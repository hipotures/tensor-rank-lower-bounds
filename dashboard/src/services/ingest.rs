//! Incremental JSONL -> SQLite ingestor (the "command" side of the CQRS split).
//!
//! Producers only ever append JSON lines. For each known file we remember
//! `(inode, byte_offset)` and on every poll read only the bytes appended since,
//! stopping at the last complete line. A shrunk file or a new inode means the
//! file was rotated or rewritten: its rows are dropped, the run's `generation`
//! is bumped (clients then reload), and the file is re-read from byte 0.
//!
//! Source directories are only read, never written, so they may be read-only
//! (e.g. an SSHFS mount of a production host).

use std::io::{Read, Seek, SeekFrom};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::Duration;

use anyhow::Result;
use serde_json::Value;
use sqlx::SqlitePool;
use tokio::sync::watch;

use crate::settings::{RunSource, Settings};
use crate::time::parse_iso_epoch;

/// Upper bound on bytes read from one file in one poll (keeps memory bounded on first ingest).
const MAX_CHUNK: u64 = 64 * 1024 * 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Status,
    Verified,
    Recubes,
    Events,
    Refits,
}

impl Kind {
    pub const ALL: [Kind; 5] = [Kind::Status, Kind::Verified, Kind::Recubes, Kind::Events, Kind::Refits];

    pub fn table(self) -> &'static str {
        match self {
            Kind::Status => "status_snapshots",
            Kind::Verified => "verified_leaves",
            Kind::Recubes => "recubes",
            Kind::Events => "controller_events",
            Kind::Refits => "controller_refits",
        }
    }
}

/// Map a file name in a run directory to its table and (if encoded in the name) target id.
pub fn classify(name: &str) -> Option<(Kind, Option<String>)> {
    let stem = name.strip_suffix(".jsonl")?;
    match stem {
        "status_history" => Some((Kind::Status, None)),
        "controller_events" => Some((Kind::Events, None)),
        "controller_refits" => Some((Kind::Refits, None)),
        _ => {
            if let Some(t) = stem.strip_prefix("verified_") {
                Some((Kind::Verified, Some(t.to_string())))
            } else {
                stem.strip_prefix("recube_trees_").map(|t| (Kind::Recubes, Some(t.to_string())))
            }
        }
    }
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct IngestStats {
    pub rows: u64,
    pub resets: u64,
}

struct Chunk {
    rel: String,
    kind: Kind,
    name_target: Option<String>,
    inode: i64,
    reset: bool,
    new_offset: i64,
    lines: Vec<Value>,
}

fn s(v: &Value, k: &str) -> Option<String> {
    v.get(k).and_then(|x| match x {
        Value::String(s) => Some(s.clone()),
        Value::Null => None,
        other => Some(other.to_string()),
    })
}
fn i(v: &Value, k: &str) -> Option<i64> {
    v.get(k).and_then(|x| x.as_i64().or_else(|| x.as_f64().map(|f| f as i64)))
}
fn f(v: &Value, k: &str) -> Option<f64> {
    v.get(k).and_then(Value::as_f64)
}

/// Read complete new lines of one file. Runs on a blocking thread.
fn read_new_lines(path: &Path, from: u64, to: u64) -> std::io::Result<(u64, Vec<Value>)> {
    let end = to.min(from + MAX_CHUNK);
    if end <= from {
        return Ok((from, Vec::new()));
    }
    let mut file = std::fs::File::open(path)?;
    file.seek(SeekFrom::Start(from))?;
    let mut buf = vec![0u8; (end - from) as usize];
    file.read_exact(&mut buf)?;
    let Some(last_nl) = buf.iter().rposition(|&b| b == b'\n') else {
        // No complete line yet (or one line longer than MAX_CHUNK: skip past it).
        return Ok(if end - from == MAX_CHUNK { (end, Vec::new()) } else { (from, Vec::new()) });
    };
    let complete = &buf[..=last_nl];
    let lines = complete
        .split(|&b| b == b'\n')
        .filter(|l| !l.iter().all(u8::is_ascii_whitespace))
        .filter_map(|l| serde_json::from_slice::<Value>(l).ok())
        .filter(Value::is_object)
        .collect();
    Ok((from + complete.len() as u64, lines))
}

/// Ingest everything new for one run in a single transaction.
pub async fn ingest_run(pool: &SqlitePool, run: &RunSource) -> Result<IngestStats> {
    let dir = run.path.clone();
    let now = crate::time::utc_now_iso();
    sqlx::query(
        "INSERT INTO runs (id, label, path, last_seen_ts) VALUES (?1, ?1, ?2, ?3)
         ON CONFLICT(id) DO UPDATE SET path = excluded.path, last_seen_ts = excluded.last_seen_ts",
    )
    .bind(&run.id)
    .bind(dir.to_string_lossy().to_string())
    .bind(&now)
    .execute(pool)
    .await?;

    let mut files: Vec<(String, Kind, Option<String>, PathBuf)> = match std::fs::read_dir(&dir) {
        Ok(rd) => rd
            .flatten()
            .filter_map(|e| {
                let name = e.file_name().to_string_lossy().to_string();
                let (kind, t) = classify(&name)?;
                Some((name, kind, t, e.path()))
            })
            .collect(),
        Err(_) => return Ok(IngestStats::default()),
    };
    files.sort_by(|a, b| a.0.cmp(&b.0));

    let known: Vec<(String, i64, i64)> =
        sqlx::query_as("SELECT file_path, inode, byte_offset FROM ingest_offsets WHERE run_id = ?")
            .bind(&run.id)
            .fetch_all(pool)
            .await?;

    let mut chunks = Vec::new();
    for (rel, kind, name_target, path) in files {
        let Ok(meta) = std::fs::metadata(&path) else { continue };
        let inode = meta.ino() as i64;
        let len = meta.len();
        let prev = known.iter().find(|k| k.0 == rel);
        let (reset, from) = match prev {
            Some(&(_, ino, off)) if ino == inode && (off as u64) <= len => (false, off as u64),
            Some(_) => (true, 0),
            None => (false, 0),
        };
        if !reset && from == len {
            continue;
        }
        let p = path.clone();
        let (new_offset, lines) = tokio::task::spawn_blocking(move || read_new_lines(&p, from, len)).await??;
        if !reset && new_offset == from {
            continue;
        }
        chunks.push(Chunk { rel, kind, name_target, inode, reset, new_offset: new_offset as i64, lines });
    }
    if chunks.is_empty() {
        return Ok(IngestStats::default());
    }

    let mut stats = IngestStats::default();
    let mut tx = pool.begin().await?;
    for c in &chunks {
        if c.reset {
            stats.resets += 1;
            sqlx::query(sqlx::AssertSqlSafe(format!("DELETE FROM {} WHERE run_id = ? AND file_path = ?", c.kind.table())))
                .bind(&run.id)
                .bind(&c.rel)
                .execute(&mut *tx)
                .await?;
        }
        for v in &c.lines {
            let Some(ts) = s(v, "ts").or_else(|| s(v, "timestamp_utc")) else { continue };
            let Some(epoch) = parse_iso_epoch(&ts) else { continue };
            let payload = v.to_string();
            let target = s(v, "target_id")
                .or_else(|| c.name_target.clone())
                .or_else(|| if c.kind == Kind::Status { s(v, "active_target") } else { None });
            let q = match c.kind {
                Kind::Status => sqlx::query(
                    "INSERT INTO status_snapshots (run_id, file_path, target_id, ts, ts_epoch, state, payload_json)
                     VALUES (?, ?, ?, ?, ?, ?, ?)",
                )
                .bind(&run.id)
                .bind(&c.rel)
                .bind(target)
                .bind(&ts)
                .bind(epoch)
                .bind(s(v, "state"))
                .bind(payload),
                Kind::Verified => sqlx::query(
                    "INSERT INTO verified_leaves (run_id, file_path, target_id, ts, ts_epoch, branch_id, rec_level, arm_id, cpu_sec, payload_json)
                     VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                )
                .bind(&run.id)
                .bind(&c.rel)
                .bind(target)
                .bind(&ts)
                .bind(epoch)
                .bind(i(v, "branch_id"))
                .bind(i(v, "rec_level"))
                .bind(s(v, "arm_id").or_else(|| s(v, "solver")))
                .bind(f(v, "cpu_sec"))
                .bind(payload),
                Kind::Recubes => sqlx::query(
                    "INSERT INTO recubes (run_id, file_path, target_id, ts, ts_epoch, branch_id, rec_level, n_cubes, reason, payload_json)
                     VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                )
                .bind(&run.id)
                .bind(&c.rel)
                .bind(target)
                .bind(&ts)
                .bind(epoch)
                .bind(i(v, "branch_id"))
                .bind(i(v, "rec_level"))
                .bind(i(v, "n_cubes"))
                .bind(s(v, "reason"))
                .bind(payload),
                Kind::Events => sqlx::query(
                    "INSERT INTO controller_events (run_id, file_path, target_id, ts, ts_epoch, event, arm_id, rec_level, payload_json)
                     VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
                )
                .bind(&run.id)
                .bind(&c.rel)
                .bind(target)
                .bind(&ts)
                .bind(epoch)
                .bind(s(v, "event"))
                .bind(s(v, "arm_id").or_else(|| s(v, "handoff_arm")))
                .bind(i(v, "rec_level"))
                .bind(payload),
                Kind::Refits => sqlx::query(
                    "INSERT INTO controller_refits (run_id, file_path, target_id, ts, ts_epoch, tier_status, payload_json)
                     VALUES (?, ?, ?, ?, ?, ?, ?)",
                )
                .bind(&run.id)
                .bind(&c.rel)
                .bind(target)
                .bind(&ts)
                .bind(epoch)
                .bind(s(v, "tier_status"))
                .bind(payload),
            };
            q.execute(&mut *tx).await?;
            stats.rows += 1;
        }
        sqlx::query(
            "INSERT INTO ingest_offsets (run_id, file_path, inode, byte_offset, generation)
             VALUES (?1, ?2, ?3, ?4, (SELECT generation FROM runs WHERE id = ?1) + ?5)
             ON CONFLICT(run_id, file_path) DO UPDATE SET
               inode = excluded.inode, byte_offset = excluded.byte_offset, generation = excluded.generation",
        )
        .bind(&run.id)
        .bind(&c.rel)
        .bind(c.inode)
        .bind(c.new_offset)
        .bind(i64::from(c.reset))
        .execute(&mut *tx)
        .await?;
    }
    sqlx::query(
        "UPDATE runs SET generation = generation + ?2, data_rev = data_rev + ?3 WHERE id = ?1",
    )
    .bind(&run.id)
    .bind(i64::from(stats.resets > 0))
    .bind(i64::from(stats.rows > 0 || stats.resets > 0))
    .execute(&mut *tx)
    .await?;
    tx.commit().await?;
    Ok(stats)
}

/// One full poll over every configured and discovered run.
pub async fn poll_once(pool: &SqlitePool, settings: &Settings) -> IngestStats {
    let mut total = IngestStats::default();
    for run in settings.discover_runs() {
        match ingest_run(pool, &run).await {
            Ok(st) => {
                total.rows += st.rows;
                total.resets += st.resets;
            }
            Err(e) => tracing::warn!(run = %run.id, error = %e, "ingest failed"),
        }
    }
    total
}

/// Background poll loop; exits promptly when `shutdown` flips to `true`.
pub async fn run_poller(pool: SqlitePool, settings: Settings, mut shutdown: watch::Receiver<bool>) {
    let period = Duration::from_millis(settings.poll_ms);
    loop {
        let st = poll_once(&pool, &settings).await;
        if st.rows > 0 || st.resets > 0 {
            tracing::info!(rows = st.rows, resets = st.resets, "ingested");
        }
        tokio::select! {
            _ = tokio::time::sleep(period) => {}
            _ = shutdown.changed() => break,
        }
        if *shutdown.borrow() {
            break;
        }
    }
}
