//! Shared read-model queries for chart modules.
//!
//! Hot columns are used for filtering/grouping; everything else is pulled from
//! `payload_json` with `json_extract`, so new producer fields need no migration.

use std::collections::BTreeMap;

use anyhow::Result;
use sqlx::SqlitePool;

use super::MarkLine;

/// Start of the bucket containing `t`.
pub fn bucket(t: i64, b: i64) -> i64 {
    t - t.rem_euclid(b.max(1))
}

fn quote_key(k: &str) -> String {
    format!("\"{}\"", k.replace('\\', "\\\\").replace('"', "\\\""))
}

/// JSON path to a per-target field of a status line: `$.targets."<tid>".<field>`.
pub fn tpath(tid: &str, field: &str) -> String {
    format!("$.targets.{}.{}", quote_key(tid), field)
}

/// JSON path to a per-target controller field: `$.adaptive_controller.targets."<tid>".<field>`.
pub fn cpath(tid: &str, field: &str) -> String {
    format!("$.adaptive_controller.targets.{}.{}", quote_key(tid), field)
}

/// Last status snapshot per bucket that mentions `tid`, with the requested JSON paths.
pub async fn status_last_per_bucket(
    pool: &SqlitePool,
    run: &str,
    tid: &str,
    b: i64,
    paths: &[String],
) -> Result<Vec<(i64, Vec<Option<f64>>)>> {
    let cols: String = (0..paths.len()).map(|i| format!(", CAST(json_extract(s.payload_json, ?{}) AS REAL)", i + 4)).collect();
    let sql = format!(
        "SELECT s.ts_epoch{cols} FROM status_snapshots s
         WHERE s.id IN (
            SELECT MAX(id) FROM status_snapshots
            WHERE run_id = ?1 AND (target_id = ?2 OR json_type(payload_json, ?3) IS NOT NULL)
            GROUP BY ts_epoch / {b}
         ) ORDER BY s.ts_epoch",
        b = b.max(1)
    );
    let mut q = sqlx::query(sqlx::AssertSqlSafe(sql)).bind(run).bind(tid).bind(format!("$.targets.{}", quote_key(tid)));
    for p in paths {
        q = q.bind(p);
    }
    use sqlx::Row;
    let rows = q.fetch_all(pool).await?;
    Ok(rows
        .iter()
        .map(|r| {
            let t: i64 = r.get(0);
            let vals = (0..paths.len()).map(|i| r.get::<Option<f64>, _>(i + 1)).collect();
            (bucket(t, b), vals)
        })
        .collect())
}

/// Latest full status payload for a run (optionally one that mentions `tid`).
pub async fn latest_status(pool: &SqlitePool, run: &str, tid: Option<&str>) -> Result<Option<serde_json::Value>> {
    let row: Option<(String,)> = match tid {
        Some(t) => {
            sqlx::query_as(
                "SELECT payload_json FROM status_snapshots WHERE run_id = ?1
                 AND (target_id = ?2 OR json_type(payload_json, ?3) IS NOT NULL) ORDER BY id DESC LIMIT 1",
            )
            .bind(run)
            .bind(t)
            .bind(format!("$.targets.{}", quote_key(t)))
            .fetch_optional(pool)
            .await?
        }
        None => {
            sqlx::query_as("SELECT payload_json FROM status_snapshots WHERE run_id = ? ORDER BY id DESC LIMIT 1")
                .bind(run)
                .fetch_optional(pool)
                .await?
        }
    };
    Ok(row.and_then(|(p,)| serde_json::from_str(&p).ok()))
}

/// One solver outcome from `controller_events` (exploit or explore).
#[derive(Debug, Clone)]
pub struct Outcome {
    pub t: i64,
    pub explore: bool,
    pub arm: String,
    pub status: String,
    pub total_cpu: f64,
    pub solve_cpu: f64,
    pub drat_sec: f64,
    pub lrat_sec: f64,
    pub zstd_sec: f64,
    pub base_cpu: Option<f64>,
    pub base_arm: Option<String>,
    pub timeout_sec: f64,
}

pub async fn outcomes(pool: &SqlitePool, run: &str, tid: &str) -> Result<Vec<Outcome>> {
    let rows: Vec<(i64, String, Option<String>, Option<String>, Option<f64>, Option<f64>, Option<f64>, Option<f64>, Option<f64>, Option<f64>, Option<String>, Option<f64>)> =
        sqlx::query_as(
            "SELECT ts_epoch, event, arm_id,
                    json_extract(payload_json, '$.status'),
                    CAST(json_extract(payload_json, '$.total_cpu_sec') AS REAL),
                    CAST(json_extract(payload_json, '$.solve_cpu_sec') AS REAL),
                    CAST(json_extract(payload_json, '$.drat_trim_sec') AS REAL),
                    CAST(json_extract(payload_json, '$.lrat_check_sec') AS REAL),
                    CAST(json_extract(payload_json, '$.zstd_sec') AS REAL),
                    CAST(json_extract(payload_json, '$.paired_base_cpu') AS REAL),
                    json_extract(payload_json, '$.paired_base_arm'),
                    CAST(json_extract(payload_json, '$.timeout_sec') AS REAL)
             FROM controller_events
             WHERE run_id = ? AND target_id = ? AND event IN ('exploit_outcome', 'explore_outcome')
             ORDER BY ts_epoch, id",
        )
        .bind(run)
        .bind(tid)
        .fetch_all(pool)
        .await?;
    Ok(rows
        .into_iter()
        .map(|r| Outcome {
            t: r.0,
            explore: r.1 == "explore_outcome",
            arm: r.2.unwrap_or_else(|| "?".into()),
            status: r.3.unwrap_or_default(),
            total_cpu: r.4.unwrap_or(0.0),
            solve_cpu: r.5.unwrap_or(0.0),
            drat_sec: r.6.unwrap_or(0.0),
            lrat_sec: r.7.unwrap_or(0.0),
            zstd_sec: r.8.unwrap_or(0.0),
            base_cpu: r.9,
            base_arm: r.10,
            timeout_sec: r.11.unwrap_or(0.0),
        })
        .collect())
}

/// Verified leaves: (ts, cpu_sec, drat_trim_sec, rec_level).
pub async fn verified(pool: &SqlitePool, run: &str, tid: &str) -> Result<Vec<(i64, f64, f64, Option<i64>)>> {
    let rows: Vec<(i64, Option<f64>, Option<f64>, Option<i64>)> = sqlx::query_as(
        "SELECT ts_epoch, cpu_sec, CAST(json_extract(payload_json, '$.drat_trim_sec') AS REAL), rec_level
         FROM verified_leaves WHERE run_id = ? AND target_id = ? ORDER BY ts_epoch, id",
    )
    .bind(run)
    .bind(tid)
    .fetch_all(pool)
    .await?;
    Ok(rows.into_iter().map(|r| (r.0, r.1.unwrap_or(0.0), r.2.unwrap_or(0.0), r.3)).collect())
}

/// Recubes: (ts, n_cubes, reason, rec_level).
pub async fn recubes(pool: &SqlitePool, run: &str, tid: &str) -> Result<Vec<(i64, i64, String, Option<i64>)>> {
    let rows: Vec<(i64, Option<i64>, Option<String>, Option<i64>)> = sqlx::query_as(
        "SELECT ts_epoch, n_cubes, reason, rec_level FROM recubes
         WHERE run_id = ? AND target_id = ? ORDER BY ts_epoch, id",
    )
    .bind(run)
    .bind(tid)
    .fetch_all(pool)
    .await?;
    Ok(rows
        .into_iter()
        .map(|r| (r.0, r.1.unwrap_or(0), r.2.unwrap_or_else(|| "?".into()), r.3))
        .collect())
}

/// Vertical markers for every non-outcome controller event (guardrails, handoffs, ...).
pub async fn event_marks(pool: &SqlitePool, run: &str, tid: &str) -> Result<Vec<MarkLine>> {
    let rows: Vec<(i64, String, Option<String>)> = sqlx::query_as(
        "SELECT ts_epoch, event, arm_id FROM controller_events
         WHERE run_id = ? AND target_id = ?
           AND event NOT IN ('exploit_outcome', 'explore_outcome', 'shadow_decision')
         ORDER BY ts_epoch, id",
    )
    .bind(run)
    .bind(tid)
    .fetch_all(pool)
    .await?;
    Ok(rows
        .into_iter()
        .map(|(t, ev, arm)| MarkLine::x_time(t, &format!("{ev}{}", arm.map(|a| format!(" {a}")).unwrap_or_default())))
        .collect())
}

/// Earliest timestamp seen for a target (used to align a baseline run).
pub async fn first_ts(pool: &SqlitePool, run: &str, tid: &str) -> Result<Option<i64>> {
    let row: (Option<i64>,) = sqlx::query_as(
        "SELECT MIN(t) FROM (
            SELECT MIN(ts_epoch) AS t FROM verified_leaves WHERE run_id = ?1 AND target_id = ?2
            UNION ALL SELECT MIN(ts_epoch) FROM controller_events WHERE run_id = ?1 AND target_id = ?2
            UNION ALL SELECT MIN(ts_epoch) FROM recubes WHERE run_id = ?1 AND target_id = ?2
            UNION ALL SELECT MIN(ts_epoch) FROM status_snapshots WHERE run_id = ?1 AND target_id = ?2)",
    )
    .bind(run)
    .bind(tid)
    .fetch_one(pool)
    .await?;
    Ok(row.0)
}

/// Pending leaves per bucket: status-reported where available, otherwise synthesized
/// from event logs as `C + Σ(n_cubes - 1 per recube) - verified`, with `C` anchored to
/// the first status snapshot (0 when the run never wrote `status_history.jsonl`).
pub async fn pending_series(pool: &SqlitePool, run: &str, tid: &str, b: i64) -> Result<BTreeMap<i64, f64>> {
    let status = status_last_per_bucket(pool, run, tid, b, &[tpath(tid, "pending")]).await?;
    let first_status: Option<(i64, f64)> = sqlx::query_as::<_, (i64, Option<f64>)>(
        "SELECT ts_epoch, CAST(json_extract(payload_json, ?3) AS REAL) FROM status_snapshots
         WHERE run_id = ?1 AND (target_id = ?2 OR json_type(payload_json, ?4) IS NOT NULL)
         ORDER BY id LIMIT 1",
    )
    .bind(run)
    .bind(tid)
    .bind(tpath(tid, "pending"))
    .bind(format!("$.targets.{}", quote_key(tid)))
    .fetch_optional(pool)
    .await?
    .and_then(|(t, v)| v.map(|v| (t, v)));

    let mut deltas: Vec<(i64, f64)> = Vec::new();
    for (t, n, _, _) in recubes(pool, run, tid).await? {
        deltas.push((t, (n - 1) as f64));
    }
    for (t, ..) in verified(pool, run, tid).await? {
        deltas.push((t, -1.0));
    }
    deltas.sort_by_key(|d| d.0);
    let anchor = match first_status {
        Some((t0, p0)) => p0 - deltas.iter().filter(|d| d.0 <= t0).map(|d| d.1).sum::<f64>(),
        None => 0.0,
    };
    let mut out = BTreeMap::new();
    let mut acc = anchor;
    for (t, d) in deltas {
        acc += d;
        out.insert(bucket(t, b), acc);
    }
    for (bt, v) in status {
        if let Some(p) = v[0] {
            out.insert(bt, p);
        }
    }
    Ok(out)
}
