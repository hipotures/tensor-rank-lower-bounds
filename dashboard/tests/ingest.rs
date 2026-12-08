//! Incremental byte-offset ingest, partial lines, truncation and inode-change resets.

mod common;

use std::io::Write;

use app::services::ingest;
use common::*;

async fn count(pool: &sqlx::SqlitePool, table: &str) -> i64 {
    sqlx::query_scalar::<_, i64>(sqlx::AssertSqlSafe(format!("SELECT COUNT(*) FROM {table}")))
        .fetch_one(pool)
        .await
        .unwrap()
}

async fn offset(pool: &sqlx::SqlitePool, file: &str) -> (i64, i64) {
    sqlx::query_as("SELECT byte_offset, inode FROM ingest_offsets WHERE run_id = 'demo' AND file_path = ?")
        .bind(file)
        .fetch_one(pool)
        .await
        .unwrap()
}

async fn rev(pool: &sqlx::SqlitePool) -> (i64, i64) {
    sqlx::query_as("SELECT generation, data_rev FROM runs WHERE id = 'demo'").fetch_one(pool).await.unwrap()
}

#[tokio::test]
async fn incremental_offsets_partial_lines_truncation_and_inode_reset() {
    let dir = tmp_dir("ingest");
    write_minute(&dir, 0);
    let st = state_for(&dir, "ingest", None).await;
    let pool = &st.pool;
    let run = &st.settings.runs[0];
    let vfile = format!("verified_{TID}.jsonl");

    let s1 = ingest::ingest_run(pool, run).await.unwrap();
    assert!(s1.rows > 0 && s1.resets == 0);
    assert_eq!(count(pool, "verified_leaves").await, 3);
    let len0 = std::fs::metadata(dir.join(&vfile)).unwrap().len() as i64;
    assert_eq!(offset(pool, &vfile).await.0, len0);
    // offsets store relative file names only
    let paths: Vec<(String,)> = sqlx::query_as("SELECT file_path FROM ingest_offsets").fetch_all(pool).await.unwrap();
    assert!(paths.iter().all(|(p,)| !p.contains('/')));

    // Idle poll: nothing new, data_rev unchanged.
    let r0 = rev(pool).await;
    assert_eq!(ingest::ingest_run(pool, run).await.unwrap().rows, 0);
    assert_eq!(rev(pool).await, r0);

    // Append one full minute plus a dangling partial line: only complete lines are taken.
    write_minute(&dir, 1);
    let mut f = std::fs::OpenOptions::new().append(true).open(dir.join(&vfile)).unwrap();
    write!(f, "{{\"ts\":\"{}\",\"cpu_sec\":1.0", iso(T0 + 119)).unwrap();
    drop(f);
    ingest::ingest_run(pool, run).await.unwrap();
    assert_eq!(count(pool, "verified_leaves").await, 6);
    let full_len = std::fs::metadata(dir.join(&vfile)).unwrap().len() as i64;
    assert!(offset(pool, &vfile).await.0 < full_len, "partial line must not be consumed");
    assert_eq!(rev(pool).await.0, 0);
    assert!(rev(pool).await.1 > r0.1);

    // Finish the partial line: it is ingested exactly once.
    let mut f = std::fs::OpenOptions::new().append(true).open(dir.join(&vfile)).unwrap();
    writeln!(f, "}}").unwrap();
    drop(f);
    ingest::ingest_run(pool, run).await.unwrap();
    assert_eq!(count(pool, "verified_leaves").await, 7);

    // Truncate (same inode, smaller size) -> rows of that file reset, generation bumped.
    std::fs::OpenOptions::new().write(true).truncate(true).open(dir.join(&vfile)).unwrap();
    common::append(&dir.join(&vfile), &serde_json::json!({"ts": iso(T0 + 5), "cpu_sec": 2.0}));
    let s = ingest::ingest_run(pool, run).await.unwrap();
    assert_eq!(s.resets, 1);
    assert_eq!(count(pool, "verified_leaves").await, 1);
    assert_eq!(rev(pool).await.0, 1);
    let other_files_events = count(pool, "controller_events").await;
    assert!(other_files_events > 0, "other files untouched by a reset");

    // Inode change (atomic replace via rename) -> reset again.
    let (_, ino_before) = offset(pool, &vfile).await;
    let tmp = dir.join("replacement.tmp");
    std::fs::write(&tmp, format!("{}\n{}\n",
        serde_json::json!({"ts": iso(T0 + 1), "cpu_sec": 1.0}),
        serde_json::json!({"ts": iso(T0 + 2), "cpu_sec": 1.0}))).unwrap();
    std::fs::rename(&tmp, dir.join(&vfile)).unwrap();
    let s = ingest::ingest_run(pool, run).await.unwrap();
    assert_eq!(s.resets, 1);
    assert_ne!(offset(pool, &vfile).await.1, ino_before);
    assert_eq!(count(pool, "verified_leaves").await, 2);
    assert_eq!(rev(pool).await.0, 2);
    assert_eq!(count(pool, "controller_events").await, other_files_events);

    let _ = std::fs::remove_dir_all(&dir);
}

#[tokio::test]
async fn runs_root_discovers_new_runs_without_restart() {
    let root = tmp_dir("root");
    let a = root.join("run_a");
    std::fs::create_dir_all(&a).unwrap();
    write_minute(&a, 0);
    std::fs::create_dir_all(root.join("not_a_run")).unwrap();
    let mut settings = state_for(&a, "root", None).await.settings;
    settings.runs.clear();
    settings.runs_root = Some(root.clone());
    let ids: Vec<String> = settings.discover_runs().into_iter().map(|r| r.id).collect();
    assert_eq!(ids, vec!["run_a"]);
    let b = root.join("run_b");
    std::fs::create_dir_all(&b).unwrap();
    std::fs::write(b.join("state.json"), "{}").unwrap();
    let ids: Vec<String> = settings.discover_runs().into_iter().map(|r| r.id).collect();
    assert_eq!(ids, vec!["run_a", "run_b"]);

    // An explicit `--run` label for a directory under runs_root wins; no duplicate entry.
    settings.runs = vec![app::settings::RunSource { id: "active".into(), path: root.join("run_a/../run_a") }];
    let ids: Vec<String> = settings.discover_runs().into_iter().map(|r| r.id).collect();
    assert_eq!(ids, vec!["active", "run_b"]);
    let _ = std::fs::remove_dir_all(&root);
}
