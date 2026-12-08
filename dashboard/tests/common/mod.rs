//! Synthetic run-directory fixtures (no real run data is used in tests).
#![allow(dead_code)]

use std::fs::OpenOptions;
use std::io::Write;
use std::path::{Path, PathBuf};

use serde_json::json;

pub const T0: i64 = 1_800_000_000; // fixed epoch, aligned to 60 s buckets
pub const TID: &str = "t_demo";

pub fn iso(t: i64) -> String {
    app::time::epoch_to_iso(t)
}

pub fn tmp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("fdash-test-{tag}-{}-{}", std::process::id(), app::time::now_epoch()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

pub fn append(path: &Path, line: &serde_json::Value) {
    let mut f = OpenOptions::new().create(true).append(true).open(path).unwrap();
    writeln!(f, "{line}").unwrap();
}

/// Append one minute of synthetic activity starting at `t` (minute index `k`).
pub fn write_minute(dir: &Path, k: i64) {
    let t = T0 + k * 60;
    let arms = ["arm_a", "arm_b"];
    for j in 0..3 {
        let ts = iso(t + 5 + j * 15);
        let arm = arms[(k + j) as usize % 2];
        append(
            &dir.join(format!("verified_{TID}.jsonl")),
            &json!({"ts": ts, "branch_id": j, "rec_level": (k % 4), "arm_id": arm, "cpu_sec": 1.5 + (k * 3 + j) as f64 % 7.0,
                    "drat_trim_sec": 0.4, "conflicts": 1000 + 10 * k, "raw_lrat_bytes": 4_000_000 + 1000 * k,
                    "lrat_zst_bytes": if j == 0 { 1_000_000 } else { 0 }}),
        );
        append(
            &dir.join("controller_events.jsonl"),
            &json!({"event": "exploit_outcome", "ts": ts, "target_id": TID, "arm_id": arm, "status": "UNSAT",
                    "rec_level": (k % 4), "solve_cpu_sec": 1.2 + 40.0 * (j == 2) as i64 as f64, "drat_trim_sec": 0.4,
                    "lrat_check_sec": 0.1, "total_cpu_sec": 1.7 + 40.0 * (j == 2) as i64 as f64,
                    "timeout_sec": if j == 1 { 30.0 } else { 60.0 }, "expected_cpu_sec": 1.5}),
        );
    }
    append(
        &dir.join("controller_events.jsonl"),
        &json!({"event": "explore_outcome", "ts": iso(t + 50), "target_id": TID, "arm_id": "arm_b", "status": "UNSAT",
                "solve_cpu_sec": 2.0, "drat_trim_sec": 0.5, "lrat_check_sec": 0.1, "total_cpu_sec": 2.6,
                "paired_base_arm": "arm_a", "paired_base_cpu": 3.0 + (k % 3) as f64, "timeout_sec": 30.0}),
    );
    if k % 2 == 0 {
        append(
            &dir.join(format!("recube_trees_{TID}.jsonl")),
            &json!({"ts": iso(t + 30), "branch_id": 0, "rec_level": k % 4, "next_level": k % 4 + 1,
                    "reason": if k % 4 == 0 { "TIMEOUT" } else { "PREDICTED" }, "n_cubes": if k % 4 == 0 { 4 } else { 8 }}),
        );
    }
    if k % 3 == 0 {
        append(
            &dir.join("controller_refits.jsonl"),
            &json!({"ts": iso(t + 40), "target_id": TID, "tier_status": "2(active)", "val_reg_r2": 0.1 + k as f64 * 0.01,
                    "val_tail_auc": 0.7, "fit_ms": 20.0, "top_features": [["f1", 0.5], ["f2", 0.3]]}),
        );
    }
    if k == 3 {
        append(
            &dir.join("controller_events.jsonl"),
            &json!({"event": "specialist_handoff", "ts": iso(t + 46), "target_id": TID, "rec_level": 3,
                    "orig_arm": "arm_b", "handoff_arm": "arm_a", "specialist_cpu_sec": 5.0, "handoff_cpu_sec": 2.0}),
        );
    }
    if k == 2 {
        append(
            &dir.join("controller_events.jsonl"),
            &json!({"event": "guardrail_demote", "ts": iso(t + 45), "target_id": TID, "arm_id": "arm_b", "reason": "test"}),
        );
    }
    append(
        &dir.join("status_history.jsonl"),
        &json!({"ts": iso(t + 59), "state": "RUNNING", "active_target": TID, "effective_parallelism": 3.5,
                "active_solve_tokens": 3, "active_verify_tokens": 1, "max_cpu_slots": 4, "session_fallbacks": 0,
                "solved_per_hour": 180.0, "lrat_archive_gb": 0.5 + 0.01 * k as f64, "free_disk_gb": 100.0 - k as f64,
                "free_tmp_gb": 50.0,
                "host": {"load_1m": 2.0 + 0.1 * k as f64, "load_5m": 1.8, "load_15m": 1.5, "host_mem_total_gb": 64.0,
                         "host_mem_used_gb": 20.0 + k as f64, "host_mem_available_gb": 44.0 - k as f64,
                         "orch_rss_mb": 18.0, "tree_rss_mb": 900.0 + 10.0 * k as f64, "tree_procs": 5},
                "targets": {TID: {"status": "ACTIVE", "pending": 50 - k, "total_verified": 3 * (k + 1), "cpu_sec": 10.0 * k as f64}},
                "adaptive_controller": {"guardrail_demotions": 0, "targets": {TID: {"effective_branching_factor": 0.9, "tier_status": "2(active)"}}}}),
    );
}

pub async fn state_for(dir: &Path, tag: &str, token: Option<&str>) -> app::services::AppState {
    let db = tmp_dir(&format!("{tag}-db")).join("cache.db");
    let settings = app::settings::Settings {
        bind: "127.0.0.1:0".parse().unwrap(),
        runs: vec![app::settings::RunSource { id: "demo".into(), path: dir.to_path_buf() }],
        runs_root: None,
        db: db.clone(),
        poll_ms: 1000,
        auth_token: token.map(str::to_string),
    };
    let pool = app::services::db::open(&db).await.unwrap();
    app::services::AppState { pool, settings }
}

/// A `state.json` with pending specs on branches 0 and 2.
pub fn write_state(dir: &Path) {
    let state = json!({"targets": {TID: {"pending_specs": [
        {"branch_id": 0}, {"branch_id": 0}, {"branch_id": 2}
    ]}}});
    std::fs::write(dir.join("state.json"), state.to_string()).unwrap();
}
