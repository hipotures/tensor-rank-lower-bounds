//! HTTP API: snapshot + diff == fresh snapshot, idle diffs, resets, and token auth.

mod common;

use axum::body::Body;
use axum::http::{Request, StatusCode};
use http_body_util::BodyExt;
use serde_json::Value;
use tower::ServiceExt;

use app::services::ingest;
use common::*;

async fn get(router: &axum::Router, uri: &str, headers: &[(&str, &str)]) -> (StatusCode, axum::http::HeaderMap, Vec<u8>) {
    let mut req = Request::builder().uri(uri);
    for (k, v) in headers {
        req = req.header(*k, *v);
    }
    let res = router.clone().oneshot(req.body(Body::empty()).unwrap()).await.unwrap();
    let status = res.status();
    let h = res.headers().clone();
    let body = res.into_body().collect().await.unwrap().to_bytes().to_vec();
    (status, h, body)
}

async fn get_json(router: &axum::Router, uri: &str) -> (Value, usize) {
    let (s, _, b) = get(router, uri, &[]).await;
    assert_eq!(s, StatusCode::OK, "{uri}: {}", String::from_utf8_lossy(&b));
    (serde_json::from_slice(&b).unwrap(), b.len())
}

/// Rust mirror of the frontend's generic `mergeDelta` (assets/js/app.js).
fn merge(model: &Value, delta: &Value) -> Value {
    if delta["mode"] == "full" {
        return delta.clone();
    }
    let mut out = delta.clone();
    let mut series: Vec<Value> = model["series"].as_array().unwrap().clone();
    for ds in delta["series"].as_array().unwrap() {
        match series.iter_mut().find(|s| s["name"] == ds["name"]) {
            None => series.push(ds.clone()),
            Some(cur) => {
                let new = ds["data"].as_array().unwrap();
                if let Some(first) = new.first() {
                    let fx = first[0].as_i64().unwrap();
                    let mut data: Vec<Value> =
                        cur["data"].as_array().unwrap().iter().filter(|p| p[0].as_i64().unwrap() < fx).cloned().collect();
                    data.extend(new.iter().cloned());
                    cur["data"] = Value::Array(data);
                }
            }
        }
    }
    out["series"] = Value::Array(series);
    out
}

fn comparable(chart: &Value) -> Value {
    serde_json::json!({
        "id": chart["id"], "kind": chart["kind"], "series": chart["series"],
        "mark_lines": chart["mark_lines"], "y_axes": chart["y_axes"], "cursor_ts": chart["cursor_ts"],
    })
}

#[tokio::test]
async fn snapshot_plus_diff_equals_fresh_snapshot_and_idle_diff_is_tiny() {
    let dir = tmp_dir("api");
    for k in 0..5 {
        write_minute(&dir, k);
    }
    write_state(&dir);
    let st = state_for(&dir, "api", None).await;
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let router = app::server::router(st.clone()).await.unwrap();

    let (runs, _) = get_json(&router, "/api/runs").await;
    assert_eq!(runs["runs"][0]["targets"][0], TID, "target discovered from data");
    let (index_status, _, index) = get(&router, "/", &[]).await;
    assert_eq!(index_status, StatusCode::OK);
    assert!(String::from_utf8_lossy(&index).contains("./vendor/frontier-dash/js/app.js"));
    let (asset_status, ..) = get(&router, "/vendor/frontier-dash/vendor/echarts.min.js", &[]).await;
    assert_eq!(asset_status, StatusCode::OK);

    let (snap1, _) = get_json(&router, "/api/runs/demo/snapshot?bucket_sec=60").await;
    assert_eq!(snap1["target_id"], TID);
    let charts1 = snap1["charts"].as_array().unwrap();
    assert!(charts1.len() >= 6);
    let chart = |id: &str| charts1.iter().find(|c| c["id"] == id).unwrap_or_else(|| panic!("chart {id} missing")).clone();
    for id in ["host_memory", "host_load_disk", "branch_progress", "proof_size", "solver_throughput", "ml_accuracy"] {
        let c = chart(id);
        assert!(c["series"].as_array().unwrap().iter().any(|s| !s["data"].as_array().unwrap().is_empty()), "{id} empty");
    }
    let closure = chart("certified_closure");
    assert!(closure["series"].as_array().unwrap().iter().all(|s|
        s["data"].as_array().unwrap().iter().all(|p| p[1].is_null())));
    let rate = snap1["kpis"].as_array().unwrap().iter().find(|k| k["key"] == "solved_per_hour").unwrap();
    assert_eq!(rate["value"], "15");
    // nested `$.host.*` extraction
    let hm = chart("host_memory");
    let tree = hm["series"].as_array().unwrap().iter().find(|s| s["name"] == "solver tree RSS MB").unwrap();
    assert_eq!(tree["data"].as_array().unwrap().last().unwrap()[1], 940);
    let hl = chart("host_load_disk");
    assert!(hl["series"].as_array().unwrap().iter().any(|s| s["name"] == "load 15m"));
    assert!(hl["mark_lines"].as_array().unwrap().iter().any(|m| m["value"] == 4.0));
    // per-branch pending from state.json, horizontal category chart
    let bp = chart("branch_progress");
    assert_eq!(bp["horizontal"], true);
    let pend = bp["series"].as_array().unwrap().iter().find(|s| s["name"] == "pending").unwrap();
    assert_eq!(pend["data"][0], serde_json::json!(["b000", 2]));
    // ML accuracy notes summarise soft timeouts and handoffs
    let notes = chart("ml_accuracy")["notes"].to_string();
    assert!(notes.contains("soft-timeout leaves") && notes.contains("specialist handoffs 1"), "{notes}");
    // CPU pipeline never exceeds the stage concurrency of the fixture (3 leaves / minute)
    let cpu = chart("cpu_pipeline");
    let max_cores: f64 = cpu["series"].as_array().unwrap().iter().filter(|s| s["stack"] == "cpu")
        .flat_map(|s| s["data"].as_array().unwrap().iter().map(|p| p[1].as_f64().unwrap_or(0.0))).fold(0.0, f64::max);
    assert!(max_cores < 3.0, "per-stage cores must be spread over run time, got {max_cores}");
    // top features: horizontal, descending
    let tf = chart("refit_features");
    assert_eq!(tf["horizontal"], true);
    assert_eq!(tf["series"][0]["data"][0][0], "f1");
    assert_eq!(tf["notes"][0], "top 2 features (producer logs no more)");
    // auto bucket when bucket_sec is omitted (short fixture -> 1 min)
    let (auto, _) = get_json(&router, "/api/runs/demo/snapshot").await;
    assert_eq!(auto["bucket_sec"], 60);
    // KPI strip surfaces host RAM / solver tree
    let host_kpi = snap1["kpis"].as_array().unwrap().iter().find(|k| k["key"] == "host").unwrap().clone();
    assert_eq!(host_kpi["value"], "24.0 / 64 GB");
    assert!(host_kpi["sub"].as_str().unwrap().contains("940 MB · 5 procs"));
    assert!(charts1.iter().all(|c| c["series"].is_array() && c["mode"] == "full"));
    let gen1 = snap1["gen"].as_i64().unwrap();
    let rev1 = snap1["data_rev"].as_i64().unwrap();
    let since = snap1["cursor"]["last_bucket_ts"].as_i64().unwrap();

    // Idle diff: unchanged and tiny.
    let (idle, idle_len) =
        get_json(&router, &format!("/api/runs/demo/diff?bucket_sec=60&gen={gen1}&since_rev={rev1}&since_bucket_ts={since}")).await;
    assert_eq!(idle["unchanged"], true);
    assert!(idle_len < 200, "idle diff should be tiny, got {idle_len} B");

    // New data arrives.
    for k in 5..7 {
        write_minute(&dir, k);
    }
    append(&dir.join("status_history.jsonl"), &serde_json::json!({
        "ts": iso(T0 + 7 * 60), "state": "STOPPED", "active_target": TID,
        "targets": {TID: {"status": "ACTIVE", "total_verified":21, "pending":3, "in_flight":0,
             "certified_closure":{"closed_fraction":0.75,"closed_weight_per_cpu_h":null,"closed_roots":0,"roots":5}}}
    }));
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let (delta, delta_len) =
        get_json(&router, &format!("/api/runs/demo/diff?bucket_sec=60&gen={gen1}&since_rev={rev1}&since_bucket_ts={since}")).await;
    assert!(delta["data_rev"].as_i64().unwrap() > rev1);
    let (fresh, fresh_len) = get_json(&router, "/api/runs/demo/snapshot?bucket_sec=60").await;
    assert!(delta_len < fresh_len, "diff ({delta_len} B) must be smaller than a snapshot ({fresh_len} B)");

    let fresh_charts = fresh["charts"].as_array().unwrap();
    for fc in fresh_charts {
        let id = &fc["id"];
        let old = charts1.iter().find(|c| &c["id"] == id).unwrap();
        let d = delta["charts"].as_array().unwrap().iter().find(|c| &c["id"] == id).unwrap();
        if fc["x_axis"]["type"] == "time" {
            assert_eq!(d["mode"], "append_or_update_tail", "chart {id}");
        }
        assert_eq!(comparable(&merge(old, d)), comparable(fc), "chart {id}: snapshot+diff != fresh snapshot");
    }
    assert_eq!(delta["kpis"], fresh["kpis"]);
    let closure = fresh_charts.iter().find(|c| c["id"] == "certified_closure").unwrap();
    let last = |i: usize| closure["series"][i]["data"].as_array().unwrap().last().unwrap()[1].clone();
    assert_eq!(last(0).as_f64(), Some(75.0));
    assert_eq!(closure["notes"][0], "0/5 roots closed");
    assert!(!closure["notes"].to_string().contains("Last hour"));
    assert!(last(1).is_null());
    let state = fresh["kpis"].as_array().unwrap().iter().find(|k| k["key"] == "status").unwrap();
    assert_eq!(state["value"], "STOPPED");
    append(&dir.join("status_history.jsonl"), &serde_json::json!({
        "ts": iso(T0 + 7200), "state": "RUNNING", "active_target": TID,
        "targets": {TID: {"status": "ACTIVE", "total_verified":21}}
    }));
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let (later, _) = get_json(&router, "/api/runs/demo/snapshot?bucket_sec=60").await;
    let rate = later["kpis"].as_array().unwrap().iter().find(|k| k["key"] == "solved_per_hour").unwrap();
    assert_eq!(rate["value"], "0");

    // A generation change forces a client reset.
    let (reset, _) = get_json(&router, &format!("/api/runs/demo/diff?bucket_sec=60&gen={}&since_rev=0", gen1 + 7)).await;
    assert_eq!(reset["reset"], true);

    // Unknown run -> 404.
    let (s, ..) = get(&router, "/api/runs/nope/snapshot", &[]).await;
    assert_eq!(s, StatusCode::NOT_FOUND);

    let _ = std::fs::remove_dir_all(&dir);
}

#[tokio::test]
async fn auth_token_protects_api_and_page() {
    let dir = tmp_dir("auth");
    write_minute(&dir, 0);
    let st = state_for(&dir, "auth", Some("s3cret")).await;
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let router = app::server::router(st).await.unwrap();

    assert_eq!(get(&router, "/api/runs", &[]).await.0, StatusCode::UNAUTHORIZED);
    assert_eq!(get(&router, "/", &[]).await.0, StatusCode::UNAUTHORIZED);
    assert_eq!(get(&router, "/api/runs", &[("authorization", "Bearer wrong")]).await.0, StatusCode::UNAUTHORIZED);
    assert_eq!(get(&router, "/api/runs", &[("authorization", "Bearer s3cret")]).await.0, StatusCode::OK);
    assert_eq!(get(&router, "/?token=wrong", &[]).await.0, StatusCode::UNAUTHORIZED);

    let (s, h, _) = get(&router, "/?token=s3cret", &[]).await;
    assert_eq!(s, StatusCode::SEE_OTHER);
    assert_eq!(h.get("location").unwrap(), "./");
    let cookie = h.get("set-cookie").unwrap().to_str().unwrap().to_string();
    assert!(cookie.contains("HttpOnly"), "{cookie}");
    let pair = cookie.split(';').next().unwrap().to_string();
    assert_eq!(get(&router, "/", &[("cookie", &pair)]).await.0, StatusCode::OK);
    assert_eq!(get(&router, "/api/runs", &[("cookie", &pair)]).await.0, StatusCode::OK);

    let _ = std::fs::remove_dir_all(&dir);
}

#[tokio::test]
async fn legacy_flat_host_keys_still_chart() {
    let dir = tmp_dir("legacy");
    write_minute(&dir, 0);
    // An older status line: no nested `host` object, only flat keys.
    std::fs::write(
        dir.join("status_history.jsonl"),
        format!("{}\n", serde_json::json!({"ts": iso(T0 + 59), "active_target": TID,
            "targets": {TID: {"pending": 3}}, "host_loadavg_1m": 7.5, "proc_tree_rss_mb": 321.0,
            "host_mem_used_gb": 9.0})),
    )
    .unwrap();
    let st = state_for(&dir, "legacy", None).await;
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let router = app::server::router(st).await.unwrap();
    let (snap, _) = get_json(&router, "/api/runs/demo/snapshot?bucket_sec=60").await;
    let find = |chart: &str, series: &str| -> Value {
        let c = snap["charts"].as_array().unwrap().iter().find(|c| c["id"] == chart).unwrap();
        c["series"].as_array().unwrap().iter().find(|s| s["name"] == series).unwrap()["data"][0][1].clone()
    };
    assert_eq!(find("host_load_disk", "load 1m"), 7.5);
    assert_eq!(find("host_memory", "solver tree RSS MB"), 321);
    assert_eq!(find("host_memory", "host mem used GB"), 9);
    let _ = std::fs::remove_dir_all(&dir);
}

#[tokio::test]
async fn empty_or_missing_runs_root_is_reported_and_recovers() {
    let base = tmp_dir("noruns");
    let root = base.join("runs");
    let db = base.join("cache.db");
    let settings = app::settings::Settings {
        bind: "127.0.0.1:0".parse().unwrap(),
        runs: vec![],
        runs_root: Some(root.clone()),
        db: db.clone(),
        poll_ms: 1000,
        auth_token: None,
    };
    let pool = app::services::db::open(&db).await.unwrap();
    let st = app::services::AppState { pool: pool.clone(), settings: settings.clone() };
    let router = app::server::router(st).await.unwrap();

    // Missing root: empty list, and the response says why.
    ingest::poll_once(&pool, &settings).await;
    let (r, _) = get_json(&router, "/api/runs").await;
    assert_eq!(r["runs"].as_array().unwrap().len(), 0);
    assert_eq!(r["watch"]["runs_root_exists"], false);
    let shown = r["watch"]["runs_root"].as_str().unwrap();
    assert!(std::path::Path::new(shown).is_absolute(), "{shown}");
    assert!(shown.ends_with("runs"), "{shown}");

    // Root exists but holds no runs.
    std::fs::create_dir_all(&root).unwrap();
    let (r, _) = get_json(&router, "/api/runs").await;
    assert_eq!(r["runs"].as_array().unwrap().len(), 0);
    assert_eq!(r["watch"]["runs_root_exists"], true);

    // A run appears: the next poll discovers it without a restart.
    let run = root.join("r1");
    std::fs::create_dir_all(&run).unwrap();
    write_minute(&run, 0);
    ingest::poll_once(&pool, &settings).await;
    let (r, _) = get_json(&router, "/api/runs").await;
    assert_eq!(r["runs"][0]["id"], "r1");
    assert_eq!(r["runs"][0]["targets"][0], TID);

    let _ = std::fs::remove_dir_all(&base);
}

#[tokio::test]
async fn downtime_breaks_lines_and_diff_carries_the_hole() {
    let dir = tmp_dir("gap");
    for k in 0..5 {
        write_minute(&dir, k);
    }
    write_state(&dir);
    let st = state_for(&dir, "gap", None).await;
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let router = app::server::router(st.clone()).await.unwrap();
    let (snap1, _) = get_json(&router, "/api/runs/demo/snapshot?bucket_sec=60").await;
    let charts1 = snap1["charts"].as_array().unwrap().clone();
    let (gen1, rev1) = (snap1["gen"].as_i64().unwrap(), snap1["data_rev"].as_i64().unwrap());
    let since = snap1["cursor"]["last_bucket_ts"].as_i64().unwrap();
    let nulls = |c: &Value| -> usize {
        c["series"].as_array().unwrap().iter().filter(|s| s["type"] == "line")
            .flat_map(|s| s["data"].as_array().unwrap().iter()).filter(|p| p[1].is_null()).count()
    };
    let cpu1 = charts1.iter().find(|c| c["id"] == "cpu_pipeline").unwrap();
    assert_eq!(nulls(cpu1), 0, "no downtime yet");

    // The run stops for 15 minutes (no status lines), then resumes.
    for k in 20..23 {
        write_minute(&dir, k);
    }
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let (delta, _) =
        get_json(&router, &format!("/api/runs/demo/diff?bucket_sec=60&gen={gen1}&since_rev={rev1}&since_bucket_ts={since}")).await;
    let (fresh, _) = get_json(&router, "/api/runs/demo/snapshot?bucket_sec=60").await;
    let fresh_charts = fresh["charts"].as_array().unwrap();

    let cpu = fresh_charts.iter().find(|c| c["id"] == "cpu_pipeline").unwrap();
    let eff = cpu["series"].as_array().unwrap().iter().find(|s| s["name"] == "eff_par").unwrap();
    let data = eff["data"].as_array().unwrap();
    let hole = data.iter().position(|p| p[1].is_null()).expect("eff_par must have a hole across the downtime");
    let (before, at, after) = (data[hole - 1][0].as_i64().unwrap(), data[hole][0].as_i64().unwrap(), data[hole + 1][0].as_i64().unwrap());
    assert!(before < at && at < after && after - before >= 15 * 60_000, "{before} {at} {after}");

    for fc in fresh_charts {
        let id = &fc["id"];
        let old = charts1.iter().find(|c| &c["id"] == id).unwrap();
        let d = delta["charts"].as_array().unwrap().iter().find(|c| &c["id"] == id).unwrap();
        assert_eq!(comparable(&merge(old, d)), comparable(fc), "chart {id}: snapshot+diff != fresh snapshot");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

fn tier_kpi(snap: &Value) -> Value {
    snap["kpis"].as_array().unwrap().iter().find(|k| k["key"] == "tier").unwrap().clone()
}

#[tokio::test]
async fn cuber_legacy_run_has_no_readout() {
    let dir = tmp_dir("cuber-legacy");
    for k in 0..4 {
        write_minute(&dir, k); // status + recube lines without any cuber field
    }
    write_state(&dir);
    let st = state_for(&dir, "cuber-legacy", None).await;
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let router = app::server::router(st).await.unwrap();
    let (snap, _) = get_json(&router, "/api/runs/demo/snapshot?bucket_sec=60").await;

    let c = &snap["cuber"];
    assert!(c["mode"].is_null() && c["session"].is_null() && c["label"].is_null(), "{c}");
    assert_eq!(c["trees"], serde_json::json!({"legacy": 2}), "untagged splits count as legacy");
    let tier = tier_kpi(&snap);
    assert_eq!(tier["sub"], "R² gate off · tail gate off", "legacy subtitle unchanged");
    assert!(tier.get("title").is_none());
    assert!(!snap.to_string().contains("undefined"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[tokio::test]
async fn cuber_mixed_history_counts_session_and_tree() {
    let dir = tmp_dir("cuber-mixed");
    for k in 0..4 {
        write_minute(&dir, k); // 2 legacy (untagged) splits
    }
    write_state(&dir);
    let t = T0 + 5 * 60;
    for (i, tag) in ["march_cu", "factor_lookahead", "factor_lookahead", "factor_lookahead"].iter().enumerate() {
        append(
            &dir.join(format!("recube_trees_{TID}.jsonl")),
            &serde_json::json!({"ts": iso(t + i as i64), "branch_id": 1, "rec_level": 2, "next_level": 3,
                                "reason": "TIMEOUT", "n_cubes": 4, "cuber": tag}),
        );
    }
    // A newer producer session: cuber fields both run-wide and per target.
    append(
        &dir.join("status_history.jsonl"),
        &serde_json::json!({"ts": iso(t + 30), "state": "RUNNING", "active_target": TID, "effective_parallelism": 3.0,
            "cuber_mode": "auto", "cuber_counts": {"factor_lookahead": 3, "march_cu": 0},
            "targets": {TID: {"status": "ACTIVE", "pending": 40, "total_verified": 20}},
            "adaptive_controller": {"targets": {TID: {"tier_status": "2(active)",
                "cuber_counts": {"factor_lookahead": 3, "march_cu": 0}}}}}),
    );
    let st = state_for(&dir, "cuber-mixed", None).await;
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let router = app::server::router(st).await.unwrap();
    let (snap, _) = get_json(&router, "/api/runs/demo/snapshot?bucket_sec=60").await;

    let c = &snap["cuber"];
    assert_eq!(c["mode"], "auto");
    assert_eq!(c["session"], serde_json::json!({"factor_lookahead": 3, "march_cu": 0}));
    assert_eq!(c["trees"], serde_json::json!({"factor_lookahead": 3, "legacy": 2, "march_cu": 1}));
    assert_eq!(c["label"], "cuber: auto · FL 3 / MC 1");
    let tier = tier_kpi(&snap);
    assert_eq!(tier["sub"], "cuber: auto · FL 3 / MC 1 · gates off");
    let title = tier["title"].as_str().unwrap();
    assert!(title.contains("session splits: factor_lookahead 3, march_cu 0"), "{title}");
    assert!(title.contains("legacy 2") && title.contains("tail gate off"), "{title}");

    // The diff carries the same summary, so the KPI stays live.
    let (generation, rev) = (snap["gen"].as_i64().unwrap(), snap["data_rev"].as_i64().unwrap() - 1);
    let (d, _) = get_json(&router, &format!("/api/runs/demo/diff?bucket_sec=60&gen={generation}&since_rev={rev}")).await;
    assert_eq!(d["cuber"], *c);
    let _ = std::fs::remove_dir_all(&dir);
}

#[tokio::test]
async fn fallback_counts_coverage_once_and_excludes_it_from_controller_decisions() {
    use app::charts::sql::{ebf_fallback, pending_series};
    use serde_json::json;
    let dir = tmp_dir("coverage");
    append(&dir.join("status_history.jsonl"), &json!({
        "ts": iso(T0), "active_target": TID, "targets": {TID: {"pending": 100}}
    }));
    append(&dir.join(format!("recube_trees_{TID}.jsonl")), &json!({
        "ts": iso(T0+60), "n_cubes": 4, "ref_tag": "coverage"
    }));
    let verified = dir.join(format!("verified_{TID}.jsonl"));
    append(&verified, &json!({"ts": iso(T0+65), "is_refutation": true, "branch_tag": "coverage"}));
    for j in 0..19 {
        append(&verified, &json!({"ts": iso(T0+120+j)}));
    }
    let st = state_for(&dir, "coverage", None).await;
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let pending = pending_series(&st.pool, "demo", TID, 60).await.unwrap();
    assert_eq!(pending[&(T0+60)], 103.);
    assert_eq!(pending[&(T0+120)], 84.);
    let ebf = ebf_fallback(&st.pool, "demo", TID, 60, 200).await.unwrap();
    assert_eq!(ebf[&(T0+120)], 4. / 20.);
}

#[tokio::test]
async fn closure_reports_last_hour_separately_from_cumulative_rate() {
    let dir = tmp_dir("closure-rate");
    write_minute(&dir, 0);
    for (minute, cpu, weight) in [(1, 3600, 4.99990), (61, 10800, 4.99994)] {
        append(&dir.join("status_history.jsonl"), &serde_json::json!({
            "ts": iso(T0 + minute * 60), "active_target": TID,
            "targets": {TID: {"cpu_sec":cpu, "certified_closure":{
                "closed_roots":0,"roots":5,"closed_fraction":weight/5.0,
                "closed_weight":weight,"closed_weight_per_cpu_h":weight*3600.0/cpu as f64
            }}}
        }));
    }
    let st = state_for(&dir, "closure-rate", None).await;
    ingest::ingest_run(&st.pool, &st.settings.runs[0]).await.unwrap();
    let router = app::server::router(st).await.unwrap();
    let (snap, _) = get_json(&router, "/api/runs/demo/snapshot?bucket_sec=60").await;
    let chart = snap["charts"].as_array().unwrap().iter().find(|c| c["id"] == "certified_closure").unwrap();
    assert_eq!(chart["notes"][0], "0/5 roots closed");
    assert_eq!(chart["notes"][1], "Last hour 2.000e-5 root weight / CPU-h");
    let _ = std::fs::remove_dir_all(&dir);
}
