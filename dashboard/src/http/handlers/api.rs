//! Read-only JSON API. All chart data flows through the chart registry.

use laravel::prelude::*;
use axum::extract::Query;
use serde::Deserialize;
use serde_json::{Value, json};

use crate::charts::{self, ChartQuery};
use crate::services::AppState;
use crate::services::read_model::{self, RunRev};

/// Query string shared by `snapshot` and `diff`.
///
/// Note: plain serde + Axum's `Query` here, because `#[laravel::query]` (0.2) cannot
/// express a field named `gen` (a reserved keyword in Rust 2024).
#[derive(Debug, Default, Deserialize)]
pub struct ViewParams {
    pub target: Option<String>,
    /// Bucket size; when absent it is chosen from the target's time span
    /// (< 2 h → 1 min, 2–12 h → 5 min, > 12 h → 15 min).
    pub bucket_sec: Option<i64>,
    pub baseline: Option<String>,
    #[serde(rename = "gen")]
    pub generation: Option<i64>,
    pub since_rev: Option<i64>,
    pub since_bucket_ts: Option<i64>,
    /// Alias of `since_bucket_ts` (cursor naming used by the snapshot response).
    pub last_bucket_ts: Option<i64>,
}

/// Default bucket for a run span in seconds.
pub fn auto_bucket(span_sec: i64) -> i64 {
    match span_sec {
        s if s < 2 * 3600 => 60,
        s if s <= 12 * 3600 => 300,
        _ => 900,
    }
}

fn err(status: StatusCode, msg: &str) -> Response {
    Json(json!({ "error": msg })).with_status(status)
}

fn internal(e: anyhow::Error) -> Response {
    tracing::warn!(error = %e, "api error");
    err(StatusCode::INTERNAL_SERVER_ERROR, "internal error")
}

/// GET /api/runs
pub async fn runs(state: Inject<AppState>) -> Response {
    match runs_inner(&state).await {
        Ok(v) => Json(v).into_response(),
        Err(e) => internal(e),
    }
}

async fn runs_inner(state: &AppState) -> anyhow::Result<Value> {
    let rows: Vec<(String, String, Option<String>, i64, i64)> =
        sqlx::query_as("SELECT id, label, last_seen_ts, generation, data_rev FROM runs ORDER BY id")
            .fetch_all(&state.pool)
            .await?;
    // Only runs that are configured/discovered right now (the cache may hold older ones).
    let watched: Vec<String> = state.settings.discover_runs().into_iter().map(|r| r.id).collect();
    let mut out = Vec::new();
    for (id, label, last_seen, generation, data_rev) in rows.into_iter().filter(|r| watched.contains(&r.0)) {
        let targets = read_model::targets(&state.pool, &id).await?;
        let active = read_model::default_target(&state.pool, &id).await?;
        let kpis = match &active {
            Some(t) => serde_json::to_value(read_model::kpis(&state.pool, &id, t).await?)?,
            None => json!([]),
        };
        out.push(json!({
            "id": id, "label": label, "last_seen_ts": last_seen,
            "gen": generation, "data_rev": data_rev,
            "targets": targets, "active_target": active, "kpis": kpis,
        }));
    }
    // What the server watches, so the UI can explain an empty run list.
    let (runs_root, runs_root_exists) = match state.settings.runs_root_status() {
        Some((p, ok)) => (Some(p.display().to_string()), ok),
        None => (None, false),
    };
    Ok(json!({
        "runs": out,
        "watch": {
            "runs_root": runs_root,
            "runs_root_exists": runs_root_exists,
            "explicit_runs": state.settings.runs.len(),
        },
    }))
}

struct Resolved {
    q: ChartQuery,
    rev: RunRev,
    targets: Vec<String>,
}

async fn resolve(state: &AppState, run_id: &str, p: &ViewParams) -> anyhow::Result<Option<Resolved>> {
    let Some(main) = read_model::run_rev(&state.pool, run_id).await? else { return Ok(None) };
    let targets = read_model::targets(&state.pool, run_id).await?;
    let target_id = match &p.target {
        Some(t) if targets.contains(t) => t.clone(),
        _ => read_model::default_target(&state.pool, run_id).await?.unwrap_or_default(),
    };
    let mut rev = main;
    let mut baseline = None;
    if let Some(b) = p.baseline.as_ref().filter(|b| b.as_str() != run_id)
        && let Some(brev) = read_model::run_rev(&state.pool, b).await?
    {
        let bt = read_model::targets(&state.pool, b).await?;
        let btid = if bt.contains(&target_id) { Some(target_id.clone()) } else { bt.into_iter().next() };
        if let Some(btid) = btid {
            rev.generation += brev.generation;
            rev.data_rev += brev.data_rev;
            baseline = Some((b.clone(), btid));
        }
    }
    let bucket_sec = match p.bucket_sec {
        Some(b) if (10..=86_400).contains(&b) => b,
        _ => {
            let span = crate::charts::sql::span(&state.pool, run_id, &target_id).await?;
            auto_bucket(span.map(|(a, b)| b - a).unwrap_or(0))
        }
    };
    Ok(Some(Resolved { q: ChartQuery { run_id: run_id.to_string(), target_id, bucket_sec, baseline }, rev, targets }))
}

async fn cursor(state: &AppState, r: &Resolved, charts: &[charts::ChartDelta]) -> anyhow::Result<Value> {
    let mut c = read_model::cursor_ids(&state.pool, &r.q.run_id).await?;
    c["gen"] = json!(r.rev.generation);
    c["data_rev"] = json!(r.rev.data_rev);
    c["last_bucket_ts"] = json!(charts.iter().filter_map(|d| d.cursor_ts).max());
    Ok(c)
}

/// GET /api/runs/{run_id}/snapshot
pub async fn snapshot(state: Inject<AppState>, Params(run_id): Params<String>, Query(p): Query<ViewParams>) -> Response {
    match snapshot_inner(&state, &run_id, &p).await {
        Ok(Some(v)) => Json(v).into_response(),
        Ok(None) => err(StatusCode::NOT_FOUND, "unknown run"),
        Err(e) => internal(e),
    }
}

pub async fn snapshot_inner(state: &AppState, run_id: &str, p: &ViewParams) -> anyhow::Result<Option<Value>> {
    let Some(r) = resolve(state, run_id, p).await? else { return Ok(None) };
    let charts = charts::snapshot_all(&state.pool, &r.q, r.rev.data_rev).await;
    let cursor = cursor(state, &r, &charts).await?;
    Ok(Some(json!({
        "run_id": r.q.run_id, "target_id": r.q.target_id, "targets": r.targets,
        "baseline": r.q.baseline.as_ref().map(|b| &b.0),
        "bucket_sec": r.q.bucket_sec, "gen": r.rev.generation, "data_rev": r.rev.data_rev,
        "cursor": cursor,
        "kpis": read_model::kpis(&state.pool, &r.q.run_id, &r.q.target_id).await?,
        "cuber": read_model::cuber(&state.pool, &r.q.run_id, &r.q.target_id).await?,
        "charts": charts,
    })))
}

/// GET /api/runs/{run_id}/diff
pub async fn diff(state: Inject<AppState>, Params(run_id): Params<String>, Query(p): Query<ViewParams>) -> Response {
    match diff_inner(&state, &run_id, &p).await {
        Ok(Some(v)) => Json(v).into_response(),
        Ok(None) => err(StatusCode::NOT_FOUND, "unknown run"),
        Err(e) => internal(e),
    }
}

pub async fn diff_inner(state: &AppState, run_id: &str, p: &ViewParams) -> anyhow::Result<Option<Value>> {
    let Some(r) = resolve(state, run_id, p).await? else { return Ok(None) };
    if p.generation != Some(r.rev.generation) {
        return Ok(Some(json!({ "reset": true, "gen": r.rev.generation })));
    }
    if p.since_rev == Some(r.rev.data_rev) {
        return Ok(Some(json!({ "gen": r.rev.generation, "data_rev": r.rev.data_rev, "unchanged": true, "charts": [] })));
    }
    let since = p.since_bucket_ts.or(p.last_bucket_ts);
    let charts = charts::diff_all(&state.pool, &r.q, r.rev.data_rev, since).await;
    let cursor = cursor(state, &r, &charts).await?;
    Ok(Some(json!({
        "gen": r.rev.generation, "data_rev": r.rev.data_rev, "cursor": cursor,
        "kpis": read_model::kpis(&state.pool, &r.q.run_id, &r.q.target_id).await?,
        "cuber": read_model::cuber(&state.pool, &r.q.run_id, &r.q.target_id).await?,
        "charts": charts,
    })))
}
