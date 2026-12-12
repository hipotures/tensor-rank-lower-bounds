//! Query side of the read-model: run listing, target discovery, KPIs, cursors.

use std::collections::BTreeMap;

use anyhow::Result;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sqlx::SqlitePool;

use crate::charts::sql;

#[derive(Debug, Clone, Copy, Default, Serialize, PartialEq, Eq)]
pub struct RunRev {
    pub generation: i64,
    pub data_rev: i64,
}

pub async fn run_rev(pool: &SqlitePool, run: &str) -> Result<Option<RunRev>> {
    let row: Option<(i64, i64)> = sqlx::query_as("SELECT generation, data_rev FROM runs WHERE id = ?")
        .bind(run)
        .fetch_optional(pool)
        .await?;
    Ok(row.map(|(generation, data_rev)| RunRev { generation, data_rev }))
}

/// Distinct target ids seen anywhere in a run (discovered from data, never configured).
pub async fn targets(pool: &SqlitePool, run: &str) -> Result<Vec<String>> {
    let rows: Vec<(String,)> = sqlx::query_as(
        "SELECT DISTINCT target_id FROM (
            SELECT target_id FROM verified_leaves WHERE run_id = ?1
            UNION SELECT target_id FROM recubes WHERE run_id = ?1
            UNION SELECT target_id FROM controller_events WHERE run_id = ?1
            UNION SELECT target_id FROM controller_refits WHERE run_id = ?1
            UNION SELECT target_id FROM status_snapshots WHERE run_id = ?1
         ) WHERE target_id IS NOT NULL ORDER BY target_id",
    )
    .bind(run)
    .fetch_all(pool)
    .await?;
    Ok(rows.into_iter().map(|r| r.0).collect())
}

/// The target to show by default: the latest status line's active target, else the first known.
pub async fn default_target(pool: &SqlitePool, run: &str) -> Result<Option<String>> {
    if let Some(st) = sql::latest_status(pool, run, None).await?
        && let Some(t) = st.get("active_target").and_then(Value::as_str)
    {
        return Ok(Some(t.to_string()));
    }
    Ok(targets(pool, run).await?.into_iter().next())
}

/// Highest row id per table: an exact, human-readable ingest cursor.
pub async fn cursor_ids(pool: &SqlitePool, run: &str) -> Result<Value> {
    let row: (Option<i64>, Option<i64>, Option<i64>, Option<i64>, Option<i64>) = sqlx::query_as(
        "SELECT (SELECT MAX(id) FROM status_snapshots WHERE run_id = ?1),
                (SELECT MAX(id) FROM verified_leaves WHERE run_id = ?1),
                (SELECT MAX(id) FROM controller_events WHERE run_id = ?1),
                (SELECT MAX(id) FROM controller_refits WHERE run_id = ?1),
                (SELECT MAX(id) FROM recubes WHERE run_id = ?1)",
    )
    .bind(run)
    .fetch_one(pool)
    .await?;
    Ok(json!({
        "status_id": row.0.unwrap_or(0),
        "verified_id": row.1.unwrap_or(0),
        "explore_id": row.2.unwrap_or(0),
        "refit_id": row.3.unwrap_or(0),
        "recube_id": row.4.unwrap_or(0),
    }))
}

/// One KPI tile. The frontend renders these generically, in order.
#[derive(Debug, Clone, Serialize)]
pub struct Kpi {
    pub key: &'static str,
    pub label: &'static str,
    pub value: String,
    pub sub: String,
    /// `normal`, `good`, `warning`, `danger` (only deviations are colored).
    pub tone: &'static str,
    /// Hover text; the frontend falls back to `sub` when absent.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
}

fn kpi(key: &'static str, label: &'static str, value: String, sub: String, tone: &'static str) -> Kpi {
    Kpi { key, label, value, sub, tone, title: None }
}

/// Cuber fields of a status line. Both are optional: older producers never wrote them.
#[derive(Debug, Clone, Default, Deserialize, PartialEq)]
pub struct CuberStatus {
    #[serde(default)]
    pub cuber_mode: Option<String>,
    #[serde(default)]
    pub cuber_counts: Option<BTreeMap<String, u64>>,
}

impl CuberStatus {
    /// Lenient parse: malformed cuber fields read as absent instead of failing the KPIs.
    pub fn from_value(v: &Value) -> Self {
        serde_json::from_value(v.clone()).unwrap_or_default()
    }
}

/// Splits without a `cuber` tag (producers before the cuber was recorded).
pub const LEGACY_CUBER: &str = "legacy";
const FACTOR_LOOKAHEAD: &str = "factor_lookahead";
const FACTOR_LOOKAHEAD_2PLY: &str = "factor_lookahead_2ply";
const MARCH_CU: &str = "march_cu";

/// Which cuber produced the splits of one target.
#[derive(Debug, Clone, Default, Serialize, PartialEq)]
pub struct CuberSummary {
    /// `cuber_mode` of the latest status line (`None` for older producers).
    pub mode: Option<String>,
    /// Splits per cuber in the current orchestrator session (from the status line;
    /// per-target counts preferred over the run-wide ones).
    pub session: Option<BTreeMap<String, u64>>,
    /// Cumulative splits per cuber over the whole recube tree; untagged splits count as `legacy`.
    pub trees: BTreeMap<String, u64>,
    /// One-line readout for the KPI strip; `None` for runs that never recorded a cuber.
    pub label: Option<String>,
    /// Full breakdown (hover text).
    pub detail: Option<String>,
}

impl CuberSummary {
    pub fn build(status: &Value, tid: &str, trees: BTreeMap<String, u64>) -> Self {
        let run_wide = CuberStatus::from_value(status);
        let per_target = status
            .get("adaptive_controller")
            .and_then(|a| a.get("targets"))
            .and_then(|m| m.get(tid))
            .map(CuberStatus::from_value)
            .unwrap_or_default();
        let mode = per_target.cuber_mode.or(run_wide.cuber_mode);
        let session = per_target.cuber_counts.or(run_wide.cuber_counts);
        let tagged = trees.iter().any(|(k, n)| k != LEGACY_CUBER && *n > 0);
        let mut out = Self { mode, session, trees, label: None, detail: None };
        if out.mode.is_none() && out.session.is_none() && !tagged {
            return out; // legacy run: nothing to show
        }
        let n = |m: &BTreeMap<String, u64>, k: &str| m.get(k).copied().unwrap_or(0);
        // The opt-in two-ply cuber shows up only once it produced a split.
        let fl2_trees = n(&out.trees, FACTOR_LOOKAHEAD_2PLY);
        let fl2_used = fl2_trees > 0 || out.session.as_ref().is_some_and(|s| n(s, FACTOR_LOOKAHEAD_2PLY) > 0);
        let fl2 = if fl2_used { format!(" / FL2 {fl2_trees}") } else { String::new() };
        out.label = Some(format!(
            "cuber: {} · FL {}{} / MC {}",
            out.mode.as_deref().unwrap_or("—"),
            n(&out.trees, FACTOR_LOOKAHEAD),
            fl2,
            n(&out.trees, MARCH_CU)
        ));
        let list = |m: &BTreeMap<String, u64>| m.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", ");
        let mut lines = vec![format!("cuber mode: {}", out.mode.as_deref().unwrap_or("not reported"))];
        if let Some(s) = &out.session {
            lines.push(format!("session splits: {}", list(s)));
        }
        lines.push(format!("tree splits (cumulative): {}", if out.trees.is_empty() { "none".into() } else { list(&out.trees) }));
        out.detail = Some(lines.join("\n"));
        out
    }
}

/// Cumulative splits per cuber tag in a target's recube tree.
pub async fn cuber_tree_counts(pool: &SqlitePool, run: &str, tid: &str) -> Result<BTreeMap<String, u64>> {
    let rows: Vec<(Option<String>, i64)> = sqlx::query_as(
        "SELECT NULLIF(json_extract(payload_json, '$.cuber'), ''), COUNT(*) FROM recubes
         WHERE run_id = ? AND target_id = ? GROUP BY 1",
    )
    .bind(run)
    .bind(tid)
    .fetch_all(pool)
    .await?;
    let mut out = BTreeMap::new();
    for (tag, n) in rows {
        *out.entry(tag.unwrap_or_else(|| LEGACY_CUBER.into())).or_insert(0) += n.max(0) as u64;
    }
    Ok(out)
}

/// Cuber summary for a run/target (latest status line + recube tree).
pub async fn cuber(pool: &SqlitePool, run: &str, tid: &str) -> Result<CuberSummary> {
    let st = sql::latest_status(pool, run, Some(tid)).await?.unwrap_or(Value::Null);
    Ok(CuberSummary::build(&st, tid, cuber_tree_counts(pool, run, tid).await?))
}

fn f(v: &Value, path: &[&str]) -> Option<f64> {
    let mut c = v;
    for p in path {
        c = c.get(*p)?;
    }
    c.as_f64()
}
fn s(v: &Value, path: &[&str]) -> Option<String> {
    let mut c = v;
    for p in path {
        c = c.get(*p)?;
    }
    match c {
        Value::String(x) => Some(x.clone()),
        Value::Null => None,
        o => Some(o.to_string()),
    }
}
fn fmt(v: Option<f64>, digits: usize) -> String {
    v.map(|x| format!("{x:.digits$}")).unwrap_or_else(|| "—".into())
}

/// Headline KPIs for a run/target, from the latest status line with event-log fallbacks.
pub async fn kpis(pool: &SqlitePool, run: &str, tid: &str) -> Result<Vec<Kpi>> {
    let st = sql::latest_status(pool, run, Some(tid)).await?.unwrap_or(Value::Null);
    let t = st.get("targets").and_then(|m| m.get(tid)).cloned().unwrap_or(Value::Null);
    let c = st
        .get("adaptive_controller")
        .and_then(|a| a.get("targets"))
        .and_then(|m| m.get(tid))
        .cloned()
        .unwrap_or(Value::Null);

    let (n_verified, last_ts): (i64, Option<i64>) =
        sqlx::query_as("SELECT COUNT(*), MAX(ts_epoch) FROM verified_leaves WHERE run_id = ? AND target_id = ?")
            .bind(run)
            .bind(tid)
            .fetch_one(pool)
            .await?;
    let status_ts = s(&st, &["ts"]).and_then(|x| crate::time::parse_iso_epoch(&x));
    let newest = status_ts.max(last_ts);
    // Anchor historical runs at the latest observation. The producer's
    // solved_per_hour is a session average across all targets.
    let last_hour: (i64,) = sqlx::query_as(
        "SELECT COUNT(*) FROM verified_leaves WHERE run_id = ?1 AND target_id = ?2
         AND ts_epoch > ?3 - 3600 AND ts_epoch <= ?3",
    )
    .bind(run)
    .bind(tid)
    .bind(newest)
    .fetch_one(pool)
    .await?;
    let cpu_events: (Option<f64>,) = sqlx::query_as(
        "SELECT CAST(SUM(json_extract(payload_json, '$.total_cpu_sec')) AS REAL) FROM controller_events
         WHERE run_id = ? AND target_id = ? AND event IN ('exploit_outcome', 'explore_outcome')",
    )
    .bind(run)
    .bind(tid)
    .fetch_one(pool)
    .await?;

    let age = newest.map(|x| crate::time::now_epoch() - x);
    let verified = f(&t, &["total_verified"]).map(|v| v as i64).unwrap_or(n_verified);
    let pending = f(&t, &["pending"]);
    let ebf = f(&c, &["effective_branching_factor"]);
    let max_slots = f(&st, &["max_cpu_slots"]);
    let (sv, vv) = (f(&st, &["active_solve_tokens"]), f(&st, &["active_verify_tokens"]));
    let cpu_h = f(&t, &["cpu_sec"]).or(cpu_events.0).map(|x| x / 3600.0);
    let tier = s(&c, &["tier_status"]);
    let r2_gated = c.get("r2_gated").and_then(Value::as_bool).unwrap_or(false);
    let tail_gated = c.get("tail_gated").and_then(Value::as_bool).unwrap_or(false);
    let status = s(&t, &["status"]).unwrap_or_else(|| "—".into());
    let run_state = s(&st, &["state"]);
    let paused = status == "ACTIVE" && run_state.as_deref().is_some_and(|v| v != "RUNNING");
    // Nested `host.*` (current producers) with legacy flat-key fallbacks.
    let host = |k: &str, legacy: &[&str]| -> Option<f64> {
        f(&st, &["host", k]).or_else(|| f(&st, &[k])).or_else(|| legacy.iter().find_map(|l| f(&st, &[l])))
    };
    let mem_used = host("host_mem_used_gb", &[]);
    let mem_total = host("host_mem_total_gb", &[]);
    let mem_avail = host("host_mem_available_gb", &[]);
    let tree_rss = host("tree_rss_mb", &["proc_tree_rss_mb"]);
    let tree_procs = host("tree_procs", &[]);
    let orch_rss = host("orch_rss_mb", &[]);
    let cuber = CuberSummary::build(&st, tid, cuber_tree_counts(pool, run, tid).await?);
    let gates = match (r2_gated, tail_gated) {
        (false, false) => None,
        (r2, tail) => Some(
            [r2.then_some("R² gate ON"), tail.then_some("tail gate ON")].into_iter().flatten().collect::<Vec<_>>().join(" · "),
        ),
    };
    let gates_long =
        format!("R² gate {} · tail gate {}", if r2_gated { "ON" } else { "off" }, if tail_gated { "ON" } else { "off" });
    // One subtitle line: with a cuber readout the gates shrink to `gates off` (or the ON ones).
    let (tier_sub, tier_title) = match (&cuber.label, &cuber.detail) {
        (Some(l), Some(d)) => (
            format!("{l} · {}", gates.clone().unwrap_or_else(|| "gates off".into())),
            Some(format!("{gates_long}\n{d}")),
        ),
        _ => (gates_long, None),
    };

    Ok(vec![
        kpi(
            "status",
            if paused { "Run · target open" } else { "Target" },
            if paused { run_state.unwrap_or_default() } else { status.clone() },
            match age {
                Some(a) => format!("{tid} · data {}s ago", a.max(0)),
                None => tid.to_string(),
            },
            match status.as_str() {
                "UNSAT_LRAT" | "SAT" => "good",
                _ if paused || age.is_some_and(|a| a > 900) => "warning",
                _ => "normal",
            },
        ),
        kpi("verified", "Verified / Pending", format!("{verified} / {}", fmt(pending, 0)), format!("incl. coverage · {} in flight", fmt(f(&t, &["in_flight"]), 0)), "normal"),
        kpi(
            "ebf",
            "EBF",
            fmt(ebf, 3),
            "vs 1.0".into(),
            match ebf {
                Some(e) if e > 1.0 => "warning",
                Some(_) => "good",
                None => "normal",
            },
        ),
        kpi(
            "eff_par",
            "eff_par",
            fmt(f(&st, &["effective_parallelism"]), 2),
            format!("S{}+V{} / {}", fmt(sv, 0), fmt(vv, 0), fmt(max_slots, 0)),
            "normal",
        ),
        kpi(
            "solved_per_hour",
            "Verified / h",
            fmt(last_ts.map(|_| last_hour.0 as f64), 0),
            "last hour of data".into(),
            "normal",
        ),
        kpi("cpu_h", "Total CPU-h", fmt(cpu_h, 1), "target".into(), "normal"),
        kpi(
            "storage",
            "Archive / Disk / Tmp",
            format!(
                "{} / {} GB",
                fmt(f(&st, &["lrat_archive_gb"]), 2),
                fmt(f(&st, &["free_disk_gb"]), 1)
            ),
            format!("archive / free disk · free tmp {} GB", fmt(f(&st, &["free_tmp_gb"]), 1)),
            match f(&st, &["free_disk_gb"]) {
                Some(g) if g < 5.0 => "danger",
                Some(g) if g < 20.0 => "warning",
                _ => "normal",
            },
        ),
        kpi(
            "host",
            "Host RAM / solver tree",
            format!("{} / {} GB", fmt(mem_used, 1), fmt(mem_total, 0)),
            format!(
                "tree {} MB · {} procs · orch {} MB",
                fmt(tree_rss, 0),
                fmt(tree_procs, 0),
                fmt(orch_rss, 0)
            ),
            match (mem_avail, mem_total) {
                (Some(a), Some(t)) if t > 0.0 && a / t < 0.05 => "danger",
                (Some(a), Some(t)) if t > 0.0 && a / t < 0.15 => "warning",
                _ => "normal",
            },
        ),
        Kpi {
            title: tier_title,
            ..kpi(
                "tier",
                "Tier & gates",
                tier.unwrap_or_else(|| "—".into()),
                tier_sub,
                if r2_gated || tail_gated { "warning" } else { "normal" },
            )
        },
        kpi(
            "fallbacks",
            "Fallbacks",
            fmt(f(&st, &["session_fallbacks"]), 0),
            format!("guardrails {}", fmt(f(&st, &["adaptive_controller", "guardrail_demotions"]), 0)),
            match f(&st, &["session_fallbacks"]) {
                Some(x) if x > 0.0 => "warning",
                _ => "normal",
            },
        ),
    ])
}

#[cfg(test)]
mod cuber_tests {
    use super::*;

    #[test]
    fn legacy_status_without_cuber_fields_deserializes_to_none() {
        let st = json!({"ts": "2026-01-01T00:00:00Z", "effective_parallelism": 3.5, "targets": {"t": {"pending": 1}}});
        assert_eq!(CuberStatus::from_value(&st), CuberStatus::default());
        let s = CuberSummary::build(&st, "t", BTreeMap::from([(LEGACY_CUBER.to_string(), 7)]));
        assert_eq!((s.mode, s.session, s.label, s.detail), (None, None, None, None));
        assert_eq!(s.trees[LEGACY_CUBER], 7);
    }

    #[test]
    fn malformed_cuber_fields_read_as_absent() {
        let st = json!({"cuber_mode": 3, "cuber_counts": "x"});
        assert_eq!(CuberStatus::from_value(&st), CuberStatus::default());
    }

    #[test]
    fn per_target_counts_win_over_run_wide_and_label_uses_tree_counts() {
        let st = json!({"cuber_mode": "auto", "cuber_counts": {"factor_lookahead": 99, "march_cu": 0},
                        "adaptive_controller": {"targets": {"t": {"cuber_counts": {"factor_lookahead": 2, "march_cu": 1}}}}});
        let trees = BTreeMap::from([("factor_lookahead".to_string(), 5), ("march_cu".to_string(), 1), (LEGACY_CUBER.to_string(), 9)]);
        let s = CuberSummary::build(&st, "t", trees);
        assert_eq!(s.mode.as_deref(), Some("auto"));
        assert_eq!(s.session.as_ref().unwrap()["factor_lookahead"], 2);
        assert_eq!(s.label.as_deref(), Some("cuber: auto · FL 5 / MC 1"));
        assert!(s.detail.unwrap().contains("legacy 9"));
    }

    #[test]
    fn two_ply_cuber_tag_is_counted_and_labelled() {
        let st = json!({"cuber_mode": "factor-lookahead-2ply",
                        "cuber_counts": {"factor_lookahead": 0, "march_cu": 1, "factor_lookahead_2ply": 6}});
        let trees = BTreeMap::from([
            ("factor_lookahead_2ply".to_string(), 6),
            ("march_cu".to_string(), 1),
            (LEGACY_CUBER.to_string(), 3),
        ]);
        let s = CuberSummary::build(&st, "t", trees);
        assert_eq!(s.label.as_deref(), Some("cuber: factor-lookahead-2ply · FL 0 / FL2 6 / MC 1"));
        assert!(s.detail.unwrap().contains("factor_lookahead_2ply 6"));
    }
}
