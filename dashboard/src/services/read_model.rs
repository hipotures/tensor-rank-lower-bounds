//! Query side of the read-model: run listing, target discovery, KPIs, cursors.

use anyhow::Result;
use serde::Serialize;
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
}

fn kpi(key: &'static str, label: &'static str, value: String, sub: String, tone: &'static str) -> Kpi {
    Kpi { key, label, value, sub, tone }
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
    let last_hour: (i64,) = sqlx::query_as(
        "SELECT COUNT(*) FROM verified_leaves WHERE run_id = ?1 AND target_id = ?2
         AND ts_epoch > (SELECT MAX(ts_epoch) FROM verified_leaves WHERE run_id = ?1 AND target_id = ?2) - 3600",
    )
    .bind(run)
    .bind(tid)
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

    let status_ts = s(&st, &["ts"]).and_then(|x| crate::time::parse_iso_epoch(&x));
    let newest = status_ts.max(last_ts);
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

    Ok(vec![
        kpi(
            "status",
            "Target",
            status.clone(),
            match age {
                Some(a) => format!("{tid} · data {}s ago", a.max(0)),
                None => tid.to_string(),
            },
            match status.as_str() {
                "UNSAT_LRAT" | "SAT" => "good",
                _ if age.is_some_and(|a| a > 900) => "warning",
                _ => "normal",
            },
        ),
        kpi("verified", "Verified / Pending", format!("{verified} / {}", fmt(pending, 0)), "leaves".into(), "normal"),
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
            "Solved / h",
            fmt(f(&st, &["solved_per_hour"]).or(Some(last_hour.0 as f64)), 1),
            "last hour".into(),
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
        kpi(
            "tier",
            "Tier & gates",
            tier.unwrap_or_else(|| "—".into()),
            format!("R² gate {} · tail gate {}", if r2_gated { "ON" } else { "off" }, if tail_gated { "ON" } else { "off" }),
            if r2_gated || tail_gated { "warning" } else { "normal" },
        ),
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
