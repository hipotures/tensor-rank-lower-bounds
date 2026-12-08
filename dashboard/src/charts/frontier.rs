//! Panel 1 — Frontier & tree health: pending, EBF, solved/h, cumulative CPU-h,
//! optional baseline overlay, and controller event markers.

use std::collections::BTreeMap;

use sqlx::SqlitePool;

use super::sql::{self, bucket};
use super::*;

pub struct Frontier;

/// Cumulative CPU-hours per bucket from controller outcomes (falls back to verified leaves).
async fn cpu_hours(pool: &SqlitePool, run: &str, tid: &str, b: i64) -> anyhow::Result<BTreeMap<i64, f64>> {
    let mut per: BTreeMap<i64, f64> = BTreeMap::new();
    let outs = sql::outcomes(pool, run, tid).await?;
    if outs.is_empty() {
        for (t, cpu, drat, _) in sql::verified(pool, run, tid).await? {
            *per.entry(bucket(t, b)).or_default() += cpu + drat;
        }
    } else {
        for o in outs {
            *per.entry(bucket(o.t, b)).or_default() += o.total_cpu;
        }
    }
    let mut acc = 0.0;
    Ok(per.into_iter().map(|(t, v)| { acc += v; (t, acc / 3600.0) }).collect())
}

impl ChartSpec for Frontier {
    fn id(&self) -> &'static str {
        "frontier"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Frontier & tree health",
            kind: ChartKind::DualAxis,
            group: "frontier",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("pending"), YAxis::right("solved/h · CPU-h"), YAxis::right("EBF").offset(72)],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let (run, tid, b) = (q.run_id.as_str(), q.target_id.as_str(), q.bucket_sec);
            let mut d = ChartDelta::new(self.id(), self.meta());

            let mut pending = Series::line("pending").area();
            for (t, v) in sql::pending_series(pool, run, tid, b).await? {
                pending.push_t(t, Some(v));
            }

            let mut solved: BTreeMap<i64, f64> = BTreeMap::new();
            for (t, ..) in sql::verified(pool, run, tid).await? {
                *solved.entry(bucket(t, b)).or_default() += 1.0;
            }
            let mut sph = Series::line("solved/h").axis(1);
            for (t, n) in &solved {
                sph.push_t(*t, Some(n * 3600.0 / b as f64));
            }

            let cpu = cpu_hours(pool, run, tid, b).await?;
            let mut cpu_s = Series::line("CPU-h (cum.)").axis(1).dotted();
            for (t, v) in &cpu {
                cpu_s.push_t(*t, Some(*v));
            }

            let ebf_rows =
                sql::status_last_per_bucket(pool, run, tid, b, &[sql::cpath(tid, "effective_branching_factor")]).await?;
            // Status-reported EBF where available; before status_history.jsonl existed,
            // the controller's definition reconstructed from recube/verified logs.
            let mut ebf_map = sql::ebf_fallback(pool, run, tid, b, 200).await?;
            let mut reported = 0usize;
            for (t, v) in ebf_rows {
                if let Some(x) = v[0] {
                    ebf_map.insert(t, x);
                    reported += 1;
                }
            }
            let mut ebf = Series::line("EBF").axis(2).dashed();
            for (t, v) in &ebf_map {
                ebf.push_t(*t, Some(*v));
            }
            if reported < ebf_map.len() {
                d.notes.push("EBF before status_history.jsonl: reconstructed from recube/verified logs (last 200)".into());
            }

            let last_main = [pending.data.last(), sph.data.last(), cpu_s.data.last()]
                .into_iter()
                .flatten()
                .filter_map(|p| p[0].as_i64())
                .max()
                .map(|ms| ms / 1000);
            d.series.extend([pending, sph, cpu_s, ebf]);

            // Baseline overlay, aligned so both runs start at the same x.
            if let Some((brun, btid)) = &q.baseline
                && let (Some(start), Some(bstart), Some(last)) =
                    (sql::first_ts(pool, run, tid).await?, sql::first_ts(pool, brun, btid).await?, last_main)
            {
                let shift = bucket(start, b) - bucket(bstart, b);
                let mut bp = Series::line(format!("baseline {brun} pending")).dotted();
                for (t, v) in sql::pending_series(pool, brun, btid, b).await? {
                    if t + shift <= last {
                        bp.push_t(t + shift, Some(v));
                    }
                }
                let mut bc = Series::line(format!("baseline {brun} CPU-h")).axis(1).dotted();
                for (t, v) in cpu_hours(pool, brun, btid, b).await? {
                    if t + shift <= last {
                        bc.push_t(t + shift, Some(v));
                    }
                }
                d.series.extend([bp, bc]);
            }

            d.mark_lines.push(MarkLine::y(1.0, "EBF 1.0", 2, "threshold"));
            d.mark_lines.extend(sql::event_marks(pool, run, tid).await?);
            Ok(d)
        })
    }
}
