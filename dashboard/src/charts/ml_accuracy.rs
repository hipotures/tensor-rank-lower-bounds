//! Panel 8d — ML prediction & soft-timeout accuracy:
//! - rolling median of `actual CPU / predicted CPU` over the last 30 solved exploit leaves
//!   (1.0 = perfect; >1 = under-predicted),
//! - rolling soft-timeout hit rate: of the last 50 exploit leaves that ran with a
//!   soft timeout (below the largest timeout seen so far, i.e. the hard limit),
//!   the % that actually timed out (and were recubed),
//! - summary notes: totals and specialist hand-off count / CPU overhead.

use std::collections::BTreeMap;

use super::rolling::{LastN, median};
use super::sql::{self, bucket};
use super::*;

pub struct MlAccuracy;

impl ChartSpec for MlAccuracy {
    fn id(&self) -> &'static str {
        "ml_accuracy"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "ML prediction & soft-timeout accuracy",
            kind: ChartKind::DualAxis,
            group: "branches",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("actual/pred ×"), YAxis::right("soft-timeout hit %").range(0.0, 100.0)],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let b = q.bucket_sec;
            let mut d = ChartDelta::new(self.id(), self.meta());
            let outs = sql::outcomes(pool, &q.run_id, &q.target_id).await?;
            let mut ratio_win = LastN::new(30);
            let mut soft_win: LastN<bool> = LastN::new(50);
            let mut ratio_pts: BTreeMap<i64, f64> = BTreeMap::new();
            let mut hit_pts: BTreeMap<i64, f64> = BTreeMap::new();
            let mut hard = 0.0f64;
            let (mut soft_n, mut soft_hits) = (0u64, 0u64);
            for o in outs.iter().filter(|o| !o.explore) {
                hard = hard.max(o.timeout_sec);
                if o.solved()
                    && let Some(p) = o.expected_cpu.filter(|p| *p > 0.05)
                {
                    ratio_win.push((o.total_cpu + 0.05) / (p + 0.05));
                    let mut v: Vec<f64> = ratio_win.items.iter().copied().collect();
                    if let Some(m) = median(&mut v) {
                        ratio_pts.insert(bucket(o.t, b), m);
                    }
                }
                if o.timeout_sec > 0.0 && o.timeout_sec < hard * 0.999 {
                    let hit = !o.solved();
                    soft_win.push(hit);
                    soft_n += 1;
                    soft_hits += u64::from(hit);
                    let h = soft_win.items.iter().filter(|x| **x).count() as f64;
                    hit_pts.insert(bucket(o.t, b), 100.0 * h / soft_win.len() as f64);
                }
            }
            let mut r = Series::line("median actual/pred (30 leaves)");
            for (t, v) in ratio_pts {
                r.push_t(t, Some(v));
            }
            let mut h = Series::line("soft-timeout hit % (50 leaves)").axis(1).dashed();
            for (t, v) in hit_pts {
                h.push_t(t, Some(v));
            }
            d.series.extend([r, h]);
            d.mark_lines.push(MarkLine::y(1.0, "perfect", 0, "target"));

            let handoff: (i64, Option<f64>, Option<f64>) = sqlx::query_as(
                "SELECT COUNT(*), CAST(SUM(json_extract(payload_json, '$.specialist_cpu_sec')) AS REAL),
                        CAST(SUM(json_extract(payload_json, '$.handoff_cpu_sec')) AS REAL)
                 FROM controller_events WHERE run_id = ? AND target_id = ? AND event = 'specialist_handoff'",
            )
            .bind(&q.run_id)
            .bind(&q.target_id)
            .fetch_one(pool)
            .await?;
            if soft_n > 0 {
                d.notes.push(format!(
                    "soft-timeout leaves {soft_n} · hit {:.1}% (hard limit {hard:.0}s)",
                    100.0 * soft_hits as f64 / soft_n as f64
                ));
            }
            d.notes.push(format!(
                "specialist handoffs {} · specialist CPU {:.0}s · handoff CPU {:.0}s",
                handoff.0,
                handoff.1.unwrap_or(0.0),
                handoff.2.unwrap_or(0.0)
            ));
            Ok(d)
        })
    }
}
