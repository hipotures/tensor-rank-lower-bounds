//! Panel 4 — Paired [EXPLORE] 1:1 speedup per arm: rolling mean of
//! `log_r = ln((base_cpu + 0.05) / (cand_cpu + 0.05))` (same as the controller),
//! shown as CPU delta vs the anchor in percent (negative = arm is cheaper).

use std::collections::{BTreeMap, VecDeque};

use super::sql::{self, bucket};
use super::*;

pub struct ExploreSpeedup;

/// Paired samples per arm in the rolling window.
const WINDOW: usize = 20;

impl ChartSpec for ExploreSpeedup {
    fn id(&self) -> &'static str {
        "explore_speedup"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Paired [EXPLORE] speedup vs anchor (rolling CPU Δ %)",
            kind: ChartKind::Timeseries,
            group: "explore",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("CPU Δ %")],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let b = q.bucket_sec;
            let mut d = ChartDelta::new(self.id(), self.meta());
            // arm -> (window, wins, total, bucket -> (delta%, wins, total, mean_log_r))
            #[allow(clippy::type_complexity)]
            let mut st: BTreeMap<String, (VecDeque<f64>, u64, u64, BTreeMap<i64, [f64; 4]>)> = BTreeMap::new();
            for o in sql::outcomes(pool, &q.run_id, &q.target_id).await? {
                let (true, Some(base)) = (o.explore, o.base_cpu) else { continue };
                let cand = if o.status == "UNSAT" || o.status == "SAT" { o.total_cpu } else { o.timeout_sec * 1.15 };
                let log_r = ((base + 0.05) / (cand + 0.05)).ln();
                let e = st.entry(o.arm.clone()).or_default();
                e.0.push_back(log_r);
                if e.0.len() > WINDOW {
                    e.0.pop_front();
                }
                e.2 += 1;
                if log_r > 0.0 {
                    e.1 += 1;
                }
                let mean = e.0.iter().sum::<f64>() / e.0.len() as f64;
                let delta = ((-mean).exp() - 1.0) * 100.0;
                e.3.insert(bucket(o.t, b), [delta, e.1 as f64, e.2 as f64, mean]);
            }
            for (arm, (_, _, _, pts)) in st {
                let mut s = Series::line(arm).extras(&["wins", "total", "mean_log_r"]);
                for (t, v) in pts {
                    s.push_t_extra(t, Some(v[0]), &v[1..]);
                }
                d.series.push(s);
            }
            d.mark_lines.push(MarkLine::y(0.0, "anchor", 0, "neutral"));
            Ok(d)
        })
    }
}
