//! Panel 8c — solver throughput per arm: conflicts per CPU-second over each
//! arm's last 30 verified leaves (rolling, as of each bucket end).

use std::collections::BTreeMap;

use super::rolling::LastN;
use super::sql::{self, bucket};
use super::*;

pub struct SolverThroughput;

const WINDOW: usize = 30;

impl ChartSpec for SolverThroughput {
    fn id(&self) -> &'static str {
        "solver_throughput"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Throughput: k conflicts / CPU-s (last 30 leaves per arm)",
            kind: ChartKind::Timeseries,
            group: "branches",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("k conflicts/s")],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let b = q.bucket_sec;
            let mut d = ChartDelta::new(self.id(), self.meta());
            let mut wins: BTreeMap<String, LastN<(f64, f64)>> = BTreeMap::new();
            let mut pts: BTreeMap<String, BTreeMap<i64, f64>> = BTreeMap::new();
            for l in sql::leaves(pool, &q.run_id, &q.target_id).await? {
                let Some(c) = l.conflicts else { continue };
                let w = wins.entry(l.arm.clone()).or_insert_with(|| LastN::new(WINDOW));
                w.push((c, l.cpu));
                let (cs, ss) = w.items.iter().fold((0.0, 0.0), |a, x| (a.0 + x.0, a.1 + x.1));
                if ss > 0.0 {
                    pts.entry(l.arm).or_default().insert(bucket(l.t, b), cs / ss / 1000.0);
                }
            }
            for (arm, m) in pts {
                let mut s = Series::line(arm);
                for (t, v) in m {
                    s.push_t(t, Some(v));
                }
                d.series.push(s);
            }
            Ok(d)
        })
    }
}
