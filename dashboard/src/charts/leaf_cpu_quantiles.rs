//! Panel 6b — leaf CPU tail over time: p50 / p90 / p99 of verified leaf CPU per bucket.

use std::collections::BTreeMap;

use super::sql::{self, bucket};
use super::*;

pub struct LeafCpuQuantiles;

fn quantile(sorted: &[f64], p: f64) -> f64 {
    let idx = ((sorted.len() as f64 - 1.0) * p).round() as usize;
    sorted[idx.min(sorted.len() - 1)]
}

impl ChartSpec for LeafCpuQuantiles {
    fn id(&self) -> &'static str {
        "leaf_cpu_quantiles"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Leaf CPU p50 / p90 / p99",
            kind: ChartKind::Timeseries,
            group: "depth",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("CPU s")],
            percent: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let b = q.bucket_sec;
            let mut d = ChartDelta::new(self.id(), self.meta());
            let mut per: BTreeMap<i64, Vec<f64>> = BTreeMap::new();
            for (t, cpu, ..) in sql::verified(pool, &q.run_id, &q.target_id).await? {
                per.entry(bucket(t, b)).or_default().push(cpu);
            }
            let mut s = [Series::line("p50"), Series::line("p90").dashed(), Series::line("p99").dotted()];
            for (t, mut v) in per {
                v.sort_by(f64::total_cmp);
                for (i, p) in [0.5, 0.9, 0.99].into_iter().enumerate() {
                    s[i].push_t(t, Some(quantile(&v, p)));
                }
            }
            d.series.extend(s);
            Ok(d)
        })
    }
}
