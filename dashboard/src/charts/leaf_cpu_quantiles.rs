//! Panel 6b — leaf CPU tail over time: p50 / p90 / p99 of the last 50 verified
//! leaves as of each bucket end (rolling, so sparse buckets don't draw barcodes).

use std::collections::BTreeMap;

use super::rolling::LastN;
use super::sql::{self, bucket};
use super::*;

pub struct LeafCpuQuantiles;

const WINDOW: usize = 50;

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
            title: "Leaf CPU p50 / p90 / p99 (last 50 leaves)",
            kind: ChartKind::Timeseries,
            group: "depth",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("CPU s")],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let b = q.bucket_sec;
            let mut d = ChartDelta::new(self.id(), self.meta());
            let mut win = LastN::new(WINDOW);
            let mut per: BTreeMap<i64, [f64; 3]> = BTreeMap::new();
            for (t, cpu, ..) in sql::verified(pool, &q.run_id, &q.target_id).await? {
                win.push(cpu);
                let mut v: Vec<f64> = win.items.iter().copied().collect();
                v.sort_by(f64::total_cmp);
                per.insert(bucket(t, b), [quantile(&v, 0.5), quantile(&v, 0.9), quantile(&v, 0.99)]);
            }
            let mut s = [Series::line("p50"), Series::line("p90").dashed(), Series::line("p99").dotted()];
            for (t, qs) in per {
                for i in 0..3 {
                    s[i].push_t(t, Some(qs[i]));
                }
            }
            d.series.extend(s);
            Ok(d)
        })
    }
}
