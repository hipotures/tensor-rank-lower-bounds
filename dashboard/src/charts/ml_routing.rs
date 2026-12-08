//! Panel 3 — ML routing & overhead: 100 % stacked exploit-arm share per bucket,
//! plus explore CPU as a percentage of all solver CPU.

use std::collections::{BTreeMap, BTreeSet};

use super::sql::{self, bucket};
use super::*;

pub struct MlRouting;

impl ChartSpec for MlRouting {
    fn id(&self) -> &'static str {
        "ml_routing"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "ML routing — exploit arm share & explore overhead",
            kind: ChartKind::StackedArea,
            group: "routing",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("share %").range(0.0, 100.0), YAxis::right("explore CPU %")],
            percent: true,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let b = q.bucket_sec;
            let mut d = ChartDelta::new(self.id(), self.meta());
            let mut counts: BTreeMap<i64, BTreeMap<String, f64>> = BTreeMap::new();
            let mut cpu: BTreeMap<i64, (f64, f64)> = BTreeMap::new(); // (explore, total)
            let mut arms: BTreeSet<String> = BTreeSet::new();
            for o in sql::outcomes(pool, &q.run_id, &q.target_id).await? {
                let bt = bucket(o.t, b);
                let c = cpu.entry(bt).or_default();
                c.1 += o.total_cpu;
                if o.explore {
                    c.0 += o.total_cpu;
                } else {
                    *counts.entry(bt).or_default().entry(o.arm.clone()).or_default() += 1.0;
                    arms.insert(o.arm);
                }
            }
            for arm in &arms {
                let mut s = Series::line(arm.clone()).stacked("share").area().extras(&["leaves"]);
                for (t, m) in &counts {
                    let tot: f64 = m.values().sum();
                    let n = m.get(arm).copied().unwrap_or(0.0);
                    s.push_t_extra(*t, Some(if tot > 0.0 { 100.0 * n / tot } else { 0.0 }), &[n]);
                }
                d.series.push(s);
            }
            let mut ex = Series::line("explore CPU %").axis(1).dashed();
            for (t, (e, tot)) in &cpu {
                ex.push_t(*t, Some(if *tot > 0.0 { 100.0 * e / tot } else { 0.0 }));
            }
            d.series.push(ex);
            Ok(d)
        })
    }
}
