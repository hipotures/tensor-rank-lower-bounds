//! Panel 3 — ML routing & overhead, smoothed:
//! - exploit arm share % over the last 30 exploit leaves (as of each bucket end),
//! - explore CPU % of all solver CPU over a trailing 15-minute window.
//! Raw per-bucket shares at 1-minute resolution were single-leaf "barcode" noise.

use std::collections::{BTreeMap, BTreeSet};

use super::rolling::LastN;
use super::sql::{self, bucket};
use super::*;

pub struct MlRouting;

const SHARE_WINDOW_LEAVES: usize = 30;
const EXPLORE_WINDOW_SEC: i64 = 900;

impl ChartSpec for MlRouting {
    fn id(&self) -> &'static str {
        "ml_routing"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "ML routing — exploit arm share (last 30 leaves) & explore CPU (15 min)",
            kind: ChartKind::StackedArea,
            group: "routing",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("share %").range(0.0, 100.0), YAxis::right("explore CPU %")],
            percent: true,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let b = q.bucket_sec;
            let mut d = ChartDelta::new(self.id(), self.meta());
            let outs = sql::outcomes(pool, &q.run_id, &q.target_id).await?;
            let arms: BTreeSet<String> = outs.iter().filter(|o| !o.explore).map(|o| o.arm.clone()).collect();

            // Arm shares: state of the trailing window after the last leaf of each bucket.
            let mut win: LastN<String> = LastN::new(SHARE_WINDOW_LEAVES);
            let mut shares: BTreeMap<i64, BTreeMap<String, f64>> = BTreeMap::new();
            for o in outs.iter().filter(|o| !o.explore) {
                win.push(o.arm.clone());
                let mut m: BTreeMap<String, f64> = BTreeMap::new();
                for a in &win.items {
                    *m.entry(a.clone()).or_default() += 1.0;
                }
                shares.insert(bucket(o.t, b), m);
            }
            for arm in &arms {
                let mut s = Series::line(arm.clone()).stacked("share").area().extras(&["leaves in window"]);
                for (t, m) in &shares {
                    let tot: f64 = m.values().sum();
                    let n = m.get(arm).copied().unwrap_or(0.0);
                    s.push_t_extra(*t, Some(if tot > 0.0 { 100.0 * n / tot } else { 0.0 }), &[n]);
                }
                d.series.push(s);
            }

            // Explore CPU %: trailing time window ending at each active bucket's end.
            let buckets: BTreeSet<i64> = outs.iter().map(|o| bucket(o.t, b)).collect();
            let mut ex = Series::line("explore CPU % (15 min)").axis(1).dashed();
            let mut lo = 0usize;
            let mut hi = 0usize;
            let (mut e_sum, mut t_sum) = (0.0, 0.0);
            for bt in buckets {
                let end = bt + b; // exclusive
                while hi < outs.len() && outs[hi].t < end {
                    t_sum += outs[hi].total_cpu;
                    if outs[hi].explore {
                        e_sum += outs[hi].total_cpu;
                    }
                    hi += 1;
                }
                while lo < hi && outs[lo].t < end - EXPLORE_WINDOW_SEC {
                    t_sum -= outs[lo].total_cpu;
                    if outs[lo].explore {
                        e_sum -= outs[lo].total_cpu;
                    }
                    lo += 1;
                }
                ex.push_t(bt, Some(if t_sum > 1e-9 { 100.0 * e_sum / t_sum } else { 0.0 }));
            }
            d.series.push(ex);
            Ok(d)
        })
    }
}
