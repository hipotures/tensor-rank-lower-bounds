//! Panel 6c — recubes by split width (`n_cubes`, e.g. 4 / 8 / 16), stacked by reason.

use std::collections::{BTreeMap, BTreeSet};

use super::sql;
use super::*;

pub struct RecubeBreakdown;

impl ChartSpec for RecubeBreakdown {
    fn id(&self) -> &'static str {
        "recube_breakdown"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Recubes by width × reason",
            kind: ChartKind::Bar,
            group: "depth",
            x_axis: XAxis::category("n_cubes"),
            y_axes: vec![YAxis::left("recubes")],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let mut d = ChartDelta::new(self.id(), self.meta());
            let mut per: BTreeMap<i64, BTreeMap<String, f64>> = BTreeMap::new();
            let mut reasons = BTreeSet::new();
            for (_, n, reason, _) in sql::recubes(pool, &q.run_id, &q.target_id).await? {
                *per.entry(n).or_default().entry(reason.clone()).or_default() += 1.0;
                reasons.insert(reason);
            }
            for r in reasons {
                let mut s = Series::bar(r.clone()).stacked("reason");
                for (n, m) in &per {
                    s.push_cat(n.to_string(), Some(m.get(&r).copied().unwrap_or(0.0)));
                }
                d.series.push(s);
            }
            Ok(d)
        })
    }
}
