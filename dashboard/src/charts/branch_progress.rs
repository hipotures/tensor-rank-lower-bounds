//! Panel 8a — per-branch progress: verified vs pending leaves and CPU-h per
//! `branch_id` (branches discovered from data; pending from the run's state.json).

use std::collections::BTreeMap;

use super::sql;
use super::*;

pub struct BranchProgress;

impl ChartSpec for BranchProgress {
    fn id(&self) -> &'static str {
        "branch_progress"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Branches, proof size & ML accuracy — per-branch progress",
            kind: ChartKind::Bar,
            group: "branches",
            x_axis: XAxis::category("branch"),
            y_axes: vec![YAxis::left("leaves"), YAxis::right("CPU-h")],
            percent: false,
            horizontal: true,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let mut d = ChartDelta::new(self.id(), self.meta());
            let mut per: BTreeMap<i64, (f64, f64)> = BTreeMap::new(); // (verified, cpu s)
            for l in sql::leaves(pool, &q.run_id, &q.target_id).await? {
                let e = per.entry(l.branch_id.unwrap_or(-1)).or_default();
                e.0 += 1.0;
                e.1 += l.cpu + l.drat;
            }
            let pending = sql::state_pending_by_branch(pool, &q.run_id, &q.target_id).await?;
            if let Some(p) = &pending {
                for b in p.keys() {
                    per.entry(*b).or_default();
                }
            }
            let label = |b: i64| if b < 0 { "?".to_string() } else { format!("b{b:03}") };
            let mut v = Series::bar("verified").stacked("leaves");
            let mut p = Series::bar("pending").stacked("leaves");
            let mut c = Series::bar("CPU-h").axis(1);
            for (b, (n, cpu)) in &per {
                v.push_cat(label(*b), Some(*n));
                p.push_cat(label(*b), pending.as_ref().map(|m| m.get(b).copied().unwrap_or(0.0)));
                c.push_cat(label(*b), Some(cpu / 3600.0));
            }
            d.series.push(v);
            if pending.is_some() {
                d.series.push(p);
            } else {
                d.notes.push("pending per branch needs the run's state.json".into());
            }
            d.series.push(c);
            Ok(d)
        })
    }
}
