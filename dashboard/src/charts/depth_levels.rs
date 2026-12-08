//! Panel 6a — per recursion level: verified leaf count and mean leaf CPU,
//! plus specialist hand-offs per level.

use std::collections::BTreeMap;

use super::sql;
use super::*;

pub struct DepthLevels;

impl ChartSpec for DepthLevels {
    fn id(&self) -> &'static str {
        "depth_levels"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Leaves by rec_level",
            kind: ChartKind::Bar,
            group: "depth",
            x_axis: XAxis::category("rec_level"),
            y_axes: vec![YAxis::left("leaves"), YAxis::right("mean CPU s")],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let mut d = ChartDelta::new(self.id(), self.meta());
            let mut per: BTreeMap<i64, (f64, f64)> = BTreeMap::new();
            for (_, cpu, _, lvl) in sql::verified(pool, &q.run_id, &q.target_id).await? {
                let e = per.entry(lvl.unwrap_or(-1)).or_default();
                e.0 += 1.0;
                e.1 += cpu;
            }
            let handoffs: Vec<(Option<i64>, i64)> = sqlx::query_as(
                "SELECT rec_level, COUNT(*) FROM controller_events
                 WHERE run_id = ? AND target_id = ? AND event = 'specialist_handoff' GROUP BY rec_level",
            )
            .bind(&q.run_id)
            .bind(&q.target_id)
            .fetch_all(pool)
            .await?;
            for (lvl, _) in &handoffs {
                per.entry(lvl.unwrap_or(-1)).or_default();
            }
            let mut n = Series::bar("leaves");
            let mut m = Series::line("mean CPU s").axis(1);
            let mut h = Series::bar("specialist handoffs");
            for (lvl, (cnt, cpu)) in &per {
                let x = lvl.to_string();
                n.push_cat(&x, Some(*cnt));
                m.push_cat(&x, if *cnt > 0.0 { Some(cpu / cnt) } else { None });
                let hc = handoffs.iter().find(|(l, _)| l.unwrap_or(-1) == *lvl).map(|(_, c)| *c as f64);
                h.push_cat(&x, hc);
            }
            d.series.extend([n, m]);
            if !handoffs.is_empty() {
                d.series.push(h);
            }
            Ok(d)
        })
    }
}
