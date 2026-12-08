//! Panel 7a — host memory & processes from the nested `host` object of
//! `status_history.jsonl` (`$.host.*`, falling back to legacy flat keys).

use super::sql::{self, host_field};
use super::*;

pub struct HostMemory;

impl ChartSpec for HostMemory {
    fn id(&self) -> &'static str {
        "host_memory"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Host resources & storage — memory & processes",
            kind: ChartKind::DualAxis,
            group: "host",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("host GB"), YAxis::right("RSS MB"), YAxis::right("procs").offset(72)],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let mut d = ChartDelta::new(self.id(), self.meta());
            let rows = sql::status_fields(
                pool,
                &q.run_id,
                &q.target_id,
                q.bucket_sec,
                &[
                    host_field("host_mem_used_gb", &[]),
                    host_field("host_mem_available_gb", &[]),
                    host_field("tree_rss_mb", &["proc_tree_rss_mb"]),
                    host_field("orch_rss_mb", &[]),
                    host_field("tree_procs", &[]),
                    host_field("host_mem_total_gb", &[]),
                ],
            )
            .await?;
            let mut used = Series::line("host mem used GB").area();
            let mut avail = Series::line("host mem available GB").dashed();
            let mut tree = Series::line("solver tree RSS MB").axis(1);
            let mut orch = Series::line("orchestrator RSS MB").axis(1).dotted();
            let mut procs = Series::line("tree procs").axis(2).dashed();
            let mut total = None;
            for (t, v) in rows {
                used.push_t(t, v[0]);
                avail.push_t(t, v[1]);
                tree.push_t(t, v[2]);
                orch.push_t(t, v[3]);
                procs.push_t(t, v[4]);
                total = v[5].or(total);
            }
            d.series.extend([used, avail, tree, orch, procs].into_iter().filter(|s| s.data.iter().any(|p| !p[1].is_null())));
            if let Some(tot) = total {
                d.mark_lines.push(MarkLine::y(tot, "host total", 0, "neutral"));
            }
            Ok(d)
        })
    }
}
