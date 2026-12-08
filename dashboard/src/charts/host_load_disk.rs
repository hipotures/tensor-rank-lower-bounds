//! Panel 7b — host load averages vs CPU slots, and archive / free-space trends.

use super::sql::{self, host_field};
use super::*;

pub struct HostLoadDisk;

impl ChartSpec for HostLoadDisk {
    fn id(&self) -> &'static str {
        "host_load_disk"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Load & disk",
            kind: ChartKind::DualAxis,
            group: "host",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("load"), YAxis::right("GB")],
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
                    host_field("load_1m", &["host_loadavg_1m"]),
                    host_field("load_5m", &[]),
                    host_field("load_15m", &[]),
                    vec!["$.lrat_archive_gb".into()],
                    vec!["$.free_disk_gb".into()],
                    vec!["$.free_tmp_gb".into()],
                    vec!["$.max_cpu_slots".into()],
                ],
            )
            .await?;
            let mut s = [
                Series::line("load 1m"),
                Series::line("load 5m").dashed(),
                Series::line("load 15m").dotted(),
                Series::line("LRAT archive GB").axis(1).area(),
                Series::line("free disk GB").axis(1).dashed(),
                Series::line("free tmp GB").axis(1).dotted(),
            ];
            let mut slots = None;
            for (t, v) in rows {
                for i in 0..6 {
                    s[i].push_t(t, v[i]);
                }
                slots = v[6].or(slots);
            }
            d.series.extend(s.into_iter().filter(|s| s.data.iter().any(|p| !p[1].is_null())));
            if let Some(m) = slots {
                d.mark_lines.push(MarkLine::y(m, "max CPU slots", 0, "threshold"));
            }
            Ok(d)
        })
    }
}
