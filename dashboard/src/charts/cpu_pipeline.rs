//! Panel 2 — CPU pipeline & host: cores busy per stage (stacked), eff_par,
//! solve/verify tokens, and host load average.
//!
//! Outcomes are logged when a leaf *finishes*. Counting all of its CPU in the
//! completion bucket produced impossible spikes (e.g. 35–40 "cores" on an 8-core
//! host at 1-minute buckets). Instead each stage's CPU is spread over the interval
//! it ran in: stages are single-threaded and sequential, ending at the event time
//! (`solve → drat-trim → lrat-check → zstd`), so `cores = CPU-s / bucket-s`.

use std::collections::BTreeMap;

use super::rolling::spread;
use super::sql;
use super::*;

pub struct CpuPipeline;

impl ChartSpec for CpuPipeline {
    fn id(&self) -> &'static str {
        "cpu_pipeline"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "CPU pipeline & host",
            kind: ChartKind::StackedArea,
            group: "cpu",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("cores (CPU-s/s)"), YAxis::right("load · tokens")],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let (run, tid, b) = (q.run_id.as_str(), q.target_id.as_str(), q.bucket_sec);
            let mut d = ChartDelta::new(self.id(), self.meta());
            let stages = ["solve", "drat-trim", "lrat-check", "zstd"];
            let mut per: [BTreeMap<i64, f64>; 4] = Default::default();
            let mut longest = 0.0f64;
            for o in sql::outcomes(pool, run, tid).await? {
                let parts = [o.solve_cpu, o.drat_sec, o.lrat_sec, o.zstd_sec];
                let total: f64 = parts.iter().sum();
                longest = longest.max(total);
                // Lay the stages back-to-back, ending at the event time.
                let mut start = o.t as f64 - total;
                for (i, v) in parts.into_iter().enumerate() {
                    spread(&mut per[i], start, start + v, v, b);
                    start += v;
                }
            }
            d.lookback_sec = longest.ceil() as i64;
            let all: std::collections::BTreeSet<i64> = per.iter().flat_map(|m| m.keys().copied()).collect();
            for (i, name) in stages.iter().enumerate() {
                if per[i].values().all(|v| *v == 0.0) {
                    continue; // e.g. zstd_sec is only charted once the producer logs it
                }
                let mut s = Series::line(*name).stacked("cpu").area();
                for t in &all {
                    s.push_t(*t, Some(per[i].get(t).copied().unwrap_or(0.0) / b as f64));
                }
                d.series.push(s);
            }

            let rows = sql::status_fields(
                pool,
                run,
                tid,
                b,
                &[
                    vec!["$.effective_parallelism".into(), "$.eff_par".into()],
                    vec!["$.active_solve_tokens".into(), "$.solve_tokens".into()],
                    vec!["$.active_verify_tokens".into(), "$.verify_tokens".into()],
                    sql::host_field("load_1m", &["host_loadavg_1m"]),
                    vec!["$.max_cpu_slots".into()],
                ],
            )
            .await?;
            let mut eff = Series::line("eff_par");
            let mut st = Series::line("solve tokens").axis(1).dashed();
            let mut vt = Series::line("verify tokens").axis(1).dashed();
            let mut load = Series::line("host load 1m").axis(1).dotted();
            let mut max_slots = None;
            for (t, v) in rows {
                eff.push_t(t, v[0]);
                st.push_t(t, v[1]);
                vt.push_t(t, v[2]);
                load.push_t(t, v[3]);
                max_slots = v[4].or(max_slots);
            }
            d.series.extend([eff, st, vt, load].into_iter().filter(|s| s.data.iter().any(|p| !p[1].is_null())));
            if let Some(m) = max_slots {
                d.mark_lines.push(MarkLine::y(m, "max slots", 0, "target"));
            }
            Ok(d)
        })
    }
}
