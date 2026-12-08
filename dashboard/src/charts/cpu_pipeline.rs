//! Panel 2 — CPU pipeline & host: cores busy per stage (stacked), eff_par,
//! solve/verify tokens, and host load average.

use std::collections::BTreeMap;

use super::sql::{self, bucket};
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
            y_axes: vec![YAxis::left("cores"), YAxis::right("load / tokens")],
            percent: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let (run, tid, b) = (q.run_id.as_str(), q.target_id.as_str(), q.bucket_sec);
            let mut d = ChartDelta::new(self.id(), self.meta());
            // stage -> bucket -> cpu seconds
            let stages = ["solve", "drat-trim", "lrat-check", "zstd"];
            let mut per: [BTreeMap<i64, f64>; 4] = Default::default();
            for o in sql::outcomes(pool, run, tid).await? {
                let bt = bucket(o.t, b);
                for (i, v) in [o.solve_cpu, o.drat_sec, o.lrat_sec, o.zstd_sec].into_iter().enumerate() {
                    *per[i].entry(bt).or_default() += v;
                }
            }
            let all: std::collections::BTreeSet<i64> = per.iter().flat_map(|m| m.keys().copied()).collect();
            for (i, name) in stages.iter().enumerate() {
                if per[i].values().all(|v| *v == 0.0) {
                    continue;
                }
                let mut s = Series::line(*name).stacked("cpu").area();
                for t in &all {
                    s.push_t(*t, Some(per[i].get(t).copied().unwrap_or(0.0) / b as f64));
                }
                d.series.push(s);
            }

            let rows = sql::status_last_per_bucket(
                pool,
                run,
                tid,
                b,
                &[
                    "$.effective_parallelism".into(),
                    "$.active_solve_tokens".into(),
                    "$.active_verify_tokens".into(),
                    "$.host.load_1m".into(),
                    "$.max_cpu_slots".into(),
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
