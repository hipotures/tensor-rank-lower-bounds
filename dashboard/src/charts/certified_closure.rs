//! Structural closure progress: intentionally distinct from raw leaf counts.
use super::sql;
use super::*;

pub struct CertifiedClosure;

impl ChartSpec for CertifiedClosure {
    fn id(&self) -> &'static str { "certified_closure" }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Certified subtree closure",
            kind: ChartKind::DualAxis,
            group: "certified_closure",
            x_axis: XAxis::time(),
            y_axes: vec![YAxis::left("structural closure %").range(0.0, 100.0),
                         YAxis::right("root weight / CPU-h")],
            percent: false,
            horizontal: false,
        }
    }

    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let (run, tid, b) = (q.run_id.as_str(), q.target_id.as_str(), q.bucket_sec);
            let mut d = ChartDelta::new(self.id(), self.meta());
            let mut fraction = Series::line("structural closure").area();
            let mut rate = Series::line("root weight / CPU-h").axis(1);
            let rows = sql::status_last_per_bucket(pool, run, tid, b, &[
                sql::tpath(tid, "certified_closure.closed_fraction"),
                sql::tpath(tid, "certified_closure.closed_weight_per_cpu_h"),
            ]).await?;
            let mut has_data = false;
            for (t, v) in rows {
                has_data |= v[0].is_some();
                fraction.push_t(t, v[0].map(|x| x * 100.0));
                rate.push_t(t, v[1]);
            }
            if has_data {
                d.notes.push("Equal-child structural weight; not SAT volume or a formal completion certificate".into());
            } else {
                d.notes.push("No producer closure telemetry (enable --closure-telemetry)".into());
            }
            d.series.extend([fraction, rate]);
            Ok(d)
        })
    }
}
