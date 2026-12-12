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
            y_axes: vec![YAxis::left("structural closure %"),
                         YAxis::right("cumulative root weight / CPU-h")],
            percent: false,
            horizontal: false,
        }
    }

    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let (run, tid, b) = (q.run_id.as_str(), q.target_id.as_str(), q.bucket_sec);
            let mut d = ChartDelta::new(self.id(), self.meta());
            let mut fraction = Series::line("structural closure");
            let mut rate = Series::line("root weight / CPU-h").axis(1);
            let rows = sql::status_last_per_bucket(pool, run, tid, b, &[
                sql::tpath(tid, "certified_closure.closed_fraction"),
                sql::tpath(tid, "certified_closure.closed_weight_per_cpu_h"),
                sql::tpath(tid, "certified_closure.closed_roots"),
                sql::tpath(tid, "certified_closure.roots"),
                sql::tpath(tid, "certified_closure.closed_weight"),
                sql::tpath(tid, "cpu_sec"),
            ]).await?;
            if let Some((now, latest)) = rows.last() {
                if let (Some(done), Some(total)) = (latest[2], latest[3]) {
                    d.notes.push(format!("{done:.0}/{total:.0} roots closed"));
                }
                // Compare endpoints within one bucket of the trailing hour.
                // Imported histories suppress the producer rate and this rate too.
                if let Some((_, prior)) = rows.iter().rev().find(|(t, _)| now - t >= 3600 && now - t < 3600 + b) {
                    if let (Some(_), Some(_), Some(w), Some(w0), Some(cpu), Some(cpu0)) =
                        (latest[1], prior[1], latest[4], prior[4], latest[5], prior[5])
                    {
                        if cpu > cpu0 && w >= w0 {
                            let gain = (w - w0) * 3600.0 / (cpu - cpu0);
                            d.notes.push(format!("Last hour {gain:.3e} root weight / CPU-h"));
                        }
                    }
                }
            }
            let mut has_data = false;
            for (t, v) in rows {
                has_data |= v[0].is_some();
                fraction.push_t(t, v[0].map(|x| x * 100.0));
                rate.push_t(t, v[1]);
            }
            if has_data {
                d.notes.push("Equal-child weight is advisory".into());
            } else {
                d.notes.push("No producer closure telemetry (enable --closure-telemetry)".into());
            }
            d.series.extend([fraction, rate]);
            Ok(d)
        })
    }
}
