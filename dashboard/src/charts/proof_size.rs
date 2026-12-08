//! Panel 8b — proof size per solver arm: mean raw LRAT vs mean archived `.zst`
//! size (MB) and the compression ratio.

use std::collections::BTreeMap;

use super::sql;
use super::*;

pub struct ProofSize;

impl ChartSpec for ProofSize {
    fn id(&self) -> &'static str {
        "proof_size"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Proof size by arm",
            kind: ChartKind::Bar,
            group: "branches",
            x_axis: XAxis::category("arm"),
            y_axes: vec![YAxis::left("mean MB"), YAxis::right("raw/zst ×")],
            percent: false,
            // Arm names are long: horizontal bars keep every label readable.
            horizontal: true,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let mut d = ChartDelta::new(self.id(), self.meta());
            // arm -> (raw sum, raw n, zst sum, raw sum where zst known, zst n)
            let mut per: BTreeMap<String, [f64; 5]> = BTreeMap::new();
            for l in sql::leaves(pool, &q.run_id, &q.target_id).await? {
                let e = per.entry(l.arm.clone()).or_default();
                if let Some(r) = l.raw_bytes.filter(|r| *r > 0.0) {
                    e[0] += r;
                    e[1] += 1.0;
                    if let Some(z) = l.zst_bytes.filter(|z| *z > 0.0) {
                        e[2] += z;
                        e[3] += r;
                        e[4] += 1.0;
                    }
                }
            }
            const MB: f64 = 1024.0 * 1024.0;
            let mut raw = Series::bar("mean raw LRAT MB");
            let mut zst = Series::bar("mean .zst MB");
            let mut ratio = Series::line("compression ×").axis(1);
            for (arm, e) in &per {
                raw.push_cat(arm, (e[1] > 0.0).then(|| e[0] / e[1] / MB));
                zst.push_cat(arm, (e[4] > 0.0).then(|| e[2] / e[4] / MB));
                ratio.push_cat(arm, (e[2] > 0.0).then(|| e[3] / e[2]));
            }
            let archived: f64 = per.values().map(|e| e[4]).sum();
            let total: f64 = per.values().map(|e| e[1]).sum();
            if total > 0.0 {
                d.notes.push(format!("{archived:.0} of {total:.0} leaves have an archived .zst size"));
            }
            d.series.extend([raw, zst, ratio]);
            Ok(d)
        })
    }
}
