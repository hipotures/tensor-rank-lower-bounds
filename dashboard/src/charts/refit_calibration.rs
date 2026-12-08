//! Panel 5a — Tier-2 calibration from `[REFIT]` records: validation R², tail AUC
//! and fit time, with the gate thresholds as reference lines.

use super::*;

pub struct RefitCalibration;

impl ChartSpec for RefitCalibration {
    fn id(&self) -> &'static str {
        "refit_calibration"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Tier-2 calibration [REFIT]",
            kind: ChartKind::DualAxis,
            group: "refit",
            x_axis: XAxis::time(),
            // Display clamp: one early negative R² outlier must not squash the [0, 1] band
            // and the gate lines. Raw values stay in the data (and the tooltip).
            y_axes: vec![YAxis::left("R² · AUC").range(-0.5, 1.0), YAxis::right("fit ms")],
            percent: false,
            horizontal: false,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let b = q.bucket_sec;
            let mut d = ChartDelta::new(self.id(), self.meta());
            let rows: Vec<(i64, Option<f64>, Option<f64>, Option<f64>)> = sqlx::query_as(
                "SELECT ts_epoch, CAST(json_extract(payload_json, '$.val_reg_r2') AS REAL),
                        CAST(json_extract(payload_json, '$.val_tail_auc') AS REAL), CAST(json_extract(payload_json, '$.fit_ms') AS REAL)
                 FROM controller_refits WHERE id IN (
                    SELECT MAX(id) FROM controller_refits WHERE run_id = ? AND target_id = ?
                    GROUP BY ts_epoch / ?) ORDER BY ts_epoch",
            )
            .bind(&q.run_id)
            .bind(&q.target_id)
            .bind(b)
            .fetch_all(pool)
            .await?;
            let mut r2 = Series::line("val R²");
            let mut auc = Series::line("val tail AUC").dashed();
            let mut ms = Series::bar("fit ms").axis(1);
            let below = rows.iter().filter(|r| r.1.is_some_and(|v| v < -0.5)).count();
            if below > 0 {
                d.notes.push(format!("{below} R² value(s) below −0.5 clipped (raw value in tooltip)"));
            }
            for (t, a, c, f) in rows {
                let bt = super::sql::bucket(t, b);
                r2.push_t(bt, a);
                auc.push_t(bt, c);
                ms.push_t(bt, f);
            }
            d.series.extend([r2, auc, ms]);
            d.mark_lines.push(MarkLine::y(0.05, "R² 0.05", 0, "threshold"));
            d.mark_lines.push(MarkLine::y(0.15, "R² 0.15", 0, "target"));
            d.mark_lines.push(MarkLine::y(0.65, "AUC 0.65", 0, "threshold"));
            Ok(d)
        })
    }
}
