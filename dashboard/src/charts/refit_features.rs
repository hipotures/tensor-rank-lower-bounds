//! Panel 5b — latest `[REFIT]` top feature importances.

use super::*;

pub struct RefitFeatures;

impl ChartSpec for RefitFeatures {
    fn id(&self) -> &'static str {
        "refit_features"
    }
    fn meta(&self) -> ChartMeta {
        ChartMeta {
            title: "Latest top features",
            kind: ChartKind::Bar,
            group: "refit",
            x_axis: XAxis::category("feature"),
            y_axes: vec![YAxis::left("importance")],
            percent: false,
            horizontal: true,
        }
    }
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
        Box::pin(async move {
            let mut d = ChartDelta::new(self.id(), self.meta());
            let row: Option<(Option<String>, Option<i64>)> = sqlx::query_as(
                "SELECT json_extract(payload_json, '$.top_features'),
                        CAST(json_extract(payload_json, '$.n_zero_gain_features') AS INTEGER)
                 FROM controller_refits
                 WHERE run_id = ? AND target_id = ? ORDER BY id DESC LIMIT 1",
            )
            .bind(&q.run_id)
            .bind(&q.target_id)
            .fetch_optional(pool)
            .await?;
            let mut s = Series::bar("importance");
            let mut feats: Vec<(String, f64)> = Vec::new();
            let zero = row.as_ref().and_then(|r| r.1);
            if let Some((Some(raw), _)) = row
                && let Ok(serde_json::Value::Array(items)) = serde_json::from_str(&raw)
            {
                for it in items {
                    if let (Some(name), Some(v)) = (it.get(0).and_then(|v| v.as_str()), it.get(1).and_then(|v| v.as_f64())) {
                        feats.push((name.to_string(), v));
                    }
                }
            }
            // Older producers logged only the top 8 and no zero count.
            match zero {
                Some(z) => d.notes.push(format!("{} features with importance > 0 · {z} with 0", feats.len())),
                None if !feats.is_empty() => d.notes.push(format!("top {} features (producer logs no more)", feats.len())),
                None => {}
            }
            // Descending: the renderer lists horizontal categories top to bottom.
            feats.sort_by(|a, b| b.1.total_cmp(&a.1));
            for (name, v) in feats {
                s.push_cat(name, Some(v));
            }
            d.series.push(s);
            Ok(d)
        })
    }
}
