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
            let row: Option<(Option<String>,)> = sqlx::query_as(
                "SELECT json_extract(payload_json, '$.top_features') FROM controller_refits
                 WHERE run_id = ? AND target_id = ? ORDER BY id DESC LIMIT 1",
            )
            .bind(&q.run_id)
            .bind(&q.target_id)
            .fetch_optional(pool)
            .await?;
            let mut s = Series::bar("importance");
            let mut feats: Vec<(String, f64)> = Vec::new();
            if let Some((Some(raw),)) = row
                && let Ok(serde_json::Value::Array(items)) = serde_json::from_str(&raw)
            {
                for it in items {
                    if let (Some(name), Some(v)) = (it.get(0).and_then(|v| v.as_str()), it.get(1).and_then(|v| v.as_f64())) {
                        feats.push((name.to_string(), v));
                    }
                }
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
