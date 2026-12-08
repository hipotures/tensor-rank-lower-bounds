# AGENTS.md — frontier-dash

Live telemetry dashboard: append-only JSONL → SQLite (WAL) read-model → cursor diffs → ECharts.
Built on **Laravel Rust** (`laravel-rust` 0.2, Axum + Tokio) with a static, framework-free frontend.
`CLAUDE.md` imports this file, so every coding agent reads the same rules.

## Layout

| Path | What it holds |
| --- | --- |
| `src/main.rs` | CLI entry: parse settings, call `server::serve`. |
| `src/server.rs` | Open DB, start the ingest poller, serve the Laravel router, graceful shutdown + WAL checkpoint. |
| `src/app.rs` | Laravel `Application::configure()`: services, route files, embedded assets, middleware. |
| `src/settings.rs` | Config precedence `CLI > FRONTIER_DASH_* env > --config TOML`; run discovery. |
| `src/routes/{web,api}.rs` | Route files (`/` and `/api/...`). |
| `src/http/handlers/` | `ui::index` (embedded HTML) and `api::{runs, snapshot, diff}`. |
| `src/http/middleware/auth.rs` | Optional bearer/cookie token (`--auth-token`). |
| `src/services/ingest.rs` | Incremental JSONL ingest (byte offsets, inode/truncation resets). |
| `src/services/read_model.rs` | Targets, KPIs, cursors. |
| `src/charts/` | **Chart registry**: one module per chart + shared SQL helpers (`sql.rs`). |
| `database/migrations/` | sqlx migrations (embedded at compile time). |
| `assets/` | Embedded static files: `index.html`, `css/mechanics.css`, `js/theme.js`, `js/select.js`, `js/app.js`, `vendor/echarts.min.js`. |
| `tests/` | Integration tests with synthetic fixtures (`tests/common`). |

## Verify before every commit

```sh
cargo build --release          # must finish with 0 warnings
cargo test                     # all green
node --check assets/js/app.js && node --check assets/js/theme.js && node --check assets/js/select.js
# Portability: must print nothing (first-party code only; vendored echarts excluded)
rg -l -i '/home/|exp-kg3|kg3_f2_r12|localhost:8787|/tmp/exp' src assets database --glob '!assets/vendor/**'
```

## Add a new chart in 3 steps

1. **Create** `src/charts/my_chart.rs`:

   ```rust
   use super::*;

   pub struct MyChart;

   impl ChartSpec for MyChart {
       fn id(&self) -> &'static str { "my_chart" }
       fn meta(&self) -> ChartMeta {
           ChartMeta {
               title: "Conflicts per bucket",
               kind: ChartKind::Timeseries,       // timeseries | stacked_area | bar | dual_axis
               group: "my_group",                 // same group = same dashboard panel
               x_axis: XAxis::time(),
               y_axes: vec![YAxis::left("conflicts")],
               percent: false,
               horizontal: false,                 // category charts: true = horizontal bars
           }
       }
       fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>> {
           Box::pin(async move {
               let mut d = ChartDelta::new(self.id(), self.meta());
               // Any JSONL field is reachable via json_extract — no migration needed.
               let rows: Vec<(i64, Option<f64>)> = sqlx::query_as(
                   "SELECT (ts_epoch / ?3) * ?3 AS b,
                           CAST(SUM(json_extract(payload_json, '$.conflicts')) AS REAL)
                    FROM verified_leaves WHERE run_id = ?1 AND target_id = ?2
                    GROUP BY b ORDER BY b",
               )
               .bind(&q.run_id).bind(&q.target_id).bind(q.bucket_sec)
               .fetch_all(pool).await?;
               let mut s = Series::line("conflicts");
               for (t, v) in rows { s.push_t(t, v); }
               d.series.push(s);
               Ok(d)
           })
       }
   }
   ```

2. **Register** it in `src/charts/mod.rs`: add `pub mod my_chart;` and `&my_chart::MyChart,` to `registry()`.
3. **Run** `cargo test` and reload the page. No JavaScript changes: the generic renderer and diff merger
   draw any `ChartDelta`.

## Rules for chart modules

- **Causal time series.** A time bucket's value may depend only on rows at or before it. The registry
  derives diffs by slicing each chart's tail (`ChartDelta::into_tail`), and the test
  `snapshot_plus_diff_equals_fresh_snapshot...` enforces equivalence.
- **Jobs that span buckets.** If a row revises earlier buckets (e.g. spreading a finished leaf's CPU
  over the time it ran, see `cpu_pipeline.rs`), set `d.lookback_sec` to the longest span so diffs
  re-send enough history. Prefer rolling windows (`charts/rolling.rs`) over raw per-bucket values
  at 1-minute resolution, which otherwise draw single-leaf "barcode" noise.
- **Summaries** go in `d.notes` (short lines under the chart title), not in new UI code.
- **Host metrics** live in the nested `host` object of `status_history.jsonl`; read them with
  `sql::host_field("tree_rss_mb", &["legacy_alias"])` + `sql::status_fields`, which fall back to
  flat legacy keys.
- **Cast numbers.** Wrap numeric `json_extract(...)` in `CAST(... AS REAL)`: JSON integers decode as
  SQLite `INTEGER`, and sqlx refuses to decode those into `f64`.
- **Dynamic SQL** must be wrapped in `sqlx::AssertSqlSafe(...)` (sqlx 0.9). Bind values; never format them in.
- **Discover, never hardcode.** Target ids, arm names, levels and event kinds come from the data.
  No host paths, usernames, run names, ports-with-hosts or target names in `src/`, `assets/`, migrations.
- **Hot columns vs payload.** Filter/group on hot columns (`run_id`, `target_id`, `ts_epoch`, `arm_id`,
  `rec_level`, `branch_id`, `event`); read everything else from `payload_json`. Add a hot column (new
  migration + `ingest.rs` bind) only when a query is too slow without an index.

## Conventions and gotchas

- Library crate is named `app` (Laravel Rust convention); the binary is `frontier-dash`.
- Routes: `routing.routes(...)` (no middleware group) for `/`, `routing.api(...)` for `/api`.
  We do not use the `web` group: no sessions, CSRF, or `APP_KEY` are needed.
- `TrustHosts` is removed in `app.rs`: the server must answer on any IP or proxy host name.
- Static files are compiled in with `laravel::embed!("assets")` and served at `./vendor/frontier-dash/...`.
  The frontend uses **relative URLs only** (`./api/...`, `./vendor/...`), so it works behind a subpath proxy.
- `#[laravel::query]` cannot express a field named `gen` (Rust 2024 keyword); `ViewParams` uses
  serde + Axum's `Query` instead.
- The frontend follows *The Mechanics* design system (2px ink frames, 0 radius panels, 2px radius
  controls, mono numerals, color only for deviations). Theme tokens live in `assets/css/mechanics.css`;
  ECharts reads them at runtime through `assets/js/theme.js`.
- Selects: never style the native option popup. `js/select.js` (`TMSelect.enhance`) renders a
  Mechanics listbox; the hidden native `<select>` stays the source of truth (`.value`, `change`).
  After setting `.value` from code, call `TMSelect.sync(select)`.
- SQLite is a cache: deleting the DB file is always safe; it is rebuilt from the JSONL files.
