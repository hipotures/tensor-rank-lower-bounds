# Stack blueprint: Laravel Rust + SQLite WAL + ECharts + The Mechanics

A reusable, non-Python pattern for live dashboards over **append-only JSONL telemetry**, built to be
extended by humans and AI coding agents. `frontier-dash` is the reference implementation; nothing in
`src/`, `assets/` or `database/` is specific to one host, run or project.

```
 producer(s)                    frontier-dash (one static binary)                       browser
 ───────────                    ─────────────────────────────────────                   ───────
 *.jsonl  ──read-only──▶  ingest poller ──tx──▶ SQLite WAL read-model ──▶ chart registry ──▶ /api ──▶ generic ECharts
 (append)   (local/SSHFS)  byte offsets          hot cols + payload_json    ChartSpec × N     snapshot     renderer +
                           inode/trunc reset                                                  diff         diff merger
```

## 1. Why this shape

- **Producers stay dumb and crash-safe.** They only append one JSON object per line. No database,
  no locks, nothing to corrupt on `kill -9`, and it works over SSHFS read-only mounts.
- **CQRS.** The ingestor is the only writer (command side); HTTP handlers only read (query side).
  SQLite is a **rebuildable cache**: delete the file and it is re-derived from the JSONL.
- **WAL + `synchronous=NORMAL`.** Readers never block the single writer; one fsync per transaction.
  On shutdown we run `PRAGMA wal_checkpoint(TRUNCATE)`.
- **Diffs, not reloads.** The browser loads one snapshot, then every 60 s asks for what changed since
  its cursor. Idle diffs are ~60 bytes; active diffs are a few KB.

## 2. Project layout (Laravel Rust conventions)

```
dashboard/
├── Cargo.toml                 # [lib] name = "app" (framework convention), own [workspace]
├── build.rs                   # rerun on migrations/assets change (both are embedded)
├── AGENTS.md / CLAUDE.md      # agent rules; CLAUDE.md is just `@AGENTS.md`
├── dashboard.example.toml     # placeholder-only config
├── database/migrations/       # sqlx SQL migrations, embedded via sqlx::migrate!
├── assets/                    # embedded with laravel::embed!, served at ./vendor/<ns>/...
│   ├── index.html  css/mechanics.css  js/theme.js  js/app.js
│   └── vendor/echarts.min.js  (+ Apache-2.0 LICENSE/NOTICE)
├── src/
│   ├── main.rs  server.rs  app.rs  settings.rs  time.rs
│   ├── routes/{web,api}.rs
│   ├── http/handlers/{ui,api}.rs   http/middleware/auth.rs
│   ├── services/{db,ingest,read_model}.rs
│   └── charts/{mod.rs, sql.rs, <one file per chart>.rs}
└── tests/{common,ingest.rs,api.rs}
```

How Laravel Rust is used:

| Need | Laravel Rust feature | Note |
| --- | --- | --- |
| Routing, handlers, extractors | `with_routing`, `Router::get`, `Params`, `Inject<T>`, `Json` | `routing.routes(..)` (no group) for `/`, `routing.api(..)` for `/api`. |
| Shared state | `with_services(|app| app.instance(AppState{..}))` | Handlers take `Inject<AppState>`. |
| Middleware | `#[middleware]` fn + `with_middleware(..).append(..)` | Token auth; `remove::<TrustHosts>()` for multi-host use. |
| Static files | `routing.assets("frontier-dash", laravel::embed!("assets"))` | Compiled into the binary; dev builds read from disk. |
| Serving | `Application::create()` → `boot()` → `into_router()` | We own the Axum listener: custom `--bind`, graceful shutdown, WAL checkpoint. |
| Database | **not** the framework's DB layer | We use our own `sqlx::SqlitePool` (the framework defaults to PostgreSQL and its `database-*` features pull in the ORM/queue stack). The SQLite path is officially supported (`database-sqlite`), but a dedicated pool gives exact WAL pragmas and a typed `&SqlitePool` for `ChartSpec`. |
| Frontend | **not** Inertia/React/Vite | Default features are disabled (`default-features = false`): no Node toolchain, no build step. |

## 3. The ingest pattern

Per run directory, per file, the `ingest_offsets` table stores
`(run_id, file_path [relative], inode, byte_offset, generation)`. Each poll (`--poll-ms`, default 5000):

1. `stat` the file. Same inode and `size >= offset` → read `[offset, size)`. Otherwise **reset**:
   delete that file's rows, bump `runs.generation`, re-read from byte 0.
2. Consume only up to the **last `\n`**; a half-written line waits for the next poll.
3. Insert all rows from all files of the run in **one transaction**, update offsets, bump `runs.data_rev`.

Tables are hybrid: indexed hot columns (`run_id`, `target_id`, `ts_epoch`, `arm_id`, `rec_level`,
`branch_id`, `event`, …) **plus** `payload_json TEXT` with the original line. A field the producer adds
tomorrow is chartable today with `json_extract(payload_json, '$.field')` — no migration.

Runs come from `--run label=dir` (repeatable) and/or `--runs-root dir` (rescanned every poll, so a newly
started run appears without a restart). Older runs without `status_history.jsonl` still chart: pending,
solved/h, CPU-h and CPU stages are synthesized from `verified_*`, `recube_trees_*` and `controller_*` logs.

## 4. The chart contract (registry)

Every chart is one module implementing:

```rust
pub trait ChartSpec: Send + Sync {
    fn id(&self) -> &'static str;
    fn meta(&self) -> ChartMeta;
    fn query<'a>(&'a self, pool: &'a SqlitePool, q: &'a ChartQuery) -> BoxFuture<'a, anyhow::Result<ChartDelta>>;
}
```

and returns the canonical JSON shape:

```json
{ "id": "frontier", "title": "...", "kind": "timeseries|stacked_area|bar|dual_axis", "group": "frontier",
  "percent": false, "horizontal": false, "x_axis": {"type": "time|category", "name": ""},
  "y_axes": [{"name": "pending", "position": "left", "offset": 0, "min": null, "max": null}],
  "series": [{"name": "pending", "type": "line|bar", "y_axis": 0, "stack": null, "area": true,
              "style": "solid|dashed|dotted", "extra_dims": [], "data": [[1796678700000, 435]]}],
  "mark_lines": [{"axis": "x|y", "value": 1.0, "label": "EBF 1.0", "y_axis": 2, "tone": "threshold|target|event|neutral"}],
  "notes": ["optional summary line"],
  "mode": "full|append_or_update_tail", "cursor_ts": 1796711700, "data_rev": 42 }
```

`horizontal` draws category charts as horizontal bars (categories top-to-bottom in data order); lists longer than 8 rows (20 in the zoom dialog) show a scrollable window whose position survives refreshes.
A chart whose new rows revise older buckets (CPU spread over a job's run time) also sets a
server-side `lookback_sec`; diffs then re-send that much extra history, keeping equivalence exact.

The frontend has exactly one renderer (`buildOption`) and one merger (`mergeDelta`) for this shape.
Charts sharing a `group` share a panel. **Adding chart #N is one Rust file plus one registry line,
with zero JavaScript.**

## 5. The diff cursor contract

```
GET ./api/runs                                         → runs, discovered targets, headline KPIs
GET ./api/runs/{run}/snapshot?target=[&bucket_sec=60][&baseline=]   (no bucket_sec: <2 h → 60, 2–12 h → 300, >12 h → 900)
    → { kpis, gen, data_rev, cursor:{gen,data_rev,status_id,verified_id,explore_id,refit_id,recube_id,last_bucket_ts}, charts[] }
GET ./api/runs/{run}/diff?target=&bucket_sec=60&gen=&since_rev=&since_bucket_ts=
    → {"reset": true}                         if gen changed (file rotated/truncated) → client re-snapshots
    → {"unchanged": true, "charts": []}       if since_rev == data_rev (≈60 bytes)
    → { kpis, gen, data_rev, cursor, charts[] }  time charts: buckets ≥ since − 2 buckets, mode=append_or_update_tail
                                                 category charts: full, mode=full
```

Client merge rule for `append_or_update_tail`: per series, drop local points with `x ≥ first incoming x`,
append incoming points; replace `mark_lines`. Because chart queries are **causal**, `snapshot + diff`
equals a fresh snapshot — this is an automated test (`tests/api.rs`).

## 6. Configuration and deployment

Precedence: **CLI flags > `FRONTIER_DASH_*` env > `--config file.toml`**.

| Flag | Env | Default |
| --- | --- | --- |
| `--bind` | `FRONTIER_DASH_BIND` | `127.0.0.1:8787` |
| `--run label=dir` (repeatable) | `FRONTIER_DASH_RUN` (comma-separated) | — |
| `--runs-root dir` | `FRONTIER_DASH_RUNS_ROOT` | — |
| `--db path` | `FRONTIER_DASH_DB` | `$XDG_CACHE_HOME/frontier-dash/cache.db`, else `./frontier-dash.db` |
| `--poll-ms` | `FRONTIER_DASH_POLL_MS` | `5000` |
| `--auth-token` | `FRONTIER_DASH_AUTH_TOKEN` | off |

**Auth.** With a token, every route requires `Authorization: Bearer <token>` or the HttpOnly,
`SameSite=Strict` cookie set by opening `./?token=<token>` once (it redirects to `./`, removing the token
from the address bar). Use HTTPS (reverse proxy) when the token crosses a network.
At startup the server prints ready-to-click `open:` URLs carrying the token (loopback plus every LAN
IPv4 address when bound to `0.0.0.0`; container bridges are skipped), so a phone on the same network
needs no typing.

**Reverse proxy.** All frontend URLs are relative, so root and subpath mounts both work:

```caddy
dash.example.com {
    reverse_proxy 127.0.0.1:8787
}
# or under a subpath (strip the prefix):
example.com {
    handle_path /dash/* {
        reverse_proxy 127.0.0.1:8787
    }
}
```

**systemd** (`ExecStart=/opt/frontier-dash/frontier-dash --runs-root /srv/runs --bind 127.0.0.1:8787`):
`SIGTERM` stops accepting connections, drains requests, stops the poller and checkpoints the WAL.

**SSHFS.** Mount the producer's run directory read-only (`sshfs -o ro,reconnect host:/runs /mnt/prod`).
Inode numbers must stay stable for the mount's lifetime (default sshfs behavior); a remount that changes
them only triggers a clean re-ingest.

## 7. Reusing the stack for another project

1. Copy `dashboard/`, rename the package and the asset namespace in `app.rs` / `index.html`.
2. Edit `services/ingest.rs::classify` (file name → table) and the hot-column binds; adjust the migration.
3. Delete the chart modules, write yours from the "Add a new chart in 3 steps" recipe in `AGENTS.md`.
4. Replace `read_model::kpis` (it returns a generic list of tiles; the UI needs no change).
5. Keep the tests: the ingest test and the snapshot+diff equivalence test carry over almost verbatim.

## 8. Lessons learned (Laravel Rust 0.2 with AI agents)

- **Read the bundled docs, not memory.** The crate ships its full Markdown docs (`docs/` in the
  `laravel-rust` package); `cargo info laravel-rust` and the extracted crate were the reliable source.
- **`into_router()` is the escape hatch.** It returns a plain `axum::Router`, so you keep framework
  routing/middleware/extractors while owning the listener, shutdown and background tasks.
- **Turn default features off** for a JSON API + static page: no Inertia/React/Vite/Node, small binary.
- **Production host checks.** `APP_ENV` defaults to `production`, where `TrustHosts` rejects any host
  other than `APP_URL`; remove it (or list hosts) for LAN/IP/proxy access.
- **Skip the `web` group** when you need no sessions: it requires `APP_KEY` and encrypts cookies.
- **`#[laravel::query]` vs keywords.** It can't express a field named `gen` (Rust 2024 reserved word,
  `r#gen` breaks the macro); Axum's serde `Query` with `#[serde(rename = "gen")]` works.
- **sqlx 0.9 specifics.** Dynamic SQL needs `sqlx::AssertSqlSafe(..)`; numeric `json_extract` needs
  `CAST(.. AS REAL)` or integer JSON values fail to decode as `f64`.
- **Make equivalence a test.** "snapshot + diff == fresh snapshot" catches non-causal charts and merge bugs
  that are otherwise only visible after hours of live use.
- **Give agents one contract.** A single `ChartDelta` shape and a copy-paste recipe kept every new chart
  a 1-file change; agents never needed to touch the JavaScript.
