# Frontier telemetry for Visualis

The optional Rust producer (`crates/frontier-orch/src/visualis.rs`) follows Visualis protocol v1.
Use the same private absolute spool directory as the `visualis-source` daemon.
When running inside Agent Angel (`a2`), `VISUALIS_SPOOL`, `A2_SESSION`, and `A2_RUN_ID` are injected automatically.

```bash
cargo build --release --locked --manifest-path crates/frontier-orch/Cargo.toml --bins
bash tools/resume_frontier.sh 023 --start
```

At startup the producer reads `VISUALIS_SPOOL` from the environment, or the literal `VISUALIS_SPOOL=/absolute/path` setting from `~/.config/visualis/source.env`. It ignores other settings and does not execute the file. Set `VISUALIS_SPOOL=` to disable telemetry for a run. With no configuration, telemetry remains disabled. The producer uses no network or credentials.
Keep the source token out of the solver environment. Monitor free space during outages. The `visualis-source` daemon alone removes acknowledged files.

* Each target keeps its experiment ID in `<run>/.visualis-<target>.json` (falling back to historical `.mv-<target>.json` when resuming older runs). Keep this file when resuming. Use a fresh run directory for independent trials.
* Under `$VISUALIS_SPOOL/<id>/`, the producer publishes `definitions/00000001.json` before `pending/<uuid>.json`. It syncs the file, creates an atomic hard link without replacement, and syncs the directory. Conflicting definitions reject publication.
* When `A2_SESSION` is set, new definitions include immutable `session` metadata (`id = A2_SESSION`) and `run` metadata (`budget_s`, `cadence_s`). When `A2_RUN_ID` is set inside an `a2` session directory, `(A2_RUN_ID, experiment_id)` is registered atomically for rejection alerts.
* Observations follow startup, status updates, disk pressure, and orderly shutdown. The worker drains on exit. A full four-sample queue or publication failure logs a `[VISUALIS]` warning and can lose a sample.
* Lifecycle status mapping: `COMPLETED`, `BUDGET_EXPIRED`, or resolved target (`SAT`/`UNSAT_LRAT`) emit `"completed"`; `RUNNING`/`DISK_LOW` emit `"running"`; `STOPPED` (signal or `.a2/stop`) emits `"interrupted"`; `UNRESOLVED` emits `"failed"`.
* `verify-lrat-batch` also emits its own Visualis v1 stream (`LRAT Replay · <target>`) under the same `A2_SESSION`.
* To export read-model charts from `frontier-dash.db` into Visualis, use `dashboard/src/bin/frontier-visualis.rs`.

## Reproduce the checks

```bash
tmp=$(mktemp -d)
mkdir "$tmp/spool"
VISUALIS_TEST_SPOOL="$tmp/spool" VISUALIS_TEST_ARCHIVE="$tmp/archive.json" \
  cargo test --locked --manifest-path crates/frontier-orch/Cargo.toml visualis::
visualis validate "$tmp/archive.json"
for d in "$tmp"/spool/*; do
  visualis validate --check-layout "$d"/definitions/*.json "$d"/pending/*.json
done
```
