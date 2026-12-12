# Frontier telemetry for Machina Visualis

The optional Rust producer follows [protocol v1](https://github.com/hipotures/machina-visualis/tree/61aa7c7509fd3235bcbe42fafb29cc3273c8a86c/protocol).
Use the same private absolute spool directory as the source daemon.
When the host already runs the Machina Visualis systemd user service, reuse
its configured spool. From the repository root, build and resume Run 023 with
the commands below. The last command starts computation.

```bash
cargo build --release --locked --manifest-path crates/frontier-orch/Cargo.toml
bash tools/resume_frontier.sh 023 --start
```

At startup the producer reads the literal `MV_SPOOL=/absolute/path` setting
from `~/.config/machina-visualis/source.env`. It ignores other settings and
does not execute the file. An explicit `MV_SPOOL` environment variable
overrides the file. Set `MV_SPOOL=` to disable telemetry for a run. With no
configuration, telemetry remains disabled. The producer uses no network or
credentials.
Register the running source once with the central service. Reuse it for future
experiments. To set up a new host, see the Machina Visualis source documentation.
Keep the source token out of the solver environment. Monitor free space during outages.
The source alone removes acknowledged files.

* Each target keeps its experiment ID in `<run>/.mv-<target>.json`. Keep this file when resuming. Use a fresh run directory and a separate spool for independent trials.
* Under `$MV_SPOOL/<id>/`, the producer publishes `definitions/00000001.json` before `pending/<uuid>.json`. It syncs the file, creates an atomic hard link without replacement and syncs the directory. Use a trusted local filesystem supporting hard links. Conflicting definitions reject publication.
* Observations follow startup, status updates (normally 30 seconds), disk pressure and orderly shutdown. The worker drains on exit. A full four-sample queue or publication failure logs an [MV] warning and can lose a sample. Abrupt termination may omit the final sample. No history is backfilled.
* Each target has four KPIs, a status snapshot and six charts. A target with a SAT or UNSAT_LRAT verdict is completed even if the campaign is still running. The status table displays both the campaign state and the target verdict. Resource series are shared campaign totals. CPU hours refer to the target. Verified includes split coverage.
* Enable `--closure-telemetry` for equal-child weight and fully closed roots (already enabled in the Run 023 wrapper). Gain divides change in weight by target CPU hours since the previous published sample within this session. Missing closure or zero CPU change yields a gap. Weight is advisory. Only the proof audit establishes closure.

## Reproduce the checks

Set MV_DIR to the Machina Visualis checkout containing the built mv-protocol validator.

```bash
tmp=$(mktemp -d)
mkdir "$tmp/spool"
MV_TEST_SPOOL="$tmp/spool" MV_TEST_ARCHIVE="$tmp/archive.json" \
  cargo test --locked --manifest-path crates/frontier-orch/Cargo.toml
"$MV_DIR/target/release/mv-protocol" "$tmp/archive.json"
for d in "$tmp"/spool/*; do
  "$MV_DIR/target/release/mv-protocol" "$d"/definitions/*.json "$d"/pending/*.json
done
node "$MV_DIR/scripts/check-renderer.mjs"
```

Ten alternating tiny SAT test pairs averaged 131 ms disabled and 130 ms enabled
(debug test harness, 10 ms timer resolution). All produced verified witnesses.
The difference is within timer resolution. These measurements do not estimate
production throughput. With the collector stopped, ten definitions and twenty
pending measurements used 66,570 bytes of JSON. Isolated source and central
services then imported all twenty samples from a copy and acknowledged them.
The synthetic archive rendered six charts in Light, Dark and Coffee at 390
and 1440 pixels.
