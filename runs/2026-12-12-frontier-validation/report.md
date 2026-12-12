# Frontier validation on 12 December 2026

Compared the series through `bcf35de` against `5dd2907`. The two stopped campaigns remain distinct from all test runs. The recommended configurations below passed the local checks. The host that owns RUN022 must still run preflight against its own checkout and archive. Options with insufficient benefit or missing activation evidence remain off.

## Resume on the host that owns each run

Run from the repository root in a persistent terminal. No campaign files need replacing. Do not copy the review snapshot back. Each invocation checks for a stopped state, target order, pending tree, proof journal, retained file sizes, SAT witnesses, storage and identical DIMACS output. It tests the local LRAT checker and, if necessary, builds a separate corrected one using GCC and a pinned source from GitHub. Omit `--start` for preflight alone. Starting saves a copy of mutable state, witnesses and the command under `work/snapshot-run*-*`. Hard links protect existing proof files against unlink on this volume. Maintain a separate backup for disk failure.

### RUN022 on its original server

```bash
git pull --ff-only &&
cargo build --release --locked --manifest-path crates/frontier-orch/Cargo.toml &&
bash tools/resume_frontier.sh 022 --start
```

Use symbolic F2 for SS3, KG3 and KT4 in the original order, 16 slots and 12 concurrent verifiers. `--fresh-controller` skips the old model and historical rehydration on **every** launch, including a later restart. It preserves all proof history. The supplied copy had 6,814 verified SS3 entries and 4,812 pending.

### RUN023 on gpu-new

```bash
git pull --ff-only &&
cargo build --release --locked --manifest-path crates/frontier-orch/Cargo.toml &&
bash tools/resume_frontier.sh 023 --start
```

Keep `--kg3-tight` and existing controller learning, 16 slots and 8 verifiers. KT4 m1 already has a SAT witness. Both commands keep auto recubing, 460 s wall timeout, 3.6 GiB raw cap, 600 s trim timeout, 30 s status and a seven-day foreground budget. The script prints the full command. Follow the run's `orchestrator.log` from another terminal.

**Archive policy.** The previous wrapper enabled full retention with a 32 GiB stop threshold. RUN023 reached ARCHIVE_LIMIT after 3,468 s despite ample filesystem space. In-flight work raised the archive to 34.307 GiB. The revised wrapper enables `--archive-coverage-only --max-lrat-archive-gb 0 --disk-min-gb 16`. It keeps all existing files and all new split coverage proofs. Ordinary proofs are checked and hashed, then discarded. Replaying those leaves needs regeneration. The default has no fixed archive stop or pruning. Low space can still pause dispatch. Monitor both volumes. Set `KEEP_ALL_LRAT=1` for full future retention only when enough space is available. The old 24 GiB policy had already suppressed ordinary storage above 92% utilization. A later policy change cannot restore those files.

For rollback disable generation or scheduling flags individually, preserving every encoding reader. Never restore an older checkpoint over newer journal entries. Stop gracefully before changing the configuration. The evidence applies to the target, solver and resource limits tested.

## What the two dashboard samples show

[screenshots.json](screenshots.json) matches the saved controller samples. Starting at 8,709 unresolved, 7,132 ordinary KG3-tight completions and 429 four-way splits yield 8,709 − 7,132 + 429 × 3 = 2,864. The first screenshot has 2,844 queued and 20 in flight. Eight more completions and two more four-way splits give 2,842 queued and 20 in flight. The verified counter includes the two coverage proofs. EBF of 0.080 and 0.100 describes recent child generation. It cannot certify closure. The one-minute chart scales a bucket by 60, so a burst is not a sustained hourly rate. The corrected KPI uses a trailing target hour. Missing history requires approximation. Fixes exclude coverage records from reconstructed EBF, account for the coverage obligation in pending, and give stopped campaign state precedence over ACTIVE target state.

[progress.json](progress.json) compares the actual before and after checkpoints of the user's restart. Both original journals are intact byte prefixes. 19,271 → 20,443 verified, 2,870 − 1,093 + 79 × 3 = 2,014 pending, zero hard failures and zero in flight. All 7,441 retained KG3 compressed files matched their hashes. Another 13,002 records have no stored proof. This was an integrity check, not a complete logical replay. Structural weight increased from 4.99977225 to 4.99989480 of 5. **Zero of five roots are fully closed.** Small remaining weights may represent expensive subtrees. There is no completion time estimate.

## Gate A — correctness and compatibility

* **Mathematical review passed for the tested encoder contract.** Over F2 each active summand of the contraction has rank at most one. For k active terms, the image of M lies in their B span and the row space in their C span. Both spans have dimension at most k. If rank(M) = k both inclusions are equalities, even for a nonminimal global decomposition. Parity determines activity and exact guarded thresholds select equality. Signed units and mode permutations follow the base allocation. Lex ordering of concatenated A/B columns implies ordered A prefixes on the sorted suffix. A fixed A0 or B0 is outside the suffix when required. Nonminimal zero columns remain possible. Forbidden vectors are base restrictions. Enumeration must overapproximate feasible profiles or fall back safely. `8721c60` checks provenance. Tiny exhaustive arithmetic and projection tests cover fixed columns, zeros, padding, permutations, rank defects, infeasible ranks, restrictions and fallback. F3 and coverage keep the base CNF.
* **Build and tests passed.** 53 orchestrator tests plus the separately run release snapshot measurement, 12 Python tests, Rust formatting, locked release build, dashboard release build, 19 dashboard tests, JS syntax, portability and shell checks. CLI bounds and incompatible policies fail early. The health check reported a pre-existing defunct Python process unrelated to these runs.
* **Local byte identity passed.** [dimacs.json](dimacs.json) records 39 production/restart/Python byte matches and six expected rejections. Cache separation, concurrent initialization and mismatch rejection are tested. `fa46f07` records minimality with backward-compatible replay. Rebuilt SS3 proofs matched all 24 selected digests from the other server. Direct execution of the 39-case suite on that server is **pending**. The wrapper compares the manifest before launch.
* **Checker failed initially, then passed after correction.** [proofs.json](proofs.json) records an invalid empty clause accepted for a satisfiable unit CNF. A pivotless RAT check could succeed without any propagation conflict. `cca9a57` requires a conflict on this path, preserves the original tool and runs positive and negative controls. [proofs-strict.json](proofs-strict.json) and [remote-strict.json](remote-strict.json) cover 64 mixed retained proofs on 16 binary/four-way subtrees using both solver paths, 24 regenerated KG3 and 24 regenerated SS3 proofs. The independent RUP/RAT check and corrected checker passed these samples. This does not constitute a formal verification of the checker or all past proofs. Direct manual launches bypass the wrapper's tool checks.
* **Persistence passed on private copies.** [resume-latest.json](resume-latest.json) covers graceful stop, kill, journal skew, pressure, fresh and rehydrated controller state with the same verified sets. Invalid splits stay unresolved. Proof writes are durable before credit. Invalid target initialization fails. [transitions-strict.json](transitions-strict.json) covers complete F2 then F3 test targets, 9 and 12 closed roots, 81 and 122 verified entries, four replays and unchanged journals after restart. A native UNSAT transition requires a complete proof tree. These test targets are separate from the campaigns.

## Gate B — matched certification costs

Primary score is certified structural weight per CPU-hour, with credit only for verified descendants under coverage-proved disjoint splits. A closed subtree needs every child and coverage. Overlapping incomplete partitions receive zero partial credit. The table uses isolated ordinary subtrees with their actual branch weights. Some sampled ancestors overlap. Rates compare paired configurations only and cannot be summed into campaign progress. KT4 includes the cost of the independently checked SAT witness with zero UNSAT credit. KG3 and KT4 aliases share branch fixtures.

The [pilot](pilot-summary.json) used 58 samples and 190 trials. Auto and symbolic produced identical bytes on every pair. Enumeration hit eligibility or budget fallback. The [corrected-checker repeat](strict-pilot-summary.json) confirmed the recommendations. The [expanded repeat](repeat-summary.json) used 186 samples, 428 trials, Kissat smallproof seed 0, 21 s wall and 1.5 GiB. Here CPU includes solve, verification, storage and censored attempts. Rates include cold template overhead. Median and p95 are per-trial CPU seconds. Censored includes wall exits. Raw files preserve sizes, RSS, conflicts, CPU stages, flags and tool digests.

| Target | Encoding | Verified UNSAT / attempts | Censored | Median / p95 | Total CPU s | Weight / CPU-h |
|---|---|---:|---:|---:|---:|---:|
| SS3 | base | 14/42 | 28 | 20.50 / 20.94 | 613.98 | 2.796 |
| SS3 | symbolic | 42/42 | 0 | 0.21 / 0.25 | 8.30 | 413.192 |
| KG3 | base | 18/56 | 38 | 20.86 / 23.70 | 924.42 | 0.01798 |
| KG3 | symbolic | 48/56 | 8 | 0.13 / 20.88 | 222.38 | 0.07924 |
| KG3 m1 | base | 18/56 | 38 | 20.82 / 23.59 | 922.20 | 0.01802 |
| KG3 m1 | symbolic | 48/56 | 8 | 0.13 / 20.93 | 222.89 | 0.07906 |
| KG3 m1 | legacy | 47/56 | 9 | 0.12 / 20.91 | 218.33 | 0.08064 |
| KT4 | base | 15/16 | 0 | 0.10 / 18.53 | 19.98 | 2,703 |
| KT4 | symbolic | 15/16 | 0 | 0.12 / 0.48 | 2.26 | 15,585 |
| KT4 m1 | base | 15/16 | 0 | 0.09 / 18.23 | 19.65 | 2,748 |
| KT4 m1 | symbolic | 15/16 | 0 | 0.12 / 0.47 | 2.30 | 15,493 |

Use symbolic for new SS3, KG3 and KT4 work. The small KG3 m1 margin is insufficient to displace legacy. [Six short dispatch trials](resume-trials.json) used exact stopped copies, a 15 s budget and full-process wait4 CPU. SS3 symbolic with fresh learning closed one more root (28 → 29), gained 0.00151747 weight in 109.95 CPU s and preserved old proofs. Both SS3 baseline variants and all three KG3 variants gained zero in that short window. This supports SS3 and leaves the remaining KG3 tail uncertain. The larger historical timing sets predate the external checker correction. Only the 190-trial panel and the explicit strict proof and transition suites were repeated with the corrected tool.

## Gate C — independent decisions and combinations

[flags.json](flags.json) compares 116 matched KG3 depth-five subtrees with an unresolved sentinel, one-second wall limit, 0.12 GiB cap, depth six and a shortened learning threshold. Full rate counts completely closed sample parents per process CPU-hour. Both baseline and updated default closed 95/116. All 94 shared direct proof digests matched. Full rates were 2,150 and 2,045. One schedule with noisy censoring cannot establish exact performance parity. “Hold” means correct operation in the tests with insufficient evidence to promote the flag.

| Commit | Gate outcome and decision |
|---|---|
| `1b44004` | Pass on sampled F2 projections, byte replay and end-to-end costs. Select symbolic as above. |
| `63b9a7c` | Hold. Scaled adaptive selected 10 higher caps out of 220 and closed 95 at 2,009/h. No benefit in fixed controls. |
| `8409bc5` | Pass for exclusivity and release through verification. One 7.2 GiB selection in the KG3 stopped-copy trial. No sustained high-cap win demonstrated. |
| `bb2c7a3` | Hold. Adaptive closed 95 at 2,063/h. SS3 stopped-copy decisions stayed at 460 s. |
| `60b8b9b` | Both growth tiers tested with controlled inputs. No field activation demonstrated. Hold. |
| `41274f7` | Pass for split coverage. Fixed binary closed 95 at 3,009/h versus four-way 96 at 1,555/h, with 22 actual splits in each. Adaptive produced only widths 4 and 8. Hold at auto because the scaled improvement did not carry over to tightened KG3. |
| `ef535bb` | Retention and cap stop passed, 94 closed. The actual archive stop made the 32 GiB policy unsuitable. [Coverage-only trial](coverage.json) stored all 22 coverage records and no ordinary files. |
| `c6429cc` | Pass, enable for diagnosis. Invalid, orphaned, cyclic and ambiguous edges get no unsupported credit. Full closure is independent of rounding. [50 release samples](snapshots.json) averaged 7.81 ms SS3 and 20.19 ms KG3. |
| `a7e1d10` | Pass for measured explore CPU including unsuccessful work. 1.32% versus 4.22% default, two jobs, 95 closed. Hold given selective observations and possible one-job overshoot. |
| `c7c3029` | Pass, internal build and controller tests. No independent runtime switch. |
| `182c891` | Hold. Active and shadow closed 95. Sparse data gave no reliable calibrated alternative. Tested censoring, family holdout, monotonic projection, incumbent margins, sparse and degenerate cases and guardrails. No unbiased evidence under regime shift. |
| `3ed4f08` | Bounded scan, priority and causal sibling tests passed. 95 at 2,097/h. Hold. |
| `b9d313b` | CPU accounting fixed in `1ad83b8`. Actual widths feed a future cost estimate separately from measured CPU. 96 at 1,864/h. Hold. |
| `f128c01` | Correct on tested enumeration and fallback. 58/58 matching symbolic hashes in pilot. Hold. |
| `6f4f62e` | Pass on copied checkpoints, 95 in isolation. Use only for RUN022's encoding change. |
| `e72a5c0` | Pass for dashboard snapshot, diff, absent legacy telemetry and fallback. Rebuild and restart the dashboard separately to serve the new assets. |
| `bcf35de` | Validation plan. Remaining external checks and limits are identified here. |

[Long fixed controls](limits.json) include 21 trials on historically censored units with baseline encoding. For three KG3 cases each of 3.6, 5.4 and 7.2 GiB certified one, with rates 8.686, 8.412 and 8.504 × 10⁻⁶ weight/CPU-h. Raw DRAT never reached 3.6 GiB. SS3 at 460, 690 and 920 s certified 3/4, 4/4 and 4/4 with rates 1.672, 1.544 and 1.540 × 10⁻⁵. Larger limits failed the benefit gate. No production guarantee on RAM or disk follows from the reservations. An earlier interrupted subset was discarded.

[Combinations](combinations.json) followed isolated trials. Legacy with coverage-only storage and closure telemetry, legacy with fixed binary and coverage-only storage, and symbolic with fresh learning, coverage-only storage and telemetry each closed 116/116. Rates were 36,403, 35,411 and 32,773/h respectively. No split occurred. Startup dominates these very short runs.

**Effective Parallelism = sum(job_cpu_time) / wall_time.** One shared 16-worker queue for paired jobs. Pilot 13.27, corrected repeat 13.25. A campaign launch during the first expanded batch reduced utilization to 7.57 and distorted wall censoring. Exclude that batch from selection. The idle-host repeat measured 3,176.52 / 210.51 = 15.09. Long controls 14,183.34 / 1,327.88 = 10.68 due to the long solver and trimming tail. Isolated policies 2,587.05 / 229.52 = 11.27 due to short restarts and uneven final children. Combinations 5.59 over 6.44 s due to startup and immediate closure. Stopped copies 9.57 over 91.56 s including startup and storage throttling. The actual RUN023 session measured 14.55.

## Reproduction

Use an idle machine with the toolchain recorded in the JSON manifests. Set `COPY22`, `COPY23`, `AFTER23` to isolated stopped directories. COPY23 denotes the 19,271-entry checkpoint and AFTER23 the 20,443-entry checkpoint. Use the existing frozen panels to avoid sampling drift. The raw timing manifests record the exact original binary and tool hashes. Wall outcomes can vary. Do not mix trial scratch with a live campaign.

```bash
set -euo pipefail
out=runs/2026-12-12-frontier-validation
crate=crates/frontier-orch
bin=$crate/target/release/frontier-orch
w=$(mktemp -d "$PWD/work/recheck-XXXXXXXX")
export TMPDIR="$w"
mkdir "$w/specs" "$w/original"
cp -a "$COPY22/target_specs_cache/." "$w/specs/"
cp -a "$COPY23/target_specs_cache/." "$w/specs/"
bash tools/ensure_frontier_checker.sh
cargo fmt --manifest-path "$crate/Cargo.toml" -- --check
cargo test --manifest-path "$crate/Cargo.toml"
cargo build --release --locked --manifest-path "$crate/Cargo.toml"
python3 -m unittest discover -s tools -p 'test_*.py'
python3 tools/check_frontier_dimacs.py --binary "$bin" --specs "$w/specs" --out "$w/dimacs.json"
cmp "$out/dimacs.json" "$w/dimacs.json"
python3 tools/check_frontier_proofs.py --binary "$bin" --specs "$w/specs" --source "$COPY23" --tags "$out/regenerate.json" --out "$w/proofs.json"
python3 tools/check_frontier_remote.py --binary "$bin" --source "$COPY22" --out "$w/remote.json"
python3 tools/check_frontier_resume.py --binary "$bin" --source "$COPY22" --source "$AFTER23" --out "$w/resume.json"
python3 tools/check_frontier_transition.py --binary "$bin" --out "$w/transitions.json"
FRONTIER_COPY="$AFTER23" cargo test --release --manifest-path "$crate/Cargo.toml" measure_snapshot_cost -- --ignored --nocapture
common=(--binary "$bin" --specs "$w/specs")
python3 tools/frontier_pairs.py "${common[@]}" --panel "$out/panel.json" --out "$w/pilot.json"
python3 tools/frontier_pairs.py "${common[@]}" --panel "$out/expanded-panel.json" --timeout 21 --cap 1.5 --encoding base --encoding kg3-tight-v1 --encoding f2-contraction-tight-v1 --out "$w/repeat.json"
python3 tools/summarize_frontier_pairs.py --input "$w/repeat.json" --panel "$out/expanded-panel.json" --out "$w/summary.json"
python3 tools/frontier_limits.py "${common[@]}" --panel "$out/limits-panel.json" --out "$w/limits.json"
git archive 5dd2907 "$crate" | tar -xf - -C "$w/original"
cargo build --release --manifest-path "$w/original/$crate/Cargo.toml"
flags=("${common[@]}" --original "$w/original/$bin" --source "$COPY23")
python3 tools/check_frontier_flags.py "${flags[@]}" --out "$w/flags.json"
python3 tools/check_frontier_flags.py "${flags[@]}" --combinations --out "$w/combinations.json"
python3 tools/benchmark_frontier_resume.py --binary "$bin" --run022 "$COPY22" --run023 "$AFTER23" --out "$w/resumed.json"
```
