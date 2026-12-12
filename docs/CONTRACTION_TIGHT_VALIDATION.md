# Experimental frontier optimization series: validation and deployment gates

**Reviewed 2026-12-12.** See the [gate results, per-target decisions and guarded resume commands](../runs/2026-12-12-frontier-validation/report.md). Continue RUN023 alone with 16 shared CPU slots and three concurrent verifiers and adaptive binary recubing. RUN022 completed SS3 and overlaps RUN023 on KG3 and KT4. Several options failed to demonstrate sufficient benefit and remain disabled. The original series arrived untested and opt-in. Baseline `5dd2907994c39ab3a1e0de47a2c9c3341bc0353a`.

## Independent changes and activation

| Change | Commit | Activation |
| --- | --- | --- |
| Generic symbolic F2 contraction encoding | `1b44004` | `--contraction-tight symbolic` |
| Resource-aware raw proof cap | `63b9a7c` | `--adaptive-raw-lrat-max-gb 7.2` |
| Adaptive timeout extension | `bb2c7a3` | `--adaptive-timeout-max 920` |
| Binary recubing | `41274f7` | `--recube-depth 1` or `--adaptive-binary-recube` with auto |
| Non-destructive complete retention | `ef535bb` | `--retain-all-lrat` |
| Structural closure telemetry | `c6429cc` | `--closure-telemetry` |
| CPU-budgeted paired exploration | `a7e1d10` | `--explore-cpu-pct 2` |
| Controller borrow/gate cleanup | `c7c3029` | Internal |
| Censor-aware CPU-horizon models | `182c891` | `--horizon-ml` |
| Sibling-aware dispatch | `3ed4f08` | `--sibling-aware-queue` |
| Actual-child end-to-end recube cost | `b9d313b` | `--actual-recube-cost` |
| Bounded generic profile enumeration / automatic fallback | `f128c01` | `--contraction-tight auto` |
| Fresh controller learning | `6f4f62e` | `--fresh-controller` |
| Exclusive boosted proof permit | `8409bc5` | Same proof-cap option |
| Second bounded timeout tier | `60b8b9b` | Same timeout option |
| Dashboard closure chart | `e72a5c0` | Rebuild dashboard; no schema migration |

The original KG3 flag and encoding remain supported. When both contraction flags are present, legacy `--kg3-tight` takes precedence for its eligible leaves. All other ordinary F2 leaves use the requested generic encoding. F3 and refutation nodes retain baseline CNF. The old symbolic ID is `f2-contraction-tight-v1`; auto has a distinct replay ABI, `f2-contraction-auto-v1`. The latter uses actual dimensions, rank, mode permutation, branch fixed-column metadata and deterministic budgets to choose enumeration or symbolic fallback. Do not change a versioned encoding's clause order, variable allocation, selection limits, or mathematical constraints without a new ID and a retained replay path.

The generic encoding is generated once per branch/minimality/encoding key using the existing Python bridge and Rust cache. This is not a per-leaf Python solver. The production base cache is checked byte-for-byte before accepting the template. Generation errors fail closed. No extra variables enter persistent split cubes or baseline refutation CNFs.

## Gate A: correctness (mandatory before production)

1. Review the mathematical lemma. For any direction u, M = sum_i (u^T a_i) b_i c_i^T. Let k be the number of active terms. rank(M) <= k. When k = rank(M), the column/row spans of the corresponding active factors equal those of M. This does not require the global decomposition to be minimal. Review F2 arithmetic, mode permutation, exact threshold guards, signed literals and deterministic allocation. For enumeration, prove the profile restriction follows from the actual base encoder's A/B lex constraint, including fixed A0, fixed B0, nonminimal zero columns, forbidden vectors and lex start. Unknown metadata must fail closed or use a provably safe symbolic path.
2. Run `python3 tools/test_contraction_tight.py`, existing Python tests, `cargo fmt --manifest-path crates/frontier-orch/Cargo.toml -- --check`, `cargo test --manifest-path crates/frontier-orch/Cargo.toml`, and `cargo build --release --manifest-path crates/frontier-orch/Cargo.toml`. Check the CLI help and add missing integration tests. Follow dashboard/AGENTS.md for dashboard build, tests, JS checks and portability checks. No execution was available when this series was authored.
3. Independently exhaust tiny tensor decompositions, including zeros, padding, nonidentity permutations, fixed A0/B0 and forbidden vectors; compare original vs strengthened SAT projection onto factor variables for both new encodings. Test rank-deficient contractions, rank greater than term count, enumeration budget fallback and F3 fallback. Use independently verified known SAT witnesses and known UNSAT ranks. LRAT alone does not establish mathematical soundness of the strengthening.
4. For representative branches and cube units, compare actual Rust-emitted DIMACS byte-for-byte with closure verifier reconstruction (variable count, clause order and auxiliary allocation). Repeat after restart and across hosts. Verify base-cache mismatch fails closed, concurrent initialization and branch/minimality/encoding cache separation.
5. Produce retained LRAT proofs through each solver path, verify with lrat-check, then replay using closure verification. Mix baseline, legacy KG3, symbolic and auto records. Verify unknown encoding rejection and old records without encoding. Check SAT decoding and verification, binary/four-way parent/refutation closure, and absence of auxiliary variables in persistent cube logs.
6. Simulate graceful stop, crash recovery and resume on **copies** of RUN022/RUN023 state and verified/tree logs. No verified leaf may disappear or be reclassified. Do not use live campaign paths, scratch directories or archives for testing. Review controller state isolation: `--fresh-controller` deliberately skips both checkpoint model loading and historical rehydration on every invocation, not the proof state. Reusing the default history after an encoding change may mix performance regimes. Preserve a backup of the old controller checkpoint and record which regime was used.
7. Test every CLI flag individually, default-off parity with baseline, combinations, invalid numeric values, resource limits, cancellation, timeout, errors, shutdown, target transitions, empty/overlapping/corrupt trees, archive cap and no-archive conflict. Confirm dashboard remains usable on old status JSON.

## Gate B: paired performance experiments

Use fixed representative ordinary leaves sampled by branch, rec_level, difficulty and previous outcome, with identical base/cube, solver arm, timeout, seed, resource caps and core allocation. Include censored observations and failures, not just completed leaves.

| Target | Compare |
| --- | --- |
| kg3_f2_r13_m1 | baseline, kg3-tight-v1, symbolic, auto |
| ss3_f2_r11 | baseline, symbolic, auto |
| kg3_f2_r13 | baseline, symbolic, auto |
| kt4_d1_f2_r12 and kt4_d1_f2_r12_m1 | baseline, symbolic, auto |

Capture CNF size and generation CPU/wall/RSS, solve CPU, conflicts, proof raw/compressed bytes, trim/check/compression CPU, timeout/size-cap events, child count, verification status, and end-to-end certified closure per CPU-hour. Separate cold template initialization from steady state. Report paired distributions, medians, tails, timeout rates and failure reasons; do not claim a speedup from survivor-only comparisons. Record commit, tool versions, host and flags.

Start with a small discriminating sample, then expand only promising configurations. A correctness failure blocks deployment regardless of speed. Require evidence of no material regression in total certification cost and a credible improvement in target-specific closure. If a target regresses, use the measured better encoding or baseline; do not hardcode a tensor name into the generic mechanism.

## Gate C: test the remaining implemented optimization flags separately

### Raw proof cap

KG3 had many size-cap recubes. Compare baseline 3.6 GiB with resource-safe larger limits (5.4 and 7.2 GiB), both fixed and adaptive. The adaptive option only boosts ordinary deep leaves when scratch/RAM headroom allows it; at most one boosted attempt is held through verification. Baseline cap is the floor. The headroom estimate is not a physical reservation or guaranteed RSS bound; existing unboosted jobs may also grow. Log the actual selected cap and verify identical cap through solving, trimming and fallback. Test permit release on all exit paths. Confirm that increased proof size does not shift the bottleneck to drat-trim/lrat-check, or cause OOM/disk exhaustion.

### Timeout and recubing

SS3 had predominantly timeout-driven recubes. Compare baseline 460 s to fixed 690/920 s and adaptive extension. The new extension is 1.5x or 2x of the configured base, bounded by the user maximum, and is gated by calibrated difficulty, recent growth and depth. Existing solver monitor timeouts are wall-clock limits; do not equate them to CPU measurements. Compare fixed binary vs existing four-way splits and adaptive binary mode, including coverage proof verification and the cost of unsuccessful attempts. Measure actual child widths (external cuber behavior is not guaranteed by the requested depth).

### Archive retention

Legacy behavior stops requesting ordinary archives above 92% of the configured cap (22.08 GiB at 24 GiB), and may prune archives above the full cap. With `--retain-all-lrat`, retain newly generated proof files and drain/stop rather than prune at the archive cap. In-flight proofs can exceed the nominal cap; disk safety remains a separate requirement. Do not enable with the present 24 GiB cap unless sufficient headroom is expected or stopping is intentional. Test cap-triggered resume, retained files, refutation handling and state integrity. Already discarded proofs are not restored by the new option.

### Closure telemetry

The producer reports equal-child structural weight, fully closed roots, fraction and root weight per target CPU-hour. Count only coverage-proved disjoint splits for partial credit; require all children and coverage proof for full subtree closure. Overlapping partitions receive no partial credit. Imported histories may be incomplete and suppress normalized rate. The metric is advisory, not a formal proof, SAT-volume measure or ETA. Test malformed/duplicate/cyclic logs, mixed proof versions, refutation-only nodes, historical imports and large-tree query overhead. Compare dashboard snapshot and diff behavior and ensure null values for absent historical telemetry.

### Exploration, queue and ML

Compare baseline vs `--explore-cpu-pct 2` (soft cumulative session CPU budget, one job can overshoot); check the actual explore cost including failed attempts and existing guardrails. Harder completed leaves become eligible for paired exploration; the sample remains selective. Evaluate `--sibling-aware-queue`: prefer fewer in-flight siblings at the same depth, with bounded scanning and no reduction of total concurrency or change to refutation priority. Check starvation and causal feature accuracy.

With `--actual-recube-cost`, charge actual spawned children times estimated child CPU in addition to measured pipeline CPU. This is a heuristic future-cost estimate, not the measured cost of the full subtree. Verify complete accounting of handoff, failed solver, trim/check/archive, split and exploration cost, including in baseline metrics. Do not count the same CPU twice.

With `--horizon-ml`, train per-arm direct-certification probability at 30/60/120/240/460 CPU-second horizons from newly observed costs. A success is labeled according to actual measured CPU; a censored attempt ending before a horizon is unknown, not a negative label. Earlier observations from validation sibling families are removed from training. Require adequate positives/negatives, AUC and Brier improvement over training prior before activating a horizon; enforce monotonic predictions. Test family split, informative censoring, feature leakage, regime shifts, per-arm selection bias, degenerate calibration and sparse arms. Existing guardrails and specialist restrictions remain authoritative. Active routing compares calibrated same-backend arms at a fixed horizon; shadow mode collects telemetry without applying the routing. This is a fixed-horizon classifier, not a fully validated survival estimator or an unbiased counterfactual treatment model. Compare against original regression/paired controller and assess total certification cost. If the incumbent arm has no calibrated alternative, routing must not switch.

## Deployment and rollback

Both current launch commands remain valid. No live campaign should use the experimental options until its relevant gates pass. First validate one flag at a time; compare matched samples and record actual selected settings. After Gate A/B passes, build release binary. For RUN022, test adding `--contraction-tight symbolic` or `--contraction-tight auto`. For RUN023, retaining `--kg3-tight` while adding the new flag preserves legacy KG3 and enables generic F2 on other ordinary leaves; removing old flag selects generic encoding for KG3 too. Select measured winner per target. The `--fresh-controller` option starts clean performance learning, but leaves all proof/tree history intact. Stop gracefully and back up state, logs and proofs before restart.

Disable a behavior flag to roll back that optimization without changing campaign state. Separate commits permit targeted reverts; some patches touch the same code, so review conflicts and dependencies. **Never revert or delete a verifier encoding implementation once any retained proof uses its ID**. Roll back encoding by disabling its generation flag, keeping replay compatibility. Never discard verified history. Do not enable every experimental flag simultaneously before individual correctness and benefit have been established.

## Agent deliverables

Commit and push validated fixes, tests, reproducible benchmark commands, raw results or durable manifests, and a concise report of pass/fail for each gate and each commit. Clearly distinguish not run, failed, and passed. Recommend exact per-host commands only when supported by evidence. Follow the repository's existing persistence workflow. Keep code and documentation in English.
