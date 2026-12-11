# Experimental contraction encoding: validation and deployment gate

Status: **UNVALIDATED / OPT-IN**. This changes neither running processes nor existing campaign data. Do not enable on production campaigns until the correctness gates pass. Baseline: commit 5dd2907994c39ab3a1e0de47a2c9c3341bc0353a.

## Scope of this commit

- New `--contraction-tight auto` enables the versioned symbolic `f2-contraction-tight-v1` for ordinary F2 leaves, both minimal and non-minimal. F3 and refutation nodes retain baseline CNF. Default is `off`. Legacy `--kg3-tight` and `kg3-tight-v1` are unchanged; when both flags are present legacy encoding takes precedence for its eligible leaves.
- The generator uses actual permuted tensor coordinates and factor variable IDs, exact XORs, exact threshold DP and rank-tight nullspace constraints. Exhaustive directions for mode A dimension <=6; larger dimensions use at most 63 deterministic weight-1/2 directions. No profile enumeration explosion.
- The existing Python base-CNF bridge is used once per branch/minimality mode, with an in-process Rust cache. This is not a per-leaf Python solver. The production base cache is checked byte-for-byte before accepting the new template. Generation errors fail closed, not as baseline UNSAT.
- Split/refutation CNFs stay in the original variable space. The verified JSONL record selects the exact replay version. No change to prior record format or old proof replay.
- This is not yet a performance-adaptive encoding chooser, an F3 encoder, or a full Rust port. Changes to timeouts, LRAT resource policy, recubing, ML objectives and weighted closure telemetry are deferred pending the experiments below.

## Gate A: correctness (mandatory before production)

1. Review the mathematical lemma. For any direction u, M = sum_i (u^T a_i) b_i c_i^T. Let k be the number of active terms. rank(M) <= k. When k = rank(M), the column/row spans of the corresponding active factors equal those of M. This does not require the global decomposition to be minimal. Review F2 arithmetic, mode permutation, exact threshold guards, signed literals and deterministic allocation. Reject any unsupported field/metadata mismatch.
2. Run `python3 tools/test_contraction_tight.py`, existing Python tests, `cargo fmt --manifest-path crates/frontier-orch/Cargo.toml -- --check`, `cargo test --manifest-path crates/frontier-orch/Cargo.toml`, and `cargo build --release --manifest-path crates/frontier-orch/Cargo.toml`. Check the CLI help and add missing integration tests. No test execution was available when this change was authored.
3. Independently exhaust tiny tensor decompositions, including zeros, padding, nonidentity permutations, fixed A0/B0 and forbidden vectors; compare original vs strengthened SAT projection onto factor variables. Test rank-deficient contractions, rank greater than term count, and F3 fallback. Use independently verified known SAT witnesses and known UNSAT ranks. Do not treat LRAT alone as proof that the strengthening is sound.
4. For representative branches and cube units, compare the actual Rust emitted DIMACS byte-for-byte with `verify_target_closure.py` reconstruction (variable count, clause order and auxiliary allocation). Repeat after restart and across hosts. Verify base-cache mismatch fails closed. Check concurrent initialization and branch/minimality cache separation.
5. Produce retained LRAT proofs with each supported solver path, verify with lrat-check, then replay them using closure verification. Mix baseline, legacy KG3 and symbolic records. Verify unknown encoding rejection and old records without encoding. Check SAT decoding and verification, recube parent/refutation closure and absence of auxiliary variables in persistent cube logs.
6. Simulate graceful stop, crash recovery and resume on **copies** of RUN022/RUN023 state and verified/tree logs. No verified leaf may disappear or be reclassified. No live campaign paths, scratch directories or archives may be used for testing. Inspect controller history across encoding changes; reset or segregate learned performance state only after documenting the effect and ensuring proof/tree persistence.

## Gate B: paired performance experiments

Use fixed representative ordinary leaves sampled by branch, rec_level, difficulty and previous outcome, with identical base/cube, solver arm, timeout, seed, resource caps and core allocation. Include censored observations and failures, not just completed leaves.

| Target | Compare |
| --- | --- |
| kg3_f2_r13_m1 | baseline, kg3-tight-v1, symbolic |
| ss3_f2_r11 | baseline, symbolic |
| kg3_f2_r13 | baseline, symbolic |
| kt4_d1_f2_r12 and kt4_d1_f2_r12_m1 | baseline, symbolic |

Capture CNF size and generation CPU/wall/RSS, solve CPU, conflicts, proof raw/compressed bytes, trim/check/compression CPU, timeout/size-cap events, child count, verification status, and end-to-end certified closure per CPU-hour. Separate cold template initialization from steady state. Report paired distributions, medians, tails, timeout rates and failure reasons; do not claim a speedup from survivor-only comparisons. Record commit, tool versions, host and flags.

Start with a small discriminating sample, then expand only promising configurations. A correctness failure blocks deployment regardless of speed. Require evidence of no material regression in total certification cost and a credible improvement in target-specific closure. If a target regresses, keep the old encoding for it; design a measured selector instead of hard-coding tensor names.

## Gate C: remaining optimization work

Use existing logs and isolated copies to quantify the following before editing production defaults. Keep each experiment separate from the encoding comparison.

- KG3: many recubes were attributed to raw LRAT size cap. Compare 3.6 GiB baseline with resource-safe larger limits (e.g. 5.4 and 7.2 GiB), subject to concurrent scratch and memory headroom. Inspect the actual solver and trim/check cap paths. Distinguish raw proof cap from the archive retention cap.
- SS3: timeouts dominated. Compare 460 s with 690/920 s only on matched hard leaves; measure certified closure and net frontier growth, including the cost of failed attempts. Test binary versus four-way recubing against existing automatic policy. Avoid assuming that a smaller split is faster.
- Both: inspect the effective branching factor definition and add a conserved closure-weight metric across disjoint, certified partitions plus completely closed initial subtrees. Raw solved leaves/hour alone rewards fragmentation. Avoid treating equal child weights as a measure of SAT volume.
- Audit controller features, censoring, family/time-separated validation, drift and exploration guardrails. Evaluate survival or horizon classification and use end-to-end certification cost rather than solver CPU alone. Preserve existing behavior until matched evidence supports a change.
- Archive limit: current implementation stops requesting ordinary archives above 92% of the configured cap (22.08 GiB at 24 GiB). Check actual retention, available disk, replay costs and policy before changing it. Never silently delete evidence.

## Deployment and rollback

Existing commands remain valid. After all relevant gates pass, build the release binary. For RUN022, test adding `--contraction-tight auto` to the existing command. For RUN023, retaining `--kg3-tight` while adding the new flag preserves legacy KG3 and enables symbolic F2 on other ordinary leaves; removing the old flag selects symbolic for KG3 too. Choose only the measured winner per campaign. Do not combine other resource changes in the first deployment. Preserve campaign directories, state, verified JSONL, tree logs and proofs; stop gracefully and back up state before restarting. Inspect encoding IDs and replay evidence after the first completed leaves. Rollback by removing the new flag while retaining the updated verifier (needed to replay any symbolic records); never discard verified history.

## Agent deliverables

Commit and push validated fixes, tests, reproducible benchmark commands, raw results or durable manifests, and a concise report of pass/fail for each gate. Clearly distinguish not run, failed, and passed. Recommend exact per-host commands only when supported by the evidence. Follow the repository's existing persistence workflow. Keep code and documentation in English.
