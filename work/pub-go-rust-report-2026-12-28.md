# Rust/CLI Publication-GO Remediation & Verification Report (`2026-12-28`)

**Branch:** `fix/pub-go-frontier-orch` (branched from `origin/main` at `5d4b769`)  
**Scope:** `crates/frontier-orch/`, `certificates/2026-12-28/`, root `README.md`, and this report (`work/pub-go-rust-report-2026-12-28.md`). `formal/`, `work/f3-closure-2026-12-28/`, and `/home/user/DEV/nodus` were untouched.  
**Reference audits:** `work/astra-rust-port-reaudit-2026-12-28.md` (Round 1: `C1–C3`, `H1–H7`) and `work/astra-rust-reaudit-v2-2026-12-28.md` (Round 2: remaining 5 blockers).

---

## 1. Finding-by-Finding Resolution Map (`C1–C3`, `H1–H7`, Round 1 + Round 2)

| Finding | Resolution Summary | Exact File:Line Anchors | Regression Tests |
| :--- | :--- | :--- | :--- |
| **C1** (Minimality override, strict predecessor chain, suffixless binding & publication exit gate) | Explicit `_m0`/`_m1` suffix is authoritative (`resolve_obligation_minimality`); suffixless legacy targets (e.g. `ss3_f2_r11`) now require explicit `--assume-minimal 0|1` (no silent default). Predecessor chains strictly reject superfluous/revisiting/gapped/backward links, forbid `--predecessor` on `m0` targets, require link 0 to be an `m0` base on identical core, every subsequent link to be a distinct `m1` step with strictly `prev_rank + 1 == curr_rank`, ending at `target_rank - 1`. Publication gate (`--require-established`, enforced by default) marks ungrounded `m1` closures `passed: false` (`UNGROUNDED_M1_LOWER_BOUND`) and exits non-zero unless `--allow-conditional` is explicitly passed. Root `README.md` updated with refreshed prefixes and pinned replay command. | `tensor.rs:1810–1875`, `strict_closure.rs:102–185,1030–1420`, `main.rs:443–510,870–995`, `README.md:9–38` | `strict_closure::tests::c1_astra_rect1x1x1_m0_override_rejected_and_m1_conditional_only`, `strict_closure::tests::c1_h1_strict_predecessor_chain_suffixless_and_stabilizer_policy_rejected`, `strict_closure::tests::astra_m0_m1_mismatch_counterexample_rejected` |
| **C2** ($\mathbb{F}_2$ contraction shift aliasing for width $\ge 64$) | Added `MAX_F2_CONTRACTION_WIDTH = 63` and `validate_f2_dims([da, db, dc])?` before any `u64` packing or fallback in `extra_clauses_f2_v1`–`v4` and `auto`, plus defense-in-depth width assertions in `f2_directions`, `f2_rref`, `f2_nullspace`, `f2_min_weight_nullspace`, and `get_parity_cached`. *(Closed in Round 1.)* | `contraction.rs:15–105,193–200,275–285,436–442,455–465,555–565,865–875` | `contraction::tests::c2_f2_contraction_width_boundary_63_64_65` (`--release` widths 63, 64, and Astra's `rect1x1x65_f2_r65_m0`) |
| **C3** (Hostile checkpoints, canonical geometry binding & unverified progress labels) | Bound recovery (`reconcile_for_target`, `check_complete_for_target`) strictly to requested target key and freshly constructed `TargetContext` (`validate_checkpoint_identity_and_geometry`): rejects mismatched `target_id`, tampered `n_base_branches`/dims/perm/rank/peel, untrusted terminal `UNSAT_LRAT` checkpoints, and unverified terminal `SAT` checkpoints (`validate_sat_checkpoint_evidence` verifies decoded core witness against `ctx.tc`). Removed misleading `"Certified frontier"` / `"certified_closure"` labels in `visualis.rs` and `orchestrator.rs` (`"Unverified frontier progress"`, `"advisory_closure"`, `"unverified_until_strict_closure": true`). | `recovery.rs:400–625`, `orchestrator.rs:2535–2540,2790–2818,3205–3220,3430–3450`, `visualis.rs:385–392,468–490,990–1015` | `recovery::tests::c3_astra_ss3_r12_m0_truncated_root_count_and_forged_sat_rejected`, `recovery::tests::c3_hostile_imported_count_and_terminal_status_rejected`, `recovery::tests::c3_hostile_tampered_root_cube_rejected_on_resume` |
| **H1** (Explicit stabilizer policy binding on target & every predecessor) | `state.json` can NEVER self-declare `stabilizer_c0` in strict verification: `resolve_stabilizer_policy` mandates explicit `--stabilizer-c0 0|1` on the target AND explicit `::stab=0|1` on every `--predecessor` link, failing on omission or mismatch (and rejecting `stabilizer_tag` when `stab=0`). `init_target_native` refuses to adopt pre-existing non-empty `recube_trees_<tid>.jsonl` under `stabilizer_c0=true`. Orchestrator resume checks every target bidirectionally. | `strict_closure.rs:245–298,1080–1105`, `main.rs:905–965`, `orchestrator.rs:2138–2152,2325–2360` | `strict_closure::tests::c1_h1_strict_predecessor_chain_suffixless_and_stabilizer_policy_rejected`, `strict_closure::tests::h1_h2_h4_hardening_rejects_stab_injection_bad_digests_case_imp_and_spare_records`, `orchestrator::h1_resume_checks_all_targets_bidirectionally_for_stabilizer_policy` |
| **H2 / H3** (Zero-TOCTOU snapshots, atomic fresh writes, dual binary pinning & `manifest_sha256` v2) | Eliminated archive TOCTOU via `open_archive_confined_nofollow` (`O_NOFOLLOW` + `fstat` + `(dev, ino)` match against canonicalized confined path) and single-pass streaming copy+SHA-256 into an exclusive `0o700` private snapshot `leaf_NNNNNN.lrat.zst`; external FD is closed before `zstd` and `lrat-check-frontier` execute solely inside the private scratch dir. Hardened `atomic_write_fresh_json` to stage inside a private `0o700` sibling directory with `O_CREAT\|O_EXCL\|O_NOFOLLOW` + `hard_link` (rejects even dangling symlinks). Resolved `zstd` executable on `PATH` (`solver.rs`), added `--expected-zstd-sha256`, and made BOTH `--expected-checker-sha256` and `--expected-zstd-sha256` mandatory (`require_pinned_binary_sha256`). Upgraded `manifest_sha256` to v2 binding full `ProofObligation`, verdict/grounding state, predecessor chain, both binary pins, sorted split tree edges (tags + exact cubes), and leaf encodings/digests/sizes. Fixed `certificates/2026-12-28/README.md` checksum instructions (zero CWD assumption). | `strict_closure.rs:845–1025,1440–1635`, `types.rs:91–150`, `solver.rs:50–78`, `certificates/2026-12-28/README.md:62–100` | `strict_closure::tests::h2_h3_manifest_v2_sensitivity_and_binary_pinning`, `strict_closure::tests::h2_h3_fresh_output_and_archive_confinement` |
| **H4** (Strict metadata, `IMP:`, record exhaustion, checked levels) | Case-insensitive trimmed `is_imp_tag`, narrow `is_safe_tag`, full record exhaustion, exact `verified_tags` equality, embedded target/bound/status checks, checked `rec_level`, strict JSONL loader. *(Closed in Round 1.)* | `recovery.rs:20–42`, `strict_closure.rs:206–240,300–840` | `strict_closure::tests::h1_h2_h4_hardening_rejects_stab_injection_bad_digests_case_imp_and_spare_records` |
| **H5** (Batch replay diagnostic-only) | Marked `verify-lrat-batch` diagnostic-only (`diagnostic_only: true`), rejected `--limit 0` and empty journals, in-memory fresh context, private scratch, join panic checks. *(Closed in Round 1.)* | `replay.rs:1–18,386–765`, `main.rs:413` | `replay::tests::h5_batch_replay_rejects_limit_zero_and_empty_journal` |
| **H6** (Arithmetic, BCP/lookahead validation, variable overflow, duplicate JSON keys) | Continued validating all trailing literals after tautological pair detection in `Bcp0Engine::try_from_raw_clauses`; `propagate_inplace`, `try_factor_lookahead_cubes`, and `try_factor_lookahead_2ply_cubes` return `Err` on illegal assumptions instead of silently skipping; checked arithmetic in `build_structured_tensor`; `CnfBuilder::try_new_var` + `check_encoded_var_budget` prevent `i32::MAX` panics; custom `serde::de::Visitor` in `parse_sat_model_text` rejects duplicate JSON keys. | `cnf.rs:195–225,540–635,765–1075`, `tensor.rs:160–215`, `encoder.rs:280–298,825–870,1010–1060` | `cnf::cache_tests::h6_bcp0_parser_and_probe_return_errors`, `encoder::tests::h6_parse_sat_model_rejects_malformed_min_and_contradictions` |
| **H7** (Rust/CLI provenance & TCB wording) | Aligned `write-leaf-cnf` with strict `write_job` (Round 1), fixed misleading `"pure-Rust"` CLI help wording in `main.rs:443` and root `README.md` to explicitly document external pinned `zstd` + `lrat-check-frontier`. | `main.rs:443,525–545,995–1035`, `solver.rs:1235–1280`, `README.md:9–38` | `h7_write_leaf_cnf_matches_strict_write_job_and_enforces_c1` |

---

## 2. Test Suite Execution (`cargo test --release`)

Command:
```bash
cargo test --release --manifest-path crates/frontier-orch/Cargo.toml
cargo build --release --locked --manifest-path crates/frontier-orch/Cargo.toml --bin frontier-orch
```
Result: **0 compiler warnings, 109/109 tests passed, 0 failed** (`9` lib unit tests, `97` `frontier-orch` binary tests + `1` ignored benchmark helper, `3` `virt-bench` tests).

---

## 3. Fresh Isolated Strict Replay Results (Round 2 — All 13 Curated Archives)

All 13 archives under `/home/user/MATH-ARCH/2026-12-28__*__certified/` were replayed fresh in isolation with:
- `--expected-checker-sha256 48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3`
- `--expected-zstd-sha256 bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c`
- Explicit `--assume-minimal` and `--stabilizer-c0` on every target and `::stab=0|1` on every `--predecessor` link
- `--require-established` on all **11** grounded/unconditional targets, and `--allow-conditional` ONLY on the **2** ungrounded targets (`ss3_f2_r11`, `kg3_f2_r13_m1`)
- Negative CLI gate check confirmed `ss3_f2_r11` exits non-zero with `UNGROUNDED_M1_LOWER_BOUND` when `--allow-conditional` is omitted.

Total wall time: `3m50s` (`13/13` tree-closed, `0` failed leaves, `0` missing leaves):

| Target | Mode / Stab | Leaves | `tree_closed` | `lower_bound_established` | Conclusion & Established Full LB | Wall / Check CPU | `manifest_sha256` (v2) / `SHA256SUMS.txt` Prefix |
| :--- | :---: | ---: | :---: | :---: | :--- | ---: | :--- |
| `ss3_f2_r12_m0` | `m0` / `off` | 37/37 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`13`) | 1.01s / 4.85s | `0c759fa0748520be` / `6ca59e053d93fc53` |
| `ss3_f2_r13_m1` | `m1` / `stab-h-v2` | 37/37 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`14`, pred `r12_m0`) | 2.32s / 22.12s | `f0c63dafe9d89980` / `34831879c4ef5795` |
| `ss3_f2_r14_m1` | `m1` / `stab-h-v2` | 337/337 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`15`, pred `r12_m0 → r13_m1`) | 146.50s / 584.29s | `b637a1870df20e35` / `1a94ba7668bf51a5` |
| `kt4_f2_r12_m0` | `m0` / `stab-h-v2` | 63/63 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`13`) | 3.98s / 22.73s | `3b40e2c3cc7509f2` / `619930261193a44e` |
| `kt4_f2_r13_m1` | `m1` / `stab-h-v2` | 267/267 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`14`, pred `r12_m0`) | 44.48s / 517.51s | `6cf209dd93231d77` / `f6201e167f947d4e` |
| `kg3_f2_r13_m0` | `m0` / `off` | 65/65 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`14`) | 2.77s / 1.46s | `761e3489c455b389` / `87a22472ee22cbfb` |
| `kg3_f2_r14_m1` | `m1` / `off` | 85/85 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`15`, pred `r13_m0`) | 3.57s / 2.79s | `8d4e0d449ec111d5` / `bcf90eb711806136` |
| `st3_pp_f3_r7_m0` | `m0` / `off` | 156/156 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`10`, `peel_cost=2`) | 0.92s / 2.59s | `de1c2039f9c8795a` / `40276ee01dd90275` |
| `wt3_pp_f3_r7_m0` | `m0` / `off` | 156/156 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`10`, `peel_cost=2`) | 0.78s / 2.73s | `6ae2ae2e9bd8029f` / `2b3554e2a8fd4176` |
| `ss3_f2_r11_m0` | `m0` / `off` | 37/37 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`12`) | 0.82s / 1.58s | `6d7884f954bd79fa` / `e49c9bc2bcd922d5` |
| `ss3_f2_r12_m1` | `m1` / `off` | 37/37 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`13`, pred `r11_m0`) | 0.87s / 4.14s | `ff166b72d38e2df6` / `dcc55ffdc2c9a486` |
| `ss3_f2_r11` | legacy `m1` / `off` | 37/37 | `true` | `false` | `CONDITIONAL_TREE_CLOSURE_ONLY` (`None`, `--allow-conditional`) | 0.79s / 1.43s | `1eaa702a2982f72d` / `f0cb5b01c90cc259` |
| `kg3_f2_r13_m1` | `m1` / `off` | 85/85 | `true` | `false` | `CONDITIONAL_TREE_CLOSURE_ONLY` (`None`, `--allow-conditional`) | 2.78s / 1.22s | `76182608b38c8c4a` / `fcd8e3f5c566273e` |

All 13 refreshed `strict_closure.json` and `SHA256SUMS.txt` manifests have been updated in `certificates/2026-12-28/` (zero `.lrat.zst` files committed to Git).

---

## 4. Exact Trusted Computing Base (TCB) Boundary (H7)

- **Pure Rust (zero Python invoked anywhere in orchestration, witness decoding, or strict verification):**
  - Tensor definitions (`tensor.rs`), exact $\mathbb{F}_q$ concise reduction, verified lossy corner peeling, automorphism discovery & orbit branching, base CNF encoders (`encoder.rs`), $\mathbb{F}_2$/$\mathbb{F}_3$ symbolic Sylvester contractions (`contraction.rs`, strictly bounded to width $\le 63$ for $\mathbb{F}_2$), root stabilizer `stab-h-v2` (`stabilizer.rs`), SAT witness decoding & direct tensor verification (`encoder::verify_sat_model_native` / `solver::verify_sat_model_rust`), tree-closure verification (`strict_closure.rs`), and SHA-256 hashing.
- **External binaries spawned during strict replay (BOTH mandatory SHA-256 pinned via CLI and logged in `trusted_external_binaries`):**
  - `/usr/bin/zstd` (`SHA-256: bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c`) — decompression only (`zstd -dq -c` on a private `0o700` already-verified snapshot into an exclusively created FD); decompressed output is cryptographically verified against mandatory `raw_lrat_sha256` and `raw_lrat_bytes`.
  - `work/bin/lrat-check-frontier` (`SHA-256: 48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3`) — independent LRAT proof checker, pinned via `--expected-checker-sha256`.
- **Untrusted search tools (campaign execution only, never trusted during verification):** `nodus`, `cadical`, `kissat`, `drat-trim`, `march_cu`.
