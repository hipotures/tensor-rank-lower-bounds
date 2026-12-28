# Rust/CLI Publication-GO Remediation & Verification Report (`2026-12-28`)

**Branch:** `fix/pub-go-frontier-orch` (branched from `origin/main` at `5d4b769`)  
**Scope:** `crates/frontier-orch/`, `certificates/2026-12-28/`, root `README.md`, and this report (`work/pub-go-rust-report-2026-12-28.md`). `formal/`, `work/f3-closure-2026-12-28/`, and `/home/user/DEV/nodus` were untouched.  
**Reference audits:** `work/astra-rust-port-reaudit-2026-12-28.md` (Round 1: `C1–C3`, `H1–H7`), `work/astra-rust-reaudit-v2-2026-12-28.md` (Round 2: 5 blockers), and `work/astra-rust-reaudit-v3-2026-12-28.md` (Round 3 final: `C3`, `H6`, `H2/H3`).

---

## 1. Finding-by-Finding Resolution Map (`C1–C3`, `H1–H7`, Rounds 1–3)

| Finding | Resolution Summary | Exact File:Line Anchors | Regression Tests |
| :--- | :--- | :--- | :--- |
| **C1** (Minimality override, strict predecessor chain, suffixless binding & publication exit gate) | Explicit `_m0`/`_m1` suffix authoritative; suffixless legacy targets require explicit `--assume-minimal 0\|1`. Predecessor chains strictly enforce `m0` base at link 0, distinct consecutive `m1` steps with `prev_rank + 1 == curr_rank`, ending at `target_rank - 1`, and forbid predecessors on `m0`. `--require-established` enforced by default (ungrounded `m1` exits non-zero unless `--allow-conditional`). *(Closed in Round 2.)* | `tensor.rs:1810–1875`, `strict_closure.rs:102–185,1030–1420`, `main.rs:443–510,870–995`, `README.md:9–38` | `strict_closure::tests::c1_astra_rect1x1x1_m0_override_rejected_and_m1_conditional_only`, `strict_closure::tests::c1_h1_strict_predecessor_chain_suffixless_and_stabilizer_policy_rejected` |
| **C2** ($\mathbb{F}_2$ contraction shift aliasing for width $\ge 64$) | `MAX_F2_CONTRACTION_WIDTH = 63` + `validate_f2_dims` across `v1`–`v4` and `auto`. *(Closed in Round 1.)* | `contraction.rs:15–105,193–200,275–285,436–465,555–565,865–875` | `contraction::tests::c2_f2_contraction_width_boundary_63_64_65` |
| **C3** (Hostile checkpoints, unconditional reconstruction error propagation & exact-rank SAT witness validation) | `validate_checkpoint_identity_and_geometry` now returns `Result<TargetContext, String>` and **unconditionally propagates** `build_target_context_fresh` errors (no fallback to checkpoint root counts or skipped geometry/witness checks). `verify_decomposition(t, factors, expected_rank, q)` takes explicit `expected_rank` and checks exact row counts, exact row width `== expected_rank` on EVERY row of `U`, `V`, `W`, and entry range `< q` before indexing (rejecting oversized witnesses like a 15-column SS3 witness relabeled to `ss3_f2_r14_m1`, and rejecting jagged/short rows without panicking). Campaign labels are advisory/unverified. | `recovery.rs:430–565,610–735`, `encoder.rs:1240–1300`, `orchestrator.rs:2535–2540,2790–2818,3205–3220,3430–3450`, `visualis.rs:385–392,468–490` | `recovery::tests::c3_r3_reconstruction_error_and_oversized_or_jagged_sat_witness_rejected`, `recovery::tests::c3_astra_ss3_r12_m0_truncated_root_count_and_forged_sat_rejected`, `recovery::tests::c3_hostile_imported_count_and_terminal_status_rejected`, `recovery::tests::c3_hostile_tampered_root_cube_rejected_on_resume` |
| **H1** (Explicit stabilizer policy binding on target & every predecessor) | Explicit `--stabilizer-c0 0\|1` required on target and `::stab=0\|1` on every `--predecessor` link (`state.json` cannot self-declare); `init_target_native` refuses pre-existing split journals under `stabilizer_c0=true`. *(Closed in Round 2.)* | `strict_closure.rs:245–298,1080–1105`, `main.rs:905–965`, `orchestrator.rs:2138–2152,2325–2360` | `strict_closure::tests::c1_h1_strict_predecessor_chain_suffixless_and_stabilizer_policy_rejected`, `orchestrator::h1_resume_checks_all_targets_bidirectionally_for_stabilizer_policy` |
| **H2 / H3** (Descriptor-relative `openat` archive opens, protected parent chains, `O_TMPFILE`+`linkat` atomic fresh writes & clean-checkout reproducibility) | Opened archive root directory once (`open_dir_chain_nofollow`) and replaced ancestor pathname lookups with component-by-component `openat(..., O_RDONLY \| O_NOFOLLOW \| O_CLOEXEC)` relative to pinned `lrat_root_fd` (`open_archive_confined_at`). Added `verify_protected_dir_chain` & `verify_protected_file_and_parents` enforcing owner (`root` or `euid`) and non-writable permissions (allowing sticky `0o1000` or verified sole-member User Private Group) on scratch root, output destination, and both pinned external binaries (`lrat-check-frontier`, `zstd`), hashing binaries directly on the verified FD. Upgraded `atomic_write_fresh_json` to retain descriptor identity via Linux `O_TMPFILE` + `sync_all` + `linkat("/proc/self/fd/<fd>", parent_fd, fname, AT_SYMLINK_FOLLOW)` (with direct `O_CREAT \| O_EXCL \| O_NOFOLLOW` fallback + unlink-on-error). Expanded all 13 `SHA256SUMS.txt` manifests to cover `.lrat.zst` + `run/state.json` + `run/verified_*.jsonl` + `run/recube_trees_*.jsonl` + `strict_closure.json`. Added Archive Retrieval & Provenance (`34.6 GiB`), `tools/ensure_frontier_checker.sh` build provenance, local-OS TCB threat model, and `manifest_sha256` diff comparison in `certificates/2026-12-28/README.md` & `README.md`. | `types.rs:91–460`, `strict_closure.rs:850–1060,1150–1185,1425–1470,1520–1570,1740–1940`, `certificates/2026-12-28/README.md:5,55–125`, `README.md:9–38` | `strict_closure::tests::h2_h3_fresh_output_and_archive_confinement`, `strict_closure::tests::h2_h3_manifest_v2_sensitivity_and_binary_pinning` |
| **H4** (Strict metadata, `IMP:`, record exhaustion, checked levels) | Case-insensitive trimmed `is_imp_tag`, narrow `is_safe_tag`, full record exhaustion, exact `verified_tags` equality, embedded target/bound/status checks, checked `rec_level`, strict JSONL loader. *(Closed in Round 1.)* | `recovery.rs:20–42`, `strict_closure.rs:206–240,300–840` | `strict_closure::tests::h1_h2_h4_hardening_rejects_stab_injection_bad_digests_case_imp_and_spare_records` |
| **H5** (Batch replay diagnostic-only) | Marked `verify-lrat-batch` diagnostic-only, rejected `--limit 0` and empty journals, in-memory fresh context, private scratch, join panic checks. *(Closed in Round 1.)* | `replay.rs:1–18,386–765`, `main.rs:413` | `replay::tests::h5_batch_replay_rejects_limit_zero_and_empty_journal` |
| **H6** (Fallible variable-ID allocation & exact auxiliary preflight) | Made CNF encoding 100% fallible (`CnfBuilder::try_new_var`, `try_add_xor_const`, `try_add_lex`, `try_encode_f2_rank`, `try_encode_f3_rank`, `build_encoded_branch` — zero `.expect(...)` on variable allocation). Tightened `check_encoded_var_budget` to simulate exact XOR-tree (`q=2`), sum-reduction (`q=3`, `>= 2*(r-3)`), projective-norm, and lexicographic (`>= 3*(r-2)`) auxiliaries with checked arithmetic so `rect1x1x1_f3_r150000000_m0` fails fast with an explicit `i32::MAX` overflow `Err`. | `encoder.rs:284–395,435–1070`, `cnf.rs:195–225,540–635,765–1075`, `tensor.rs:160–215` | `encoder::tests::h6_parse_sat_model_rejects_malformed_min_and_contradictions` (tests `rect1x1x1_f3_r150000000_m0` + allocator overflow near `i32::MAX` + rank/jagged witness checks), `cnf::cache_tests::h6_bcp0_parser_and_probe_return_errors` |
| **H7** (Rust/CLI provenance & TCB wording) | Aligned `write-leaf-cnf` with strict `write_job` and explicitly named pinned external `zstd` + `lrat-check-frontier` in CLI help and READMEs. *(Closed in Round 2.)* | `main.rs:443,525–545,995–1035`, `solver.rs:1235–1280`, `README.md:9–38` | `h7_write_leaf_cnf_matches_strict_write_job_and_enforces_c1` |

---

## 2. Test Suite Execution (`cargo test --release`)

Command:
```bash
cargo test --release --manifest-path crates/frontier-orch/Cargo.toml
cargo build --release --locked --manifest-path crates/frontier-orch/Cargo.toml --bin frontier-orch
```
Result: **0 compiler warnings, 110/110 tests passed, 0 failed** (`9` lib unit tests, `98` `frontier-orch` binary tests + `1` ignored benchmark helper, `3` `virt-bench` tests).

---

## 3. Fresh Isolated Strict Replay Results (Round 3 — All 13 Curated Archives)

All 13 archives under `/home/user/MATH-ARCH/2026-12-28__*__certified/` were replayed fresh in isolation with:
- `--expected-checker-sha256 48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3`
- `--expected-zstd-sha256 bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c`
- Explicit `--assume-minimal` and `--stabilizer-c0` on every target and `::stab=0|1` on every `--predecessor` link
- `--require-established` on all **11** grounded/unconditional targets, and `--allow-conditional` ONLY on the **2** ungrounded targets (`ss3_f2_r11`, `kg3_f2_r13_m1`)
- End-to-end verification on `ss3_f2_r14_m1` confirmed `sha256sum -c` passes across all `337` `.lrat.zst` files + `run/state.json` + `run/verified_ss3_f2_r14_m1.jsonl` + `run/recube_trees_ss3_f2_r14_m1.jsonl` + `strict_closure.json`, and `diff` confirmed bit-for-bit identical `manifest_sha256` (`b637a1870df20e355bb84e93957f81e85614a5950a6a12ef3657baf2b24680f3`).

Total wall time: `4m35s` including clean test+build (`13/13` tree-closed, `0` failed leaves, `0` missing leaves, all 13 `manifest_sha256` v2 digests bit-for-bit identical to Round 2):

| Target | Mode / Stab | Leaves | `tree_closed` | `lower_bound_established` | Conclusion & Established Full LB | Wall / Check CPU | `manifest_sha256` (v2) / `SHA256SUMS.txt` Prefix |
| :--- | :---: | ---: | :---: | :---: | :--- | ---: | :--- |
| `ss3_f2_r12_m0` | `m0` / `off` | 37/37 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`13`) | 0.91s / 4.28s | `0c759fa0748520be` / `51e0310df5a3a1bd` |
| `ss3_f2_r13_m1` | `m1` / `stab-h-v2` | 37/37 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`14`, pred `r12_m0`) | 2.32s / 21.82s | `f0c63dafe9d89980` / `1bf4e5bb030f2615` |
| `ss3_f2_r14_m1` | `m1` / `stab-h-v2` | 337/337 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`15`, pred `r12_m0 → r13_m1`) | 65.87s / 604.38s | `b637a1870df20e35` / `b7e7f1a72f95b871` |
| `kt4_f2_r12_m0` | `m0` / `stab-h-v2` | 63/63 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`13`) | 3.74s / 21.39s | `3b40e2c3cc7509f2` / `915abf6954f8aca8` |
| `kt4_f2_r13_m1` | `m1` / `stab-h-v2` | 267/267 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`14`, pred `r12_m0`) | 54.21s / 505.50s | `6cf209dd93231d77` / `f9e47d51966c5955` |
| `kg3_f2_r13_m0` | `m0` / `off` | 65/65 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`14`) | 2.67s / 1.42s | `761e3489c455b389` / `a2d02338ab369fa9` |
| `kg3_f2_r14_m1` | `m1` / `off` | 85/85 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`15`, pred `r13_m0`) | 3.62s / 2.82s | `8d4e0d449ec111d5` / `013f9dc8405ee540` |
| `st3_pp_f3_r7_m0` | `m0` / `off` | 156/156 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`10`, `peel_cost=2`) | 0.93s / 2.70s | `de1c2039f9c8795a` / `6797269ca3ed9e5f` |
| `wt3_pp_f3_r7_m0` | `m0` / `off` | 156/156 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`10`, `peel_cost=2`) | 0.94s / 2.58s | `6ae2ae2e9bd8029f` / `fba762fb68474a6a` |
| `ss3_f2_r11_m0` | `m0` / `off` | 37/37 | `true` | `true` | `UNCONDITIONAL_LOWER_BOUND` (`12`) | 0.73s / 1.47s | `6d7884f954bd79fa` / `883cb9620586a81f` |
| `ss3_f2_r12_m1` | `m1` / `off` | 37/37 | `true` | `true` | `GROUNDED_M1_LOWER_BOUND` (`13`, pred `r11_m0`) | 0.83s / 3.73s | `ff166b72d38e2df6` / `5c9bfff61e9c60d8` |
| `ss3_f2_r11` | legacy `m1` / `off` | 37/37 | `true` | `false` | `CONDITIONAL_TREE_CLOSURE_ONLY` (`None`, `--allow-conditional`) | 0.85s / 1.41s | `1eaa702a2982f72d` / `47f281141df7c938` |
| `kg3_f2_r13_m1` | `m1` / `off` | 85/85 | `true` | `false` | `CONDITIONAL_TREE_CLOSURE_ONLY` (`None`, `--allow-conditional`) | 2.87s / 1.24s | `76182608b38c8c4a` / `1270adc0d07633d9` |

All 13 refreshed `strict_closure.json` and expanded `SHA256SUMS.txt` manifests (covering `.lrat.zst`, `run/state.json`, `run/verified_*.jsonl`, `run/recube_trees_*.jsonl`, and `strict_closure.json`) have been updated in `certificates/2026-12-28/` (zero `.lrat.zst` files committed to Git).

---

## 4. Exact Trusted Computing Base (TCB) Boundary (H7)

- **Pure Rust (zero Python invoked anywhere in orchestration, witness decoding, or strict verification):**
  - Tensor definitions (`tensor.rs`), exact $\mathbb{F}_q$ concise reduction, verified lossy corner peeling, automorphism discovery & orbit branching, base CNF encoders (`encoder.rs`), $\mathbb{F}_2$/$\mathbb{F}_3$ symbolic Sylvester contractions (`contraction.rs`, strictly bounded to width $\le 63$ for $\mathbb{F}_2$), root stabilizer `stab-h-v2` (`stabilizer.rs`), SAT witness decoding & direct tensor verification (`encoder::verify_sat_model_native` / `solver::verify_sat_model_rust`), tree-closure verification (`strict_closure.rs`), and SHA-256 hashing.
- **External binaries spawned during strict replay (BOTH mandatory SHA-256 pinned via CLI and logged in `trusted_external_binaries`):**
  - `/usr/bin/zstd` (`SHA-256: bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c`) — decompression only (`zstd -dq -c` on a private `0o700` already-verified snapshot into an exclusively created FD); decompressed output is cryptographically verified against mandatory `raw_lrat_sha256` and `raw_lrat_bytes`.
  - `work/bin/lrat-check-frontier` (`SHA-256: 48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3`) — independent LRAT proof checker, pinned via `--expected-checker-sha256`.
- **Untrusted search tools (campaign execution only, never trusted during verification):** `nodus`, `cadical`, `kissat`, `drat-trim`, `march_cu`.

---

## 5. Round-4 Audit Closure (`work/astra-rust-reaudit-v4-2026-12-28.md`)

Closed both remaining Rust code findings (`H6` and `H2/H3` symlink-alias / fallback gaps; the `<PENDING_CAMERA_READY_DEPOSIT>` Zenodo URL placeholder remains intentionally deferred until manual deposit upload):

1. **H6 closed completely (zero panicking variable allocators anywhere):**
   - Removed panicking `CnfBuilder::new_var` completely (`encoder.rs:284–295`).
   - Routed every remaining variable allocation in `contraction.rs` (`v1`–`v4`, `auto`, `f3-v1`/`v2`) and `stabilizer.rs` (`CnfAcc::try_new_var`, `add_lex_le`, `add_parity`, `add_f3_neg`, `add_f3_add_or_sub`, `emit_c0_lex_clauses`, `TargetAutGroup::build_branch_c0_clauses` at `stabilizer.rs:1247–1530,1860–1886`) through fallible `try_new_var() -> Result<i32, String>`.
   - Added regression tests `stabilizer::tests::h6_stabilizer_build_branch_c0_clauses_overflow_returns_err_without_panic` (exercising both `emit_c0_lex_clauses` and `TargetAutGroup::build_branch_c0_clauses` on a genuine nontrivial $\mathbb{F}_2$ stabilizer cover with `start_n_vars = i32::MAX` and `i32::MAX - 1`) and `contraction::tests::h6_contraction_var_id_overflow_returns_err`.
2. **H2/H3 symlink-alias, verified canonical path retention, and private fallback staging closed:**
   - Replaced premature `fs::canonicalize` in `verify_protected_dir_chain` / `verify_protected_file_and_parents` (and added `ensure_protected_dir_chain` / `verify_protected_existing_prefix`) with component-by-component `walk_protected_path` (`types.rs:391–735`) that verifies every ancestor along **both** the supplied lexical alias path and every resolved symlink target chain (plus symlink ownership `root`/`euid`) and returns `(OwnedFd / fs::File, verified_canonical_path)`.
   - Threaded verified descriptors and verified canonical paths through `Scratch::new_in_verified_dir` (`storage.rs:213–275`), `atomic_write_fresh_json` (`types.rs:857–950`), and `require_pinned_binary_sha256` / `run_strict_closure_audit*` (`strict_closure.rs:1093–1425`), so scratch creation, output writes, and external `zstd` / `lrat-check-frontier` invocations never reuse an unverified alias pathname.
   - Upgraded `atomic_write_fresh_fallback` (`types.rs:737–855`, used when `O_TMPFILE` is unavailable) to stage inside a private `0o700` directory within the verified `parent_fd`, `sync_all()`, atomically publish via `linkat(..., 0)`, and always unlink/remove staging entries via RAII guard so incomplete JSON is never exposed.
   - Expanded `strict_closure::tests::h2_h3_fresh_output_and_archive_confinement` to verify rejection of symlinks inside a `0o777` non-sticky dir pointing to a protected dir/file (and reverse), verified canonical path return on safe symlinks, `Scratch::new_in_verified_dir`, and direct `atomic_write_fresh_fallback` coverage.
3. **Round-4 Verification:**
   - `cargo test --release` + `cargo build --release --locked --bin frontier-orch`: **0 compiler warnings, 114/114 tests passed** (`11` lib, `100` bin + `1` ignored benchmark helper, `3` `virt-bench`).
   - Isolated strict replay smoke test on `kg3_f2_r14_m1` (with `kg3_f2_r13_m0` predecessor and both pinned tool SHA-256s): `passed=true tree_closed=true lower_bound_established=true leaves=85/85 wall=3.38s check_cpu=2.78s`, bit-for-bit identical v2 `manifest_sha256 = 8d4e0d449ec111d53e01e81b46781a9365b538404ce396db818665a1948496ad`.
