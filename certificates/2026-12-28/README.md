# Certified LRAT Closure Manifests & Witnesses (`2026-12-28`)

This directory stores the lightweight cryptographic verification artifacts (`strict_closure.json` and `SHA256SUMS.txt`) for all **13** SAT/LRAT closure archives produced on `2026-12-28` and freshly re-verified in isolation with the hardened `frontier-orch verify-closure` verifier, together with the verified upper-bound decomposition witnesses ([witnesses/](witnesses/)) establishing exact ranks and characteristic-2 / necessary-denominator-$1/2$ ring separations.

> **External Cold-Archive Hosting:** Compressed `.lrat.zst` proof bundles together with each archive's `run/` checkpoint and journals (`34.6 GiB` total across the 13 targets) are excluded from Git and hosted in external cold archival storage (see §4 below for retrieval layout and provenance). Every `.lrat.zst` proof file, `run/state.json`, `run/verified_<target>.jsonl`, `run/recube_trees_<target>.jsonl`, and `strict_closure.json` is cryptographically bound to this repository via `<target>/SHA256SUMS.txt` and `<target>/strict_closure.json` (`tree_closed: true`, `failed_leaves: 0`, `missing_leaves: 0`, `manifest_sha256`).

## 1. Fresh Isolated Strict-Closure Manifests (`13/13` Tree Closed; `11/13` Lower Bounds Established)

All 13 archives below passed **fresh isolated `frontier-orch verify-closure`** with in-memory CNF/context/layout regeneration (`f2-contraction-tight-v4` / `f3-contraction-tight-v2` + explicit root-frozen `stab-h-v2` where authorized), authoritative `_m0`/`_m1` suffix enforcement, descriptor-relative `openat(..., O_NOFOLLOW)` archive snapshots into private `0o700` scratch dirs under verified protected parent chains, mandatory raw & compressed SHA-256/byte-size verification, zero `IMP:` imports, v2 `manifest_sha256` binding the complete split tree, leaf encodings, stabilizer policy, predecessor chain, and both pinned external binaries (`lrat-check-frontier` SHA-256 `48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3` and `/usr/bin/zstd` SHA-256 `bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c`):

| Target | Field / Mode | Core Dims / Peel | Roots | Verified Leaves | Verdict (`lower_bound_established`) | `manifest_sha256` / `SHA256SUMS.txt` Prefix | Lower Bound & Predecessor Grounding |
| :--- | :---: | :---: | ---: | ---: | :---: | :--- | :--- |
| [`ss3_f2_r14_m1`](ss3_f2_r14_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 337/337 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `b637a1870df20e35` / `b7e7f1a72f95b871` | **$R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) = R_{\mathbb{Z}} = R_{\mathbb{Z}_T} = 15$** (chain-replayed `ss3_f2_r12_m0` $\to$ `ss3_f2_r13_m1`) |
| [`ss3_f2_r13_m1`](ss3_f2_r13_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 37/37 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `f0c63dafe9d89980` / `1bf4e5bb030f2615` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 14$ (chain-replayed `ss3_f2_r12_m0`) |
| [`ss3_f2_r12_m0`](ss3_f2_r12_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `6×6×9` / `0` | 37/37 | 37/37 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `0c759fa0748520be` / `51e0310df5a3a1bd` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 13$ (unconditional base for `r13_m1` $\to$ `r14_m1`) |
| [`ss3_f2_r12_m1`](ss3_f2_r12_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 37/37 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `ff166b72d38e2df6` / `5c9bfff61e9c60d8` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 13$ (chain-replayed `ss3_f2_r11_m0`) |
| [`ss3_f2_r11_m0`](ss3_f2_r11_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `6×6×9` / `0` | 37/37 | 37/37 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `6d7884f954bd79fa` / `883cb9620586a81f` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 12$ (unconditional) |
| [`ss3_f2_r11`](ss3_f2_r11/strict_closure.json) | $\mathbb{F}_2$ / legacy `m1` | `6×6×9` / `0` | 37/37 | 37/37 | `CONDITIONAL_TREE_CLOSURE_ONLY` (`false`) | `1eaa702a2982f72d` / `47f281141df7c938` | Conditional tree closure only (`--allow-conditional`; superseded by `ss3_f2_r11_m0`) |
| [`kg3_f2_r14_m1`](kg3_f2_r14_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `3×9×9` / `0` | 5/5 | 85/85 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `8d4e0d449ec111d5` / `013f9dc8405ee540` | **$R_{\mathbb{F}_2}(\mathrm{kg}_3) = R_{\mathbb{Z}}(\mathrm{kg}_3) = R_{\mathbb{Z}_T}(\mathrm{kg}_3) = 15 > 14 = R_{\mathbb{Z}[1/2]}(\mathrm{kg}_3) = R_{\mathbb{Q}}(\mathrm{kg}_3)$** (chain-replayed `kg3_f2_r13_m0`) |
| [`kg3_f2_r13_m0`](kg3_f2_r13_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `3×9×9` / `0` | 5/5 | 65/65 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `761e3489c455b389` / `a2d02338ab369fa9` | $R_{\mathbb{F}_2}(\mathrm{kg}_3) \ge 14$ (unconditional base for `kg3_f2_r14_m1`) |
| [`kg3_f2_r13_m1`](kg3_f2_r13_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `3×9×9` / `0` | 5/5 | 85/85 | `CONDITIONAL_TREE_CLOSURE_ONLY` (`false`) | `76182608b38c8c4a` / `1270adc0d07633d9` | Conditional tree closure only (`--allow-conditional`; superseded by `kg3_f2_r13_m0`) |
| [`kt4_f2_r13_m1`](kt4_f2_r13_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 63/63 | 267/267 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `6cf209dd93231d77` / `f9e47d51966c5955` | **$R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 14 \implies R_{\mathbb{Z}}(\mathrm{kt}_4) \ge 14$** (depth-0, zero peeling; chain-replayed `kt4_f2_r12_m0`) |
| [`kt4_f2_r12_m0`](kt4_f2_r12_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `6×6×9` / `0` | 63/63 | 63/63 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `3b40e2c3cc7509f2` / `915abf6954f8aca8` | $R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 13$ (unconditional depth-0 base for `kt4_f2_r13_m1`) |
| [`st3_pp_f3_r7_m0`](st3_pp_f3_r7_m0/strict_closure.json) | $\mathbb{F}_3$ / **`m0`** | `4×4×6` / **`2`** | 11/11 | 156/156 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `de1c2039f9c8795a` / `6797269ca3ed9e5f` | $R_{\mathbb{F}_3}(\mathrm{st}_3'') \ge 8 \implies$ **$R_{\mathbb{F}_3}(\mathrm{st}_3) = R_{\mathbb{Z}[1/2]}(\mathrm{st}_3) = 10$** (unconditional) |
| [`wt3_pp_f3_r7_m0`](wt3_pp_f3_r7_m0/strict_closure.json) | $\mathbb{F}_3$ / **`m0`** | `4×4×6` / **`2`** | 11/11 | 156/156 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `6ae2ae2e9bd8029f` / `fba762fb68474a6a` | $R_{\mathbb{F}_3}(\mathrm{wt}_3'') \ge 8 \implies$ **$R_{\mathbb{F}_3}(\mathrm{wt}_3) \ge 10, R_{\mathbb{Z}[1/2]}(\mathrm{wt}_3) \ge 10$** (unconditional) |

## 2. Grounding Dependency Chains (`m0` $\to$ `m1`)

Every published `m1` lower bound is grounded in-process by independently replaying its `m0` predecessor chain on the identical reconstructed core tensor (`core_tensor_sha256` equality verified):

- `ss3_f2_r12_m0` (`m0`, $\ge 13$) $\longrightarrow$ `ss3_f2_r13_m1` (`m1`, $\ge 14$) $\longrightarrow$ `ss3_f2_r14_m1` (`m1`, $\ge 15$)
- `kt4_f2_r12_m0` (`m0`, $\ge 13$) $\longrightarrow$ `kt4_f2_r13_m1` (`m1`, $\ge 14$)
- `kg3_f2_r13_m0` (`m0`, $\ge 14$) $\longrightarrow$ `kg3_f2_r14_m1` (`m1`, $\ge 15$)
- `st3_pp_f3_r7_m0` (`m0`, `peel_cost=2`, $\ge 10$) and `wt3_pp_f3_r7_m0` (`m0`, `peel_cost=2`, $\ge 10$) are unconditional.

Ungrounded `m1` manifests (`ss3_f2_r11`, `kg3_f2_r13_m1`) explicitly report `tree_closed: true`, `lower_bound_established: false`, `established_full_lower_bound: null`, and `conclusion_kind: "CONDITIONAL_TREE_CLOSURE_ONLY"`.

## 3. Upper-Bound Witnesses (`witnesses/`)

Verified decomposition witnesses (from the ISSAC '26 / `flip-cpd` baseline catalog and pure-Rust SAT decoding, checksummed in [`witnesses/SHA256SUMS.txt`](witnesses/SHA256SUMS.txt)):

| File | Tensor | Rank | Coefficient Ring | Role in Exact / Ring-Separation Theorems |
| :--- | :---: | ---: | :---: | :--- |
| [`ss-333-rank15-rec-0-0-0-z.txt`](witnesses/ss-333-rank15-rec-0-0-0-z.txt) | `ss3` | 15 | $\mathbb{Z}_T$ ($\{-1,0,1\}$) | Tight upper bound for $R_{\mathbb{F}_2}=R_{\mathbb{Z}}=R_{\mathbb{Z}_T}(\mathrm{ss}_3)=15$ |
| [`ss-333-rank14-rec-0-2-0-q.txt`](witnesses/ss-333-rank14-rec-0-2-0-q.txt) | `ss3` | 14 | $\mathbb{Z}[1/2]$ | Establishes strict ring separation $15 > 14 \ge R_{\mathbb{Z}[1/2]}(\mathrm{ss}_3) \ge R_{\mathbb{Q}}(\mathrm{ss}_3)$ |
| [`witness_ss3_f2_r15_m1.json`](witnesses/witness_ss3_f2_r15_m1.json) | `ss3`/`sw3`/`ww3` | 15 | $\mathbb{F}_2$ | Pure-Rust SAT-decoded $\mathbb{F}_2$ rank-15 core witness |
| [`sw-333-rank15-rec-0-0-0-z.txt`](witnesses/sw-333-rank15-rec-0-0-0-z.txt) | `sw3` | 15 | $\mathbb{Z}_T$ ($\{-1,0,1\}$) | Tight upper bound for $R_{\mathbb{F}_2}=R_{\mathbb{Z}}=R_{\mathbb{Z}_T}(\mathrm{sw}_3)=15$ |
| [`sw-333-rank14-rec-0-2-1-q.txt`](witnesses/sw-333-rank14-rec-0-2-1-q.txt) | `sw3` | 14 | $\mathbb{Z}[1/2]$ | Establishes strict ring separation $15 > 14 \ge R_{\mathbb{Z}[1/2]}(\mathrm{sw}_3) \ge R_{\mathbb{Q}}(\mathrm{sw}_3)$ |
| [`ww-333-rank15-rec-0-0-0-z.txt`](witnesses/ww-333-rank15-rec-0-0-0-z.txt) | `ww3` | 15 | $\mathbb{Z}_T$ ($\{-1,0,1\}$) | Tight upper bound for $R_{\mathbb{F}_2}=R_{\mathbb{Z}}=R_{\mathbb{Z}_T}(\mathrm{ww}_3)=15$ |
| [`kg-333-rank15-rec-0-0-0-z.txt`](witnesses/kg-333-rank15-rec-0-0-0-z.txt) | `kg3` | 15 | $\mathbb{Z}_T$ ($\{-1,0,1\}$) | Tight upper bound for $R_{\mathbb{F}_2}=R_{\mathbb{Z}}=R_{\mathbb{Z}_T}(\mathrm{kg}_3)=15$ |
| [`kg-333-rank14-rec-0-0-0-q.txt`](witnesses/kg-333-rank14-rec-0-0-0-q.txt) | `kg3` | 14 | $\mathbb{Z}[1/2]$ | Establishes exact separation $15 > 14 = R_{\mathbb{Z}[1/2]}(\mathrm{kg}_3) = R_{\mathbb{Q}}(\mathrm{kg}_3)$ |
| [`witness_kg3_f2_r15_m1.json`](witnesses/witness_kg3_f2_r15_m1.json) | `kg3` | 15 | $\mathbb{F}_2$ | Pure-Rust SAT-decoded $\mathbb{F}_2$ rank-15 core witness |
| [`st-333-rank10-rec-0-3-0-q.txt`](witnesses/st-333-rank10-rec-0-3-0-q.txt) | `st3` | 10 | $\mathbb{Z}[1/2]$ | Tight upper bound for $R_{\mathbb{F}_3}(\mathrm{st}_3)=R_{\mathbb{Z}[1/2]}(\mathrm{st}_3)=10$ |
| [`st-333-rank11-rec-0-2-1-z.txt`](witnesses/st-333-rank11-rec-0-2-1-z.txt) | `st3` | 11 | $\mathbb{Z}_T$ ($\{-1,0,1\}$) | Matches $R_{\mathbb{F}_2}(\mathrm{st}_3)=R_{\mathbb{Z}}(\mathrm{st}_3)=11 > 10 = R_{\mathbb{Z}[1/2]}(\mathrm{st}_3)$ |

## 4. Archive Retrieval, Provenance & Trusted Computing Base (TCB)

### 4.1 Archive Retrieval & Expected Layout (`34.6 GiB` Total)

The 13 compressed LRAT proof bundles (`1,399` `.lrat.zst` files plus each bundle's `run/state.json`, `run/verified_<target>.jsonl`, and `run/recube_trees_<target>.jsonl`; `34.6 GiB` total: `ss3_f2_r14_m1` `19G`, `kt4_f2_r13_m1` `15G`, `ss3_f2_r13_m1` `665M`, `kt4_f2_r12_m0` `618M`, remaining 9 bundles `<100M` each) are archived externally outside Git:

- **External archival deposit locator:** Zenodo / GitHub Release proof-archive deposit (`DOI: 10.5281/zenodo.<PENDING_CAMERA_READY_DEPOSIT>` — update upon camera-ready archival publication; local host reference archive root: `/home/user/MATH-ARCH/`).
- **Required extracted directory layout under `ARCHIVE_DIR`:**
  ```text
  $ARCHIVE_DIR/
  └── 2026-12-28__<TARGET>__certified/
      ├── run/
      │   ├── state.json
      │   ├── verified_<TARGET>.jsonl
      │   └── recube_trees_<TARGET>.jsonl      # present when the target has split edges
      └── lrat/
          └── <TARGET>/
              └── <branch_tag>.lrat.zst        # all 1,399 proofs across the 13 targets
  ```
Every `.lrat.zst` file AND every `run/state.json`, `run/verified_<TARGET>.jsonl`, `run/recube_trees_<TARGET>.jsonl`, and `strict_closure.json` is listed in `<TARGET>/SHA256SUMS.txt`.

### 4.2 External Tool Provenance & Build Steps

- **Pure Rust (zero Python):** tensor construction, concise reduction, verified corner peeling, automorphism orbit branching, base CNF encoding, $\mathbb{F}_2$/$\mathbb{F}_3$ symbolic contraction (`v1`–`v4`, `f3-v1`/`v2`), root stabilizer (`stab-h-v2`), SAT witness verification, tree-closure verification, and SHA-256 hashing.
- **Pinned external spawned binaries (both mandatory via CLI SHA-256 pins and logged in `trusted_external_binaries` inside every `strict_closure.json`):**
  1. **`work/bin/lrat-check-frontier`** — independent LRAT proof checker built from upstream [`marijnheule/drat-trim`](https://github.com/marijnheule/drat-trim) commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` (`lrat-check.c` SHA-256 `bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95`) with the 1-line empty-clause conflict patch (`if (size == 0) return FAILED;`, preventing vacuous RAT on empty clauses) compiled via `gcc -std=gnu99 -DLONGTYPE -O2`. Reproduce and run positive/negative controls via [`tools/ensure_frontier_checker.sh`](../../tools/ensure_frontier_checker.sh). Reference host binary SHA-256:
     `48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3`.
  2. **`/usr/bin/zstd`** (`Zstandard CLI v1.5.7`) — decompression only (runs solely on a private `0o700` snapshot already verified against `lrat_zst_sha256`; decompressed output is verified against mandatory `raw_lrat_sha256` and `raw_lrat_bytes`). Reference host binary SHA-256:
     `bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c`.
     *(Note: when rebuilding `lrat-check-frontier` on a different compiler/libc or using a different distro `zstd` binary, pin your locally audited `sha256sum` values via `--expected-checker-sha256` and `--expected-zstd-sha256`; note that `manifest_sha256` binds both pinned tool SHA-256s.)*
- **Threat Model (Local-OS Assumptions):** Strict replay relies on the standard local-OS threat model: protected parent directories for scratch, output, and tool binaries (enforced at runtime via `verify_protected_dir_chain` — non-root/non-owner or non-sticky world/shared-group-writable ancestors are rejected), immutable pinned external binaries (`lrat-check-frontier` and `zstd`), descriptor-relative `openat(..., O_NOFOLLOW)` archive opens, `O_TMPFILE`+`linkat` atomic fresh report writes, and the Linux kernel/filesystem.

### 4.3 End-to-End Clean-Checkout Reproduction & Digest Comparison

```bash
export REPO_ROOT="/abs/path/to/tensor-rank-lower-bounds"
export ARCHIVE_DIR="/abs/path/to/external-archives"
export TARGET="ss3_f2_r14_m1"

# 1. Build/verify the strict LRAT checker (positive + vacuous-SAT negative controls)
"$REPO_ROOT/tools/ensure_frontier_checker.sh"
CHK_SHA=$(sha256sum "$REPO_ROOT/work/bin/lrat-check-frontier" | awk '{print $1}')
ZST_SHA=$(sha256sum "$(command -v zstd)" | awk '{print $1}')

# 2. Verify EVERY .lrat.zst proof AND run/{state.json,verified_*.jsonl,recube_trees_*.jsonl}
#    against the Git-tracked SHA256SUMS.txt (no hidden CWD assumption)
(cd "$ARCHIVE_DIR/2026-12-28__${TARGET}__certified" \
  && grep -E '  (lrat|run)/' "$REPO_ROOT/certificates/2026-12-28/$TARGET/SHA256SUMS.txt" | sha256sum -c -)
(cd "$REPO_ROOT/certificates/2026-12-28/$TARGET" \
  && grep '  strict_closure.json$' SHA256SUMS.txt | sha256sum -c -)

# 3. Build the Rust verifier (zero Python required)
RUSTFLAGS="-C target-cpu=native" cargo build --release --locked \
  --manifest-path "$REPO_ROOT/crates/frontier-orch/Cargo.toml" --bin frontier-orch

# 4. Independently regenerate every leaf CNF in memory and replay 100% of LRAT proofs
#    (example for ss3_f2_r14_m1 with full in-process predecessor chain, explicit stabilizer
#    policies on every link, and both pinned external binary SHA-256 digests):
FRESH_OUT="/var/tmp/verify_replay_${TARGET}_fresh.json"
"$REPO_ROOT/crates/frontier-orch/target/release/frontier-orch" --repo-root "$REPO_ROOT" verify-closure \
  --run-dir "$ARCHIVE_DIR/2026-12-28__ss3_f2_r14_m1__certified/run" \
  --target "ss3_f2_r14_m1" \
  --lrat-dir "$ARCHIVE_DIR/2026-12-28__ss3_f2_r14_m1__certified/lrat" \
  --tmp-dir "/var/tmp/verify_replay_tmp" \
  --out "$FRESH_OUT" \
  --workers 16 --pin-mode off --timeout-sec 300 \
  --assume-minimal 1 --stabilizer-c0 1 --require-established \
  --expected-checker-sha256 "$CHK_SHA" \
  --expected-zstd-sha256 "$ZST_SHA" \
  --predecessor "ss3_f2_r12_m0::$ARCHIVE_DIR/2026-12-28__ss3_f2_r12_m0__certified/run::$ARCHIVE_DIR/2026-12-28__ss3_f2_r12_m0__certified/lrat::stab=0" \
  --predecessor "ss3_f2_r13_m1::$ARCHIVE_DIR/2026-12-28__ss3_f2_r13_m1__certified/run::$ARCHIVE_DIR/2026-12-28__ss3_f2_r13_m1__certified/lrat::stab=1"

# 5. Compare freshly computed manifest_sha256 (v2) directly against Git-tracked strict_closure.json
#    (matches identically when using the reference pinned tool hashes above):
diff -u \
  <(jq -r '.manifest_sha256' "$FRESH_OUT") \
  <(jq -r '.manifest_sha256' "$REPO_ROOT/certificates/2026-12-28/$TARGET/strict_closure.json")
```
*(Always supply a fresh, non-existent `--out` path under a protected directory and a scratch `--tmp-dir` with at least ~20 GiB free for 16-worker parallel decompression on large archives. `--assume-minimal` asserts agreement with explicit `_m0`/`_m1` suffixes and is required for suffixless legacy targets; `--stabilizer-c0` and both binary SHA-256 pins are mandatory; `--require-established` is enforced by default and ungrounded `m1` audits exit non-zero unless `--allow-conditional` is passed.)*
