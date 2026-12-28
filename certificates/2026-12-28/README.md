# Certified LRAT Closure Manifests & Witnesses (`2026-12-28`)

This directory stores the lightweight cryptographic verification artifacts (`strict_closure.json` and `SHA256SUMS.txt`) for all **13** SAT/LRAT closure archives produced on `2026-12-28` and freshly re-verified in isolation with the hardened `frontier-orch verify-closure` verifier, together with the verified upper-bound decomposition witnesses ([witnesses/](witnesses/)) establishing exact ranks and characteristic-2 / necessary-denominator-$1/2$ ring separations.

> **External Cold-Archive Hosting:** Compressed `.lrat.zst` proof bundles (`~36 GiB` total across the 13 targets) are excluded from Git and hosted in external cold archival storage (NAS / Zenodo). Every proof file in an external bundle is cryptographically bound to this repository via its SHA-256 entry in `<target>/SHA256SUMS.txt` and its full isolated replay verdict in `<target>/strict_closure.json` (`tree_closed: true`, `failed_leaves: 0`, `missing_leaves: 0`, `manifest_sha256`).

## 1. Fresh Isolated Strict-Closure Manifests (`13/13` Tree Closed; `11/13` Lower Bounds Established)

All 13 archives below passed **fresh isolated `frontier-orch verify-closure`** with in-memory CNF/context/layout regeneration (`f2-contraction-tight-v4` / `f3-contraction-tight-v2` + root-frozen `stab-h-v2` where authorized), authoritative `_m0`/`_m1` suffix enforcement, mandatory raw & compressed SHA-256/byte-size verification, zero `IMP:` imports, exclusive private `0o700` scratch dirs with opaque filenames, confined archive reads, and 100% leaf + split-refutation replay through the pinned external checker `lrat-check-frontier` (`SHA-256: 48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3`):

| Target | Field / Mode | Core Dims / Peel | Roots | Verified Leaves | Verdict (`lower_bound_established`) | `manifest_sha256` / `SHA256SUMS.txt` Prefix | Lower Bound & Predecessor Grounding |
| :--- | :---: | :---: | ---: | ---: | :---: | :--- | :--- |
| [`ss3_f2_r14_m1`](ss3_f2_r14_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 337/337 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `49e02d9034470bac` / `3ac616a83b678f3f` | **$R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) = R_{\mathbb{Z}} = R_{\mathbb{Z}_T} = 15$** (chain-replayed `ss3_f2_r12_m0` $\to$ `ss3_f2_r13_m1`) |
| [`ss3_f2_r13_m1`](ss3_f2_r13_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 37/37 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `8f85d72b4c54dbc6` / `d04a1d3c0e2c3b61` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 14$ (chain-replayed `ss3_f2_r12_m0`) |
| [`ss3_f2_r12_m0`](ss3_f2_r12_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `6×6×9` / `0` | 37/37 | 37/37 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `ffa56a1326e35b7f` / `fcf9c25c287f015e` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 13$ (unconditional base for `r13_m1` $\to$ `r14_m1`) |
| [`ss3_f2_r12_m1`](ss3_f2_r12_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 37/37 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `cd52adab3529b73f` / `9fe9b762a4ec8423` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 13$ (chain-replayed `ss3_f2_r11_m0`) |
| [`ss3_f2_r11_m0`](ss3_f2_r11_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `6×6×9` / `0` | 37/37 | 37/37 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `72160f3abf58a129` / `b92818f19cb215a2` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 12$ (unconditional) |
| [`ss3_f2_r11`](ss3_f2_r11/strict_closure.json) | $\mathbb{F}_2$ / legacy `m1` | `6×6×9` / `0` | 37/37 | 37/37 | `CONDITIONAL_TREE_CLOSURE_ONLY` (`false`) | `59c345764c8c297c` / `6fe8ec9c092a9a17` | Conditional tree closure only (ungrounded legacy `m1`; superseded by `ss3_f2_r11_m0`) |
| [`kg3_f2_r14_m1`](kg3_f2_r14_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `3×9×9` / `0` | 5/5 | 85/85 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `3144e8eb7d24a8e3` / `544683ae354eaa74` | **$R_{\mathbb{F}_2}(\mathrm{kg}_3) = R_{\mathbb{Z}}(\mathrm{kg}_3) = R_{\mathbb{Z}_T}(\mathrm{kg}_3) = 15 > 14 = R_{\mathbb{Z}[1/2]}(\mathrm{kg}_3) = R_{\mathbb{Q}}(\mathrm{kg}_3)$** (chain-replayed `kg3_f2_r13_m0`) |
| [`kg3_f2_r13_m0`](kg3_f2_r13_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `3×9×9` / `0` | 5/5 | 65/65 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `c6dbfb7bd9b05d6f` / `0b82f65c2e9b2749` | $R_{\mathbb{F}_2}(\mathrm{kg}_3) \ge 14$ (unconditional base for `kg3_f2_r14_m1`) |
| [`kg3_f2_r13_m1`](kg3_f2_r13_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `3×9×9` / `0` | 5/5 | 85/85 | `CONDITIONAL_TREE_CLOSURE_ONLY` (`false`) | `3454dbde25df9c10` / `b8b6073bf8435c43` | Conditional tree closure only (ungrounded `m1`; superseded by `kg3_f2_r13_m0`) |
| [`kt4_f2_r13_m1`](kt4_f2_r13_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 63/63 | 267/267 | `GROUNDED_M1_LOWER_BOUND` (`true`) | `27b2a8d49061a827` / `f687b7d090ebd424` | **$R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 14 \implies R_{\mathbb{Z}}(\mathrm{kt}_4) \ge 14$** (depth-0, zero peeling; chain-replayed `kt4_f2_r12_m0`) |
| [`kt4_f2_r12_m0`](kt4_f2_r12_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `6×6×9` / `0` | 63/63 | 63/63 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `fe16d9dbc0243cbd` / `bb9981e67846452e` | $R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 13$ (unconditional depth-0 base for `kt4_f2_r13_m1`) |
| [`st3_pp_f3_r7_m0`](st3_pp_f3_r7_m0/strict_closure.json) | $\mathbb{F}_3$ / **`m0`** | `4×4×6` / **`2`** | 11/11 | 156/156 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `4cd1e87b8c265635` / `5cd9b53956d7b153` | $R_{\mathbb{F}_3}(\mathrm{st}_3'') \ge 8 \implies$ **$R_{\mathbb{F}_3}(\mathrm{st}_3) = R_{\mathbb{Z}[1/2]}(\mathrm{st}_3) = 10$** (unconditional) |
| [`wt3_pp_f3_r7_m0`](wt3_pp_f3_r7_m0/strict_closure.json) | $\mathbb{F}_3$ / **`m0`** | `4×4×6` / **`2`** | 11/11 | 156/156 | `UNCONDITIONAL_LOWER_BOUND` (`true`) | `8a79b7bf605e5244` / `14d8ded3584e540c` | $R_{\mathbb{F}_3}(\mathrm{wt}_3'') \ge 8 \implies$ **$R_{\mathbb{F}_3}(\mathrm{wt}_3) \ge 10, R_{\mathbb{Z}[1/2]}(\mathrm{wt}_3) \ge 10$** (unconditional) |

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

## 4. Trusted Computing Base (TCB) & Independent Replay Command

- **Pure Rust (zero Python):** tensor construction, concise reduction, verified corner peeling, automorphism orbit branching, base CNF encoding, $\mathbb{F}_2$/$\mathbb{F}_3$ symbolic contraction (`v1`–`v4`, `f3-v1`/`v2`), root stabilizer (`stab-h-v2`), SAT witness verification, tree-closure verification, and SHA-256 hashing.
- **External spawned binaries (explicitly logged in `trusted_external_binaries` inside every `strict_closure.json`):**
  - `/usr/bin/zstd` — decompression only; decompressed output is verified against mandatory `raw_lrat_sha256` and `raw_lrat_bytes`.
  - `work/bin/lrat-check-frontier` — independent LRAT proof checker, pinned via `--expected-checker-sha256 48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3`.

After downloading an external `.lrat.zst` archive bundle into `<ARCHIVE_DIR>/<TARGET>/`:

```bash
# 1. Verify archive checksums against the Git-tracked manifest
(cd "<ARCHIVE_DIR>/<TARGET>" && sha256sum -c "$(pwd)/../../certificates/2026-12-28/<TARGET>/SHA256SUMS.txt")

# 2. Build pure-Rust verifier (zero Python required)
RUSTFLAGS="-C target-cpu=native" cargo build --release --locked \
  --manifest-path crates/frontier-orch/Cargo.toml --bin frontier-orch

# 3. Independently regenerate every leaf CNF in memory and replay 100% of LRAT proofs
#    (example for ss3_f2_r14_m1 with full in-process predecessor chain replay):
./crates/frontier-orch/target/release/frontier-orch --repo-root . verify-closure \
  --run-dir "<ARCHIVE_DIR>/ss3_f2_r14_m1/run" \
  --target "ss3_f2_r14_m1" \
  --lrat-dir "<ARCHIVE_DIR>/ss3_f2_r14_m1/lrat" \
  --tmp-dir "/tmp/verify_replay_tmp" \
  --out "/tmp/verify_replay_ss3_f2_r14_m1_fresh.json" \
  --workers 16 --pin-mode off --timeout-sec 300 \
  --assume-minimal 1 --stabilizer-c0 1 \
  --expected-checker-sha256 48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3 \
  --predecessor "ss3_f2_r12_m0::<ARCHIVE_DIR>/ss3_f2_r12_m0/run::<ARCHIVE_DIR>/ss3_f2_r12_m0/lrat" \
  --predecessor "ss3_f2_r13_m1::<ARCHIVE_DIR>/ss3_f2_r13_m1/run::<ARCHIVE_DIR>/ss3_f2_r13_m1/lrat"
```
*(Always supply a fresh, non-existent `--out` path; `--assume-minimal` asserts agreement with explicit `_m0`/`_m1` suffixes and never overrides them.)*
