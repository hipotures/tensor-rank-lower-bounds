# Certified LRAT Closure Manifests & Witnesses (`2026-12-28`)

This directory stores the lightweight cryptographic verification artifacts (`strict_closure.json` and `SHA256SUMS.txt`) for all **13** pure-Rust SAT/LRAT lower-bound certificates produced on `2026-12-28`, together with the verified upper-bound decomposition witnesses ([witnesses/](witnesses/)) establishing exact ranks and characteristic-2 / necessary-denominator-$1/2$ ring separations.

> **External Cold-Archive Hosting:** Compressed `.lrat.zst` proof bundles (`~36 GiB` total across the 13 targets) are excluded from Git and hosted in external cold archival storage (NAS / Zenodo). Every proof file in an external bundle is cryptographically bound to this repository via its SHA-256 entry in `<target>/SHA256SUMS.txt` and its full replay verdict in `<target>/strict_closure.json` (`passed: true`, `failed_leaves: 0`, `missing_leaves: 0`).

## 1. Certified Closure Manifests (`13/13` Strict-Closure PASS)

All 13 targets below passed **100% pure-Rust `frontier-orch verify-closure`** with freshly regenerated CNFs (`f2-contraction-tight-v4` / `f3-contraction-tight-v2` + `stab-h-v2` where applicable), frozen `m0`/`m1` obligations, zero `IMP:` imports, and 100% leaf + split-refutation replay via `lrat-check-frontier` (`SHA-256: 48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3`):

| Target | Field / Mode | Core Dims / Peel | Roots | Verified Leaves | `SHA256SUMS.txt` Prefix | Implied Lower Bound & Grounding |
| :--- | :---: | :---: | ---: | ---: | :--- | :--- |
| [`ss3_f2_r14_m1`](ss3_f2_r14_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 337/337 | `97879e5f01d3ad2d` | **$R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) = R_{\mathbb{Z}} = R_{\mathbb{Z}_T} = 15$** (grounded by `ss3_f2_r13_m1`) |
| [`ss3_f2_r13_m1`](ss3_f2_r13_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 37/37 | `4945a4c516a5f347` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 14$ (grounded by `ss3_f2_r12_m0`) |
| [`ss3_f2_r12_m0`](ss3_f2_r12_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `6×6×9` / `0` | 37/37 | 37/37 | `77f44b3b2dd0cf95` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 13$ (unconditional base for `r13_m1` $\to$ `r14_m1`) |
| [`ss3_f2_r12_m1`](ss3_f2_r12_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 37/37 | `776a3e891a38aa52` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 13$ (cross-check grounded by `ss3_f2_r11_m0`) |
| [`ss3_f2_r11_m0`](ss3_f2_r11_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `6×6×9` / `0` | 37/37 | 37/37 | `bedf86c3ba8755e6` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 12$ (unconditional) |
| [`ss3_f2_r11`](ss3_f2_r11/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 37/37 | 37/37 | `5c7e7b9985f55529` | $R_{\mathbb{F}_2}(\mathrm{ss}_3,\mathrm{sw}_3,\mathrm{ww}_3) \ge 12$ |
| [`kg3_f2_r14_m1`](kg3_f2_r14_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `3×9×9` / `0` | 5/5 | 85/85 | `3cf72a7d96fe485b` | **$R_{\mathbb{F}_2}(\mathrm{kg}_3) = R_{\mathbb{Z}}(\mathrm{kg}_3) = R_{\mathbb{Z}_T}(\mathrm{kg}_3) = 15 > 14 = R_{\mathbb{Z}[1/2]}(\mathrm{kg}_3) = R_{\mathbb{Q}}(\mathrm{kg}_3)$** (grounded by `kg3_f2_r13_m0`) |
| [`kg3_f2_r13_m1`](kg3_f2_r13_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `3×9×9` / `0` | 5/5 | 85/85 | `58e66dc2ab525a94` | $R_{\mathbb{F}_2}(\mathrm{kg}_3) \ge 14$ |
| [`kg3_f2_r13_m0`](kg3_f2_r13_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `3×9×9` / `0` | 5/5 | 65/65 | `151cc90b07077542` | $R_{\mathbb{F}_2}(\mathrm{kg}_3) \ge 14$ (unconditional base for `kg3_f2_r14_m1`) |
| [`kt4_f2_r13_m1`](kt4_f2_r13_m1/strict_closure.json) | $\mathbb{F}_2$ / `m1` | `6×6×9` / `0` | 63/63 | 267/267 | `19a55f2a73ea8253` | **$R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 14 \implies R_{\mathbb{Z}}(\mathrm{kt}_4) \ge 14$** (depth-0, zero peeling; grounded by `kt4_f2_r12_m0`) |
| [`kt4_f2_r12_m0`](kt4_f2_r12_m0/strict_closure.json) | $\mathbb{F}_2$ / **`m0`** | `6×6×9` / `0` | 63/63 | 63/63 | `c117688b28986541` | $R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 13$ (unconditional depth-0 base for `kt4_f2_r13_m1`) |
| [`st3_pp_f3_r7_m0`](st3_pp_f3_r7_m0/strict_closure.json) | $\mathbb{F}_3$ / **`m0`** | `4×4×6` / **`2`** | 11/11 | 156/156 | `d8d6bc59be83c292` | $R_{\mathbb{F}_3}(\mathrm{st}_3'') \ge 8 \implies$ **$R_{\mathbb{F}_3}(\mathrm{st}_3) = R_{\mathbb{Z}[1/2]}(\mathrm{st}_3) = 10$** (unconditional) |
| [`wt3_pp_f3_r7_m0`](wt3_pp_f3_r7_m0/strict_closure.json) | $\mathbb{F}_3$ / **`m0`** | `4×4×6` / **`2`** | 11/11 | 156/156 | `4a7080810ba3a220` | $R_{\mathbb{F}_3}(\mathrm{wt}_3'') \ge 8 \implies$ **$R_{\mathbb{F}_3}(\mathrm{wt}_3) \ge 10, R_{\mathbb{Z}[1/2]}(\mathrm{wt}_3) \ge 10$** (unconditional) |

## 2. Grounding Dependency Chains (`m0` $\to$ `m1`)

Every `assume_minimal = true` (`m1`) proof is strictly grounded by an unconditionally certified (`m0`) predecessor at rank $r - 1$:

- `ss3_f2_r12_m0` (`m0`, $\ge 13$) $\longrightarrow$ `ss3_f2_r13_m1` (`m1`, $\ge 14$) $\longrightarrow$ `ss3_f2_r14_m1` (`m1`, $\ge 15$)
- `kg3_f2_r13_m0` (`m0`, $\ge 14$) $\longrightarrow$ `kg3_f2_r14_m1` (`m1`, $\ge 15$)
- `kt4_f2_r12_m0` (`m0`, $\ge 13$) $\longrightarrow$ `kt4_f2_r13_m1` (`m1`, $\ge 14$)
- `st3_pp_f3_r7_m0` (`m0`, `peel_cost=2`, $\ge 10$) and `wt3_pp_f3_r7_m0` (`m0`, `peel_cost=2`, $\ge 10$) are unconditional.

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

## 4. Independent Pure-Rust Replay Command

After downloading an external `.lrat.zst` archive bundle into `<ARCHIVE_DIR>/<TARGET>/`:

```bash
# 1. Verify archive checksums against the Git-tracked manifest
(cd "<ARCHIVE_DIR>/<TARGET>" && sha256sum -c "$(pwd)/../../certificates/2026-12-28/<TARGET>/SHA256SUMS.txt")

# 2. Build pure-Rust verifier (zero Python required)
RUSTFLAGS="-C target-cpu=native" cargo build --release --locked \
  --manifest-path crates/frontier-orch/Cargo.toml --bin frontier-orch

# 3. Independently regenerate every leaf CNF and replay 100% of LRAT proofs
./crates/frontier-orch/target/release/frontier-orch --repo-root . verify-closure \
  --run-dir "<ARCHIVE_DIR>/<TARGET>/run" \
  --target "<TARGET>" \
  --lrat-dir "<ARCHIVE_DIR>/<TARGET>/lrat" \
  --tmp-dir "work/verify_replay_<TARGET>" \
  --out "work/verify_replay_<TARGET>/strict_closure.json" \
  --workers 16 --pin-mode off --timeout-sec 300 --assume-minimal 1
```
*(Use `--assume-minimal 0` for `*_m0` targets.)*
