# tensor-rank-lower-bounds

Computational, SAT/LRAT-certified, and algebraic lower bounds (plus verified SAT rank decompositions) on structured matrix multiplication tensors over $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{Z}$, $\mathbb{Z}[1/2]$, $\mathbb{Q}$, and $\mathbb{R}$, alongside real octonion tensor rank bounds ($18 \le R_{\mathbb{R}}(T_{\mathbb{O}}) \le 24$) via the Clifford slice-peeling ladder:

$$R_{\mathbb{R}}(T_{\mathbb{O}}) \ge (8 - k) + R_{\mathbb{R}}(S_k).$$

## Certified Theorems & Ring-Separation Table (2026-12-28)

All lower bounds below are **certified via isolated Rust `frontier-orch verify-closure` + pinned external `lrat-check-frontier` & `zstd` replay** (`passed = true`, `tree_closed = true`, `lower_bound_established = true`, `failed_leaves = 0`, `missing_leaves = 0`, zero `IMP:` imports, freshly regenerated in-memory CNFs, zero Python). Lightweight verification manifests (`strict_closure.json`, `SHA256SUMS.txt`) and upper-bound witnesses are tracked in [`certificates/2026-12-28/`](certificates/2026-12-28/README.md); compressed `.lrat.zst` proof blobs (`34.6 GiB` total) and campaign journals are archived externally (see [`certificates/2026-12-28/README.md`](certificates/2026-12-28/README.md#4-archive-retrieval-provenance--trusted-computing-base-tcb)) and cryptographically bound via `SHA256SUMS.txt` and `manifest_sha256` (v2). Strict replay assumes the standard local-OS threat model: protected parent directories (enforced at runtime via `verify_protected_dir_chain`), immutable pinned external binaries (`lrat-check-frontier` and `zstd`), and the Linux kernel/filesystem.

| Tensor Family | $\mathbb{F}_2$ | $\mathbb{Z}_T$ / $\mathbb{Z}$ | $\mathbb{Z}[1/2]$ / $\mathbb{Q}$ | Certified Theorem & Ring Separation | Grounded Proof Chain (`m0` $\to$ `m1`) & `manifest_sha256` / `SHA256SUMS.txt` Prefix |
| :--- | :---: | :---: | :---: | :--- | :--- |
| **`ss3`** ($S_1 \cdot S_2$) | **`= 15`** | **`= 15`** | $\le 14$ ($\mathbb{Z}[1/2]$) | **$R_{\mathbb{F}_2} = R_{\mathbb{Z}} = R_{\mathbb{Z}_T} = 15 > 14 \ge R_{\mathbb{Z}[1/2]} \ge R_{\mathbb{Q}}$** *(strict char-2 / necessary $1/2$ separation)* | [`ss3_f2_r12_m0`](certificates/2026-12-28/ss3_f2_r12_m0/strict_closure.json) $\to$ [`ss3_f2_r13_m1`](certificates/2026-12-28/ss3_f2_r13_m1/strict_closure.json) $\to$ [`ss3_f2_r14_m1`](certificates/2026-12-28/ss3_f2_r14_m1/strict_closure.json) (`b637a1870df20e35` / `b7e7f1a72f95b871`) |
| **`sw3`** ($S \cdot W$) | **`= 15`** | **`= 15`** | $\le 14$ ($\mathbb{Z}[1/2]$) | **$R_{\mathbb{F}_2} = R_{\mathbb{Z}} = R_{\mathbb{Z}_T} = 15 > 14 \ge R_{\mathbb{Z}[1/2]} \ge R_{\mathbb{Q}}$** *(strict char-2 / necessary $1/2$ separation; $\mathrm{sw}_3 \equiv \mathrm{ss}_3 \pmod 2$)* | Same grounded chain (`ss3_f2_r12_m0` $\to$ `r13_m1` $\to$ `r14_m1`) + [`sw-333-rank14/15`](certificates/2026-12-28/witnesses/sw-333-rank14-rec-0-2-1-q.txt) |
| **`ww3`** ($W_1 \cdot W_2$) | **`= 15`** | **`= 15`** | $\le 15$ | **$R_{\mathbb{F}_2} = R_{\mathbb{Z}} = R_{\mathbb{Z}_T} = 15$** *($\mathrm{ww}_3 \equiv \mathrm{ss}_3 \pmod 2$)* | Same grounded chain (`ss3_f2_r12_m0` $\to$ `r13_m1` $\to$ `r14_m1`) + [`ww-333-rank15`](certificates/2026-12-28/witnesses/ww-333-rank15-rec-0-0-0-z.txt) |
| **`kg3`** ($K \cdot G$) | **`= 15`** | **`= 15`** | **`= 14`** ($\mathbb{Z}[1/2]$) | **$R_{\mathbb{F}_2} = R_{\mathbb{Z}} = R_{\mathbb{Z}_T} = 15 > 14 = R_{\mathbb{Z}[1/2]} = R_{\mathbb{Q}}$** *(exact separation across all rings)* | [`kg3_f2_r13_m0`](certificates/2026-12-28/kg3_f2_r13_m0/strict_closure.json) $\to$ [`kg3_f2_r14_m1`](certificates/2026-12-28/kg3_f2_r14_m1/strict_closure.json) (`8d4e0d449ec111d5` / `013f9dc8405ee540`) + Lean $\mathcal{K}_1$ |
| **`kt4`** ($K_4 \cdot T_4$) | **$\ge 14$** | **$\ge 14$** | $\le 15$ | **$R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 14 \implies R_{\mathbb{Z}}(\mathrm{kt}_4) \ge 14$** *(depth-0, zero peeling)* | [`kt4_f2_r12_m0`](certificates/2026-12-28/kt4_f2_r12_m0/strict_closure.json) $\to$ [`kt4_f2_r13_m1`](certificates/2026-12-28/kt4_f2_r13_m1/strict_closure.json) (`6cf209dd93231d77` / `f9e47d51966c5955`) |
| **`st3`** ($S \cdot T$) | `= 11` | `= 11` | **`= 10`** ($\mathbb{Z}[1/2]$) | **$R_{\mathbb{F}_3}(\mathrm{st}_3) = R_{\mathbb{Z}[1/2]}(\mathrm{st}_3) = 10 < 11 = R_{\mathbb{F}_2} = R_{\mathbb{Z}}$** *(unconditional `peel_cost=2`)* | [`st3_pp_f3_r7_m0`](certificates/2026-12-28/st3_pp_f3_r7_m0/strict_closure.json) (`de1c2039f9c8795a` / `6797269ca3ed9e5f`) + [`st-333-rank10`](certificates/2026-12-28/witnesses/st-333-rank10-rec-0-3-0-q.txt) |
| **`wt3`** ($W \cdot T$) | $\ge 10$ | $\ge 10$ | **$\ge 10$** ($\mathbb{Z}[1/2]$) | **$R_{\mathbb{F}_3}(\mathrm{wt}_3) \ge 10 \implies R_{\mathbb{Z}[1/2]}(\mathrm{wt}_3) \ge 10$** *(unconditional `peel_cost=2`)* | [`wt3_pp_f3_r7_m0`](certificates/2026-12-28/wt3_pp_f3_r7_m0/strict_closure.json) (`6ae2ae2e9bd8029f` / `fba762fb68474a6a`) |

### Formal Soundness Audit (Lean `4.36.0`) & Isolated Strict Replay

- **Lean `4.36.0` Formalization (`formal/`)**: **`138` audited theorems, `0` `sorry`**, zero external dependencies (Core Lean only), axioms strictly within `{propext, Classical.choice, Quot.sound}` (verified via [`formal/Audit.lean`](formal/Audit.lean)). Formally proves homomorphism monotonicity, rational/dyadic lifting, `assume_minimal` soundness, corner peeling, Koszul $\mathcal{K}_1$ bounds, SAT CNF & cube-splitting soundness, Sylvester contraction encodings (`f2-v2/v3/v4`, `f3-v1/v2`), and root-level stabilizer $H$ canonicalization (`stab-h-v2`).
- **Isolated Strict Replay (Rust + pinned external `zstd` & `lrat-check-frontier`, zero Python)**:
  ```bash
  RUSTFLAGS="-C target-cpu=native" cargo build --release --locked \
    --manifest-path crates/frontier-orch/Cargo.toml --bin frontier-orch
  # Example: replay ss3_f2_r14_m1 with full in-process m0 -> m1 predecessor chain,
  # explicit stabilizer policy per link, and pinned lrat-check-frontier + zstd SHA-256:
  ./crates/frontier-orch/target/release/frontier-orch --repo-root . verify-closure \
    --run-dir "<ARCHIVE_DIR>/2026-12-28__ss3_f2_r14_m1__certified/run" \
    --target ss3_f2_r14_m1 \
    --lrat-dir "<ARCHIVE_DIR>/2026-12-28__ss3_f2_r14_m1__certified/lrat" \
    --tmp-dir "work/verify_ss3_f2_r14_m1_tmp" \
    --out "work/verify_ss3_f2_r14_m1_fresh.json" \
    --workers 16 --pin-mode off --timeout-sec 300 \
    --assume-minimal 1 --stabilizer-c0 1 --require-established \
    --expected-checker-sha256 48e8991c328ba0e78697e2085209b0f449fb2cfa658d48a1e7da221f332041f3 \
    --expected-zstd-sha256 bfced8f9e4fdc1e44e7b213b616bb4c74b74c57c62792fc0ecabba266d16993c \
    --predecessor "ss3_f2_r12_m0::<ARCHIVE_DIR>/2026-12-28__ss3_f2_r12_m0__certified/run::<ARCHIVE_DIR>/2026-12-28__ss3_f2_r12_m0__certified/lrat::stab=0" \
    --predecessor "ss3_f2_r13_m1::<ARCHIVE_DIR>/2026-12-28__ss3_f2_r13_m1__certified/run::<ARCHIVE_DIR>/2026-12-28__ss3_f2_r13_m1__certified/lrat::stab=1"
  ```
  See [`certificates/2026-12-28/README.md`](certificates/2026-12-28/README.md) for all 13 manifests, checksums, and external cold-archive (NAS/Zenodo) verification instructions.

## Verified SAT Witnesses (Upper Bounds & Exact Pinning)

Every witness below is decoded and independently verified via `verify_decomposition` against the target tensor (and lifted to the full tensor whenever `peel_cost == 0`):

| Target | Core (Field, Peel) | Rank | Mathematical Significance |
|---|---|---:|---|
| [`kt4_d1_f2_r12` and `kt4_d1_f2_r12_m1`](runs/2026-12-12-frontier-validation/witnesses/witness_kt4_d1_f2_r12_m1.json) | `5×5×9` (𝔽₂, cost 1) | **12** | Exact depth-1 core rank = 12 by [Run 019](runs/2026-12-08-run019-rust-ml/kt4_d1_f2_r11_closure_verification.json) and the Run 023 witness checked against both targets. Full KT4 rank remains ≥ 13. |
| [`st3_pp_f3_r8`](runs/2026-12-10-run021-f3-r8/witnesses/witness_st3_pp_f3_r8.json) | `4×4×6` (𝔽₃, cost 2) | **8** | Exact core rank = 8; depth-2 bound `≥ 10` is sharp |
| [`wt3_pp_f3_r8`](runs/2026-12-10-run021-f3-r8/witnesses/witness_wt3_pp_f3_r8.json) | `4×4×6` (𝔽₃, cost 2) | **8** | Exact core rank = 8; depth-2 bound `≥ 10` is sharp |
| [`kk3_f2_r8`](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/kk3_f2_r8.json) | `3×3×9` (𝔽₂, cost 0) | **8** | Char-2 drop: `R_𝔽₂(kk3) = 8 < 9 = R_𝔽₃ = R_ℚ` |
| [`kt4_d2_f2_r10`](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/kt4_d2_f2_r10.json) | `4×5×8` (𝔽₂, cost 2) | **10** | Exact depth-2 core rank = 10 (bound `≥ 12` sharp) |
| [`kt4_d2_f3_r10`](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/kt4_d2_f3_r10.json) | `4×5×9` (𝔽₃, cost 2) | **10** | Depth-2 core rank `≤ 10` (rules out `d2` for `≥ 13`) |
| [`ss2_f3_r5`](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/ss2_f3_r5.json) | `3×3×4` (𝔽₃, cost 0) | **5** | Char-2 separation: `R_𝔽₃(ss2) = 5 < 6 = R_𝔽₂(ss2)` |
| [`st3_f3_r10`](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/st3_f3_r10.json) | `6×6×6` (𝔽₃, cost 0) | **10** | Exact rank `R_𝔽₃(st3) = 10 < 11 = R_𝔽₂(st3)` |
| [`uk3_f3_r10`](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/uk3_f3_r10.json) | `6×3×9` (𝔽₃, cost 0) | **10** | Char-2 separation: `R_𝔽₃(uk3) = 10 < 11 = R_𝔽₂(uk3)` |

## Frontier results from Runs 022 and 023

**SS3 over 𝔽₂.** Run 022 reports `UNSAT_LRAT` at rank 11, giving **R ≥ 12** for SS3, SW3 and WW3 over 𝔽₂ and ℤ. Their tensors agree modulo 2. The [tree audit](runs/2026-12-12-frontier-validation/results.json) reached all 37 roots, 8,825 ordinary leaves and 2,801 split coverage proofs, with zero open branches. The [published journals](runs/2026-12-12-frontier-validation/ss3) record successful LRAT checks for all 11,626 entries. This review checked tree completeness and sampled proof regeneration. Full independent replay remains outstanding. The journal lists 8,168 archived proofs and 3,458 requiring regeneration.

**KT4 over 𝔽₂.** Both runs reported SAT for the same depth-1 core. The 12-term decomposition above settles the core rank. The peeling inequality gives a lower bound for the full tensor. A core decomposition alone supplies no matching full-tensor upper bound.

**KG3 over 𝔽₂ remains open at rank 13.** Both runs address the same problem. At the [stopped checkpoints](runs/2026-12-12-frontier-validation/hosts.json), each had zero of five roots fully closed. Use [Run 023 alone for continuation](runs/2026-12-12-frontier-validation/report.md).

Run `python3 tools/check_frontier_results.py` to reconstruct both KT4 targets, check the witness, compare the three mod-2 tensors and audit the SS3 journals without a local campaign.

See [Visualis telemetry](docs/VISUALIS.md) for optional live monitoring of closure per CPU-hour during a resume.

## Certified Frontier SAT/LRAT Lower Bounds (Runs 016–020)

All refutations below are 100% cube-tree-complete and independently `lrat-check`-verified:

| Target | Core (Field, Peel) | Verified Leaves | Certified Bound | Archive |
|---|---|---:|---|---|
| `ss3_f2_r10` | `6×6×9` (𝔽₂, cost 0) | 4,429 | `R(ss3, sw3, ww3) ≥ 11` over 𝔽₂, ℤ | [Run 016](runs/2026-12-07-overnight-frontier-campaign/report.md) |
| `kg3_f2_r12` | `3×9×9` (𝔽₂, cost 0) | 22,352 | `R(kg3) ≥ 13` over 𝔽₂, ℤ | [Run 018](runs/2026-12-07-overnight-frontier-campaign-part3/report.md) |
| `st3_f3_r7` | `4×4×6` (𝔽₃, cost 2) | 1,861 | `R(st3) = 10` over 𝔽₃ (exact) | [Run 018](runs/2026-12-07-overnight-frontier-campaign-part3/report.md) |
| `kt4_d1_f2_r11` | `5×5×9` (𝔽₂, cost 1) | 8,476 | `R(kt4) ≥ 13` over 𝔽₂, ℤ | [Run 019](runs/2026-12-08-run019-rust-ml/kt4_d1_f2_r11_closure_verification.json) |
| `wt3_f3_r7` | `4×4×6` (𝔽₃, cost 2) | 2,221 | `R(wt3) ≥ 10` over 𝔽₃, ℤ | [Run 020](runs/2026-12-09-run020-wt3-f3-r7/status.json) |

## Repository Structure

```text
tensor-rank-lower-bounds/
├── LICENSE
├── README.md
├── AGENT_RULES.md               # Context, disk/inode, and operational hygiene rules
├── JULIA_PERFORMANCE_RULES.md   # Multi-process, zero-allocation, type-stability, and precision rules
├── code/                        # SAT/LRAT encoders, peeling, symmetry/orbit branching, and Clifford modules
├── crates/frontier-orch/        # Rust adaptive ML SAT/LRAT cube-and-conquer orchestrator
├── formal/                      # Lean 4 formalization of peeling and lower-bound certificates
├── paper/                       # Preprint LaTeX sources
├── tools/                       # Orchestrator bridge, independent verifiers, and healthchecks
├── env_lm/                      # Julia environment for Float64/Double64/Arblib LM sweeps & certification
├── env_sos/                     # Julia environment for JuMP/Clarabel/COSMO/SOS/SymbolicWedderburn
├── env_tssos/                   # Isolated Julia environment for TSSOS (avoids downgrading env_sos)
└── runs/                        # Archived experimental runs, reports, witnesses, and certified artifacts
```

## Octonion / Clifford Peeling Ladder Status

The initial Python prototype run is archived in [`runs/2026-12-06-octonion-clifford-lb-prototype/`](runs/2026-12-06-octonion-clifford-lb-prototype/report.md). Key findings:

- **100-digit certified upper bounds:** $R_{\mathbb{R}}(S_4) \le 15$ (residual `1.53e-100`) and $R_{\mathbb{R}}(S_5) \le 16$ (residual `3.25e-100`), capping the $k \in \{3,4,5\}$ Clifford peeling ladder at $(8-k) + R_{\mathbb{R}}(S_k) \le 19$.
- **Geometric dichotomy:**
  - $S_3$ at $r=13$ and $S_4$ at $r=14$ are degree-1 border-rank swamps ($\mathrm{res} \cdot \|\mathrm{factors}\|^3 = \mathrm{const}$), implying $\underline{R}_{\mathbb{R}}(S_3) \le 13$ and $\underline{R}_{\mathbb{R}}(S_4) \le 14$.
  - $S_5$ at $r=15$ exhibits a hard positive Euclidean distance floor (`res = 1.3858`, invariant across continuation to factor norm `77.1`), indicating $\underline{R}_{\mathbb{R}}(S_5) = R_{\mathbb{R}}(S_5) = 16$.
- **Clarification (see Erratum in archived report):** $S_4$ ($8\times 8\times 4$) and $S_3$ ($8\times 8\times 3$) are direct sums of Clifford *modules* sharing a single slice mode $W$, not 3-mode tensor direct sums ($8\times 8\times 8$ or $8\times 8\times 6$). Hence $R_{\mathbb{R}}(S_4) \le 15 < 8+8$ and $\underline{R}_{\mathbb{R}}(S_3) \le 13 < 7+7$ are strict compressions of shared-slice module sums, not counterexamples to Strassen's 3-mode tensor direct-sum conjecture.
