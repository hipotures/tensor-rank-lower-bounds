# tensor-rank-lower-bounds

Computational, SAT/LRAT-certified, and algebraic lower bounds (plus verified SAT rank decompositions) on structured matrix multiplication tensors over $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{Z}$, and $\mathbb{R}$, alongside real octonion tensor rank bounds ($18 \le R_{\mathbb{R}}(T_{\mathbb{O}}) \le 24$) via the Clifford slice-peeling ladder:

$$R_{\mathbb{R}}(T_{\mathbb{O}}) \ge (8 - k) + R_{\mathbb{R}}(S_k).$$

## Verified SAT Witnesses (Upper Bounds & Exact Pinning)

Every witness below is decoded and independently verified via `verify_decomposition` against the target tensor (and lifted to the full tensor whenever `peel_cost == 0`):

| Target | Core (Field, Peel) | Rank | Mathematical Significance | Witness |
|---|---|---:|---|---|
| `st3_pp_f3_r8` | `4×4×6` (𝔽₃, cost 2) | **8** | Exact core rank = 8; depth-2 bound `≥ 10` is sharp | [Run 021 · 4.5s](runs/2026-12-10-run021-f3-r8/witnesses/witness_st3_pp_f3_r8.json) |
| `wt3_pp_f3_r8` | `4×4×6` (𝔽₃, cost 2) | **8** | Exact core rank = 8; depth-2 bound `≥ 10` is sharp | [Run 021 · 4.9s](runs/2026-12-10-run021-f3-r8/witnesses/witness_wt3_pp_f3_r8.json) |
| `kk3_f2_r8` | `3×3×9` (𝔽₂, cost 0) | **8** | Char-2 drop: `R_𝔽₂(kk3) = 8 < 9 = R_𝔽₃ = R_ℚ` | [Run 006 · JSON](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/kk3_f2_r8.json) |
| `kt4_d2_f2_r10` | `4×5×8` (𝔽₂, cost 2) | **10** | Exact depth-2 core rank = 10 (bound `≥ 12` sharp) | [CaDiCaL · JSON](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/kt4_d2_f2_r10.json) |
| `kt4_d2_f3_r10` | `4×5×9` (𝔽₃, cost 2) | **10** | Depth-2 core rank `≤ 10` (rules out `d2` for `≥ 13`) | [Run 009 · JSON](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/kt4_d2_f3_r10.json) |
| `ss2_f3_r5` | `3×3×4` (𝔽₃, cost 0) | **5** | Char-2 separation: `R_𝔽₃(ss2) = 5 < 6 = R_𝔽₂(ss2)` | [CaDiCaL · JSON](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/ss2_f3_r5.json) |
| `st3_f3_r10` | `6×6×6` (𝔽₃, cost 0) | **10** | Exact rank `R_𝔽₃(st3) = 10 < 11 = R_𝔽₂(st3)` | [mod 3 · JSON](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/st3_f3_r10.json) |
| `uk3_f3_r10` | `6×3×9` (𝔽₃, cost 0) | **10** | Char-2 separation: `R_𝔽₃(uk3) = 10 < 11 = R_𝔽₂(uk3)` | [mod 3 · JSON](runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses/uk3_f3_r10.json) |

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
├── tools/                       # Orchestrator bridge, independent verifiers, dashboard, and healthchecks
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
