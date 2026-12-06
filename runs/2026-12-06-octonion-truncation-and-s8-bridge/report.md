# Run 004: Truncation Audit of Existing $T_{\mathbb{O}}$ Schemes (`r=24,25,26`) & Golden $S_5 \to S_8$ Bridge

- **Date (UTC):** `2026-12-06`
- **Run Directory:** `runs/2026-12-06-octonion-truncation-and-s8-bridge/`
- **Engine:** Julia `1.13.4` (`env_lm`), 16 independent OS worker processes (`OPENBLAS_NUM_THREADS=1`, `BLAS.set_num_threads(1)`).
- **Total Wall-Clock Runtime:** `~4.5 min` (Part A & B1 `< 10s`, Part B2 `17s`, Part B3 `3m46s`).
- **Healthcheck (`tools/healthcheck.sh`):** `HEALTH: OK` (worker shards archived via `tools/cleanup_scratch.sh`).

---

## Executive Summary

1. **Part A — Exact 3-Mode Truncation Audit (`r=24, 25, 26`):**
   - Slicing our own existing `T_O` schemes (`oct_r26_zt.scheme.txt`, `octonion_r25_z12_nnz291.txt`, `oct_r24_s3_krawczyk.cert.txt`) across all 3 modes (valid by octonion triality, verified to `< 1e-14`) **matches** three of our Run 001–003 bounds with exact discrete schemes:
     - `S_3`: `14` (**matched** by `r=26 Z_T` mode `W` and `r=25 Z[1/2]` mode `U`).
     - `S_4`: `15` (**matched** by `r=25 Z[1/2]` mode `U` — yielding an explicit exact $\mathbb{Z}[1/2]$ rank-15 proof for $S_4$!).
     - `S_6`: `20` (**matched** by `r=26 Z_T` mode `W` — yielding an explicit exact $Z_T$ rank-20 proof for $S_6$!).
   - Only **`S_5 (r=16)`** (exact $\mathbb{Q}(\sqrt{5})$ 5-cube/dodecahedron, beating `18` by 2) and **`S_7 (r=22)`** (beating `23` by 1) are **genuinely lower** than all truncations of `r=24, 25, 26`.
2. **Part B1 — Existing `r = 24` ($S_3$-Krawczyk) Polytope Audit:**
   - All 3 modes have `24` distinct lines, `0` collinear/orthogonal/coplanar triples, `57` distinct `|cos|`, and **`|Aut| = 6`** (only the imposed $S_3$ subgroup) with `0–2.2%` near small rationals — a generic irrational point on the smooth 8D $S_3$ manifold.
3. **Part B2 — Frozen Golden `S_5 (r=16)` Exact Extension (`16+8=24` vs `16+7=23`):**
   - **`Frozen Golden S_5 + 8 (r = 24)` SUCCEEDS DIRECTLY:** `13/400` exact hits (`3/200` unreg, `10/200` homotopy; `res = 2.72e-15`, `D64 = 2.93e-31`, **`BF = 7.98e-115`**, `|x| = 13.02`) in `6.7s`.
   - Structurally, it is vastly cleaner than `r24_S3`: `98` exact orthogonal pairs in both `U` and `V`, `32` distinct cosines in `U, V`, a $\mathbb{Z}_2$ norm pairing on the 8 new terms, and only **4 nonzero Walsh-Hadamard characters** of `C = W[6:8, 1:16]` on the 5-cube (`{1,3}, {2,3}, {1,3,4}, {2,3,4}`). However, the 4 WH vectors' pairwise cosines (`0.0055, 0.4926, -0.4366, -0.8348`) are generic irrational on a continuous extension family rather than snapping directly to $\mathbb{Q}(\sqrt{5})$.
   - **`Frozen Golden S_5 + 7 (r = 23)` FAILS:** `0/400` hits, stalling at `res = 1.4338` (a `√2`-type wall).
4. **Part B3 — Unfrozen `S_8` Probes at `r = 24` and `r = 23`:**
   - **Unfrozen `r = 24`:** `160/200` exact hits (`80/100` unreg, `80/100` hom; `16.5s`, `BF = 1.94e-107`), relaxing the frozen structure while retaining `96` orthogonal pairs in `U, V`.
   - **`S_8` at `r = 23` (`300` starts across 3 seeding strategies in `61.9s`):** **`0/300` exact hits** (`0/100` Golden `S_5+7`, `0/100` certified `S_7+1`, `0/100` fresh random). All top 3 endpoints under `+1500` continuation exhibit exact degree-1 border-rank swamp scaling (`res * norm^3 = 390 -> 383`, `882 -> 882`, `580 -> 579`), strictly classified as **`[BORDER-RANK SWAMP]`** ($\underline{R}_{\mathbb{R}}(T_{\mathbb{O}}) \le 23$, no real rank-23 decomposition found).
5. **Go / No-Go Verdict:** **CLOSE THE CONTINUOUS OCTONION TRACK CLEANLY** and **PIVOT THE REPOSITORY TO DISCRETE / SAT / DRAT LOWER BOUNDS** (where machine-checkable exact lower-bound proofs are achievable).

---

## 1. Part A: Exact 3-Mode Truncation Audit of `r = 24, 25, 26`

Script: [audit_truncations.jl](audit_truncations.jl) | Outputs: [results/part_a_truncation_and_b1_r24_audit.json](results/part_a_truncation_and_b1_r24_audit.json), [results/part_a_matched_or_beaten_truncations.json](results/part_a_matched_or_beaten_truncations.json)

All three downloaded schemes ([inputs/oct_r26_zt.scheme.txt](inputs/oct_r26_zt.scheme.txt), [inputs/octonion_r25_z12_nnz291.txt](inputs/octonion_r25_z12_nnz291.txt), [inputs/oct_r24_s3_krawczyk.cert.txt](inputs/oct_r24_s3_krawczyk.cert.txt) polished inside its certified $2^{-22}$ box by `||x* - x0||_inf = 7.74e-9`) passed zero-trust octonion verification (`norm_mul_err <= 5.33e-15`, 3-mode Clifford alternativity `<= 9.47e-15`).

### Exact Maximum-Killed Truncation Table (`k = 3..7`, `d = 8 - k`)

| Target $S_k$ (`d`) | `r=26 (Z_T)` Best (`W/U/V`) | `r=25 (Z[1/2])` Best (`W/U/V`) | `r=24 (S_3, R)` Best (`W/U/V`) | Best Truncation | Runs 001–003 | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`S_3`** (`d=5`) | **`14`** (`14/16/16`) | **`14`** (`15/14/15`) | `17` (`17/17/17`) | `14` | `14` | **`[MATCHED BY TRUNCATION]`** |
| **`S_4`** (`d=4`) | `16` (`16/19/19`) | **`15`** (`18/15/18`) | `18` (`18/18/18`) | `15` | `15` | **`[MATCHED BY TRUNCATION]`** |
| **`S_5`** (`d=3`) | `18` (`18/21/21`) | `19` (`20/19/20`) | `21` (`21/21/21`) | `18` | **`16`** ($\mathbb{Q}(\sqrt{5})$) | **`[GENUINELY LOWER]`** (`-2`) |
| **`S_6`** (`d=2`) | **`20`** (`20/23/23`) | `21` (`22/21/22`) | `22` (`22/22/22`) | `20` | `20` | **`[MATCHED BY TRUNCATION]`** |
| **`S_7`** (`d=1`) | `24` (`24/25/25`) | `23` (`23/23/23`) | `23` (`23/23/23`) | `23` | **`22`** (`94`-dig) | **`[GENUINELY LOWER]`** (`-1`) |

Every winning truncated subscheme verified reconstruction residual `< 1e-12` and induced Clifford relations `< 1e-12`; all matched `Z[1/2]`/`Z_T` subschemes (`S_3` at `14`, `S_4` at `15` over `Z[1/2]`, `S_6` at `20` over `Z_T`) are saved in [results/part_a_matched_or_beaten_truncations.json](results/part_a_matched_or_beaten_truncations.json).

---

## 2. Part B1: Polytope & Algebraic Audit of Existing `r = 24` ($S_3$-Krawczyk)

| Mode | Distinct Lines (Collinear) | Distinct `|cos|` (4dp) | Orthog / Coplanar | Exact `|Aut|` (Buckets) | `cos^2` Near Rational (`d <= 24`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`r24_W`** | `24` (`0`) | `57` | `0 / 0` | **`6`** (`6`) | `0.0%` |
| **`r24_U`** | `24` (`0`) | `57` | `0 / 0` | **`6`** (`6`) | `0.0%` |
| **`r24_V`** | `24` (`0`) | `57` | `0 / 0` | **`6`** (`6`) | `2.2%` |

**Verdict:** The certified `r = 24` $S_3$-Krawczyk solution has no hidden higher polytope symmetry or simple rational/quadratic alignment beyond its imposed $S_3$ group (`|Aut| = 6`, `6` orbit buckets).

---

## 3. Part B2: Frozen Golden `S_5 (r=16)` Exact Extension (`16+8` and `16+7`)

Script: [run_part_b2_frozen_s5.jl](run_part_b2_frozen_s5.jl) | Output: [results/part_b2_frozen_s5.json](results/part_b2_frozen_s5.json)

| Ansatz | Effective Free Vars (`192` eqs) | Exact Hits (Unreg / Hom `/200`) | Best FP64 Res (`|x|`) | Median Res (Unreg / Hom) | `Double64` / `BigFloat` | Wall Time |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`Frozen S_5 + 8 (r=24)`** | `184` (`48` in `C` + `8` terms) | **`3 / 10`** (`13/400`) | **`2.72e-15`** (`11.20`) | `0.3139` / `0.2319` | `2.93e-31` / **`7.98e-115`** | `6.7s` |
| **`Frozen S_5 + 7 (r=23)`** | `167` (`48` in `C` + `7` terms) | `0 / 0` | `1.4338` (`513.3`) | `1.5557` / `1.5457` | — | `6.5s` |

**Structure of `Frozen Golden S_5 + 8 (r=24)`:**
- **Yes — Golden `S_5 (r=16)` embeds directly inside exact real `r = 24` decompositions of $T_{\mathbb{O}}$!**
- On `9/10` top hits, `C = W[6:8, 1:16]` has only **4 nonzero Walsh-Hadamard characters** on the 5-cube (`{1,3}, {2,3}, {1,3,4}, {2,3,4}`) with a $\mathbb{Z}_2$ pairing (`||c_hat|| ∈ {1.144505, 0.788913}`), the 8 new terms come in 4 equal-norm pairs, and the full `r = 24` scheme has **`98` orthogonal pairs** and only **`32` distinct cosines** in both `U` and `V` (vs `0` orthogonal pairs and `57` distinct cosines in `r24_S3`).
- However, the 4 WH vectors' pairwise cosines (`0.0055, 0.4926, -0.4366, -0.8348`) are generic irrational on a continuous extension family (Hit 3 had a different `||C|| = 7.980` vs `7.863`), so no immediate closed-form $\mathbb{Q}(\sqrt{5})$ extension popped out without further symmetry constraints.

---

## 4. Part B3: Unfrozen `S_8` Probes at `r = 24` and `r = 23`

Script: [run_part_b3_s8_probes.jl](run_part_b3_s8_probes.jl) | Output: [results/part_b3_s8_r24_r23.json](results/part_b3_s8_r24_r23.json)

### 4.1 Unfrozen `S_8 (r = 24)` (`200` warm-starts from Part B2)
- **`160/200` exact hits** (`80/100` unreg, `80/100` homotopy, `16.5s` = `12.09 starts/s`), polished to `D64 = 1.70e-30` $\to$ **`BF = 1.94e-107`** (`|x| = 13.03`).
- Unfreezing relaxes the frozen `S_5` structure (`distinct|cos| = 94 (W), 81 (U), 81 (V)`), still retaining `96` orthogonal pairs in `U, V`, confirming a wide smooth `r = 24` manifold around Golden `S_5 + 8`.

### 4.2 Focused `S_8 (r = 23)` (`300` starts across 3 strategies in `61.9s` + `+1500` continuation)

| Seeding Strategy (`100` starts each) | Exact Hits | Min Residual | Median Residual |
| :--- | :---: | :---: | :---: |
| (a) `warm_golden_s5_plus7` (unfrozen) | `0 / 100` | `1.7684e-03` | `0.4314` |
| (b) `warm_s7_r22_plus1` (unfrozen) | `0 / 100` | `1.5382e-03` | `0.0633` |
| (c) `fresh_random` | `0 / 100` | `1.3981e-03` | `0.6122` |

**`+1500` Unregularized Continuation on Top 3 Endpoints of `S_8 (r = 23)`:**

| Endpoint | Strategy / Regime | `+0 -> +1500 it` Residual | `+0 -> +1500 it` Norm | `res * norm^3` | Diagnosis |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `top-1` | `fresh_random` / `homotopy` | `1.398e-03 -> 2.030e-04` | `65.3 -> 123.6` | **`390 -> 383`** | Exact degree-1 swamp |
| `top-2` | `warm_s7_r22_plus1` / `homotopy` | `1.538e-03 -> 2.498e-04` | `83.1 -> 152.3` | **`882 -> 882`** | Exact degree-1 swamp |
| `top-3` | `warm_s7_r22_plus1` / `homotopy` | `1.600e-03 -> 2.346e-04` | `71.3 -> 135.2` | **`580 -> 579`** | Exact degree-1 swamp |

**Strict Classification for `S_8 (r = 23)`:** **`[BORDER-RANK SWAMP]`** ($\underline{R}_{\mathbb{R}}(T_{\mathbb{O}}) \le 23$; `0/300` exact real hits, consistent with $R_{\mathbb{R}}(T_{\mathbb{O}}) = 24$).

---

## 5. Strategic Go / No-Go Recommendation

**RECOMMENDATION: CLOSE THE CONTINUOUS OCTONION TRACK CLEANLY AND PIVOT TO DISCRETE / SAT / DRAT LOWER BOUNDS.**

- **Why close the continuous octonion track now:**
  1. **Lower-bound avenues exhausted at current scale:** Complex border-rank peeling is provably capped at `19` across all $k \le 7$ (Run 003 Track A); full `S_8 (r=23)` is itself a real degree-1 border-rank swamp ($\underline{R}_{\mathbb{R}}(T_{\mathbb{O}}) \le 23$, so no real or complex Zariski-closed invariant can separate `23` from `24`); and black-box real SOS/SDP on the strictly real `√2` floors (`S_5 r=15`, `S_6 r=17`, `S_7 r=19`) is computationally intractable ($O(n^6)$ at $n \ge 38$ variables).
  2. **Upper-bound side already complete for practical purposes:** $R_{\mathbb{R}}(T_{\mathbb{O}}) \le 24$ is already rigorously Krawczyk-certified (`oct_r24_s3_krawczyk.cert.txt`), `r = 23` survived 300 multi-strategy starts as a border-rank swamp, and we additionally extracted a clean zero-error exact $\mathbb{Q}(\sqrt{5})$ proof of $R_{\mathbb{R}}(S_5) \le 16$ (and exact $\mathbb{Z}[1/2]$ / $Z_T$ truncations matching `S_4 r=15` and `S_6 r=20`).
- **Why pivot to SAT / DRAT discrete lower bounds:** Discrete finite-field ($\mathbb{F}_2$, $\mathbb{F}_3$) and ternary ($Z_T = \{-1, 0, +1\}$) tensor rank lower bounds (e.g., small matrix multiplication, quaternion/octonion $Z_T$ or $\mathbb{F}_2$ rank) are directly amenable to symmetry-breaking SAT encodings with **machine-checkable DRAT unsatisfiability proofs** — playing directly to the strengths of our 16-core / 128 GB VM.
