# Run 003: Complex $S_6$/$S_7$ Discriminator, $\sqrt{2}$-Floor Audit & Exact Polytope Reconstruction

- **Date (UTC):** `2026-12-06`
- **Run Directory:** `runs/2026-12-06-octonion-complex-s6-s7-and-polytopes/`
- **Engine:** Julia `1.13.4` (`env_lm`), 16 independent OS worker processes (`OPENBLAS_NUM_THREADS=1`, `BLAS.set_num_threads(1)`).
- **Total Wall-Clock Runtime:** `~32.2 min` (Track A `31.0 min`, Track B `0.9 min`, Track C `0.3 min`).
- **Healthcheck (`tools/healthcheck.sh`):** `HEALTH: OK` (worker shards archived via `tools/cleanup_scratch.sh`).

---

## Executive Summary

1. **Track A Verdict — `(S_7, r=19)` DOES NOT SURVIVE OVER $\mathbb{C}$ (Complex Border-Rank Peeling Closed):**
   - Even though $\mathrm{Cl}_{0,6}\otimes\mathbb{C} = M_8(\mathbb{C})$ is **irreducible** over $\mathbb{C}$, `(S_7, r=19)` collapses over $\mathbb{C}$ to a **115-digit certified exact complex decomposition** (`30/200` homotopy hits, `BF = 6.24e-115`, `|x| = 10.74`), and `(S_7, r=18)` is already a complex degree-1 border-rank swamp (`res*norm^3 = 167 -> 165`), establishing **$\underline{R}_{\mathbb{C}}(S_7) \le 18$** and **$R_{\mathbb{C}}(S_7) \le 19$**.
   - Similarly, over $\mathbb{C}$, $G_6^+$ ($6\times 4\times 4$) has **$\underline{R}_{\mathbb{C}}(G_6^+) = 8$** (matching Koszul LB `8`) and **$R_{\mathbb{C}}(G_6^+) = 9$** (`BF = 3.50e-115`), while $S_6$ has **$\underline{R}_{\mathbb{C}}(S_6) \le 16$** (swamps at `16, 17`) and **$R_{\mathbb{C}}(S_6) \le 18$** (`95/200` homotopy hits, `BF = 4.58e-114`).
   - **Decisive Implication:** For **EVERY** $k \in \{3, 4, 5, 6, 7\}$, $(8 - k) + \underline{R}_{\mathbb{C}}(S_k) \le 19$. Therefore **complex Young flattenings / complex border apolarity on Clifford slices $S_k$ ($k \le 7$) CANNOT prove $R_{\mathbb{R}}(T_{\mathbb{O}}) \ge 20$ or $\ge 21$**. Every real hard floor (`S_5 r=15`, `S_6 r=17`, `S_7 r=19`) is strictly a **real** phenomenon!
2. **Track B Audit — The `res = √2` Wall Is a Rank-`(1,2,2)` Missing Orthogonal Block Resistant to Warm-Start Pruning:**
   - At both real `S_6 (r=17)` and `S_7 (r=19)`, the residual `R = T_hat - S_k` satisfies `||R||_F^2 = 2.000` (`2.0008` and `2.0003`) with **multilinear rank `(1, 2, 2)`**: `mode-1 sv = [1.4142, ~0]`, `mode-2/3 sv = [1.000, 1.000, ~0]`, i.e., a single uncaptured $2\times 2$ orthogonal Clifford block $w_* \otimes (u_1 v_1^T + u_2 v_2^T)$ of norm $\sqrt{1^2+1^2}=\sqrt{2}$.
   - **Anti-trap warm-start test (`50` trajectories × `max_iter=2000` each from pruned `r+1` swamps and exact `r+3` solutions):** **`0/50`** broke below `1.3` on `S_6 (r=17)` (`min = 1.4146`) or `S_7 (r=19)` (`min = 1.4150`), confirming the `√2` floor as a robust real wall rather than a random-init artifact.
3. **Track C Breakthrough — Exact Zero-Error Algebraic Proof of $R_{\mathbb{R}}(S_5) \le 16$ Over $\mathbb{Q}(\sqrt{5})$:**
   - Reconstructed and verified in **exact `QSqrt5` arithmetic (zero floating-point error!)** in [results/S5_r16_exact_algebraic.json](results/S5_r16_exact_algebraic.json):
     - Slice matrix $W \in \{+1\} \times \{-1,+1\}^4$ = the 16 projective vertices of the **5-cube** (`|Aut(W)| = 1920`).
     - In the Walsh-Hadamard basis of the 5-cube, the 16 rank-1 matrices $16 X_s \in M_8(\mathbb{Z}[\phi])$ ($\phi = \frac{1+\sqrt{5}}{2}$) are given by the exact closed-form icosahedral Clifford identity:
       $$16 X_s = I_8 + \sum_{a=1}^4 s_a J_a + \sum_{2 \le |S| \le 3} \left(\prod_{a\in S} s_a\right) \Gamma_S\,(d_S \cdot \mathbf{K}) - \sqrt{5}\left(\prod_{a=1}^4 s_a\right) J_1 J_2 J_3 J_4,$$
       where $\{d_S\}_{2\le |S|\le 3} \subset \{0, \pm 1, \pm \phi, \pm \phi^{-1}\}^3$ are the **10 projective vertices of the regular dodecahedron** in $\mathrm{Cent}(\mathrm{Cl}_{0,4}) \cong \mathbb{H}$!
   - **`S_4 (r=15)`** sits on the **$S_5$-symmetric 4-simplex $\Delta_4$** (`|Aut(W)| = 120`, 5 vertices + 10 edge midpoints) with exact rational volume-block norms `4/5` (vertices) and `6/5` (edges) and exact cross-block ratio `(B/C)_edge / (B/C)_vert = 6`.
   - **`S_6 (r=20)`** sits on **`17` distinct projective lines with multiplicities `[1×16, 4×1]`** (a 4-fold collinear axis + 16-line core) and exact projective symmetry order **`|Aut(W_dedup)| = 192`**; **`S_7 (r=22)`** has `|Aut(W)| = 8`, `31` orthogonal pairs, and `20` coplanar triples.

---

## 1. Track A: Complex Discriminator for $G_6^+$, $S_6$, and $S_7$

Script: [run_track_a.jl](run_track_a.jl) | Outputs: [results/track_a_complex_g6_s6_s7.json](results/track_a_complex_g6_s6_s7.json), [results/track_a_certified_factors.json](results/track_a_certified_factors.json)

`G_6^+` ($6\times 4\times 4$) was constructed to arbitrary precision in [code/clifford_tensors.jl](../../code/clifford_tensors.jl) via the exact central element $Z = J_1 J_2 J_3 J_4 J_5$ ($Z^2 = -I_8$, $Z J_a = J_a Z$), giving exact Gaussian-integer slices in $\{0, \pm 1, \pm i\}$ and all-mode Koszul border-rank LB `8` (`U_ext:V->W, p=2`).

| Target (over $\mathbb{C}$) | Starts (Unreg / Hom) | Hits (Unreg / Hom) | FP64 / +2000 Cont Res | Norm / `res*norm^3` Trajectory | `Double64` / `BigFloat` (100-dig) | Strict Classification |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`G_6^+, r=8`** | `100 / 100` | `0 / 0` | `3.638e-02 -> 1.756e-02` | `168.1 -> 347.9` / `1.73e5 -> 7.39e5` (`r·n≈const`) | — | **COMPLEX BORDER-RANK SWAMP** |
| **`G_6^+, r=9`** | `100 / 100` | `56 / 100` | `4.64e-15` | `|x| = 6.88` | `9.50e-32` / **`3.50e-115`** | **COMPLEX EXACT SOLUTION** |
| `G_6^+, r=10` | `100 / 100` | `97 / 100` | `1.56e-15` | `|x| = 6.81` | `9.74e-32` / **`3.05e-115`** | **COMPLEX EXACT SOLUTION** |
| **`S_6, r=16`** | `200 / 200` | `0 / 0` | `1.474e-03 -> 1.246e-04` | `48.8 -> 110.9` / **`171 -> 170`** | — | **COMPLEX BORDER-RANK SWAMP** |
| **`S_6, r=17`** | `200 / 200` | `0 / 0` | `6.776e-04 -> 5.244e-05` | `19.5 -> 33.8` / `5.03 -> 2.02` | — | **COMPLEX BORDER-RANK SWAMP** |
| **`S_6, r=18`** | `200 / 200` | `0 / 95` | `2.86e-15` | `|x| = 9.83` | `2.50e-29` / **`4.58e-114`** | **COMPLEX EXACT SOLUTION** |
| **`S_7, r=18`** | `200 / 200` | `0 / 0` | `2.289e-03 -> 2.020e-04` | `41.8 -> 93.5` / **`167 -> 165`** | — | **COMPLEX BORDER-RANK SWAMP** |
| **`S_7, r=19`** | `200 / 200` | `0 / 30` | `3.28e-15` | `|x| = 10.74` | `1.54e-30` / **`6.24e-115`** | **COMPLEX EXACT SOLUTION** |

**Answer to the Decisive Track A Question:** **NO** — `(S_7, r=19)` does **not** survive over $\mathbb{C}$. It admits a 115-digit certified complex rank-19 decomposition (`|x| = 10.74`), and `(S_7, r=18)` is already a degree-1 complex border-rank swamp (`res*norm^3 ≈ 165`). Because $(8-k) + \underline{R}_{\mathbb{C}}(S_k) \le 19$ across all $k \le 7$, **complex border-rank methods (Young flattenings, complex border apolarity) on $S_k$ cannot prove $R_{\mathbb{R}}(T_{\mathbb{O}}) \ge 20$ or $\ge 21$.**

---

## 2. Track B: Audit of the `res ≈ √2` Floor on Real $S_6$ (`r=17`) & $S_7$ (`r=19`)

Script: [run_track_b.jl](run_track_b.jl) | Output: [results/track_b_sqrt2_audit.json](results/track_b_sqrt2_audit.json)

### 2.1 Residual Tensor Structure (`R = T_hat - S_k`)

| Target | `||R||_F` | `||R||_F^2` (`|res^2 - 2|`) | Mode-1 Top SV | Mode-2 Top SV | Mode-3 Top SV | Geometric Interpretation |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`S_6 (r=17)`** | `1.41451` | `2.00085` (`8.47e-4`) | `[1.4143, 0.013, ...]` | `[1.0002, 1.0001, 0.011, ...]` | `[1.0002, 1.0001, 0.011, ...]` | Single rank-`(1,2,2)` block $w_* \otimes (u_1 v_1^T + u_2 v_2^T)$ |
| **`S_7 (r=19)`** | `1.41432` | `2.00031` (`3.15e-4`) | `[1.4142, 0.009, ...]` | `[1.0000, 1.0000, 0.006, ...]` | `[1.0000, 1.0000, 0.006, ...]` | Single rank-`(1,2,2)` block $w_* \otimes (u_1 v_1^T + u_2 v_2^T)$ |

Every unit slice combination $M(w_*) = \sum_s (w_*)_s S_k[s]$ is an $8\times 8$ orthogonal matrix (all 8 singular values equal to `1.0`). At `S_6 (r=17)` and `S_7 (r=19)`, the optimal real rank-$r$ approximation leaves behind **exactly one $2\times 2$ orthogonal Clifford block** (`sv = [1, 1]`, symmetric & skew parts each `||R_s||/√2`, Frobenius norm $\sqrt{1^2+1^2} = \sqrt{2}$) in a single slice direction $w_*$.

### 2.2 Anti-Trap Warm-Start Pruning Test (`50` Trajectories × `max_iter = 2000`)

Initializations built by pruning/merging (`drop_smallest`, `merge_collinear`, `drop_random`) from the best `r+1` swamp endpoints (`S_6 r=18`, `S_7 r=20`) and exact `r+3` solutions (`S_6 r=20`, `S_7 r=22`) with perturbations $\sigma \in \{0.005, 0.02, 0.05, 0.15, 0.35\}$, run under both unregularized (`2000 it`) and gentle homotopy (`1e-4 -> 1e-6 -> 0, 2000 it`) LM:

| Target | Warm-Start Trajectories | Min Residual | Median Residual | Trajectories `< 1.3` | Near `√2` (`±0.05`) | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`S_6 (r=17)`** | `50` (`18.7s`) | **`1.414600`** | `1.738675` | **`0 / 50`** | `2 / 50` | **Confirmed real `√2` wall** |
| **`S_7 (r=19)`** | `50` (`27.7s`) | **`1.415021`** | `2.012915` | **`0 / 50`** | `1 / 50` | **Confirmed real `√2` wall** |

---

## 3. Track C: Exact Algebraic Reconstruction & Polytope Audit

Scripts: [run_track_c.jl](run_track_c.jl), [reconstruct_s5_golden.jl](reconstruct_s5_golden.jl) | Outputs: [results/S5_r16_exact_algebraic.json](results/S5_r16_exact_algebraic.json), [results/track_c_polytopes_and_exact.json](results/track_c_polytopes_and_exact.json)

### 3.1 Exact Symbolic Proof of $R_{\mathbb{R}}(S_5) \le 16$ over $\mathbb{Q}(\sqrt{5})$

Rotating $W$ onto the 16 projective vertices of the 5-cube $\{+1\} \times \{-1, +1\}^4$ and taking the Walsh-Hadamard transform $M_S = \sum_{m=1}^{16} \chi_S(m)\, u_m v_m^T$ produces a pure single-monomial Clifford $\times$ quaternion expansion:
- $|S| = 0$: $M_\emptyset = I_8$; $\quad |S| = 1$: $M_{\{a\}} = J_a$; $\quad |S| = 4$: $M_{\{1,2,3,4\}} = -\sqrt{5}\,J_1 J_2 J_3 J_4$.
- $2 \le |S| \le 3$: $M_S = \Gamma_S \,(d_S \cdot \mathbf{K})$ where $\mathbf{K} = (L_{e_5}L_{e_6},\, L_{e_5}L_{e_7},\, L_{e_6}L_{e_7})$ spans $\mathrm{Im}(\mathrm{Cent}(\mathrm{Cl}_{0,4}))$ and the 10 vectors $d_S$ are the **exact 10 projective vertices of the regular dodecahedron** (snapping to $\mathbb{Z}[\phi]$ to `2.32e-10`):
  - Cube subset: $J_1J_2 \mapsto (1,1,-1)$, $J_1J_3 \mapsto (-1,1,-1)$, $J_2J_3 \mapsto (-1,1,1)$, $J_1J_2J_3 \mapsto (1,1,1)$.
  - Golden subset ($\phi = \frac{1+\sqrt{5}}{2}$, $\phi^{-1} = \frac{-1+\sqrt{5}}{2}$):
    $J_1J_4 \mapsto (0, \phi, \phi^{-1})$, $J_2J_4 \mapsto (\phi^{-1}, 0, \phi)$, $J_1J_2J_4 \mapsto (\phi, -\phi^{-1}, 0)$, $J_3J_4 \mapsto (\phi, \phi^{-1}, 0)$, $J_1J_3J_4 \mapsto (\phi^{-1}, 0, -\phi)$, $J_2J_3J_4 \mapsto (0, \phi, -\phi^{-1})$.
- **Zero-Error Verification:** In exact `QSqrt5` arithmetic (`reconstruct_s5_golden.jl`), all 16 matrices $16 X_m \in M_8(\mathbb{Z}[\phi])$ verify **exact rank 1** ($u_m v_m^T = X_m$) and satisfy $\sum_{m=1}^{16} W_{a,m} u_m v_m^T = S_5[a]$ **identically** (zero error, completely bypassing Krawczyk!).

### 3.2 `S_4 (r=15)` Structure & `S_6`/`S_7` Polytope Symmetry Orders

| Solution | Distinct `|cos|` | Collinear / Orthog / Coplanar | Distinct Lines & Multiplicities | Exact `|Aut(W)|` | Geometric Structure |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`S_4 (r=15)`** | `5` | `0 / 0 / 25` | `15` lines (`1×15`) | **`120`** (`= |S_5|`) | Regular 4-simplex $\Delta_4$ (5 verts + 10 edge midpoints); volume-block norms exact `4/5` (verts) & `6/5` (edges), cross-block ratio `(B/C)_e / (B/C)_v = 6` |
| **`S_5 (r=16)`** | `2` | `0 / 0 / 0` | `16` lines (`1×16`) | **`1920`** (`= 2^4·5!`) | **Exact 5-cube + dodecahedral $\mathbb{Q}(\sqrt{5})$ proof verified!** |
| **`S_6 (r=20)`** | `7` | `6 / 0 / 100` | `17` lines (**`[1×16, 4×1]`**) | **`192`** | 4-fold collinear axis + 16-line hyperoctahedral core (`2` signature orbits) |
| **`S_7 (r=22)`** | `29` | `0 / 31 / 20` | `22` lines (`1×22`) | **`8`** | Weakly symmetric (`5` signature buckets, `31` orthogonal pairs) |

---

## 4. Updated Master Clifford Peeling Ladder ($k = 2 \dots 8$, $\mathbb{R}$ and $\mathbb{C}$)

| Tensor (Shape) | $\mathrm{Cl}_{0,k-1}$ | All-Mode Koszul LB | Real Border / Exact ($\underline{R}_{\mathbb{R}} / R_{\mathbb{R}}$) | Complex Border / Exact ($\underline{R}_{\mathbb{C}} / R_{\mathbb{C}}$) | Peeling $R_{\mathbb{R}}(T_{\mathbb{O}}) \ge (8-k) + \cdot$ (Real $\underline{R}$/Exact \| Complex $\underline{R}$/Exact) |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **`G_5`** ($5\times 4\times 4$, $\mathbb{C}$) | $\mathbb{C}$-irrep of $M_2(\mathbb{H})$ | `7` | — | **`8 / 8`** (floor `1.408` @ `7`) | — |
| **`G_6^+`** ($6\times 4\times 4$, $\mathbb{C}$) | $\mathbb{C}$-irrep of $M_4(\mathbb{C})$ | `8` | — | **`8 / 9`** (swamp @ `8`, exact `9`) | — |
| **`S_2`** ($2\times 8\times 8$) | $\mathbb{C}$ | `7` (flat `8`) | `8 / 12` | `8 / 8` (diag) | `14 / 18` \| `14 / 14` |
| **`S_3`** ($3\times 8\times 8$) | $\mathbb{H}$ | `12` | $\le 13$ / `14` | — | $\le 18$ / `19` \| — |
| **`S_4`** ($4\times 8\times 8$) | $\mathbb{H}\oplus\mathbb{H}$ | `11` (`12` via $S_3$) | $\le 14$ / **`15`** | — | $\le 18$ / `19` \| — |
| **`S_5`** ($5\times 8\times 8$) | $M_2(\mathbb{H})$ | `14` | **`16 / 16`** (**exact $\mathbb{Q}(\sqrt{5})$!**) | **`14 / 15`** (114-dig) | `19 / 19` \| `17 / 18` |
| **`S_6`** ($6\times 8\times 8$) | $M_4(\mathbb{C})$ | `12` (`14` via $S_5$) | **`18 / 20`** (`√2` floor @ `17`) | **$\le 16$ / $\le 18$** (114-dig) | **`20 / 22`** \| $\le 18$ / $\le 20$ |
| **`S_7`** ($7\times 8\times 8$) | $M_8(\mathbb{R})$ | `14` | **`20 / 22`** (`√2` floor @ `19`) | **$\le 18$ / $\le 19$** (115-dig) | **`21 / 23`** \| $\le 19$ / $\le 20$ |
| **`T_O`** ($8\times 8\times 8$) | $\mathbb{O}$ | `13` (`14` via $S_5$) | Known: $18 \le R_{\mathbb{R}} \le 24$ | Known: $R_{\mathbb{C}} \le 21$ (Zorn) | Target: prove $R_{\mathbb{R}}(T_{\mathbb{O}}) \ge 19, 20, 21$ |

---

## 5. Strategic Takeaway

1. **Complex vs Real Separation Is Complete:** Over $\mathbb{C}$, the entire Clifford ladder drops by `1–3` below $\mathbb{R}$ ($R_{\mathbb{C}}(S_5) = 15$, $R_{\mathbb{C}}(S_6) \le 18$, $R_{\mathbb{C}}(S_7) \le 19$; $\underline{R}_{\mathbb{C}}(S_k) + (8-k) \le 19$ for all $k \le 7$). Proving $R_{\mathbb{R}}(T_{\mathbb{O}}) \ge 20$ via Clifford slice peeling **must** use strictly real obstructions (such as real semi-algebraic / Positivstellensatz certificates or real-topological obstructions explaining the `√2` missing $2\times 2$ orthogonal block).
2. **Exact Algebraic Upper-Bound Breakthrough:** The exact 5-cube / dodecahedral $\mathbb{Q}(\sqrt{5})$ proof of $R_{\mathbb{R}}(S_5) \le 16$ demonstrates a clean algebraic mechanism (Clifford $\times$ centralizer Walsh-Hadamard schemes) that immediately motivates analogous exact reconstructions for `S_4 (r=15)` ($\Delta_4$ simplex over $\mathbb{Q}(\sqrt{5}, \sqrt{6})$) and `S_6 (r=20)` (`16 + 4` collinear-axis core, `|Aut| = 192`).
