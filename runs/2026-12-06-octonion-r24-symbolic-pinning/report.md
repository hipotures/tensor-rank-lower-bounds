# Run 005: Symbolic Pinning of `Frozen Golden S_5 + 8` (`r = 24`) via 12-Parameter Commutation Reduction

- **Date (UTC):** `2026-12-06`
- **Run Directory:** `runs/2026-12-06-octonion-r24-symbolic-pinning/`
- **Wall-Clock Runtime:** `~1 min` compute (`< 5 min` total, well within the `<= 10 min` time-box).
- **Healthcheck (`tools/healthcheck.sh`):** `HEALTH: OK` (scratch archived via `tools/cleanup_scratch.sh`).
- **Verdict on Exact Symbolic `r = 24` over a Small Number Field:** **`FAIL` (Clean Closure)** — even at the unique symmetric midpoint of the 1D commutation curve, the simplest norm invariant `G[1,1] = G[2,2]` already satisfies an irreducible non-biquadratic quartic over $\mathbb{Q}$, and all entries of `c` and `charpoly(R_1^{-1} R_2)` have algebraic degree `> 6` over $\mathbb{Q}$ and `> 3` over $\mathbb{Q}(\sqrt{5})$.

---

## 1. Step 1: Verification of the 12-Scalar Commutation IFF & Manifold Dimension

Script: [step1_inspect_commutation.jl](step1_inspect_commutation.jl) | Output: [results/step1_commutation_manifold.json](results/step1_commutation_manifold.json)

Loading Run 004's `Frozen Golden S_5 + 8` Hit 1 (`BF = 7.98e-115`):
- **Exact 4-character WH support:** Active characters on the 5-cube are `S_list = ([1,3], [2,3], [1,3,4], [2,3,4])`; all 12 other Walsh-Hadamard characters vanish to **`3.63e-16`**. (All 10 Run 004 hits share this exact 4-character pattern up to permutations of the 5-cube characters.)
- **Full-rank commutation iff confirmed:**
  - `svdvals(U_new)` and `svdvals(V_new)` are both full rank `8` (`min sv = 0.8784`, `max sv = 2.6584`).
  - All three residual slices `R_a(c) = L_{e_{4+a}} - sum_{j=1}^4 c_{a,j} Xhat_j` are invertible (`det = -26.65, +4.46, +15.48`), with `||R_a - U_new diag(W_a) V_new^T|| <= 3.12e-15`.
  - Direct 384-bit `BigFloat` Gauss-Newton on `[M_a(c), M_b(c)] = 0` converged to **`||[M_a, M_b]|| = 2.51e-113`** in **3 steps**.
- **Exact manifold dimension:**
  - Commutation Jacobian (192 eqs × 12 vars) has exact rank **`11 / 12`** (`sv_11 = 0.2843`, `sv_12 = 3.65e-15`), giving **`d_fam = 1`**!
  - Because the 3 target slices `(L_{e_5}, L_{e_6}, L_{e_7})` are fixed, `SO(3)` slice rotations do **not** act on `c` alone (`||comm(O*c)|| = 22.76`). Along the 1D tangent vector `v_null`, **`||d(G_c)/dt||_F = 2.184 != 0`**, so `d_int = 1` is a genuine 1-dimensional internal curve `c(t)` varying `G_c = c^T c`.
  - All 8 joint eigenvalues of `M_2 = R_1^{-1} R_2` and `M_3 = R_1^{-1} R_3` are strictly real and distinct (`max|imag| = 0.0`).

---

## 2. Step 2: Tracing the 1D Curve `c(t)`, Pinning & 384-Bit LLL/PSLQ Audit

Scripts: [step2_pin_1d_curve.jl](step2_pin_1d_curve.jl), [step2b_trace_symmetry_point.jl](step2b_trace_symmetry_point.jl) | Outputs: [results/step2_pinning_and_lll.json](results/step2_pinning_and_lll.json), [results/step2b_symmetry_point.json](results/step2b_symmetry_point.json)

Predictor-corrector continuation along `c(t)` in both directions showed:
- In direction `+1`: `G[1,1]` grows from `1.31` to `4.62` while eigenvalues become complex (`real = false`) past `G[1,1] ≈ 2.2`.
- In direction `-1`: eigenvalues remain strictly real (`real = true`) and the curve crosses the **unique symmetric midpoint `G[1,1] == G[2,2] == G[3,3] == G[4,4]`** (`res = 1.96e-112` in 384-bit `BigFloat`).

### Algebraic Recognition Results (384-bit LLL/PSLQ, up to deg-6 over $\mathbb{Q}$ and deg-3 over $\mathbb{Q}(\sqrt{5})$)

| Pinned Curve Point (`res < 1e-110`, all real eigs) | `G[1,1]` | `G[2,2]` | Exact LLL/PSLQ Minimal Polynomial Findings |
| :--- | :---: | :---: | :--- |
| **`G[1,1] == G[2,2]`** (unique symmetric midpoint) | `1.1445416500` | `1.1445416500` | **`G[1,1]` exact deg-4 over $\mathbb{Q}$:** `3200 x^4 - 2400 x^3 - 1600 x^2 + 180 x - 3 = 0` (`res = 3.1e-110`, irreducible non-biquadratic quartic!). All off-diagonal `G[i,j]`, `c[a,j]`, and all 8 `charpoly(M_2)` coefficients: **`NONE`** (`> deg-6/Q`, `> deg-3/Q(√5)`). |
| `G[1,3] == 0` (`c_1 ⊥ c_3`) | `1.30426976` | `0.62948199` | `G11, G22, c11, tr(M2), det(M2)`: **`NONE`** |
| `G[2,3] == 0` (`c_2 ⊥ c_3`) | `1.59804734` | `0.45030512` | `G11, G22, c11, tr(M2), det(M2)`: **`NONE`** |
| `c[1,3] == 0` | `1.33185525` | `0.59699794` | `G11, G22, c11, tr(M2), det(M2)`: **`NONE`** |
| `c[3,3] == 0` | `1.75065546` | `0.43121710` | `G11, G22, c11, tr(M2), det(M2)`: **`NONE`** |
| `c[1,4] == -c[1,2]` | `1.32537324` | `0.60412740` | `G11, G22, c11, tr(M2), det(M2)`: **`NONE`** |
| `G[2,2] == 1` | `1.16247730` | `1.00000000` | `G11, G14`: **`NONE`** |
| `G[1,1] + G[2,2] == 2` | `1.53078340` | `0.46921660` | `G11, G22, G14`: **`NONE`** |

At the unique symmetric midpoint `G[1,1] == G[2,2]`, the 4×4 Gram matrix `G_c` has rank 3 (`eigvals = [0, 0.2141, 1.9400, 2.4241]`):
- `G[1,1] = G[2,2] = G[3,3] = G[4,4] = 1.14454165000297...` (root of `y^4 - 15 y^3 - 200 y^2 + 450 y - 150 = 0` for `y = 20 G[1,1]`, whose cubic resolvent is irreducible over $\mathbb{Q}$, ruling out any biquadratic / quadratic-tower expression over $\mathbb{Q}(\sqrt{5})$).
- Consequently, the entries of `c` and the 8 eigenvalues of `M_2, M_3` (roots of a degree-8 polynomial over this high-degree field) do **not** lie in a small clean number field.

---

## 3. Closure & Readiness for Run 006

- **Octonion Continuous Track Closed Cleanly:** Across Runs 001–005 we mapped the complete real & complex Clifford peeling ladder ($k = 2 \dots 8$), ruled out complex border-rank lower bounds on $S_k$ ($k \le 7$) for $R_{\mathbb{R}}(T_{\mathbb{O}}) \ge 20$, audited the real `√2` missing-$2\times 2$-block walls, proved an exact zero-error icosahedral/5-cube $\mathbb{Q}(\sqrt{5})$ decomposition for $R_{\mathbb{R}}(S_5) \le 16$, confirmed `S_8 (r=23)` is a real degree-1 border-rank swamp, and proved that even the cleanest symmetric midpoint of `Frozen Golden S_5 + 8 (r = 24)` sits in a high-degree non-biquadratic algebraic field (leaving the existing exact `i128` Krawczyk certificate as the cleanest proof of $R_{\mathbb{R}}(T_{\mathbb{O}}) \le 24$).
- **Ready to Pivot Run 006:** Repository and 16-core / 128 GB VM are clean (`HEALTH: OK`) and ready to pivot to **discrete SAT / LRAT tensor-rank lower bounds**.
