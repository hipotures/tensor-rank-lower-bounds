# Lean 4.36.0 Publication Formalization Report (2026-12-28)

- **Branch:** `feat/lean-pub-formalization` (branched cleanly from `origin/main` at `5d4b769`)
- **Host:** `gpu` (AMD Ryzen 9 7950X3D, Linux)
- **Toolchain:** `leanprover/lean4:v4.36.0` (core/Std ONLY, zero Mathlib, zero external dependencies)
- **Kernel Hygiene:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide` across all 12 Lean files (12,872 lines total).
- **Machina Mundi Audit (`python3 tools/audit_lean.py`):** **4/4 PASS** (zero-Mathlib, forbidden-construct scan, full build + 175-theorem axiom audit, 40/40 Python-to-Lean tensor cross-check).

---

## 1. Build Performance & Resource Measurements

Measured via `/usr/bin/time -v lake build` inside `formal/`:

| Run | Jobs | Wall Clock | User Time | System Time | Peak RSS |
|---|---:|---:|---:|---:|---:|
| Baseline clean build (`5d4b769`) | 16 | `9.63 s` | `36.89 s` | `1.10 s` | `1,020,180 kB` (`0.97 GiB`) |
| Final clean build (`lake clean && lake build`) | 22 | `13.63 s` | `52.33 s` | `1.49 s` | `1,106,588 kB` (`1.06 GiB`) |

Key module build times in the clean final build:
- `StructuredMM.LowerBounds.ContractionSoundness`: `5.1 s`
- `StructuredMM.LowerBounds.Certificates`: `8.8 s` (`0` errors, `0` warnings)
- `StructuredMM.LowerBounds.TriangularCores`: `1.9 s` (`0` errors, `0` warnings)
- `StructuredMM.LowerBounds.F3Rank13`: `2.5 s` (`0` errors, `0` warnings)

---

## 2. File Inventory

All edits are strictly confined to `formal/` and this report:

| File | Action | Lines | Role |
|---|---|---:|---|
| `formal/StructuredMM/LowerBounds/StructuredTensors.lean` | Modified (+3) | 1,361 | Added `ss3`, `sw3`, `ww3` tensor definitions (`TP_spec 3`). |
| `formal/StructuredMM/LowerBounds/Certificates.lean` | Modified (+122) | 1,248 | Added rank-14 (`char ≠ 2`, `Q`, `F3`) witnesses for `ss3`, `sw3` and rank-15 integral (`CRing R`) witnesses for `ss3`, `sw3`, `ww3` from `certificates/2026-12-28/witnesses/`. |
| `formal/StructuredMM/LowerBounds/TriangularCores.lean` | Created | 1,107 | SAT-free proof of `R(st3_core) = R(wt3_core) = 8` for all fields of `char ≠ 2`, yielding `R(st3) = 10` (`char ≠ 2`, `F3`, `Q`) and `R(wt3) ≥ 10` (`char ≠ 2`, `F3`, `Q`, `Int`). |
| `formal/StructuredMM/LowerBounds/F3Rank13.lean` | Created | 3,212 | Pure algebraic slice classification + systematic-generator pivoting + 9-into-7 pigeonhole proof of `R_{F3}(ss3), R_{F3}(sw3), R_{F3}(ww3) ≥ 13` (and `Int` corollaries). Zero large witness tables. |
| `formal/StructuredMM/LowerBounds/AxiomAudit.lean` | Created | 100 | Dedicated `#print axioms` audit covering 75 publication theorems (existing + all new Phases 2–4 theorems). |
| `formal/StructuredMM/LowerBounds.lean` | Modified (+2) | 19 | Imported `TriangularCores` and `F3Rank13`. |
| `formal/Audit.lean` | Modified (+43) | 212 | Extended Machina Mundi axiom audit to 175 headline theorems. |
| `work/pub-go-lean-report-2026-12-28.md` | Created | — | This report. |

---

## 3. Proof Architecture Highlights

### Phase 2 — `ss3`, `sw3`, `ww3` Definitions & Upper-Bound Witnesses
- Added `ss3 := ofSpec (TP_spec 3 .symm .symm) 6 6 9`, `sw3 := ofSpec (TP_spec 3 .symm .skewDiag) 6 6 9`, `ww3 := ofSpec (TP_spec 3 .skewDiag .skewDiag) 6 6 9`.
- Formalized the verified rank-14 `Z[1/2]` witnesses (`ss-333-rank14-rec-0-2-0-q.txt`, `sw-333-rank14-rec-0-2-1-q.txt`) over any `[CField K]` with `2 ≠ 0` (`hasRank_charNe_of_sparse`), plus `Q` and `F3` corollaries, and the verified rank-15 integral (`D = 1`) witnesses (`*-rank15-rec-0-0-0-z.txt`) over any `[CRing R]` for `ss3`, `sw3`, and `ww3`. (No rank-14 `ww3` or rank-11 `wt3` witness exists in `certificates/2026-12-28/witnesses/`.)

### Phase 3 — SAT-Free Exact Rank of `st3_core` / `wt3_core` (`= 8`) → `st3 = 10`, `wt3 ≥ 10`
- Proved `pencilN_charNe2_rank_ge_8` for the unified `4×4×6` pencil `N_s` (`s = ±1`) over every `[CField K]` with `2 ≠ 0`:
  1. Left-inverse / right-inverse kernel transfer (`kernel_prop_of_right_inv`) uses the `6×7` field coefficient matrix `W` together with its `7×6` right inverse `A` (`W A = I_6`) to reduce a hypothetical 7-term decomposition into `7`-dimensional kernel linear algebra over the `6` slices.
  2. Forcing all 7 forbidden coordinates to vanish on every rank-1 term `M_m` (`m < 7`) via `W A = I_6` and proving proportionality of the `t`-row and diagonal-sum row (`fT m = α · fDiag m`), every rank-1 term across all 5 diagonal-support cases satisfies `M_m 0 1 = s · α · (M_m 0 0 - M_m 1 1)`.
  3. Summing weighted by the `t`-slice yields `1 = 0`, refuting rank `≤ 7` with zero SAT dependency.
- Bridged `pencilN (±1)` to `st3_core` / `wt3_core` via exact `Fin 4 ↪ Fin 6` reindexing (`rankGE_reindex_int`), proved matching integral rank-8 upper bounds (`st3_core_hasRank_8`, `wt3_core_hasRank_8`), and combined with `st3_peel_to_st3_core`, `wt3_peel_to_wt3_core`, and `st3_charNe2_hasRank_10`.

### Phase 4 — Pure Algebraic + Projective-Plane Proof of `R_{F3}(ss3), R_{F3}(sw3), R_{F3}(ww3) ≥ 13`
- Implemented the **zero-table pure algebraic route** (no 9,841-direction or 14,365-pair witness tables needed — compiles in `2.5 s` and `0.8 GiB` RSS):
  1. **Elementary linear algebra over any `[CField K]`:** `exists_indep_ker_of_eqs`, `exists_nonzero_ker_of_lt`, `linIndep_span_all`, `left_inv_imp_right_inv`, `square_transpose_inv_of_witness`, `matRankLE_imp_indep_kerR/L`, `pair_span4_indep_common_kers`, and `perp_of_indep2_dim_le_1` (3D cross product).
  2. **Unified structured `3×3` spaces `Mat3(s)` and `N(s)` (`s² = 1`):** `eval_struct_surjective`, `rank1_struct_dep`, `nullSpace_ker_dep`.
  3. **Unified algebraic slice theorems over any `[CField K]` (uniform across `sa, sb ∈ {1, -1}`):**
     - `sliceMat_rank_ge_3`: every nonzero `3×3` parameter `X` gives a `6×6` slice of rank `≥ 3`.
     - `sliceMat_rank_3_classify`: a nonzero `X` with `rank(C_X) ≤ 3` is either rank-1 (`u ⊗ v^t`) or (when `sa · sb = -1`) a nonzero scalar `λ I_3`.
     - `sliceMat_pair_not_span4`: no two linearly independent rank-3 slices lie in the span of the same 4 rank-1 matrices.
  4. **Projective-plane length-12 exclusion over `F3` (`f3_rank_ge_13_of_slice_contract`):** inductive systematic-generator pivoting (`pivot_systematic_gen`) yields 9 pivot slots and 3 tail slots; classifying the 9 tail vectors into 7 classes (3 zero-coordinate classes + 4 projective full-support classes in `PG(2, F3)`) via `fin_pigeonhole` (`7 < 9`) contradicts either `hGe3` (support size `≤ 2`) or `hNoPair4` (two independent rank-3 slices in a 4-term span).
  5. **Tensor bridge:** a tiny `6×6×9` entrywise decidable check (`checkTensorMatchesSliceF3`) bridges `ss3`, `sw3`, and `ww3` to `sliceMat` over `F3`, yielding all six `F3` and `Int` lower bounds.

---

## 4. Complete List of Newly Proved Theorem Signatures

### Phase 2 (`StructuredMM.LowerBounds.Certificates`)
```lean
theorem ss3_charNe2_hasRank_14 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K ss3) 14
theorem ss3_Q_hasRank_14 : HasRank Q (mapTensor intToQ ss3) 14
theorem ss3_f3_hasRank_14 : HasRank F3 (mapTensor intToF3 ss3) 14
theorem sw3_charNe2_hasRank_14 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K sw3) 14
theorem sw3_Q_hasRank_14 : HasRank Q (mapTensor intToQ sw3) 14
theorem sw3_f3_hasRank_14 : HasRank F3 (mapTensor intToF3 sw3) 14
theorem ss3_hasRank_15 {R : Type} [CRing R] : HasRank R (liftInt R ss3) 15
theorem sw3_hasRank_15 {R : Type} [CRing R] : HasRank R (liftInt R sw3) 15
theorem ww3_hasRank_15 {R : Type} [CRing R] : HasRank R (liftInt R ww3) 15
```

### Phase 3 (`StructuredMM.LowerBounds.TriangularCores`)
```lean
theorem kernel_prop_of_right_inv {K : Type} [CField K] {n : Nat} ...
theorem pencilN_charNe2_rank_ge_8 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) (s : Int) (hs : s = 1 ∨ s = -1) : RankGE K (liftInt K (pencilN s)) 8
theorem st3_core_charNe2_rank_ge_8 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K st3_core) 8
theorem wt3_core_charNe2_rank_ge_8 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K wt3_core) 8
theorem st3_core_hasRank_8 {R : Type} [CRing R] : HasRank R (liftInt R st3_core) 8
theorem wt3_core_hasRank_8 {R : Type} [CRing R] : HasRank R (liftInt R wt3_core) 8
theorem st3_core_charNe2_exact_rank_8 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K st3_core) 8 ∧ RankGE K (liftInt K st3_core) 8
theorem wt3_core_charNe2_exact_rank_8 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K wt3_core) 8 ∧ RankGE K (liftInt K wt3_core) 8
theorem st3_charNe2_rank_ge_10 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K st3) 10
theorem st3_f3_rank_ge_10 : RankGE F3 (mapTensor intToF3 st3) 10
theorem st3_Q_rank_ge_10 : RankGE Q (mapTensor intToQ st3) 10
theorem st3_int_rank_ge_10 : RankGE Int st3 10
theorem st3_charNe2_exact_rank_10 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K st3) 10 ∧ RankGE K (liftInt K st3) 10
theorem st3_f3_exact_rank_10 : HasRank F3 (mapTensor intToF3 st3) 10 ∧ RankGE F3 (mapTensor intToF3 st3) 10
theorem st3_Q_exact_rank_10 : HasRank Q (mapTensor intToQ st3) 10 ∧ RankGE Q (mapTensor intToQ st3) 10
theorem wt3_charNe2_rank_ge_10 {K : Type} [CField K] (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K wt3) 10
theorem wt3_f3_rank_ge_10 : RankGE F3 (mapTensor intToF3 wt3) 10
theorem wt3_Q_rank_ge_10 : RankGE Q (mapTensor intToQ wt3) 10
theorem wt3_int_rank_ge_10 : RankGE Int wt3 10
```

### Phase 4 (`StructuredMM.LowerBounds.F3Rank13`)
```lean
theorem exists_indep_ker_of_eqs {K : Type} [CField K] {n : Nat} : ∀ {k : Nat} (_hkn : k ≤ n) (L : Fin k → (Fin n → K)), ∃ v : Fin (n - k) → (Fin n → K), LinIndep v ∧ ∀ r i, dotFin (L r) (v i) = CRing.zero
theorem exists_nonzero_ker_of_lt {K : Type} [CField K] {n k : Nat} (hkn : k < n) (L : Fin k → (Fin n → K)) : ∃ v : Fin n → K, VecNonzero v ∧ ∀ r : Fin k, dotFin (L r) v = CRing.zero
theorem linIndep_span_all {K : Type} [CField K] {n : Nat} {v : Fin n → (Fin n → K)} (hv : LinIndep v) (w : Fin n → K) : ∃ c : Fin n → K, ∀ j : Fin n, sumFin (fun i => CRing.mul (c i) (v i j)) = w j
theorem left_inv_imp_right_inv {K : Type} [CField K] {n : Nat} {A B : Fin n → Fin n → K} (hAB : ∀ i j, sumFin (fun k => CRing.mul (A i k) (B k j)) = kron i j) : ∀ i j, sumFin (fun k => CRing.mul (B i k) (A k j)) = kron i j
theorem square_transpose_inv_of_witness {K : Type} [CField K] {n : Nat} {X : Fin n → Fin n → K} (h : HasRankWitness X n) : ∃ M : Fin n → Fin n → K, ...
theorem matRankLE_imp_indep_kerR {K : Type} [CField K] {m n k : Nat} (hkn : k ≤ n) {M : Fin m → Fin n → K} (h : MatRankLE M k) : ...
theorem matRankLE_imp_indep_kerL {K : Type} [CField K] {m n k : Nat} (hkm : k ≤ m) {M : Fin m → Fin n → K} (h : MatRankLE M k) : ...
theorem pair_span4_indep_common_kers {K : Type} [CField K] {M1 M2 : Fin 6 → Fin 6 → K} ...
theorem perp_of_indep2_dim_le_1 {K : Type} [CField K] {p1 p2 : Fin 3 → K} (hind : LinIndep2 p1 p2) : ...
theorem eval_struct_surjective {K : Type} [CField K] {s : K} (hs : CRing.mul s s = CRing.one) {w : Fin 3 → K} (hw : VecNonzero w) (y : Fin 3 → K) : ∃ b : Fin 6 → K, ∀ i, sumFin (fun j => CRing.mul (unpack6 s b i j) (w j)) = y i
theorem rank1_struct_dep {K : Type} [CField K] {s : K} {w : Fin 3 → K} (hw : VecNonzero w) ...
theorem nullSpace_ker_dep {K : Type} [CField K] {s : K} (hs : CRing.mul s s = CRing.one) {w : Fin 3 → K} (hw : VecNonzero w) ...
theorem sliceMat_rank_ge_3 {K : Type} [CField K] {sa sb : K} (hsa : sa = CRing.one ∨ sa = CRing.neg CRing.one) (hsb : sb = CRing.one ∨ sb = CRing.neg CRing.one) {X : Fin 3 → Fin 3 → K} (hXnz : ¬ MatIsZero X) : ¬ MatRankLE (sliceMat sa sb X) 2
theorem sliceMat_rank_3_classify {K : Type} [CField K] {sa sb : K} (hsa : sa = CRing.one ∨ sa = CRing.neg CRing.one) (hsb : sb = CRing.one ∨ sb = CRing.neg CRing.one) {X : Fin 3 → Fin 3 → K} (hXnz : ¬ MatIsZero X) (hle3 : MatRankLE (sliceMat sa sb X) 3) : ...
theorem sliceMat_pair_not_span4 {K : Type} [CField K] {sa sb : K} (hsa : sa = CRing.one ∨ sa = CRing.neg CRing.one) (hsb : sb = CRing.one ∨ sb = CRing.neg CRing.one) {X Y : Fin 3 → Fin 3 → K} ... : False
theorem f3_rank_ge_13_of_slice_contract (T : Tensor3 F3 6 6 9) ... : RankGE F3 T 13
theorem ss3_f3_rank_ge_13 : RankGE F3 (mapTensor intToF3 ss3) 13
theorem sw3_f3_rank_ge_13 : RankGE F3 (mapTensor intToF3 sw3) 13
theorem ww3_f3_rank_ge_13 : RankGE F3 (mapTensor intToF3 ww3) 13
theorem ss3_int_rank_ge_13 : RankGE Int ss3 13
theorem sw3_int_rank_ge_13 : RankGE Int sw3 13
theorem ww3_int_rank_ge_13 : RankGE Int ww3 13
```

---

## 5. Exact `#print axioms` Output (`AxiomAudit.lean`)

Running `cd formal && lake env lean StructuredMM/LowerBounds/AxiomAudit.lean` produced (75 theorems, strictly subsets of `{propext, Classical.choice, Quot.sound}`):

```text
'StructuredMM.LowerBounds.kg3_charNe2_exact_rank_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.kg3_f3_exact_rank_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.kg3_Q_exact_rank_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.kg3_int_rank_ge_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_peel_to_st3_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.wt3_peel_to_wt3_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.kt4_peel_to_kt4_d2_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.kt4_peel_to_kt4_d2_f3' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_charNe2_hasRank_10' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.st3_f3_hasRank_10' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.st3_Q_hasRank_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.mat_rank_le_or_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.sylvester_excess_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.tensor_contraction_sylvester' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.contraction_active_count_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.contraction_k_eq_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.contraction_k_le_rho_add_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.contraction_k_le_rho_add_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.contraction_k_le_rho_add_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.f2_rank_le_1_iff_factorized' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.f3_rank_le_1_iff_factorized' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.f3_q2_rank_le_1_exists_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.f2_q3_rank_le_2_exists_mask' depends on axioms: [propext]
'StructuredMM.LowerBounds.contraction_v4_all_guards_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.stabilizer_c0_canonicalization_sound' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.ss3_charNe2_hasRank_14' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.ss3_Q_hasRank_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.ss3_f3_hasRank_14' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.sw3_charNe2_hasRank_14' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.sw3_Q_hasRank_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.sw3_f3_hasRank_14' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.ss3_hasRank_15' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.sw3_hasRank_15' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.ww3_hasRank_15' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.kernel_prop_of_right_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.pencilN_charNe2_rank_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_core_charNe2_rank_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.wt3_core_charNe2_rank_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_core_hasRank_8' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.wt3_core_hasRank_8' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.st3_core_charNe2_exact_rank_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.wt3_core_charNe2_exact_rank_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_charNe2_rank_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_f3_rank_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_Q_rank_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_int_rank_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_charNe2_exact_rank_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_f3_exact_rank_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.st3_Q_exact_rank_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.wt3_charNe2_rank_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.wt3_f3_rank_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.wt3_Q_rank_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.wt3_int_rank_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.exists_indep_ker_of_eqs' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.exists_nonzero_ker_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.linIndep_span_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.left_inv_imp_right_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.square_transpose_inv_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.matRankLE_imp_indep_kerR' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.matRankLE_imp_indep_kerL' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.pair_span4_indep_common_kers' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.perp_of_indep2_dim_le_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.eval_struct_surjective' depends on axioms: [propext, Quot.sound]
'StructuredMM.LowerBounds.rank1_struct_dep' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.nullSpace_ker_dep' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.sliceMat_rank_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.sliceMat_rank_3_classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.sliceMat_pair_not_span4' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.f3_rank_ge_13_of_slice_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.ss3_f3_rank_ge_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.sw3_f3_rank_ge_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.ww3_f3_rank_ge_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.ss3_int_rank_ge_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.sw3_int_rank_ge_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'StructuredMM.LowerBounds.ww3_int_rank_ge_13' depends on axioms: [propext, Classical.choice, Quot.sound]
```
