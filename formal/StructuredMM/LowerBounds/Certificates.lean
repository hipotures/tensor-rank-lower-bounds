import StructuredMM.LowerBounds.StructuredTensors

/-!
# Concrete Kernel-Verified Lower-Bound & Witness Certificates (Zero Mathlib)

Auto-generated deterministically by `tools/generate_lean_certificates.py`.
Every theorem is verified purely inside the Lean 4.36.0 kernel (`by decide`,
zero `native_decide`, zero `sorry`, zero external axioms):
1. Arbitrary-field (`[CField K]`) peeling closures (`uu3`, `ut3`) and exact
   base-core reductions (`ul3`, `ug3`, `gt3`, `uu4`, `ut4` -> `mm222`/`mm223`).
2. Arbitrary-field (`[CField K]`) peeling chains for all SAT-refuted cores
   (`uk3`, `us3`, `uw3`, `st3`, `wt3`, `kt4`).
3. `F3` (and `Int`) flattening & Koszul `K₁` lower bounds (`kt3 >= 6`, `kk3 >= 9`,
   `kg3 >= 14`, `uk3 >= 10`).
4. Explicit rank witnesses over `F2`, `F3`, and `Q` (including the 100%
   kernel-verified Category A characteristic-2 drop `kk3_char2_drop` and
   exact `F3` closure `uk3_f3_exact_rank_10`).

Attribution & License Notice for Embedded Published Schemes:
Several explicit upper-bound decomposition schemes formalized in this file
originate from `https://github.com/khoruzhii/flip-cpd` (commit `9eeb17f4`),
licensed under the MIT License:

  MIT License

  Copyright (c) 2025 Kirill Khoruzhii

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the "Software"), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.
-/

namespace StructuredMM.LowerBounds

/-! ## 1. Arbitrary-Field (`[CField K]`) Peeling Closures & Base-Core Reductions -/

/-- Over ANY field `K`, `R_K(uu3) ≥ 10` (complete Winograd peeling closure). -/
theorem uu3_rank_ge_10 {K : Type} [CField K] : RankGE K (liftInt K uu3) 10 := by
  have hEq : 10 = (3 + (3 + (2 + (2 + 0)))) := rfl
  rw [hEq]
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m10 ⟨5, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 3 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m02 ⟨1, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 2 => (match i.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m01 ⟨3, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 2 => (match i.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  ))))

/-- Over ANY field `K`, `R_K(ut3) ≥ 10` (complete Winograd peeling closure). -/
theorem ut3_rank_ge_10 {K : Type} [CField K] : RankGE K (liftInt K ut3) 10 := by
  have hEq : 10 = (3 + (3 + (2 + (2 + 0)))) := rfl
  rw [hEq]
  exact rankGE_peel_int_m12 ⟨5, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 3 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m21 ⟨0, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m10 ⟨3, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m10 ⟨4, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  ))))

/-- Over ANY field `K`, `R_K(mm222) ≥ r → R_K(ul3) ≥ 6 + r`. -/
theorem ul3_rank_ge_of_mm222 {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K mm222) r) :
    RankGE K (liftInt K ul3) (6 + r) := by
  have hEq : 6 + r = (3 + (2 + (1 + r))) := by omega
  rw [hEq]
  exact rankGE_peel_int_m02 ⟨5, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨6, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 3 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m12 ⟨5, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 2 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_reindex_int _ mm222 (fun i : Fin 4 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 4 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 4 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (by decide) hCore
  )))

/-- Over ANY field `K`, `R_K(mm223) ≥ r → R_K(ug3) ≥ 6 + r`. -/
theorem ug3_rank_ge_of_mm223 {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K mm223) r) :
    RankGE K (liftInt K ug3) (6 + r) := by
  have hEq : 6 + r = (3 + (3 + r)) := by omega
  rw [hEq]
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m02 ⟨5, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨6, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 3 => (match i.val with | 0 => ⟨6, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_reindex_int _ mm223 (fun i : Fin 4 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 6 => (match i.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩ | 3 => ⟨6, by decide⟩ | 4 => ⟨7, by decide⟩ | 5 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 6 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (fun i : Fin 6 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | 4 => (1 : Int) | 5 => (1 : Int) | _ => 0) (fun i : Fin 6 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | 4 => (1 : Int) | 5 => (1 : Int) | _ => 0) (by decide) hCore
  ))

/-- Over ANY field `K`, `R_K(mm223) ≥ r → R_K(gt3) ≥ 6 + r`. -/
theorem gt3_rank_ge_of_mm223 {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K mm223) r) :
    RankGE K (liftInt K gt3) (6 + r) := by
  have hEq : 6 + r = (3 + (3 + r)) := by omega
  rw [hEq]
  exact rankGE_peel_int_m21 ⟨0, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m20 ⟨5, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨6, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 3 => (match i.val with | 0 => ⟨6, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    apply rankGE_swap02_int
    apply rankGE_swap12_int
    exact rankGE_reindex_int _ mm223 (fun i : Fin 4 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 6 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 6 => (match i.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩ | 3 => ⟨6, by decide⟩ | 4 => ⟨7, by decide⟩ | 5 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (fun i : Fin 6 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | 4 => (1 : Int) | 5 => (1 : Int) | _ => 0) (fun i : Fin 6 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | 4 => (1 : Int) | 5 => (1 : Int) | _ => 0) (by decide) hCore
  ))

/-- Over ANY field `K`, `R_K(mm222) ≥ r → R_K(uu4) ≥ 12 + r`. -/
theorem uu4_rank_ge_of_mm222 {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K mm222) r) :
    RankGE K (liftInt K uu4) (12 + r) := by
  have hEq : 12 + r = (4 + (4 + (2 + (2 + r)))) := by omega
  rw [hEq]
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 4 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 4 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | 3, 3 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m10 ⟨9, by decide⟩ (fun i : Fin 4 => (match i.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨8, by decide⟩ | 3 => ⟨9, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => (match i.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨8, by decide⟩ | 3 => ⟨9, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 4 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | 3, 3 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m02 ⟨7, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨7, by decide⟩ | 1 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 2 => (match i.val with | 0 => ⟨7, by decide⟩ | 1 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m12 ⟨4, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_reindex_int _ mm222 (fun i : Fin 4 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨4, by decide⟩ | 3 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => (match i.val with | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩ | 3 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨5, by decide⟩ | 3 => ⟨6, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (by decide) hCore
  ))))

/-- Over ANY field `K`, `R_K(mm222) ≥ r → R_K(ut4) ≥ 12 + r`. -/
theorem ut4_rank_ge_of_mm222 {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K mm222) r) :
    RankGE K (liftInt K ut4) (12 + r) := by
  have hEq : 12 + r = (4 + (4 + (2 + (2 + r)))) := by omega
  rw [hEq]
  exact rankGE_peel_int_m12 ⟨9, by decide⟩ (fun i : Fin 4 => (match i.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨8, by decide⟩ | 3 => ⟨9, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => (match i.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨8, by decide⟩ | 3 => ⟨9, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 4 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | 3, 3 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m21 ⟨0, by decide⟩ (fun i : Fin 4 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 4 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | 3, 3 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m10 ⟨4, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m20 ⟨7, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨7, by decide⟩ | 1 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 2 => (match i.val with | 0 => ⟨7, by decide⟩ | 1 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_reindex_int _ mm222 (fun i : Fin 4 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨5, by decide⟩ | 3 => ⟨6, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => (match i.val with | 0 => ⟨5, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨6, by decide⟩ | 3 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨4, by decide⟩ | 3 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (fun i : Fin 4 => match i.val with | 0 => (1 : Int) | 1 => (1 : Int) | 2 => (1 : Int) | 3 => (1 : Int) | _ => 0) (by decide) hCore
  ))))

/-! ## 2. Arbitrary-Field (`[CField K]`) Peeling Chains for SAT-Refuted Cores -/

def uk3_core : Tensor3 Int 6 3 9 := (restrictXZero uk3 ⟨5, by decide⟩)
/-- Over ANY field `K`, `R_K(uk3_core) ≥ r → R_K(uk3) ≥ 2 + r`. -/
theorem uk3_peel_to_uk3_core {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K uk3_core) r) :
    RankGE K (liftInt K uk3) (2 + r) := by
  have hEq : 2 + r = (2 + r) := by omega
  rw [hEq]
  exact rankGE_peel_int_m02 ⟨5, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨6, by decide⟩ | 1 => ⟨7, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (-1 : Int) | 1, 1 => (-1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact hCore
  )

def us3_core : Tensor3 Int 6 6 9 := (restrictXZero (restrictXZero us3 ⟨5, by decide⟩) ⟨0, by decide⟩)
/-- Over ANY field `K`, `R_K(us3_core) ≥ r → R_K(us3) ≥ 4 + r`. -/
theorem us3_peel_to_us3_core {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K us3_core) r) :
    RankGE K (liftInt K us3) (4 + r) := by
  have hEq : 4 + r = (3 + (1 + r)) := by omega
  rw [hEq]
  exact rankGE_peel_int_m02 ⟨5, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨6, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 3 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact hCore
  ))

def uw3_core : Tensor3 Int 6 6 9 := (restrictXZero (restrictXZero uw3 ⟨5, by decide⟩) ⟨0, by decide⟩)
/-- Over ANY field `K`, `R_K(uw3_core) ≥ r → R_K(uw3) ≥ 4 + r`. -/
theorem uw3_peel_to_uw3_core {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K uw3_core) r) :
    RankGE K (liftInt K uw3) (4 + r) := by
  have hEq : 4 + r = (3 + (1 + r)) := by omega
  rw [hEq]
  exact rankGE_peel_int_m02 ⟨5, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨6, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i : Fin 3 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 3 => match i.val, j.val with | 0, 0 => (-1 : Int) | 1, 1 => (-1 : Int) | 2, 2 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact hCore
  ))

def st3_p1 : Tensor3 Int 6 6 6 := (restrictYZero st3 ⟨5, by decide⟩)
/-- Over ANY field `K`, `R_K(st3_p1) ≥ r → R_K(st3) ≥ 1 + r`. -/
theorem st3_peel_to_st3_p1 {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K st3_p1) r) :
    RankGE K (liftInt K st3) (1 + r) := by
  have hEq : 1 + r = (1 + r) := by omega
  rw [hEq]
  exact rankGE_peel_int_m10 ⟨5, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact hCore
  )

def st3_core : Tensor3 Int 6 6 6 := (restrictXZero (restrictYZero st3 ⟨5, by decide⟩) ⟨0, by decide⟩)
/-- Over ANY field `K`, `R_K(st3_core) ≥ r → R_K(st3) ≥ 2 + r`. -/
theorem st3_peel_to_st3_core {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K st3_core) r) :
    RankGE K (liftInt K st3) (2 + r) := by
  have hEq : 2 + r = (1 + (1 + r)) := by omega
  rw [hEq]
  exact rankGE_peel_int_m10 ⟨5, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact hCore
  ))

def wt3_p1 : Tensor3 Int 6 6 6 := (restrictYZero wt3 ⟨5, by decide⟩)
/-- Over ANY field `K`, `R_K(wt3_p1) ≥ r → R_K(wt3) ≥ 1 + r`. -/
theorem wt3_peel_to_wt3_p1 {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K wt3_p1) r) :
    RankGE K (liftInt K wt3) (1 + r) := by
  have hEq : 1 + r = (1 + r) := by omega
  rw [hEq]
  exact rankGE_peel_int_m10 ⟨5, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact hCore
  )

def wt3_core : Tensor3 Int 6 6 6 := (restrictXZero (restrictYZero wt3 ⟨5, by decide⟩) ⟨0, by decide⟩)
/-- Over ANY field `K`, `R_K(wt3_core) ≥ r → R_K(wt3) ≥ 2 + r`. -/
theorem wt3_peel_to_wt3_core {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K wt3_core) r) :
    RankGE K (liftInt K wt3) (2 + r) := by
  have hEq : 2 + r = (1 + (1 + r)) := by omega
  rw [hEq]
  exact rankGE_peel_int_m10 ⟨5, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact hCore
  ))

def kt4_d2_f2 : Tensor3 Int 6 6 10 := (restrictXZero (restrictXZero kt4 ⟨0, by decide⟩) ⟨2, by decide⟩)
/-- Over ANY field `K`, `R_K(kt4_d2_f2) ≥ r → R_K(kt4) ≥ 2 + r`. -/
theorem kt4_peel_to_kt4_d2_f2 {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K kt4_d2_f2) r) :
    RankGE K (liftInt K kt4) (2 + r) := by
  have hEq : 2 + r = (1 + (1 + r)) := by omega
  rw [hEq]
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m02 ⟨2, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact hCore
  ))

def kt4_d2_f3 : Tensor3 Int 6 6 10 := (restrictXZero (restrictXZero kt4 ⟨0, by decide⟩) ⟨3, by decide⟩)
/-- Over ANY field `K`, `R_K(kt4_d2_f3) ≥ r → R_K(kt4) ≥ 2 + r`. -/
theorem kt4_peel_to_kt4_d2_f3 {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K kt4_d2_f3) r) :
    RankGE K (liftInt K kt4) (2 + r) := by
  have hEq : 2 + r = (1 + (1 + r)) := by omega
  rw [hEq]
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m02 ⟨3, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨6, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 10)) (fun i : Fin 1 => (match i.val with | 0 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (-1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact hCore
  ))

/-! ## 3. `char K ≠ 2` (`F3`, `Int`, `Q`) & `F2` Flattening and Koszul `K₁` Certificates -/

private theorem intToRing_F3_two_ne_zero : (intToRing F3).toFun 2 ≠ CRing.zero := by
  rw [intToRing_F3_eq]; decide

private def kt3_flat_rowM_int : Fin 6 → List (Fin 6 × Int) :=
  fun i : Fin 6 => match i.val with
    | 0 => [(⟨0, by decide⟩, (1 : Int)), (⟨3, by decide⟩, (1 : Int))]
    | 1 => [(⟨4, by decide⟩, (1 : Int))]
    | 2 => [(⟨2, by decide⟩, (-1 : Int))]
    | 3 => [(⟨0, by decide⟩, (1 : Int)), (⟨5, by decide⟩, (1 : Int))]
    | 4 => [(⟨1, by decide⟩, (1 : Int))]
    | 5 => [(⟨3, by decide⟩, (1 : Int)), (⟨5, by decide⟩, (1 : Int))]
    | _ => []
private def kt3_flat_colN_int : Fin 6 → List (Fin 6 × Int) :=
  fun i : Fin 6 => match i.val with
    | 0 => [(⟨0, by decide⟩, (1 : Int)), (⟨3, by decide⟩, (1 : Int)), (⟨5, by decide⟩, (-1 : Int))]
    | 1 => [(⟨4, by decide⟩, (2 : Int))]
    | 2 => [(⟨2, by decide⟩, (-2 : Int))]
    | 3 => [(⟨0, by decide⟩, (1 : Int)), (⟨3, by decide⟩, (-1 : Int)), (⟨5, by decide⟩, (1 : Int))]
    | 4 => [(⟨1, by decide⟩, (2 : Int))]
    | 5 => [(⟨0, by decide⟩, (-1 : Int)), (⟨3, by decide⟩, (1 : Int)), (⟨5, by decide⟩, (1 : Int))]
    | _ => []
/-- Mode-2 flattening certificate (`M * N = 2 • I`) over ANY field `K` with `char K ≠ 2`: `R_K(kt3) ≥ 6`. -/
theorem kt3_charNe2_rank_ge_6 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K kt3) 6 :=
  rankGE_sparse_flat_m2_charNe kt3 2 h2
    (fun i : Fin 6 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6))
    (fun i : Fin 6 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 6 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    kt3_flat_rowM_int kt3_flat_colN_int (by decide)
/-- Mode-2 flattening certificate over `F3`: `R_{F3}(kt3) ≥ 6`. -/
theorem kt3_f3_rank_ge_6 : RankGE F3 (mapTensor intToF3 kt3) 6 := by
  rw [← liftInt_F3_eq]; exact kt3_charNe2_rank_ge_6 intToRing_F3_two_ne_zero
/-- Integer rank lower bound via `intToF3`: `R_ℤ(kt3) ≥ 6`. -/
theorem kt3_int_rank_ge_6 : RankGE Int kt3 6 :=
  rank_ge_of_hom intToF3 kt3_f3_rank_ge_6
/-- Direct rational mode-2 flattening certificate: `R_ℚ(kt3) ≥ 6`. -/
theorem kt3_Q_rank_ge_6 : RankGE Q (mapTensor intToQ kt3) 6 := by
  rw [← liftInt_Q_eq]; exact kt3_charNe2_rank_ge_6 (intToRing_Q_ne_zero 2 (by omega))

private def kk3_flat_rowM_int : Fin 9 → List (Fin 9 × Int) :=
  fun i : Fin 9 => match i.val with
    | 0 => [(⟨0, by decide⟩, (-1 : Int)), (⟨4, by decide⟩, (-1 : Int))]
    | 1 => [(⟨5, by decide⟩, (-1 : Int))]
    | 2 => [(⟨2, by decide⟩, (1 : Int))]
    | 3 => [(⟨7, by decide⟩, (-1 : Int))]
    | 4 => [(⟨0, by decide⟩, (-1 : Int)), (⟨8, by decide⟩, (-1 : Int))]
    | 5 => [(⟨1, by decide⟩, (-1 : Int))]
    | 6 => [(⟨6, by decide⟩, (1 : Int))]
    | 7 => [(⟨3, by decide⟩, (-1 : Int))]
    | 8 => [(⟨4, by decide⟩, (-1 : Int)), (⟨8, by decide⟩, (-1 : Int))]
    | _ => []
private def kk3_flat_colN_int : Fin 9 → List (Fin 9 × Int) :=
  fun i : Fin 9 => match i.val with
    | 0 => [(⟨0, by decide⟩, (-1 : Int)), (⟨4, by decide⟩, (-1 : Int)), (⟨8, by decide⟩, (1 : Int))]
    | 1 => [(⟨5, by decide⟩, (-2 : Int))]
    | 2 => [(⟨2, by decide⟩, (2 : Int))]
    | 3 => [(⟨7, by decide⟩, (-2 : Int))]
    | 4 => [(⟨0, by decide⟩, (-1 : Int)), (⟨4, by decide⟩, (1 : Int)), (⟨8, by decide⟩, (-1 : Int))]
    | 5 => [(⟨1, by decide⟩, (-2 : Int))]
    | 6 => [(⟨6, by decide⟩, (2 : Int))]
    | 7 => [(⟨3, by decide⟩, (-2 : Int))]
    | 8 => [(⟨0, by decide⟩, (1 : Int)), (⟨4, by decide⟩, (-1 : Int)), (⟨8, by decide⟩, (-1 : Int))]
    | _ => []
/-- Mode-2 flattening certificate (`M * N = 2 • I`) over ANY field `K` with `char K ≠ 2`: `R_K(kk3) ≥ 9`. -/
theorem kk3_charNe2_rank_ge_9 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K kk3) 9 :=
  rankGE_sparse_flat_m2_charNe kk3 2 h2
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | 6 => ⟨6, by decide⟩ | 7 => ⟨7, by decide⟩ | 8 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨0, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    kk3_flat_rowM_int kk3_flat_colN_int (by decide)
/-- Mode-2 flattening certificate over `F3`: `R_{F3}(kk3) ≥ 9`. -/
theorem kk3_f3_rank_ge_9 : RankGE F3 (mapTensor intToF3 kk3) 9 := by
  rw [← liftInt_F3_eq]; exact kk3_charNe2_rank_ge_9 intToRing_F3_two_ne_zero
/-- Integer rank lower bound via `intToF3`: `R_ℤ(kk3) ≥ 9`. -/
theorem kk3_int_rank_ge_9 : RankGE Int kk3 9 :=
  rank_ge_of_hom intToF3 kk3_f3_rank_ge_9
/-- Direct rational mode-2 flattening certificate: `R_ℚ(kk3) ≥ 9`. -/
theorem kk3_Q_rank_ge_9 : RankGE Q (mapTensor intToQ kk3) 9 := by
  rw [← liftInt_Q_eq]; exact kk3_charNe2_rank_ge_9 (intToRing_Q_ne_zero 2 (by omega))

private def kk3_f2_flat_rowM : Fin 8 → List (Fin 8 × Int) :=
  fun i : Fin 8 => match i.val with
    | 0 => [(⟨0, by decide⟩, (1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 1 => [(⟨5, by decide⟩, (1 : Int))]
    | 2 => [(⟨2, by decide⟩, (1 : Int))]
    | 3 => [(⟨7, by decide⟩, (1 : Int))]
    | 4 => [(⟨0, by decide⟩, (1 : Int))]
    | 5 => [(⟨1, by decide⟩, (1 : Int))]
    | 6 => [(⟨6, by decide⟩, (1 : Int))]
    | 7 => [(⟨3, by decide⟩, (1 : Int))]
    | _ => []
private def kk3_f2_flat_colN : Fin 8 → List (Fin 8 × Int) :=
  fun i : Fin 8 => match i.val with
    | 0 => [(⟨4, by decide⟩, (1 : Int))]
    | 1 => [(⟨5, by decide⟩, (1 : Int))]
    | 2 => [(⟨2, by decide⟩, (1 : Int))]
    | 3 => [(⟨7, by decide⟩, (1 : Int))]
    | 4 => [(⟨0, by decide⟩, (1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 5 => [(⟨1, by decide⟩, (1 : Int))]
    | 6 => [(⟨6, by decide⟩, (1 : Int))]
    | 7 => [(⟨3, by decide⟩, (1 : Int))]
    | _ => []
/-- Mode-2 flattening certificate (`8 × 8`) over ANY field `K` with `char K = 2`: `R_K(kk3) ≥ 8`. -/
theorem kk3_char2_rank_ge_8 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 = CRing.zero) : RankGE K (liftInt K kk3) 8 :=
  rankGE_sparse_flat_m2_char2 h2 kk3
    (fun i : Fin 8 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | 6 => ⟨6, by decide⟩ | 7 => ⟨7, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9))
    (fun i : Fin 8 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 8 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨0, by decide⟩ | 7 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    kk3_f2_flat_rowM kk3_f2_flat_colN (by decide)
/-- Mode-2 flattening certificate (`8 × 8`) over `F2`: `R_{F2}(kk3) ≥ 8`. -/
theorem kk3_f2_rank_ge_8 : RankGE F2 (mapTensor intToF2 kk3) 8 := by
  rw [← liftInt_F2_eq]; exact kk3_char2_rank_ge_8 intToRing_F2_two_eq_zero

private def kg3_k1_rowM_int : Fin 27 → List (Fin 27 × Int) :=
  fun i : Fin 27 => match i.val with
    | 0 => [(⟨24, by decide⟩, (-1 : Int))]
    | 1 => [(⟨25, by decide⟩, (-1 : Int))]
    | 2 => [(⟨26, by decide⟩, (-1 : Int))]
    | 3 => [(⟨15, by decide⟩, (1 : Int))]
    | 4 => [(⟨16, by decide⟩, (1 : Int))]
    | 5 => [(⟨17, by decide⟩, (1 : Int))]
    | 6 => [(⟨12, by decide⟩, (-1 : Int)), (⟨18, by decide⟩, (1 : Int))]
    | 7 => [(⟨13, by decide⟩, (-1 : Int)), (⟨19, by decide⟩, (1 : Int))]
    | 8 => [(⟨14, by decide⟩, (-1 : Int)), (⟨20, by decide⟩, (1 : Int))]
    | 9 => [(⟨21, by decide⟩, (1 : Int))]
    | 10 => [(⟨22, by decide⟩, (1 : Int))]
    | 11 => [(⟨23, by decide⟩, (1 : Int))]
    | 12 => [(⟨6, by decide⟩, (-1 : Int)), (⟨18, by decide⟩, (-1 : Int))]
    | 13 => [(⟨7, by decide⟩, (-1 : Int)), (⟨19, by decide⟩, (-1 : Int))]
    | 14 => [(⟨8, by decide⟩, (-1 : Int)), (⟨20, by decide⟩, (-1 : Int))]
    | 15 => [(⟨3, by decide⟩, (1 : Int))]
    | 16 => [(⟨4, by decide⟩, (1 : Int))]
    | 17 => [(⟨5, by decide⟩, (1 : Int))]
    | 18 => [(⟨6, by decide⟩, (1 : Int)), (⟨12, by decide⟩, (-1 : Int))]
    | 19 => [(⟨7, by decide⟩, (1 : Int)), (⟨13, by decide⟩, (-1 : Int))]
    | 20 => [(⟨8, by decide⟩, (1 : Int)), (⟨14, by decide⟩, (-1 : Int))]
    | 21 => [(⟨9, by decide⟩, (1 : Int))]
    | 22 => [(⟨10, by decide⟩, (1 : Int))]
    | 23 => [(⟨11, by decide⟩, (1 : Int))]
    | 24 => [(⟨0, by decide⟩, (-1 : Int))]
    | 25 => [(⟨1, by decide⟩, (-1 : Int))]
    | 26 => [(⟨2, by decide⟩, (-1 : Int))]
    | _ => []
private def kg3_k1_colN_int : Fin 27 → List (Fin 27 × Int) :=
  fun i : Fin 27 => match i.val with
    | 0 => [(⟨24, by decide⟩, (-2 : Int))]
    | 1 => [(⟨25, by decide⟩, (-2 : Int))]
    | 2 => [(⟨26, by decide⟩, (-2 : Int))]
    | 3 => [(⟨15, by decide⟩, (2 : Int))]
    | 4 => [(⟨16, by decide⟩, (2 : Int))]
    | 5 => [(⟨17, by decide⟩, (2 : Int))]
    | 6 => [(⟨6, by decide⟩, (-1 : Int)), (⟨12, by decide⟩, (-1 : Int)), (⟨18, by decide⟩, (1 : Int))]
    | 7 => [(⟨7, by decide⟩, (-1 : Int)), (⟨13, by decide⟩, (-1 : Int)), (⟨19, by decide⟩, (1 : Int))]
    | 8 => [(⟨8, by decide⟩, (-1 : Int)), (⟨14, by decide⟩, (-1 : Int)), (⟨20, by decide⟩, (1 : Int))]
    | 9 => [(⟨21, by decide⟩, (2 : Int))]
    | 10 => [(⟨22, by decide⟩, (2 : Int))]
    | 11 => [(⟨23, by decide⟩, (2 : Int))]
    | 12 => [(⟨6, by decide⟩, (-1 : Int)), (⟨12, by decide⟩, (-1 : Int)), (⟨18, by decide⟩, (-1 : Int))]
    | 13 => [(⟨7, by decide⟩, (-1 : Int)), (⟨13, by decide⟩, (-1 : Int)), (⟨19, by decide⟩, (-1 : Int))]
    | 14 => [(⟨8, by decide⟩, (-1 : Int)), (⟨14, by decide⟩, (-1 : Int)), (⟨20, by decide⟩, (-1 : Int))]
    | 15 => [(⟨3, by decide⟩, (2 : Int))]
    | 16 => [(⟨4, by decide⟩, (2 : Int))]
    | 17 => [(⟨5, by decide⟩, (2 : Int))]
    | 18 => [(⟨6, by decide⟩, (1 : Int)), (⟨12, by decide⟩, (-1 : Int)), (⟨18, by decide⟩, (-1 : Int))]
    | 19 => [(⟨7, by decide⟩, (1 : Int)), (⟨13, by decide⟩, (-1 : Int)), (⟨19, by decide⟩, (-1 : Int))]
    | 20 => [(⟨8, by decide⟩, (1 : Int)), (⟨14, by decide⟩, (-1 : Int)), (⟨20, by decide⟩, (-1 : Int))]
    | 21 => [(⟨9, by decide⟩, (2 : Int))]
    | 22 => [(⟨10, by decide⟩, (2 : Int))]
    | 23 => [(⟨11, by decide⟩, (2 : Int))]
    | 24 => [(⟨0, by decide⟩, (-2 : Int))]
    | 25 => [(⟨1, by decide⟩, (-2 : Int))]
    | 26 => [(⟨2, by decide⟩, (-2 : Int))]
    | _ => []
/-- Koszul `K₁` (`27 × 27`, `M * N = 2 • I`) over ANY field `K` with `char K ≠ 2`: `R_K(kg3) ≥ 14`. -/
theorem kg3_charNe2_rank_ge_14 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K kg3) 14 :=
  rankGE_sparse_koszul_m0_charNe kg3 2 h2
    (fun i : Fin 27 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩ | 6 => ⟨0, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨0, by decide⟩ | 9 => ⟨1, by decide⟩ | 10 => ⟨1, by decide⟩ | 11 => ⟨1, by decide⟩ | 12 => ⟨1, by decide⟩ | 13 => ⟨1, by decide⟩ | 14 => ⟨1, by decide⟩ | 15 => ⟨1, by decide⟩ | 16 => ⟨1, by decide⟩ | 17 => ⟨1, by decide⟩ | 18 => ⟨2, by decide⟩ | 19 => ⟨2, by decide⟩ | 20 => ⟨2, by decide⟩ | 21 => ⟨2, by decide⟩ | 22 => ⟨2, by decide⟩ | 23 => ⟨2, by decide⟩ | 24 => ⟨2, by decide⟩ | 25 => ⟨2, by decide⟩ | 26 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 27 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | 6 => ⟨6, by decide⟩ | 7 => ⟨7, by decide⟩ | 8 => ⟨8, by decide⟩ | 9 => ⟨0, by decide⟩ | 10 => ⟨1, by decide⟩ | 11 => ⟨2, by decide⟩ | 12 => ⟨3, by decide⟩ | 13 => ⟨4, by decide⟩ | 14 => ⟨5, by decide⟩ | 15 => ⟨6, by decide⟩ | 16 => ⟨7, by decide⟩ | 17 => ⟨8, by decide⟩ | 18 => ⟨0, by decide⟩ | 19 => ⟨1, by decide⟩ | 20 => ⟨2, by decide⟩ | 21 => ⟨3, by decide⟩ | 22 => ⟨4, by decide⟩ | 23 => ⟨5, by decide⟩ | 24 => ⟨6, by decide⟩ | 25 => ⟨7, by decide⟩ | 26 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9))
    (fun i : Fin 27 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩ | 6 => ⟨0, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨0, by decide⟩ | 9 => ⟨1, by decide⟩ | 10 => ⟨1, by decide⟩ | 11 => ⟨1, by decide⟩ | 12 => ⟨1, by decide⟩ | 13 => ⟨1, by decide⟩ | 14 => ⟨1, by decide⟩ | 15 => ⟨1, by decide⟩ | 16 => ⟨1, by decide⟩ | 17 => ⟨1, by decide⟩ | 18 => ⟨2, by decide⟩ | 19 => ⟨2, by decide⟩ | 20 => ⟨2, by decide⟩ | 21 => ⟨2, by decide⟩ | 22 => ⟨2, by decide⟩ | 23 => ⟨2, by decide⟩ | 24 => ⟨2, by decide⟩ | 25 => ⟨2, by decide⟩ | 26 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 27 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | 6 => ⟨6, by decide⟩ | 7 => ⟨7, by decide⟩ | 8 => ⟨8, by decide⟩ | 9 => ⟨0, by decide⟩ | 10 => ⟨1, by decide⟩ | 11 => ⟨2, by decide⟩ | 12 => ⟨3, by decide⟩ | 13 => ⟨4, by decide⟩ | 14 => ⟨5, by decide⟩ | 15 => ⟨6, by decide⟩ | 16 => ⟨7, by decide⟩ | 17 => ⟨8, by decide⟩ | 18 => ⟨0, by decide⟩ | 19 => ⟨1, by decide⟩ | 20 => ⟨2, by decide⟩ | 21 => ⟨3, by decide⟩ | 22 => ⟨4, by decide⟩ | 23 => ⟨5, by decide⟩ | 24 => ⟨6, by decide⟩ | 25 => ⟨7, by decide⟩ | 26 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9))
    kg3_k1_rowM_int kg3_k1_colN_int (by decide)
/-- Koszul `K₁` certificate over `F3`: `R_{F3}(kg3) ≥ 14`. -/
theorem kg3_f3_rank_ge_14 : RankGE F3 (mapTensor intToF3 kg3) 14 := by
  rw [← liftInt_F3_eq]; exact kg3_charNe2_rank_ge_14 intToRing_F3_two_ne_zero
/-- Integer rank lower bound via `intToF3`: `R_ℤ(kg3) ≥ 14`. -/
theorem kg3_int_rank_ge_14 : RankGE Int kg3 14 :=
  rank_ge_of_hom intToF3 kg3_f3_rank_ge_14
/-- Direct rational Koszul `K₁` certificate: `R_ℚ(kg3) ≥ 14`. -/
theorem kg3_Q_rank_ge_14 : RankGE Q (mapTensor intToQ kg3) 14 := by
  rw [← liftInt_Q_eq]; exact kg3_charNe2_rank_ge_14 (intToRing_Q_ne_zero 2 (by omega))

private def uk3_core_k1_rowM_int : Fin 15 → List (Fin 15 × Int) :=
  fun i : Fin 15 => match i.val with
    | 0 => [(⟨14, by decide⟩, (1 : Int))]
    | 1 => [(⟨8, by decide⟩, (-1 : Int))]
    | 2 => [(⟨7, by decide⟩, (1 : Int)), (⟨12, by decide⟩, (-1 : Int))]
    | 3 => [(⟨11, by decide⟩, (-1 : Int))]
    | 4 => [(⟨10, by decide⟩, (1 : Int))]
    | 5 => [(⟨13, by decide⟩, (-1 : Int))]
    | 6 => [(⟨2, by decide⟩, (1 : Int)), (⟨12, by decide⟩, (1 : Int))]
    | 7 => [(⟨1, by decide⟩, (-1 : Int))]
    | 8 => [(⟨5, by decide⟩, (1 : Int))]
    | 9 => [(⟨4, by decide⟩, (-1 : Int))]
    | 10 => [(⟨2, by decide⟩, (-1 : Int)), (⟨7, by decide⟩, (1 : Int))]
    | 11 => [(⟨6, by decide⟩, (-1 : Int))]
    | 12 => [(⟨0, by decide⟩, (1 : Int))]
    | 13 => [(⟨9, by decide⟩, (-1 : Int))]
    | 14 => [(⟨3, by decide⟩, (1 : Int))]
    | _ => []
private def uk3_core_k1_colN_int : Fin 15 → List (Fin 15 × Int) :=
  fun i : Fin 15 => match i.val with
    | 0 => [(⟨14, by decide⟩, (2 : Int))]
    | 1 => [(⟨8, by decide⟩, (-2 : Int))]
    | 2 => [(⟨2, by decide⟩, (1 : Int)), (⟨7, by decide⟩, (1 : Int)), (⟨12, by decide⟩, (-1 : Int))]
    | 3 => [(⟨11, by decide⟩, (-2 : Int))]
    | 4 => [(⟨10, by decide⟩, (2 : Int))]
    | 5 => [(⟨13, by decide⟩, (-2 : Int))]
    | 6 => [(⟨2, by decide⟩, (1 : Int)), (⟨7, by decide⟩, (1 : Int)), (⟨12, by decide⟩, (1 : Int))]
    | 7 => [(⟨1, by decide⟩, (-2 : Int))]
    | 8 => [(⟨5, by decide⟩, (2 : Int))]
    | 9 => [(⟨4, by decide⟩, (-2 : Int))]
    | 10 => [(⟨2, by decide⟩, (-1 : Int)), (⟨7, by decide⟩, (1 : Int)), (⟨12, by decide⟩, (1 : Int))]
    | 11 => [(⟨6, by decide⟩, (-2 : Int))]
    | 12 => [(⟨0, by decide⟩, (2 : Int))]
    | 13 => [(⟨9, by decide⟩, (-2 : Int))]
    | 14 => [(⟨3, by decide⟩, (2 : Int))]
    | _ => []
/-- Koszul `K₁` (`15 × 15`, `M * N = 2 • I`) over ANY field `K` with `char K ≠ 2`: `R_K(uk3_core) ≥ 8`. -/
theorem uk3_core_charNe2_rank_ge_8 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K uk3_core) 8 :=
  rankGE_sparse_koszul_m1_charNe uk3_core 2 h2
    (fun i : Fin 15 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨1, by decide⟩ | 9 => ⟨1, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨2, by decide⟩ | 12 => ⟨2, by decide⟩ | 13 => ⟨2, by decide⟩ | 14 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 15 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨0, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨3, by decide⟩ | 9 => ⟨4, by decide⟩ | 10 => ⟨0, by decide⟩ | 11 => ⟨1, by decide⟩ | 12 => ⟨2, by decide⟩ | 13 => ⟨3, by decide⟩ | 14 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 6))
    (fun i : Fin 15 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨1, by decide⟩ | 9 => ⟨1, by decide⟩ | 10 => ⟨1, by decide⟩ | 11 => ⟨1, by decide⟩ | 12 => ⟨2, by decide⟩ | 13 => ⟨2, by decide⟩ | 14 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 15 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | 6 => ⟨0, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | 9 => ⟨3, by decide⟩ | 10 => ⟨4, by decide⟩ | 11 => ⟨5, by decide⟩ | 12 => ⟨0, by decide⟩ | 13 => ⟨1, by decide⟩ | 14 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 9))
    uk3_core_k1_rowM_int uk3_core_k1_colN_int (by decide)
/-- Combined peeling + Koszul `K₁` over ANY field `K` with `char K ≠ 2`: `R_K(uk3) ≥ 10`. -/
theorem uk3_charNe2_rank_ge_10 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K uk3) 10 :=
  uk3_peel_to_uk3_core (K := K) (r := 8) (uk3_core_charNe2_rank_ge_8 h2)
/-- Koszul `K₁` certificate over `F3`: `R_{F3}(uk3_core) ≥ 8`. -/
theorem uk3_core_f3_rank_ge_8 : RankGE F3 (mapTensor intToF3 uk3_core) 8 := by
  rw [← liftInt_F3_eq]; exact uk3_core_charNe2_rank_ge_8 intToRing_F3_two_ne_zero
/-- Combined peeling + Koszul `K₁` theorem over `F3`: `R_{F3}(uk3) ≥ 10`. -/
theorem uk3_f3_rank_ge_10 : RankGE F3 (mapTensor intToF3 uk3) 10 := by
  rw [← liftInt_F3_eq]; exact uk3_charNe2_rank_ge_10 intToRing_F3_two_ne_zero
/-- Integer rank lower bound via `intToF3`: `R_ℤ(uk3) ≥ 10`. -/
theorem uk3_int_rank_ge_10 : RankGE Int uk3 10 :=
  rank_ge_of_hom intToF3 uk3_f3_rank_ge_10
/-- Direct rational Koszul `K₁` certificate: `R_ℚ(uk3_core) ≥ 8`. -/
theorem uk3_core_Q_rank_ge_8 : RankGE Q (mapTensor intToQ uk3_core) 8 := by
  rw [← liftInt_Q_eq]; exact uk3_core_charNe2_rank_ge_8 (intToRing_Q_ne_zero 2 (by omega))
/-- Combined peeling + Koszul `K₁` theorem directly over `Q`: `R_ℚ(uk3) ≥ 10`. -/
theorem uk3_Q_rank_ge_10 : RankGE Q (mapTensor intToQ uk3) 10 := by
  rw [← liftInt_Q_eq]; exact uk3_charNe2_rank_ge_10 (intToRing_Q_ne_zero 2 (by omega))

/-! ## 3d. Complete `n = 2` Arbitrary-Field (`[CField K]`) Lower-Bound Classification (19/19) -/

/-- Over ANY field `K`, `R_K(uu2) ≥ 4` (complete Winograd peeling closure). -/
theorem uu2_rank_ge_4 {K : Type} [CField K] : RankGE K (liftInt K uu2) 4 := by
  change RankGE K (liftInt K uu2) (2 + (2 + 0))
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m10 ⟨2, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  ))

/-- Over ANY field `K`, `R_K(ut2) ≥ 4` (complete Winograd peeling closure). -/
theorem ut2_rank_ge_4 {K : Type} [CField K] : RankGE K (liftInt K ut2) 4 := by
  change RankGE K (liftInt K ut2) (2 + (2 + 0))
  exact rankGE_peel_int_m12 ⟨2, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m20 ⟨0, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  ))

/-- Over ANY field `K`, `R_K(kt2) ≥ 1` (complete Winograd peeling closure). -/
theorem kt2_rank_ge_1 {K : Type} [CField K] : RankGE K (liftInt K kt2) 1 := by
  change RankGE K (liftInt K kt2) (1 + 0)
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 1)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  )

/-- Over ANY field `K`, `R_K(ul2) ≥ 5` (complete Winograd peeling closure). -/
theorem ul2_rank_ge_5 {K : Type} [CField K] : RankGE K (liftInt K ul2) 5 := by
  change RankGE K (liftInt K ul2) (2 + (2 + (1 + 0)))
  exact rankGE_peel_int_m02 ⟨2, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m01 ⟨1, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  )))

/-- Over ANY field `K`, `R_K(uk2) ≥ 3` (complete Winograd peeling closure). -/
theorem uk2_rank_ge_3 {K : Type} [CField K] : RankGE K (liftInt K uk2) 3 := by
  change RankGE K (liftInt K uk2) (3 + 0)
  exact rankGE_peel_int_m10 ⟨0, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 3 => match i.val, j.val with | 0, 1 => (-1 : Int) | 1, 0 => (1 : Int) | 2, 2 => (-1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  )

/-- Over ANY field `K`, `R_K(ug2) ≥ 6` (complete Winograd peeling closure). -/
theorem ug2_rank_ge_6 {K : Type} [CField K] : RankGE K (liftInt K ug2) 6 := by
  change RankGE K (liftInt K ug2) (2 + (2 + (2 + 0)))
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m02 ⟨1, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 2 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m01 ⟨2, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 2 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  )))

/-- Over ANY field `K`, `R_K(gt2) ≥ 6` (complete Winograd peeling closure). -/
theorem gt2_rank_ge_6 {K : Type} [CField K] : RankGE K (liftInt K gt2) 6 := by
  change RankGE K (liftInt K gt2) (2 + (2 + (2 + 0)))
  exact rankGE_peel_int_m21 ⟨0, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m10 ⟨2, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
  exact rankGE_peel_int_m10 ⟨3, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  )))

/-- Over ANY field `K`, `R_K(kg2) ≥ 4` (complete Winograd peeling closure). -/
theorem kg2_rank_ge_4 {K : Type} [CField K] : RankGE K (liftInt K kg2) 4 := by
  change RankGE K (liftInt K kg2) (4 + 0)
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 4 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 4 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 4 => match i.val, j.val with | 0, 2 => (1 : Int) | 1, 3 => (1 : Int) | 2, 0 => (-1 : Int) | 3, 1 => (-1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  )

/-- Over ANY field `K`, `R_K(sk2) ≥ 3` (complete Winograd peeling closure). -/
theorem sk2_rank_ge_3 {K : Type} [CField K] : RankGE K (liftInt K sk2) 3 := by
  change RankGE K (liftInt K sk2) (3 + 0)
  exact rankGE_peel_int_m10 ⟨0, by decide⟩ (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 3 => match i.val, j.val with | 0, 1 => (-1 : Int) | 1, 0 => (1 : Int) | 2, 2 => (-1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  )

/-- Over ANY field `K`, `R_K(kk2) ≥ 1` (complete Winograd peeling closure). -/
theorem kk2_rank_ge_1 {K : Type} [CField K] : RankGE K (liftInt K kk2) 1 := by
  change RankGE K (liftInt K kk2) (1 + 0)
  exact rankGE_peel_int_m01 ⟨0, by decide⟩ (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 1)) (fun i : Fin 1 => (match i.val with | 0 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i j : Fin 1 => match i.val, j.val with | 0, 0 => (-1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_zero _
  )

private def us2_core_rowM_int : Fin 3 → List (Fin 3 × Int) :=
  fun i : Fin 3 => match i.val with
    | 0 => [(⟨0, by decide⟩, (1 : Int))]
    | 1 => [(⟨1, by decide⟩, (1 : Int))]
    | 2 => [(⟨2, by decide⟩, (1 : Int))]
    | _ => []
private def us2_core_colN_int : Fin 3 → List (Fin 3 × Int) :=
  fun i : Fin 3 => match i.val with
    | 0 => [(⟨0, by decide⟩, (1 : Int))]
    | 1 => [(⟨1, by decide⟩, (1 : Int))]
    | 2 => [(⟨2, by decide⟩, (1 : Int))]
    | _ => []
/-- Over ANY field `K`, `R_K(us2) ≥ 5` (lossless peel +2 and unimodular `3 × 3` mode-1 flattening). -/
theorem us2_rank_ge_5 {K : Type} [CField K] : RankGE K (liftInt K us2) 5 := by
  change RankGE K (liftInt K us2) (2 + 3)
  exact rankGE_peel_int_m02 ⟨2, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_sparse_flat_m1_charNe _ 1 (intToRing_one_ne_zero K)
      (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
      (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
      (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4))
      us2_core_rowM_int us2_core_colN_int (by decide)
  )

private def uw2_core_rowM_int : Fin 3 → List (Fin 3 × Int) :=
  fun i : Fin 3 => match i.val with
    | 0 => [(⟨0, by decide⟩, (1 : Int))]
    | 1 => [(⟨1, by decide⟩, (1 : Int))]
    | 2 => [(⟨2, by decide⟩, (1 : Int))]
    | _ => []
private def uw2_core_colN_int : Fin 3 → List (Fin 3 × Int) :=
  fun i : Fin 3 => match i.val with
    | 0 => [(⟨0, by decide⟩, (1 : Int))]
    | 1 => [(⟨1, by decide⟩, (1 : Int))]
    | 2 => [(⟨2, by decide⟩, (1 : Int))]
    | _ => []
/-- Over ANY field `K`, `R_K(uw2) ≥ 5` (lossless peel +2 and unimodular `3 × 3` mode-1 flattening). -/
theorem uw2_rank_ge_5 {K : Type} [CField K] : RankGE K (liftInt K uw2) 5 := by
  change RankGE K (liftInt K uw2) (2 + 3)
  exact rankGE_peel_int_m02 ⟨2, by decide⟩ (fun i : Fin 2 => (match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4)) (fun i : Fin 2 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3)) (fun i j : Fin 2 => match i.val, j.val with | 0, 0 => (-1 : Int) | 1, 1 => (1 : Int) | _, _ => (0 : Int)) (by decide) (by
    exact rankGE_sparse_flat_m1_charNe _ 1 (intToRing_one_ne_zero K)
      (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
      (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
      (fun i : Fin 3 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4))
      uw2_core_rowM_int uw2_core_colN_int (by decide)
  )

private def st2_k1_rowM_int : Fin 8 → List (Fin 8 × Int) :=
  fun i : Fin 8 => match i.val with
    | 0 => [(⟨5, by decide⟩, (1 : Int)), (⟨7, by decide⟩, (1 : Int))]
    | 1 => [(⟨4, by decide⟩, (-1 : Int)), (⟨6, by decide⟩, (1 : Int))]
    | 2 => [(⟨5, by decide⟩, (-1 : Int))]
    | 3 => [(⟨6, by decide⟩, (-1 : Int))]
    | 4 => [(⟨2, by decide⟩, (1 : Int))]
    | 5 => [(⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨0, by decide⟩, (-1 : Int)), (⟨2, by decide⟩, (-1 : Int))]
    | 7 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
private def st2_k1_colN_int : Fin 8 → List (Fin 8 × Int) :=
  fun i : Fin 8 => match i.val with
    | 0 => [(⟨7, by decide⟩, (1 : Int))]
    | 1 => [(⟨4, by decide⟩, (-1 : Int))]
    | 2 => [(⟨5, by decide⟩, (-1 : Int)), (⟨7, by decide⟩, (1 : Int))]
    | 3 => [(⟨4, by decide⟩, (-1 : Int)), (⟨6, by decide⟩, (-1 : Int))]
    | 4 => [(⟨0, by decide⟩, (-1 : Int)), (⟨2, by decide⟩, (1 : Int))]
    | 5 => [(⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨0, by decide⟩, (-1 : Int))]
    | 7 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
/-- Over ANY field `K`, `R_K(st2) ≥ 4` (unimodular `8 × 8` Koszul `K₁`). -/
theorem st2_rank_ge_4 {K : Type} [CField K] : RankGE K (liftInt K st2) 4 :=
  rankGE_sparse_koszul_m0_charNe st2 1 (intToRing_one_ne_zero K)
    (fun i : Fin 8 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 8 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨0, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 8 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 8 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨0, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    st2_k1_rowM_int st2_k1_colN_int (by decide)

private def wt2_k1_rowM_int : Fin 8 → List (Fin 8 × Int) :=
  fun i : Fin 8 => match i.val with
    | 0 => [(⟨5, by decide⟩, (1 : Int)), (⟨7, by decide⟩, (1 : Int))]
    | 1 => [(⟨4, by decide⟩, (-1 : Int)), (⟨6, by decide⟩, (1 : Int))]
    | 2 => [(⟨5, by decide⟩, (-1 : Int))]
    | 3 => [(⟨6, by decide⟩, (1 : Int))]
    | 4 => [(⟨2, by decide⟩, (1 : Int))]
    | 5 => [(⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨0, by decide⟩, (-1 : Int)), (⟨2, by decide⟩, (-1 : Int))]
    | 7 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
private def wt2_k1_colN_int : Fin 8 → List (Fin 8 × Int) :=
  fun i : Fin 8 => match i.val with
    | 0 => [(⟨7, by decide⟩, (1 : Int))]
    | 1 => [(⟨4, by decide⟩, (-1 : Int))]
    | 2 => [(⟨5, by decide⟩, (-1 : Int)), (⟨7, by decide⟩, (1 : Int))]
    | 3 => [(⟨4, by decide⟩, (1 : Int)), (⟨6, by decide⟩, (1 : Int))]
    | 4 => [(⟨0, by decide⟩, (-1 : Int)), (⟨2, by decide⟩, (1 : Int))]
    | 5 => [(⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨0, by decide⟩, (-1 : Int))]
    | 7 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
/-- Over ANY field `K`, `R_K(wt2) ≥ 4` (unimodular `8 × 8` Koszul `K₁`). -/
theorem wt2_rank_ge_4 {K : Type} [CField K] : RankGE K (liftInt K wt2) 4 :=
  rankGE_sparse_koszul_m0_charNe wt2 1 (intToRing_one_ne_zero K)
    (fun i : Fin 8 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 8 => (match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨0, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 8 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 8 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨0, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    wt2_k1_rowM_int wt2_k1_colN_int (by decide)

private def sg2_k1_rowM_int : Fin 12 → List (Fin 12 × Int) :=
  fun i : Fin 12 => match i.val with
    | 0 => [(⟨10, by decide⟩, (1 : Int))]
    | 1 => [(⟨11, by decide⟩, (1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int)), (⟨8, by decide⟩, (1 : Int))]
    | 3 => [(⟨7, by decide⟩, (-1 : Int)), (⟨9, by decide⟩, (1 : Int))]
    | 4 => [(⟨8, by decide⟩, (-1 : Int))]
    | 5 => [(⟨9, by decide⟩, (-1 : Int))]
    | 6 => [(⟨2, by decide⟩, (1 : Int))]
    | 7 => [(⟨3, by decide⟩, (1 : Int))]
    | 8 => [(⟨2, by decide⟩, (-1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 9 => [(⟨3, by decide⟩, (-1 : Int)), (⟨5, by decide⟩, (1 : Int))]
    | 10 => [(⟨0, by decide⟩, (-1 : Int))]
    | 11 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
private def sg2_k1_colN_int : Fin 12 → List (Fin 12 × Int) :=
  fun i : Fin 12 => match i.val with
    | 0 => [(⟨10, by decide⟩, (1 : Int))]
    | 1 => [(⟨11, by decide⟩, (1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int))]
    | 3 => [(⟨7, by decide⟩, (-1 : Int))]
    | 4 => [(⟨6, by decide⟩, (-1 : Int)), (⟨8, by decide⟩, (-1 : Int))]
    | 5 => [(⟨7, by decide⟩, (-1 : Int)), (⟨9, by decide⟩, (-1 : Int))]
    | 6 => [(⟨2, by decide⟩, (1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 7 => [(⟨3, by decide⟩, (1 : Int)), (⟨5, by decide⟩, (1 : Int))]
    | 8 => [(⟨4, by decide⟩, (1 : Int))]
    | 9 => [(⟨5, by decide⟩, (1 : Int))]
    | 10 => [(⟨0, by decide⟩, (-1 : Int))]
    | 11 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
/-- Over ANY field `K`, `R_K(sg2) ≥ 6` (unimodular `12 × 12` Koszul `K₁`). -/
theorem sg2_rank_ge_6 {K : Type} [CField K] : RankGE K (liftInt K sg2) 6 :=
  rankGE_sparse_koszul_m0_charNe sg2 1 (intToRing_one_ne_zero K)
    (fun i : Fin 12 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | 9 => ⟨2, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 12 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨3, by decide⟩ | 8 => ⟨0, by decide⟩ | 9 => ⟨1, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4))
    (fun i : Fin 12 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | 9 => ⟨2, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 12 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨3, by decide⟩ | 8 => ⟨0, by decide⟩ | 9 => ⟨1, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4))
    sg2_k1_rowM_int sg2_k1_colN_int (by decide)

private def wg2_k1_rowM_int : Fin 12 → List (Fin 12 × Int) :=
  fun i : Fin 12 => match i.val with
    | 0 => [(⟨10, by decide⟩, (-1 : Int))]
    | 1 => [(⟨11, by decide⟩, (-1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int)), (⟨8, by decide⟩, (1 : Int))]
    | 3 => [(⟨7, by decide⟩, (-1 : Int)), (⟨9, by decide⟩, (1 : Int))]
    | 4 => [(⟨8, by decide⟩, (-1 : Int))]
    | 5 => [(⟨9, by decide⟩, (-1 : Int))]
    | 6 => [(⟨2, by decide⟩, (1 : Int))]
    | 7 => [(⟨3, by decide⟩, (1 : Int))]
    | 8 => [(⟨2, by decide⟩, (1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 9 => [(⟨3, by decide⟩, (1 : Int)), (⟨5, by decide⟩, (1 : Int))]
    | 10 => [(⟨0, by decide⟩, (-1 : Int))]
    | 11 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
private def wg2_k1_colN_int : Fin 12 → List (Fin 12 × Int) :=
  fun i : Fin 12 => match i.val with
    | 0 => [(⟨10, by decide⟩, (-1 : Int))]
    | 1 => [(⟨11, by decide⟩, (-1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int))]
    | 3 => [(⟨7, by decide⟩, (-1 : Int))]
    | 4 => [(⟨6, by decide⟩, (-1 : Int)), (⟨8, by decide⟩, (-1 : Int))]
    | 5 => [(⟨7, by decide⟩, (-1 : Int)), (⟨9, by decide⟩, (-1 : Int))]
    | 6 => [(⟨2, by decide⟩, (1 : Int)), (⟨4, by decide⟩, (-1 : Int))]
    | 7 => [(⟨3, by decide⟩, (1 : Int)), (⟨5, by decide⟩, (-1 : Int))]
    | 8 => [(⟨4, by decide⟩, (1 : Int))]
    | 9 => [(⟨5, by decide⟩, (1 : Int))]
    | 10 => [(⟨0, by decide⟩, (-1 : Int))]
    | 11 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
/-- Over ANY field `K`, `R_K(wg2) ≥ 6` (unimodular `12 × 12` Koszul `K₁`). -/
theorem wg2_rank_ge_6 {K : Type} [CField K] : RankGE K (liftInt K wg2) 6 :=
  rankGE_sparse_koszul_m0_charNe wg2 1 (intToRing_one_ne_zero K)
    (fun i : Fin 12 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | 9 => ⟨2, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 12 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨3, by decide⟩ | 8 => ⟨0, by decide⟩ | 9 => ⟨1, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4))
    (fun i : Fin 12 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | 9 => ⟨2, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 12 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨3, by decide⟩ | 8 => ⟨0, by decide⟩ | 9 => ⟨1, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4))
    wg2_k1_rowM_int wg2_k1_colN_int (by decide)

private def ss2_k1_rowM_int : Fin 9 → List (Fin 9 × Int) :=
  fun i : Fin 9 => match i.val with
    | 0 => [(⟨8, by decide⟩, (1 : Int))]
    | 1 => [(⟨5, by decide⟩, (-1 : Int)), (⟨7, by decide⟩, (1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int))]
    | 3 => [(⟨7, by decide⟩, (-1 : Int))]
    | 4 => [(⟨2, by decide⟩, (1 : Int))]
    | 5 => [(⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨2, by decide⟩, (-1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 7 => [(⟨0, by decide⟩, (-1 : Int)), (⟨3, by decide⟩, (-1 : Int))]
    | 8 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
private def ss2_k1_colN_int : Fin 9 → List (Fin 9 × Int) :=
  fun i : Fin 9 => match i.val with
    | 0 => [(⟨8, by decide⟩, (1 : Int))]
    | 1 => [(⟨5, by decide⟩, (-1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int))]
    | 3 => [(⟨5, by decide⟩, (-1 : Int)), (⟨7, by decide⟩, (-1 : Int))]
    | 4 => [(⟨2, by decide⟩, (1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 5 => [(⟨0, by decide⟩, (-1 : Int)), (⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨4, by decide⟩, (1 : Int))]
    | 7 => [(⟨0, by decide⟩, (-1 : Int))]
    | 8 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
/-- Over ANY field `K`, `R_K(ss2) ≥ 5` (unimodular `9 × 9` Koszul `K₁`). -/
theorem ss2_rank_ge_5 {K : Type} [CField K] : RankGE K (liftInt K ss2) 5 :=
  rankGE_sparse_koszul_m0_charNe ss2 1 (intToRing_one_ne_zero K)
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨0, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨3, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4))
    ss2_k1_rowM_int ss2_k1_colN_int (by decide)

private def sw2_k1_rowM_int : Fin 9 → List (Fin 9 × Int) :=
  fun i : Fin 9 => match i.val with
    | 0 => [(⟨8, by decide⟩, (1 : Int))]
    | 1 => [(⟨5, by decide⟩, (1 : Int)), (⟨7, by decide⟩, (-1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int))]
    | 3 => [(⟨7, by decide⟩, (-1 : Int))]
    | 4 => [(⟨2, by decide⟩, (-1 : Int))]
    | 5 => [(⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨2, by decide⟩, (-1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 7 => [(⟨0, by decide⟩, (1 : Int)), (⟨3, by decide⟩, (-1 : Int))]
    | 8 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
private def sw2_k1_colN_int : Fin 9 → List (Fin 9 × Int) :=
  fun i : Fin 9 => match i.val with
    | 0 => [(⟨8, by decide⟩, (1 : Int))]
    | 1 => [(⟨5, by decide⟩, (1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int))]
    | 3 => [(⟨5, by decide⟩, (-1 : Int)), (⟨7, by decide⟩, (-1 : Int))]
    | 4 => [(⟨2, by decide⟩, (-1 : Int)), (⟨4, by decide⟩, (-1 : Int))]
    | 5 => [(⟨0, by decide⟩, (1 : Int)), (⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨4, by decide⟩, (1 : Int))]
    | 7 => [(⟨0, by decide⟩, (1 : Int))]
    | 8 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
/-- Over ANY field `K`, `R_K(sw2) ≥ 5` (unimodular `9 × 9` Koszul `K₁`). -/
theorem sw2_rank_ge_5 {K : Type} [CField K] : RankGE K (liftInt K sw2) 5 :=
  rankGE_sparse_koszul_m0_charNe sw2 1 (intToRing_one_ne_zero K)
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨0, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨3, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4))
    sw2_k1_rowM_int sw2_k1_colN_int (by decide)

private def ww2_k1_rowM_int : Fin 9 → List (Fin 9 × Int) :=
  fun i : Fin 9 => match i.val with
    | 0 => [(⟨8, by decide⟩, (-1 : Int))]
    | 1 => [(⟨5, by decide⟩, (1 : Int)), (⟨7, by decide⟩, (-1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int))]
    | 3 => [(⟨7, by decide⟩, (-1 : Int))]
    | 4 => [(⟨2, by decide⟩, (-1 : Int))]
    | 5 => [(⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨2, by decide⟩, (1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 7 => [(⟨0, by decide⟩, (1 : Int)), (⟨3, by decide⟩, (1 : Int))]
    | 8 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
private def ww2_k1_colN_int : Fin 9 → List (Fin 9 × Int) :=
  fun i : Fin 9 => match i.val with
    | 0 => [(⟨8, by decide⟩, (-1 : Int))]
    | 1 => [(⟨5, by decide⟩, (1 : Int))]
    | 2 => [(⟨6, by decide⟩, (-1 : Int))]
    | 3 => [(⟨5, by decide⟩, (-1 : Int)), (⟨7, by decide⟩, (-1 : Int))]
    | 4 => [(⟨2, by decide⟩, (-1 : Int)), (⟨4, by decide⟩, (1 : Int))]
    | 5 => [(⟨0, by decide⟩, (-1 : Int)), (⟨3, by decide⟩, (1 : Int))]
    | 6 => [(⟨4, by decide⟩, (1 : Int))]
    | 7 => [(⟨0, by decide⟩, (1 : Int))]
    | 8 => [(⟨1, by decide⟩, (-1 : Int))]
    | _ => []
/-- Over ANY field `K`, `R_K(ww2) ≥ 5` (unimodular `9 × 9` Koszul `K₁`). -/
theorem ww2_rank_ge_5 {K : Type} [CField K] : RankGE K (liftInt K ww2) 5 :=
  rankGE_sparse_koszul_m0_charNe ww2 1 (intToRing_one_ne_zero K)
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨0, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 3))
    (fun i : Fin 9 => (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨3, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩ : Fin 4))
    ww2_k1_rowM_int ww2_k1_colN_int (by decide)

/-! ## 4. Kernel-Checked Rank Witnesses (Any Ring, `char = 2`, `char ≠ 2`, `F2`, `F3`, `Q`) -/

private def kk3_f2_r8_terms : List SparseTerm :=
[
  ⟨1, [(1, 1)], [(2, 1)], [(0, 1), (1, 1), (2, 1), (5, 1), (8, 1)]⟩,
  ⟨1, [(1, 1)], [(0, 1)], [(0, 1), (3, 1), (6, 1), (7, 1), (8, 1)]⟩,
  ⟨1, [(1, 1), (2, 1)], [(0, 1)], [(0, 1), (3, 1), (4, 1), (5, 1), (6, 1)]⟩,
  ⟨1, [(1, 1), (2, 1)], [(0, 1), (1, 1), (2, 1)], [(0, 1), (5, 1), (8, 1)]⟩,
  ⟨1, [(0, 1), (1, 1)], [(2, 1)], [(2, 1), (3, 1), (4, 1), (5, 1), (8, 1)]⟩,
  ⟨1, [(0, 1), (1, 1)], [(0, 1), (1, 1), (2, 1)], [(0, 1), (3, 1), (8, 1)]⟩,
  ⟨1, [(0, 1), (1, 1), (2, 1)], [(0, 1), (2, 1)], [(0, 1), (4, 1), (5, 1)]⟩,
  ⟨1, [(0, 1), (1, 1), (2, 1)], [(0, 1), (1, 1)], [(0, 1), (3, 1), (5, 1), (8, 1)]⟩
]
/-- Explicit rank-8 decomposition of `kk3` over ANY ring `K` with `char K = 2` (kernel-verified). -/
theorem kk3_char2_hasRank_8 {K : Type} [CRing K]
    (h2 : (intToRing K).toFun 2 = CRing.zero) : HasRank K (liftInt K kk3) 8 :=
  hasRank_char2_of_sparse h2 kk3 kk3_f2_r8_terms (by decide)
/-- Explicit rank-8 decomposition of `kk3` over `F2` (corollary of `kk3_char2_hasRank_8`). -/
theorem kk3_f2_hasRank_8 : HasRank F2 (mapTensor intToF2 kk3) 8 := by
  rw [← liftInt_F2_eq]; exact kk3_char2_hasRank_8 intToRing_F2_two_eq_zero

private def ss2_f3_r5_terms : List SparseTerm :=
[
  ⟨1, [(1, 1)], [(0, 1), (2, 2)], [(1, 2), (2, 1)]⟩,
  ⟨1, [(1, 1), (2, 1)], [(1, 1), (2, 1)], [(2, 2), (3, 2)]⟩,
  ⟨1, [(1, 1), (2, 2)], [(1, 1), (2, 2)], [(2, 1), (3, 2)]⟩,
  ⟨1, [(0, 1), (1, 1)], [(0, 1), (1, 1)], [(0, 2), (1, 2)]⟩,
  ⟨1, [(0, 1), (1, 2)], [(0, 1), (1, 2)], [(0, 2), (1, 1)]⟩
]
/-- Explicit rank-5 decomposition of `ss2` over `F3` (kernel-verified). -/
theorem ss2_f3_hasRank_5 : HasRank F3 (mapTensor intToF3 ss2) 5 :=
  hasRank_F3_of_sparse ss2 ss2_f3_r5_terms (by decide)

private def uk3_f3_r10_terms : List SparseTerm :=
[
  ⟨1, [(5, 1)], [(1, 1)], [(0, 2), (6, 2)]⟩,
  ⟨1, [(0, 2), (1, 1), (2, 1), (3, 2), (5, 2)], [(0, 1), (1, 2), (2, 1)], [(1, 1), (3, 2)]⟩,
  ⟨1, [(0, 2), (1, 2), (2, 2), (3, 1), (5, 1)], [(0, 1), (1, 2), (2, 2)], [(1, 1), (3, 1)]⟩,
  ⟨1, [(0, 2), (1, 1), (3, 2), (4, 2)], [(1, 1), (2, 2)], [(1, 1), (2, 1), (3, 2)]⟩,
  ⟨1, [(4, 1), (5, 1)], [(2, 1)], [(1, 1), (2, 1), (4, 2)]⟩,
  ⟨1, [(2, 2), (5, 1)], [(0, 1), (1, 1)], [(0, 1), (3, 2)]⟩,
  ⟨1, [(3, 1), (5, 1)], [(2, 1)], [(2, 1), (5, 1)]⟩,
  ⟨1, [(5, 2)], [(2, 1)], [(1, 2), (2, 2), (4, 2), (5, 1), (7, 1)]⟩,
  ⟨1, [(1, 1), (2, 2), (5, 1)], [(0, 1)], [(0, 2), (3, 2)]⟩,
  ⟨1, [(0, 2), (1, 2), (3, 1), (4, 1)], [(1, 1), (2, 1)], [(1, 1), (2, 1), (3, 1)]⟩
]
/-- Explicit rank-10 decomposition of `uk3` over `F3` (kernel-verified). -/
theorem uk3_f3_hasRank_10 : HasRank F3 (mapTensor intToF3 uk3) 10 :=
  hasRank_F3_of_sparse uk3 uk3_f3_r10_terms (by decide)

private def st3_f3_r10_terms : List SparseTerm :=
[
  ⟨1, [(4, 1), (5, 2)], [(5, 1)], [(5, 2)]⟩,
  ⟨1, [(2, 1), (4, 2)], [(4, 1), (5, 1)], [(4, 2), (5, 2)]⟩,
  ⟨1, [(0, 1), (3, 2)], [(3, 1), (4, 1)], [(3, 2)]⟩,
  ⟨1, [(1, 1), (2, 2), (3, 1), (4, 2)], [(4, 1)], [(3, 2), (4, 1)]⟩,
  ⟨1, [(1, 1), (2, 2)], [(2, 1), (4, 2)], [(1, 1), (2, 2), (3, 2), (4, 1)]⟩,
  ⟨1, [(0, 1)], [(0, 1), (2, 1), (3, 2), (4, 2)], [(0, 1)]⟩,
  ⟨1, [(2, 1)], [(2, 1), (4, 1), (5, 1)], [(2, 1), (4, 1), (5, 1)]⟩,
  ⟨1, [(0, 2), (1, 2), (2, 2)], [(2, 1)], [(0, 2), (1, 2), (2, 2), (3, 1)]⟩,
  ⟨1, [(0, 2), (1, 1)], [(1, 1), (2, 1), (3, 2), (4, 2)], [(0, 2), (1, 1), (3, 2)]⟩,
  ⟨1, [(0, 2), (1, 2)], [(1, 1), (3, 1), (4, 1)], [(0, 1), (1, 1), (3, 1)]⟩
]
/-- Explicit rank-10 decomposition of `st3` over `F3` (kernel-verified). -/
theorem st3_f3_hasRank_10 : HasRank F3 (mapTensor intToF3 st3) 10 :=
  hasRank_F3_of_sparse st3 st3_f3_r10_terms (by decide)

private def kt4_d2_f2_r10_terms : List SparseTerm :=
[
  ⟨1, [(4, 1)], [(4, 1)], [(0, 1), (3, 1), (4, 1), (5, 1)]⟩,
  ⟨1, [(4, 1)], [(4, 1), (5, 1)], [(0, 1), (3, 1), (5, 1), (9, 1)]⟩,
  ⟨1, [(4, 1), (5, 1)], [(5, 1)], [(7, 1), (9, 1)]⟩,
  ⟨1, [(3, 1)], [(3, 1), (5, 1)], [(0, 1), (3, 1), (6, 1), (7, 1)]⟩,
  ⟨1, [(3, 1)], [(2, 1), (4, 1)], [(0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (8, 1)]⟩,
  ⟨1, [(3, 1)], [(2, 1), (3, 1), (4, 1)], [(0, 1), (1, 1), (3, 1), (4, 1), (6, 1)]⟩,
  ⟨1, [(1, 1)], [(1, 1), (5, 1)], [(0, 1), (7, 1)]⟩,
  ⟨1, [(1, 1), (3, 1)], [(2, 1)], [(1, 1), (8, 1)]⟩,
  ⟨1, [(1, 1), (3, 1)], [(2, 1), (3, 1)], [(1, 1)]⟩,
  ⟨1, [(1, 1), (3, 1), (4, 1)], [(5, 1)], [(0, 1), (3, 1), (7, 1)]⟩
]
/-- Explicit rank-10 decomposition of `kt4_d2_f2` over `F2` (kernel-verified). -/
theorem kt4_d2_f2_hasRank_10 : HasRank F2 (mapTensor intToF2 kt4_d2_f2) 10 :=
  hasRank_F2_of_sparse kt4_d2_f2 kt4_d2_f2_r10_terms (by decide)

private def kt4_d2_f3_r10_terms : List SparseTerm :=
[
  ⟨1, [(5, 1)], [(5, 1)], [(7, 1), (9, 1)]⟩,
  ⟨1, [(4, 1)], [(4, 1)], [(3, 1), (4, 1), (5, 1), (9, 1)]⟩,
  ⟨1, [(4, 1)], [(4, 1), (5, 2)], [(3, 2), (5, 2)]⟩,
  ⟨1, [(2, 1)], [(3, 1), (4, 2)], [(1, 2)]⟩,
  ⟨1, [(2, 1)], [(2, 1)], [(0, 1), (2, 1), (3, 1), (9, 1)]⟩,
  ⟨1, [(2, 1)], [(2, 1), (5, 2)], [(2, 2), (3, 2)]⟩,
  ⟨1, [(1, 1)], [(2, 1)], [(8, 1)]⟩,
  ⟨1, [(1, 1)], [(1, 1)], [(0, 1), (7, 1)]⟩,
  ⟨1, [(1, 1), (2, 1)], [(3, 1)], [(1, 1)]⟩,
  ⟨1, [(1, 1), (2, 1), (4, 1)], [(5, 1)], [(3, 2)]⟩
]
/-- Explicit rank-10 decomposition of `kt4_d2_f3` over `F3` (kernel-verified). -/
theorem kt4_d2_f3_hasRank_10 : HasRank F3 (mapTensor intToF3 kt4_d2_f3) 10 :=
  hasRank_F3_of_sparse kt4_d2_f3 kt4_d2_f3_r10_terms (by decide)

/-- Trivial `3 × 3` upper bound: `R_R(kk3) ≤ 9` over EVERY commutative ring `R`. -/
theorem kk3_hasRank_9 {R : Type} [CRing R] : HasRank R (liftInt R kk3) 9 :=
  hasRank_trivial_d0_d1 (liftInt R kk3)

private def kt3_z_r6_terms : List SparseTerm :=
[
  ⟨1, [(1, 1)], [(1, 1)], [(0, 1), (5, 1)]⟩,
  ⟨1, [(0, 1)], [(1, 1)], [(4, 1)]⟩,
  ⟨1, [(2, 1)], [(2, 1)], [(3, 1), (5, 1)]⟩,
  ⟨1, [(0, 1)], [(2, 1)], [(2, -1)]⟩,
  ⟨1, [(1, 1)], [(2, 1)], [(1, 1)]⟩,
  ⟨1, [(0, 1)], [(0, 1)], [(0, 1), (3, 1)]⟩
]
/-- Exact integer (`D = 1`) rank-6 decomposition of `kt3` over EVERY commutative ring `R`. -/
theorem kt3_hasRank_6 {R : Type} [CRing R] : HasRank R (liftInt R kt3) 6 :=
  hasRank_anyRing_of_sparse kt3 kt3_z_r6_terms (by decide)

private def ss2_Q_r5_terms : List SparseTerm :=
[
  ⟨2, [(1, 1), (2, -1)], [(1, 1), (2, -1)], [(3, 1)]⟩,
  ⟨1, [(0, 1), (1, 1)], [(0, 1), (1, 1)], [(0, 1), (1, 1), (2, 1), (3, 1)]⟩,
  ⟨2, [(0, 1), (2, -1)], [(1, 1)], [(2, -1), (3, -1)]⟩,
  ⟨1, [(0, 1), (1, -1)], [(0, 1), (1, -1)], [(0, 1), (1, -1), (2, -1), (3, -1)]⟩,
  ⟨2, [(1, 1)], [(0, 1), (2, -1)], [(1, -1), (3, -1)]⟩
]
/-- Exact dyadic (`D = 2`) rank-5 decomposition of `ss2` over ANY field `K` with `char K ≠ 2`. -/
theorem ss2_charNe2_hasRank_5 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K ss2) 5 :=
  hasRank_charNe_of_sparse ss2 2 h2 ss2_Q_r5_terms (by decide)
/-- Exact dyadic (`D = 2`) rank-5 decomposition of `ss2` over `Q` (corollary). -/
theorem ss2_Q_hasRank_5 : HasRank Q (mapTensor intToQ ss2) 5 := by
  rw [← liftInt_Q_eq]; exact ss2_charNe2_hasRank_5 (intToRing_Q_ne_zero 2 (by omega))

private def uk3_Q_r10_terms : List SparseTerm :=
[
  ⟨2, [(5, 1)], [(1, 1)], [(0, -1), (6, -1)]⟩,
  ⟨1, [(0, 1), (1, -1), (2, -1), (3, 1), (5, 1)], [(0, 1), (1, -1), (2, 1)], [(1, 1), (3, -1)]⟩,
  ⟨1, [(0, 1), (1, 1), (2, 1), (3, -1), (5, -1)], [(0, 1), (1, -1), (2, -1)], [(1, 1), (3, 1)]⟩,
  ⟨1, [(0, 1), (1, -1), (3, 1), (4, 1)], [(1, 1), (2, -1)], [(1, 1), (2, 1), (3, -1)]⟩,
  ⟨1, [(4, 2), (5, -1)], [(2, 1)], [(1, 1), (2, 1), (4, -1)]⟩,
  ⟨1, [(2, 1), (5, -1)], [(0, 1), (1, -2)], [(0, 1), (3, -1)]⟩,
  ⟨2, [(3, 1), (5, 1)], [(2, 1)], [(2, 1), (5, 1)]⟩,
  ⟨1, [(5, 1)], [(2, 1)], [(1, -1), (2, -1), (4, -1), (5, -2), (7, -2)]⟩,
  ⟨1, [(1, 2), (2, 1), (5, -1)], [(0, 1)], [(0, -1), (3, -1)]⟩,
  ⟨1, [(0, 1), (1, 1), (3, -1), (4, -1)], [(1, 1), (2, 1)], [(1, 1), (2, 1), (3, 1)]⟩
]
/-- Exact dyadic (`D = 2`) rank-10 decomposition of `uk3` over ANY field `K` with `char K ≠ 2`. -/
theorem uk3_charNe2_hasRank_10 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K uk3) 10 :=
  hasRank_charNe_of_sparse uk3 2 h2 uk3_Q_r10_terms (by decide)
/-- Exact dyadic (`D = 2`) rank-10 decomposition of `uk3` over `Q` (corollary). -/
theorem uk3_Q_hasRank_10 : HasRank Q (mapTensor intToQ uk3) 10 := by
  rw [← liftInt_Q_eq]; exact uk3_charNe2_hasRank_10 (intToRing_Q_ne_zero 2 (by omega))

private def st3_Q_r10_terms : List SparseTerm :=
[
  ⟨2, [(4, 1), (5, -1)], [(5, 1)], [(5, -1)]⟩,
  ⟨2, [(2, 1), (4, -1)], [(4, 1), (5, 1)], [(4, -1), (5, -1)]⟩,
  ⟨2, [(0, 1), (3, -1)], [(3, 1), (4, 1)], [(3, -1)]⟩,
  ⟨2, [(1, 1), (2, -1), (3, 1), (4, -1)], [(4, 1)], [(3, -1), (4, 1)]⟩,
  ⟨2, [(1, 1), (2, -1)], [(2, 1), (4, -1)], [(1, 1), (2, -1), (3, -1), (4, 1)]⟩,
  ⟨2, [(0, 1)], [(0, 1), (2, 1), (3, -1), (4, -1)], [(0, 1)]⟩,
  ⟨2, [(2, 1)], [(2, 1), (4, 1), (5, 1)], [(2, 1), (4, 1), (5, 1)]⟩,
  ⟨1, [(0, 1), (1, 1), (2, -2)], [(2, 1)], [(0, -1), (1, -1), (2, 2), (3, 1)]⟩,
  ⟨1, [(0, 1), (1, -1)], [(1, 1), (2, 1), (3, -1), (4, -1)], [(0, -1), (1, 1), (3, -1)]⟩,
  ⟨1, [(0, 1), (1, 1)], [(1, 1), (3, 1), (4, 1)], [(0, 1), (1, 1), (3, 1)]⟩
]
/-- Exact dyadic (`D = 2`) rank-10 decomposition of `st3` over ANY field `K` with `char K ≠ 2`. -/
theorem st3_charNe2_hasRank_10 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K st3) 10 :=
  hasRank_charNe_of_sparse st3 2 h2 st3_Q_r10_terms (by decide)
/-- Exact dyadic (`D = 2`) rank-10 decomposition of `st3` over `Q` (corollary). -/
theorem st3_Q_hasRank_10 : HasRank Q (mapTensor intToQ st3) 10 := by
  rw [← liftInt_Q_eq]; exact st3_charNe2_hasRank_10 (intToRing_Q_ne_zero 2 (by omega))

private def kg3_Q_r14_terms : List SparseTerm :=
[
  ⟨1, [(0, 1), (1, -1), (2, 1)], [(0, 1), (1, -1), (5, 1), (6, -1), (7, 1)], [(0, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, -1)]⟩,
  ⟨1, [(0, 1), (1, -1), (2, 1)], [(0, 1), (5, 1), (7, 1), (8, -1)], [(0, -1), (1, -1), (3, -1), (4, -1), (5, -1), (6, 1), (7, 1)]⟩,
  ⟨1, [(0, 1), (2, 1)], [(0, 1), (1, -1), (3, 1), (4, -1), (5, -1), (6, -1), (7, 1)], [(0, -1), (2, -1), (3, -1), (5, -1), (6, -1)]⟩,
  ⟨2, [(0, 1)], [(0, 1), (1, 1), (2, -1), (4, 1)], [(0, 2), (2, 1), (3, 1), (5, 2)]⟩,
  ⟨1, [(0, 1), (2, -1)], [(0, 1), (3, 1), (5, -1), (7, -1), (8, 1)], [(0, 1), (1, 1), (5, -1), (6, 1), (7, 1)]⟩,
  ⟨1, [(0, 1), (1, 1), (2, -1)], [(0, 1), (5, 1), (7, -1), (8, 1)], [(0, 1), (2, 1), (6, -1)]⟩,
  ⟨1, [(1, 1), (2, -2)], [(5, 1), (6, 1), (7, 1), (8, -1)], [(3, -2), (4, -2), (5, -2), (6, -2), (8, -1)]⟩,
  ⟨1, [(0, 1), (1, 1), (2, -1)], [(1, 1), (6, -1), (8, 1)], [(0, -2), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (7, -1)]⟩,
  ⟨1, [(0, 1), (2, 1)], [(1, 1), (4, 1), (6, 1), (8, -1)], [(0, 1), (1, 1), (5, -1), (6, -1), (7, -1)]⟩,
  ⟨1, [(1, 1)], [(2, 2), (5, 1)], [(0, -2), (1, -2), (2, -2), (3, -1), (4, -1), (5, -1), (8, -1)]⟩,
  ⟨1, [(0, 1), (2, -1)], [(0, 1), (1, -1), (3, 1), (4, -1), (5, -1), (6, 1), (7, -1)], [(0, -2), (1, -1), (2, -1), (3, -1), (7, -1)]⟩,
  ⟨1, [(1, 1), (2, -2)], [(5, 2), (6, 1), (7, 1), (8, -1)], [(3, 1), (4, 1), (5, 1), (6, 2), (8, 1)]⟩,
  ⟨1, [(1, 1)], [(2, 2), (5, 1), (6, -1), (7, 1), (8, 1)], [(0, 2), (1, 2), (2, 2), (3, 1), (4, 1), (5, 1)]⟩,
  ⟨2, [(0, 1)], [(0, 1), (1, 1), (2, -1), (3, -1), (4, 2), (5, 1)], [(0, -2), (2, -1), (3, -1), (5, -1)]⟩
]
/-- Exact dyadic (`D = 2`) rank-14 decomposition of `kg3` over ANY field `K` with `char K ≠ 2`. -/
theorem kg3_charNe2_hasRank_14 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K kg3) 14 :=
  hasRank_charNe_of_sparse kg3 2 h2 kg3_Q_r14_terms (by decide)
/-- Exact dyadic (`D = 2`) rank-14 decomposition of `kg3` over `Q` (corollary). -/
theorem kg3_Q_hasRank_14 : HasRank Q (mapTensor intToQ kg3) 14 := by
  rw [← liftInt_Q_eq]; exact kg3_charNe2_hasRank_14 (intToRing_Q_ne_zero 2 (by omega))

/-- Exact rank-14 decomposition of `kg3` over `F3` (corollary of `kg3_charNe2_hasRank_14`). -/
theorem kg3_f3_hasRank_14 : HasRank F3 (mapTensor intToF3 kg3) 14 := by
  rw [← liftInt_F3_eq]; exact kg3_charNe2_hasRank_14 intToRing_F3_two_ne_zero

private def ss3_Q_r14_terms : List SparseTerm :=
[
  ⟨1, [(0, 1), (1, -1), (4, -1), (5, -1)], [(2, 1), (4, -1)], [(0, 1), (1, -1), (2, 1), (3, -1), (4, -1), (5, -1)]⟩,
  ⟨2, [(0, 1), (2, 1), (3, -1), (4, -1)], [(4, 1)], [(3, -1), (4, -1), (5, -1)]⟩,
  ⟨2, [(4, 1)], [(0, 1), (2, -1), (3, -1), (4, 1)], [(1, 1), (4, 1), (7, -1)]⟩,
  ⟨1, [(0, 1), (1, 1), (2, 1), (4, 1)], [(0, 1), (1, 1), (2, -1), (4, -1)], [(0, 1), (1, 1), (3, 1), (4, 1)]⟩,
  ⟨2, [(2, 1), (4, 1), (5, 1)], [(2, 1), (4, 1), (5, -1)], [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, 1), (7, 1), (8, 1)]⟩,
  ⟨2, [(1, 1), (3, -1)], [(1, 1), (3, -1)], [(4, 1)]⟩,
  ⟨1, [(2, 1), (4, -1)], [(0, 1), (1, -1), (4, 1), (5, -1)], [(0, 1), (1, -1), (3, -1), (4, -1), (6, 1), (7, -1)]⟩,
  ⟨2, [(0, 1), (3, -1)], [(1, 1), (4, -1)], [(3, -1), (4, -1)]⟩,
  ⟨2, [(4, 1), (5, 1)], [(2, 1), (5, -1)], [(0, 1), (2, 1), (7, -1), (8, -1)]⟩,
  ⟨2, [(1, 1), (4, 1)], [(0, 1), (3, -1)], [(1, -1), (4, -1)]⟩,
  ⟨1, [(0, 1), (1, 1), (2, 2), (4, 1), (5, 1)], [(2, 1), (4, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]⟩,
  ⟨1, [(0, 1), (1, -1), (2, -1), (4, 1)], [(0, 1), (1, -1), (2, -1), (4, 1)], [(0, 1), (1, -1), (3, -1), (4, -1)]⟩,
  ⟨2, [(2, 1), (5, 1)], [(4, 1), (5, -1)], [(1, 1), (3, 1), (4, 1), (5, 1), (6, -1), (8, -1)]⟩,
  ⟨1, [(2, 1), (4, 1)], [(0, 1), (1, 1), (2, -2), (4, -1), (5, 1)], [(0, -1), (1, -1), (3, -1), (4, -1), (6, 1), (7, 1)]⟩
]
/-- Exact dyadic (`D = 2`) rank-14 decomposition of `ss3` over ANY field `K` with `char K ≠ 2`. -/
theorem ss3_charNe2_hasRank_14 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K ss3) 14 :=
  hasRank_charNe_of_sparse ss3 2 h2 ss3_Q_r14_terms (by decide)
/-- Exact dyadic (`D = 2`) rank-14 decomposition of `ss3` over `Q` (corollary). -/
theorem ss3_Q_hasRank_14 : HasRank Q (mapTensor intToQ ss3) 14 := by
  rw [← liftInt_Q_eq]; exact ss3_charNe2_hasRank_14 (intToRing_Q_ne_zero 2 (by omega))
/-- Exact rank-14 decomposition of `ss3` over `F3` (corollary). -/
theorem ss3_f3_hasRank_14 : HasRank F3 (mapTensor intToF3 ss3) 14 := by
  rw [← liftInt_F3_eq]; exact ss3_charNe2_hasRank_14 intToRing_F3_two_ne_zero

private def sw3_Q_r14_terms : List SparseTerm :=
[
  ⟨1, [(1, 1), (2, -1), (3, 1), (4, -1)], [(4, 1), (5, -1)], [(1, 2), (4, -1), (5, 1), (7, -1), (8, -1)]⟩,
  ⟨2, [(1, 1), (3, 1), (4, -1)], [(0, 1), (3, 1), (5, 1)], [(1, 1), (4, -1), (7, -1)]⟩,
  ⟨2, [(0, 1), (2, -1), (3, -1), (5, 1)], [(2, 1)], [(1, -1), (2, 1), (6, -1), (7, -1)]⟩,
  ⟨1, [(1, 1), (2, -1), (3, 1), (4, -1)], [(0, 1), (1, -1)], [(0, 1), (1, -1), (3, 1), (4, 1), (7, 2)]⟩,
  ⟨2, [(3, 1), (4, -1)], [(0, 1), (2, -1), (3, 1), (4, 1)], [(1, -1), (4, 1)]⟩,
  ⟨1, [(0, 1), (2, 1), (3, -1), (4, 1)], [(0, 1), (1, -1), (2, -1)], [(0, 1), (1, -1), (3, 1), (4, 1), (6, 1), (7, 1)]⟩,
  ⟨2, [(1, 1), (3, 1)], [(1, 1), (2, 1), (3, 1), (5, 1)], [(4, 1), (7, 1)]⟩,
  ⟨1, [(0, 1), (2, -1), (3, -1), (4, 1)], [(0, 1), (1, 1), (2, -1)], [(0, -1), (1, -1), (3, 1), (4, 1), (6, -1), (7, -1)]⟩,
  ⟨1, [(1, 1), (2, 1), (3, 1), (4, -1), (5, -2)], [(4, 1), (5, 1)], [(4, 1), (5, -1), (7, 1), (8, -1)]⟩,
  ⟨1, [(0, 2), (1, -1), (2, -1), (3, -1), (4, 1)], [(0, 1), (1, 1)], [(0, 1), (1, 1), (3, -1), (4, -1)]⟩,
  ⟨1, [(1, 1), (2, 1), (3, 1), (5, -1)], [(2, 1), (4, 1), (5, 1)], [(1, -1), (2, 1), (4, -1), (5, 1), (7, -1), (8, 1)]⟩,
  ⟨1, [(1, 1), (2, -1), (3, 1), (5, -1)], [(2, 1), (4, -1), (5, 1)], [(1, 1), (2, -1), (4, -1), (5, 1), (7, -1), (8, -1)]⟩,
  ⟨2, [(3, 1), (5, -1)], [(2, 1), (4, -1)], [(1, -1), (2, 1), (4, 1), (5, -1)]⟩,
  ⟨2, [(0, 1), (3, -1)], [(1, 1), (2, 1)], [(3, 1), (4, 1), (6, 1), (7, 1)]⟩
]
/-- Exact dyadic (`D = 2`) rank-14 decomposition of `sw3` over ANY field `K` with `char K ≠ 2`. -/
theorem sw3_charNe2_hasRank_14 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K sw3) 14 :=
  hasRank_charNe_of_sparse sw3 2 h2 sw3_Q_r14_terms (by decide)
/-- Exact dyadic (`D = 2`) rank-14 decomposition of `sw3` over `Q` (corollary). -/
theorem sw3_Q_hasRank_14 : HasRank Q (mapTensor intToQ sw3) 14 := by
  rw [← liftInt_Q_eq]; exact sw3_charNe2_hasRank_14 (intToRing_Q_ne_zero 2 (by omega))
/-- Exact rank-14 decomposition of `sw3` over `F3` (corollary). -/
theorem sw3_f3_hasRank_14 : HasRank F3 (mapTensor intToF3 sw3) 14 := by
  rw [← liftInt_F3_eq]; exact sw3_charNe2_hasRank_14 intToRing_F3_two_ne_zero

private def ss3_z_r15_terms : List SparseTerm :=
[
  ⟨1, [(1, 1), (2, 1)], [(0, 1), (1, -1), (2, -1), (4, 1)], [(1, 1), (2, 1)]⟩,
  ⟨1, [(0, 1), (2, 1)], [(0, 1), (1, -1)], [(0, 1), (2, 1)]⟩,
  ⟨1, [(2, 1), (4, 1), (5, 1)], [(2, 1), (4, 1), (5, -1)], [(6, 1), (7, 1), (8, 1)]⟩,
  ⟨1, [(0, 1), (1, 1)], [(0, 1), (2, -1)], [(0, 1), (1, 1)]⟩,
  ⟨1, [(0, 1), (1, 1), (2, 1)], [(0, 1), (1, -1), (2, -1)], [(0, -1), (1, -1), (2, -1)]⟩,
  ⟨1, [(1, 1)], [(0, 1), (2, -1), (3, -1), (4, 1)], [(1, -1), (3, 1)]⟩,
  ⟨1, [(1, 1), (3, 1)], [(3, 1), (4, -1)], [(3, 1), (4, 1)]⟩,
  ⟨1, [(3, 1), (4, 1)], [(1, 1), (3, -1)], [(4, -1), (5, -1)]⟩,
  ⟨1, [(2, 1)], [(0, 1), (1, -1), (4, 1), (5, -1)], [(2, -1), (6, 1)]⟩,
  ⟨1, [(2, 1), (5, 1)], [(4, 1), (5, -1)], [(6, -1), (8, -1)]⟩,
  ⟨1, [(1, 1), (3, 1), (4, 1)], [(1, 1), (3, -1), (4, 1)], [(3, 1), (4, 1), (5, 1)]⟩,
  ⟨1, [(2, 1), (4, 1)], [(1, 1), (2, -1), (4, -1), (5, 1)], [(6, 1), (7, 1)]⟩,
  ⟨1, [(1, 1), (4, 1)], [(1, 1), (2, -1), (3, -1), (4, 1)], [(3, -1), (5, -1)]⟩,
  ⟨1, [(4, 1), (5, 1)], [(2, 1), (5, -1)], [(7, -1), (8, -1)]⟩,
  ⟨1, [(4, 1)], [(1, 1), (2, -1), (3, -1), (5, 1)], [(5, 1), (7, -1)]⟩
]
/-- Exact integer (`D = 1`) rank-15 decomposition of `ss3` over EVERY commutative ring `R`. -/
theorem ss3_hasRank_15 {R : Type} [CRing R] : HasRank R (liftInt R ss3) 15 :=
  hasRank_anyRing_of_sparse ss3 ss3_z_r15_terms (by decide)

private def sw3_z_r15_terms : List SparseTerm :=
[
  ⟨1, [(1, 1), (2, -1), (3, -1), (5, 1)], [(4, 1)], [(5, -1), (7, -1)]⟩,
  ⟨1, [(1, 1), (3, -1), (4, 1)], [(1, 1), (3, 1), (4, -1)], [(1, 1), (4, 1), (7, 1)]⟩,
  ⟨1, [(1, 1), (3, -1)], [(3, 1), (4, -1)], [(4, -1), (7, -1)]⟩,
  ⟨1, [(0, 1), (2, -1)], [(0, 1), (1, -1)], [(0, 1), (3, 1)]⟩,
  ⟨1, [(2, 1), (5, -1)], [(4, 1), (5, 1)], [(5, -1), (8, -1)]⟩,
  ⟨1, [(3, 1), (4, -1)], [(1, 1), (3, 1)], [(1, 1), (4, 1)]⟩,
  ⟨1, [(4, 1), (5, -1)], [(2, 1), (5, 1)], [(2, -1), (8, -1)]⟩,
  ⟨1, [(0, 1), (1, -1), (2, -1), (4, 1)], [(1, 1), (2, 1)], [(3, -1), (6, -1)]⟩,
  ⟨1, [(1, 1), (2, -1), (3, -1), (4, 1)], [(1, 1), (4, -1)], [(1, -1), (7, -1)]⟩,
  ⟨1, [(2, 1), (4, 1), (5, -1)], [(2, 1), (4, 1), (5, 1)], [(2, 1), (5, 1), (8, 1)]⟩,
  ⟨1, [(0, 1), (1, -1)], [(0, 1), (2, -1)], [(0, 1), (6, 1)]⟩,
  ⟨1, [(0, 1), (2, -1), (3, -1), (4, 1)], [(1, 1)], [(1, 1), (3, 1)]⟩,
  ⟨1, [(0, 1), (1, -1), (2, -1)], [(0, 1), (1, -1), (2, -1)], [(0, -1), (3, -1), (6, -1)]⟩,
  ⟨1, [(1, 1), (2, -1), (4, -1), (5, 1)], [(2, 1), (4, 1)], [(2, 1), (5, 1)]⟩,
  ⟨1, [(0, 1), (1, -1), (4, 1), (5, -1)], [(2, 1)], [(2, 1), (6, 1)]⟩
]
/-- Exact integer (`D = 1`) rank-15 decomposition of `sw3` over EVERY commutative ring `R`. -/
theorem sw3_hasRank_15 {R : Type} [CRing R] : HasRank R (liftInt R sw3) 15 :=
  hasRank_anyRing_of_sparse sw3 sw3_z_r15_terms (by decide)

private def ww3_z_r15_terms : List SparseTerm :=
[
  ⟨1, [(2, 1)], [(0, 1), (1, -1), (4, 1), (5, 1)], [(1, -1), (7, 1)]⟩,
  ⟨1, [(4, 1)], [(1, 1), (2, 1), (3, 1), (5, 1)], [(3, -1), (6, 1)]⟩,
  ⟨1, [(1, 1), (2, 1)], [(0, 1), (2, -1)], [(0, 1), (1, 1), (6, -1), (7, -1)]⟩,
  ⟨1, [(3, 1), (4, -1)], [(1, 1), (4, 1)], [(1, 1), (2, 1), (4, 1), (5, 1)]⟩,
  ⟨1, [(0, 1), (2, -1)], [(1, 1), (2, -1)], [(0, -1), (2, -1), (3, -1), (5, -1)]⟩,
  ⟨1, [(1, 1)], [(0, 1), (2, -1), (3, -1), (4, 1)], [(1, -1), (3, -1), (6, 1), (7, 1)]⟩,
  ⟨1, [(1, 1), (3, 1), (4, -1)], [(1, 1), (3, -1), (4, 1)], [(4, -1)]⟩,
  ⟨1, [(2, 1), (5, 1)], [(4, 1), (5, 1)], [(3, -1), (5, -1), (6, 1), (8, 1)]⟩,
  ⟨1, [(2, 1), (4, 1), (5, 1)], [(2, 1), (4, 1), (5, 1)], [(1, 1), (2, 1), (3, 1), (5, 1), (6, -1), (7, -1), (8, -1)]⟩,
  ⟨1, [(0, 1), (2, -1), (3, -1), (4, 1)], [(1, 1)], [(1, 1), (2, 1), (3, 1), (5, 1)]⟩,
  ⟨1, [(4, 1), (5, 1)], [(2, 1), (5, 1)], [(1, -1), (2, -1), (7, 1), (8, 1)]⟩,
  ⟨1, [(1, 1), (2, -1), (3, -1), (5, -1)], [(4, 1)], [(1, 1), (2, 1)]⟩,
  ⟨1, [(0, 1), (1, -1), (2, -1)], [(0, 1), (1, 1), (2, -1)], [(0, 1)]⟩,
  ⟨1, [(0, 1), (1, 1), (4, 1), (5, 1)], [(2, 1)], [(3, -1), (5, -1)]⟩,
  ⟨1, [(1, 1), (4, -1)], [(3, 1), (4, -1)], [(3, -1), (4, -1), (6, 1), (7, 1)]⟩
]
/-- Exact integer (`D = 1`) rank-15 decomposition of `ww3` over EVERY commutative ring `R`. -/
theorem ww3_hasRank_15 {R : Type} [CRing R] : HasRank R (liftInt R ww3) 15 :=
  hasRank_anyRing_of_sparse ww3 ww3_z_r15_terms (by decide)

/-! ## 5. Headline Self-Contained Category A Theorems -/

/-- **Category A Characteristic-2 Rank Drop (`kk3_char2_drop`)**:
100% kernel-verified separation: `R_{F2}(kk3) ≤ 8` while `R_{F3}(kk3) ≥ 9` (and `R_ℚ(kk3) ≥ 9`). -/
theorem kk3_char2_drop :
    HasRank F2 (mapTensor intToF2 kk3) 8 ∧ RankGE F3 (mapTensor intToF3 kk3) 9 :=
  ⟨kk3_f2_hasRank_8, kk3_f3_rank_ge_9⟩

/-- **Category A Full All-Fields Dichotomy for `kk3` (Characteristic 2)**:
For ANY field `K` with `char K = 2`, `R_K(kk3) = 8`. -/
theorem kk3_char2_exact_rank_8 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 = CRing.zero) :
    HasRank K (liftInt K kk3) 8 ∧ RankGE K (liftInt K kk3) 8 :=
  ⟨kk3_char2_hasRank_8 h2, kk3_char2_rank_ge_8 h2⟩

/-- **Category A Full All-Fields Dichotomy for `kk3` (Characteristic ≠ 2)**:
For ANY field `K` with `char K ≠ 2`, `R_K(kk3) = 9`. -/
theorem kk3_charNe2_exact_rank_9 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :
    HasRank K (liftInt K kk3) 9 ∧ RankGE K (liftInt K kk3) 9 :=
  ⟨kk3_hasRank_9, kk3_charNe2_rank_ge_9 h2⟩

/-- **Category A Exact `F2` Rank Closure (`kk3_f2_exact_rank_8`)**:
100% kernel-verified exact rank over `F2`: `R_{F2}(kk3) = 8`. -/
theorem kk3_f2_exact_rank_8 :
    HasRank F2 (mapTensor intToF2 kk3) 8 ∧ RankGE F2 (mapTensor intToF2 kk3) 8 :=
  ⟨kk3_f2_hasRank_8, kk3_f2_rank_ge_8⟩

/-- **Category A Exact `char ≠ 2` Rank Closure (`ss2_charNe2_exact_rank_5`)**:
For ANY field `K` with `char K ≠ 2`, `R_K(ss2) = 5`. -/
theorem ss2_charNe2_exact_rank_5 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :
    HasRank K (liftInt K ss2) 5 ∧ RankGE K (liftInt K ss2) 5 :=
  ⟨ss2_charNe2_hasRank_5 h2, ss2_rank_ge_5⟩

/-- **Category A Exact `char ≠ 2` Rank Closure (`kt3_charNe2_exact_rank_6`)**:
For ANY field `K` with `char K ≠ 2`, `R_K(kt3) = 6`. -/
theorem kt3_charNe2_exact_rank_6 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :
    HasRank K (liftInt K kt3) 6 ∧ RankGE K (liftInt K kt3) 6 :=
  ⟨kt3_hasRank_6, kt3_charNe2_rank_ge_6 h2⟩

/-- **Category A Exact `char ≠ 2` Rank Closure (`uk3_charNe2_exact_rank_10`)**:
For ANY field `K` with `char K ≠ 2`, `R_K(uk3) = 10`. -/
theorem uk3_charNe2_exact_rank_10 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :
    HasRank K (liftInt K uk3) 10 ∧ RankGE K (liftInt K uk3) 10 :=
  ⟨uk3_charNe2_hasRank_10 h2, uk3_charNe2_rank_ge_10 h2⟩

/-- **Category A Exact `char ≠ 2` Rank Closure (`kg3_charNe2_exact_rank_14`)**:
For ANY field `K` with `char K ≠ 2`, `R_K(kg3) = 14`. -/
theorem kg3_charNe2_exact_rank_14 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :
    HasRank K (liftInt K kg3) 14 ∧ RankGE K (liftInt K kg3) 14 :=
  ⟨kg3_charNe2_hasRank_14 h2, kg3_charNe2_rank_ge_14 h2⟩

/-- **Category A Exact `F3` Rank Closure (`uk3_f3_exact_rank_10`)**:
100% kernel-verified exact rank over `F3`: `R_{F3}(uk3) = 10`. -/
theorem uk3_f3_exact_rank_10 :
    HasRank F3 (mapTensor intToF3 uk3) 10 ∧ RankGE F3 (mapTensor intToF3 uk3) 10 :=
  ⟨uk3_f3_hasRank_10, uk3_f3_rank_ge_10⟩

/-- **Category A Exact `Q` Rank Closure (`uk3_Q_exact_rank_10`)**:
100% kernel-verified exact rank over `Q`: `R_ℚ(uk3) = 10`. -/
theorem uk3_Q_exact_rank_10 :
    HasRank Q (mapTensor intToQ uk3) 10 ∧ RankGE Q (mapTensor intToQ uk3) 10 :=
  ⟨uk3_Q_hasRank_10, uk3_Q_rank_ge_10⟩

/-- **Category A Exact `F3` Rank Closure (`kg3_f3_exact_rank_14`)**:
100% kernel-verified exact rank over `F3`: `R_{F3}(kg3) = 14`. -/
theorem kg3_f3_exact_rank_14 :
    HasRank F3 (mapTensor intToF3 kg3) 14 ∧ RankGE F3 (mapTensor intToF3 kg3) 14 :=
  ⟨kg3_f3_hasRank_14, kg3_f3_rank_ge_14⟩

/-- **Category A Exact `Q` Rank Closure (`kg3_Q_exact_rank_14`)**:
100% kernel-verified exact rank over `Q`: `R_ℚ(kg3) = 14`. -/
theorem kg3_Q_exact_rank_14 :
    HasRank Q (mapTensor intToQ kg3) 14 ∧ RankGE Q (mapTensor intToQ kg3) 14 :=
  ⟨kg3_Q_hasRank_14, kg3_Q_rank_ge_14⟩

end StructuredMM.LowerBounds
