import StructuredMM.LowerBounds.Certificates

/-!
# SAT-Free Exact Rank of `st3_core` and `wt3_core` (`= 8`) over All Fields of `char ≠ 2`

Formalizes the algebraic one-dimensional extension argument (Section 8 of
`astra-wt3-and-ss3r13-orbits-2026-12-28.md`) over EVERY field `[CField K]`
with `(intToRing K).toFun 2 ≠ 0`:

1. `st3_core_charNe2_rank_ge_8` and `wt3_core_charNe2_rank_ge_8`:
   `R_K(st3_core) ≥ 8` and `R_K(wt3_core) ≥ 8` for every field `K` with `char K ≠ 2`.
2. `st3_core_hasRank_8` and `wt3_core_hasRank_8`:
   Explicit integral (`D = 1`) 8-dyad decompositions over EVERY commutative ring `R`.
3. Combined with `st3_peel_to_st3_core`, `wt3_peel_to_wt3_core`, and `st3_charNe2_hasRank_10`:
   - `st3_charNe2_exact_rank_10`, `st3_f3_exact_rank_10`, `st3_Q_exact_rank_10`
   - `wt3_charNe2_rank_ge_10`, `wt3_f3_rank_ge_10`, `wt3_Q_rank_ge_10`, `wt3_int_rank_ge_10`
-/

namespace StructuredMM.LowerBounds

open CRing CField

/-! ## 1. Auxiliary Commutative Ring & `Fin` Sum Lemmas -/

private theorem mul_eq_zero_iff {K : Type} [CField K] {a b : K} :
    CRing.mul a b = CRing.zero ↔ a = CRing.zero ∨ b = CRing.zero := by
  constructor
  · intro hab
    by_cases ha : a = CRing.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (CRing.mul (CField.inv a)) hab
      rw [← CRing.mul_assoc, CField.inv_mul_cancel a ha, CRing.one_mul, CRing.mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact CRing.zero_mul b
    · exact CRing.mul_zero a

private theorem sub_eq_zero_iff {R : Type} [CRing R] {a b : R} :
    CRing.sub a b = CRing.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => CRing.add x b) h
    rw [CRing.add_sub_cancel, CRing.zero_add] at h1
    exact h1
  · rintro rfl; exact CRing.sub_self a

private theorem intToRing_zero {K : Type} [CRing K] : (intToRing K).toFun 0 = CRing.zero := rfl

private theorem intToRing_one {K : Type} [CRing K] : (intToRing K).toFun 1 = CRing.one :=
  (intToRing K).map_one

private theorem div_eq_of_cross_mul {K : Type} [CField K] {u1 u0 v m1 m0 : K}
    (hv : v ≠ CRing.zero) (hm0 : m0 ≠ CRing.zero)
    (h : CRing.mul (CRing.mul u1 v) m0 = CRing.mul m1 (CRing.mul u0 v)) :
    u1 = CRing.mul (CRing.mul m1 (CField.inv m0)) u0 := by
  have h1 := congrArg (fun z => CRing.mul z (CField.inv m0)) h
  rw [CRing.mul_assoc (CRing.mul u1 v) m0 (CField.inv m0), CField.mul_inv_cancel m0 hm0, CRing.mul_one] at h1
  have h2 := congrArg (fun z => CRing.mul z (CField.inv v)) h1
  rw [CRing.mul_assoc u1 v (CField.inv v), CField.mul_inv_cancel v hv, CRing.mul_one] at h2
  rw [h2]
  calc CRing.mul (CRing.mul (CRing.mul m1 (CRing.mul u0 v)) (CField.inv m0)) (CField.inv v)
      = CRing.mul (CRing.mul m1 (CField.inv m0)) (CRing.mul (CRing.mul u0 v) (CField.inv v)) := by
          rw [CRing.mul_assoc m1 (CRing.mul u0 v) (CField.inv m0),
              CRing.mul_comm (CRing.mul u0 v) (CField.inv m0),
              ← CRing.mul_assoc m1 (CField.inv m0) (CRing.mul u0 v),
              CRing.mul_assoc (CRing.mul m1 (CField.inv m0)) (CRing.mul u0 v) (CField.inv v)]
    _ = CRing.mul (CRing.mul m1 (CField.inv m0)) u0 := by
          rw [CRing.mul_assoc u0 v (CField.inv v), CField.mul_inv_cancel v hv, CRing.mul_one]

private theorem add_right_cancel {R : Type} [CRing R] {a b c : R}
    (h : CRing.add a c = CRing.add b c) : a = b := by
  rw [CRing.add_comm a c, CRing.add_comm b c] at h
  exact CRing.add_left_cancel h

private theorem evalTerms_eq_sumFin {K : Type} [CRing K] {d0 d1 d2 : Nat}
    (ts : List (Rank1Term K d0 d1 d2)) (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms ts a b c =
    sumFin fun m : Fin ts.length =>
      CRing.mul (CRing.mul (ts[m.val].u a) (ts[m.val].v b)) (ts[m.val].w c) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [evalTerms, List.length_cons, sumFin, Fin.val_zero, List.getElem_cons_zero]
    rw [ih]
    congr 1

private theorem evalMatTerms_finRange_eq_sumFin' {K : Type} [CRing K] {n N : Nat}
    (X : Fin N → Fin n → K) (Y : Fin n → Fin N → K) (i j : Fin N) :
    evalMatTerms ((List.finRange n).map fun m => ⟨fun p => X p m, fun q => Y m q⟩) i j =
    sumFin fun m : Fin n => CRing.mul (X i m) (Y m j) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, evalMatTerms, sumFin]
    congr 1
    rw [List.map_map]
    exact ih (fun p m => X p m.succ) (fun m q => Y m.succ q)

private theorem sumFin_split_last {K : Type} [CRing K] {n : Nat} (f : Fin (n + 1) → K) :
    sumFin f = CRing.add (sumFin fun i : Fin n => f ⟨i.val, by omega⟩) (f ⟨n, by omega⟩) := by
  induction n with
  | zero =>
    change CRing.add (f ⟨0, by omega⟩) CRing.zero = CRing.add CRing.zero (f ⟨0, by omega⟩)
    rw [CRing.add_zero, CRing.zero_add]
  | succ k ih =>
    change CRing.add (f 0) (sumFin fun i : Fin (k + 1) => f i.succ) =
           CRing.add (CRing.add (f ⟨0, by omega⟩) (sumFin fun i : Fin k => f ⟨i.val + 1, by omega⟩)) (f ⟨k + 1, by omega⟩)
    rw [ih (fun i => f i.succ), CRing.add_assoc]
    rfl

private theorem sumFin_split_last2 {K : Type} [CRing K] {n : Nat} (f : Fin (n + 2) → K) :
    sumFin f = CRing.add (CRing.add
      (sumFin fun i : Fin n => f ⟨i.val, by omega⟩)
      (f ⟨n, by omega⟩)) (f ⟨n + 1, by omega⟩) := by
  rw [sumFin_split_last (n := n + 1) f]
  congr 1
  exact sumFin_split_last (n := n) (fun i => f ⟨i.val, by omega⟩)

/-! ## 2. Kernel Rank ≤ 1 Lemma for `n × (n + 1)` Matrices with a Right Inverse -/

/-- If `W : Fin n → Fin (n + 1) → K` has a right inverse `A : Fin (n + 1) → Fin n → K`
(`W * A = I_n`), then any two vectors `x, y : Fin (n + 1) → K` in the right kernel of `W`
are linearly dependent (`x m₁ * y m₂ = x m₂ * y m₁`).

Proof: Otherwise the `(n + 2) × (n + 2)` block lower-triangular matrix formed by `[W; e_{m₁}^t; e_{m₂}^t] * [A | x | y]`
is invertible yet factors through `Fin (n + 1)`, contradicting `mat_rank_ge_of_right_inv`. -/
theorem kernel_prop_of_right_inv {K : Type} [CField K] {n : Nat}
    (W : Fin n → Fin (n + 1) → K) (A : Fin (n + 1) → Fin n → K)
    (hWA : ∀ i j : Fin n, sumFin (fun m => CRing.mul (W i m) (A m j)) = kron i j)
    {x y : Fin (n + 1) → K}
    (hx : ∀ i : Fin n, sumFin (fun m => CRing.mul (W i m) (x m)) = CRing.zero)
    (hy : ∀ i : Fin n, sumFin (fun m => CRing.mul (W i m) (y m)) = CRing.zero)
    (m1 m2 : Fin (n + 1)) :
    CRing.mul (x m1) (y m2) = CRing.mul (x m2) (y m1) := by
  let det := CRing.sub (CRing.mul (x m1) (y m2)) (CRing.mul (x m2) (y m1))
  by_cases hdet : det = CRing.zero
  · exact sub_eq_zero_iff.mp hdet
  · exfalso
    let d := CField.inv det
    let d00 := CRing.mul d (y m2)
    let d01 := CRing.neg (CRing.mul d (y m1))
    let d10 := CRing.neg (CRing.mul d (x m2))
    let d11 := CRing.mul d (x m1)
    -- Verify the 2×2 right inverse identities for D = [[x m1, y m1], [x m2, y m2]]
    have hD00 : CRing.add (CRing.mul (x m1) d00) (CRing.mul (y m1) d10) = CRing.one := by
      dsimp [d00, d10, d]
      rw [CRing.mul_neg, ← CRing.mul_assoc, CRing.mul_comm (x m1) (CField.inv det), CRing.mul_assoc,
          ← CRing.mul_assoc (y m1), CRing.mul_comm (y m1) (CField.inv det), CRing.mul_assoc (CField.inv det),
          CRing.mul_comm (y m1) (x m2), ← CRing.mul_neg, ← CRing.left_distrib]
      exact CField.inv_mul_cancel det hdet
    have hD01 : CRing.add (CRing.mul (x m1) d01) (CRing.mul (y m1) d11) = CRing.zero := by
      dsimp [d01, d11]
      rw [CRing.mul_neg, ← CRing.mul_assoc, CRing.mul_comm (x m1) d, CRing.mul_assoc,
          ← CRing.mul_assoc (y m1), CRing.mul_comm (y m1) d, CRing.mul_assoc d,
          CRing.mul_comm (y m1) (x m1), CRing.add_left_neg]
    have hD10 : CRing.add (CRing.mul (x m2) d00) (CRing.mul (y m2) d10) = CRing.zero := by
      dsimp [d00, d10]
      rw [CRing.mul_neg, ← CRing.mul_assoc, CRing.mul_comm (x m2) d, CRing.mul_assoc,
          ← CRing.mul_assoc (y m2), CRing.mul_comm (y m2) d, CRing.mul_assoc d,
          CRing.mul_comm (y m2) (x m2), CRing.add_right_neg]
    have hD11 : CRing.add (CRing.mul (x m2) d01) (CRing.mul (y m2) d11) = CRing.one := by
      dsimp [d01, d11, d]
      rw [CRing.mul_neg, ← CRing.mul_assoc, CRing.mul_comm (x m2) (CField.inv det), CRing.mul_assoc,
          ← CRing.mul_assoc (y m2), CRing.mul_comm (y m2) (CField.inv det), CRing.mul_assoc (CField.inv det),
          CRing.mul_comm (y m2) (x m1), CRing.add_comm, ← CRing.mul_neg, ← CRing.left_distrib]
      exact CField.inv_mul_cancel det hdet

    let L : Fin (n + 2) → Fin (n + 1) → K := fun i m =>
      if h : i.val < n then W ⟨i.val, h⟩ m
      else if i.val = n then kron m1 m
      else kron m2 m
    let R : Fin (n + 1) → Fin (n + 2) → K := fun m j =>
      if h : j.val < n then A m ⟨j.val, h⟩
      else if j.val = n then x m
      else y m
    let ZInv : Fin (n + 2) → Fin (n + 2) → K := fun r j =>
      if hr : r.val < n then
        if hj : j.val < n then kron ⟨r.val, hr⟩ ⟨j.val, hj⟩ else CRing.zero
      else if r.val = n then
        if hj : j.val < n then
          CRing.neg (CRing.add (CRing.mul d00 (A m1 ⟨j.val, hj⟩)) (CRing.mul d01 (A m2 ⟨j.val, hj⟩)))
        else if j.val = n then d00 else d01
      else
        if hj : j.val < n then
          CRing.neg (CRing.add (CRing.mul d10 (A m1 ⟨j.val, hj⟩)) (CRing.mul d11 (A m2 ⟨j.val, hj⟩)))
        else if j.val = n then d10 else d11

    let tsZ : List (MatRank1 K (n + 2) (n + 2)) :=
      (List.finRange (n + 1)).map fun m => ⟨fun i => L i m, fun j => R m j⟩

    have hZ_eval : ∀ i j : Fin (n + 2),
        evalMatTerms tsZ i j = sumFin fun m : Fin (n + 1) => CRing.mul (L i m) (R m j) :=
      fun i j => evalMatTerms_finRange_eq_sumFin' L R i j

    -- Compute each block of Z = evalMatTerms tsZ
    have hlt1 : ¬ (n + 1 < n) := by omega
    have hne1 : ¬ (n + 1 = n) := by omega
    have hZ_top_left : ∀ (i j : Fin n),
        evalMatTerms tsZ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = kron i j := by
      intro i j; rw [hZ_eval]; simp [L, R, i.isLt, j.isLt, hWA i j]
    have hZ_top_n : ∀ (i : Fin n),
        evalMatTerms tsZ ⟨i.val, by omega⟩ ⟨n, by omega⟩ = CRing.zero := by
      intro i; rw [hZ_eval]; simp [L, R, i.isLt, hx i]
    have hZ_top_n1 : ∀ (i : Fin n),
        evalMatTerms tsZ ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ = CRing.zero := by
      intro i; rw [hZ_eval]; simp [L, R, i.isLt, hlt1, hy i]
    have hZ_n_left : ∀ (j : Fin n),
        evalMatTerms tsZ ⟨n, by omega⟩ ⟨j.val, by omega⟩ = A m1 j := by
      intro j; rw [hZ_eval]; simp [L, R, j.isLt, sumFin_kron_mul]
    have hZ_n1_left : ∀ (j : Fin n),
        evalMatTerms tsZ ⟨n + 1, by omega⟩ ⟨j.val, by omega⟩ = A m2 j := by
      intro j; rw [hZ_eval]; simp [L, R, j.isLt, hlt1, sumFin_kron_mul]
    have hZ_nn : evalMatTerms tsZ ⟨n, by omega⟩ ⟨n, by omega⟩ = x m1 := by
      rw [hZ_eval]; simp [L, R, sumFin_kron_mul]
    have hZ_nn1 : evalMatTerms tsZ ⟨n, by omega⟩ ⟨n + 1, by omega⟩ = y m1 := by
      rw [hZ_eval]; simp [L, R, hlt1, sumFin_kron_mul]
    have hZ_n1n : evalMatTerms tsZ ⟨n + 1, by omega⟩ ⟨n, by omega⟩ = x m2 := by
      rw [hZ_eval]; simp [L, R, hlt1, sumFin_kron_mul]
    have hZ_n1n1 : evalMatTerms tsZ ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ = y m2 := by
      rw [hZ_eval]; simp [L, R, hlt1, sumFin_kron_mul]

    have hInv : ∀ i j : Fin (n + 2),
        sumFin (fun r => CRing.mul (evalMatTerms tsZ i r) (ZInv r j)) = kron i j := by
      intro i j
      rw [sumFin_split_last2]
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      by_cases hi : iv < n
      · have htop_r : ∀ r : Fin n, evalMatTerms tsZ ⟨iv, hiv⟩ ⟨r.val, by omega⟩ = kron ⟨iv, hi⟩ r :=
          fun r => hZ_top_left ⟨iv, hi⟩ r
        have htop_n : evalMatTerms tsZ ⟨iv, hiv⟩ ⟨n, by omega⟩ = CRing.zero :=
          hZ_top_n ⟨iv, hi⟩
        have htop_n1 : evalMatTerms tsZ ⟨iv, hiv⟩ ⟨n + 1, by omega⟩ = CRing.zero :=
          hZ_top_n1 ⟨iv, hi⟩
        simp only [htop_r, htop_n, htop_n1, CRing.zero_mul, CRing.add_zero]
        by_cases hj : jv < n
        · have hfn : (fun r : Fin n => CRing.mul (kron (R := K) ⟨iv, hi⟩ r) (ZInv ⟨r.val, by omega⟩ ⟨jv, hjv⟩)) =
                     (fun r : Fin n => CRing.mul (kron (R := K) ⟨iv, hi⟩ r) (kron r ⟨jv, hj⟩)) := by
            funext r; simp [ZInv, r.isLt, hj]
          rw [hfn, sumFin_kron_mul]
          by_cases hij : iv = jv
          · subst hij; simp [kron]
          · have h1 : (⟨iv, hiv⟩ : Fin (n + 2)) ≠ ⟨jv, hjv⟩ := fun h => hij (congrArg Fin.val h)
            have h2 : (⟨iv, hi⟩ : Fin n) ≠ ⟨jv, hj⟩ := fun h => hij (congrArg Fin.val h)
            simp [kron, h1, h2]
        · have hfn : (fun r : Fin n => CRing.mul (kron (R := K) ⟨iv, hi⟩ r) (ZInv ⟨r.val, by omega⟩ ⟨jv, hjv⟩)) =
                     fun _ => CRing.zero := by
            funext r; simp [ZInv, r.isLt, hj, CRing.mul_zero]
          rw [hfn, sumFin_zero]
          have hij : (⟨iv, hiv⟩ : Fin (n + 2)) ≠ ⟨jv, hjv⟩ := fun h => by
            have hv : iv = jv := congrArg Fin.val h; omega
          simp [kron, hij]
      · by_cases hin : iv = n
        · subst iv
          simp only [hZ_n_left, hZ_nn, hZ_nn1]
          by_cases hj : jv < n
          · have hfn : (fun r : Fin n => CRing.mul (A m1 r) (ZInv ⟨r.val, by omega⟩ ⟨jv, hjv⟩)) =
                       (fun r : Fin n => CRing.mul (kron ⟨jv, hj⟩ r) (A m1 r)) := by
              funext r; simp only [ZInv, r.isLt, hj, ↓reduceDIte]
              rw [CRing.mul_comm]
              congr 1
              by_cases hrj : r = ⟨jv, hj⟩
              · subst hrj; simp [kron]
              · have hne : (⟨jv, hj⟩ : Fin n) ≠ r := fun h => hrj h.symm
                simp [kron, hrj, hne]
            rw [hfn, sumFin_kron_mul]
            simp only [ZInv, Nat.lt_irrefl, hlt1, hne1, hj, ↓reduceDIte, ↓reduceIte]
            have hij : (⟨n, hiv⟩ : Fin (n + 2)) ≠ ⟨jv, hjv⟩ := fun h => by
              have hv : n = jv := congrArg Fin.val h; omega
            simp only [kron, hij, ↓reduceIte]
            let a1 := A m1 ⟨jv, hj⟩
            let a2 := A m2 ⟨jv, hj⟩
            change CRing.add (CRing.add a1 (CRing.mul (x m1) (CRing.neg (CRing.add (CRing.mul d00 a1) (CRing.mul d01 a2)))))
                             (CRing.mul (y m1) (CRing.neg (CRing.add (CRing.mul d10 a1) (CRing.mul d11 a2)))) = CRing.zero
            rw [CRing.mul_neg, CRing.mul_neg, CRing.left_distrib, CRing.left_distrib,
                CRing.neg_add, CRing.neg_add,
                ← CRing.mul_assoc (x m1) d00 a1, ← CRing.mul_assoc (x m1) d01 a2,
                ← CRing.mul_assoc (y m1) d10 a1, ← CRing.mul_assoc (y m1) d11 a2]
            have hreg : ∀ p q r s t : K,
                CRing.add (CRing.add p (CRing.add (CRing.neg q) (CRing.neg r)))
                          (CRing.add (CRing.neg s) (CRing.neg t)) =
                CRing.add (CRing.add p (CRing.neg (CRing.add q s))) (CRing.neg (CRing.add r t)) := by
              intro p q r s t
              rw [CRing.neg_add, CRing.neg_add, CRing.add_assoc p, CRing.add_assoc p]
              congr 1
              rw [CRing.add_assoc (CRing.neg q), ← CRing.add_assoc (CRing.neg r),
                  CRing.add_comm (CRing.neg r) (CRing.neg s),
                  CRing.add_assoc (CRing.neg s), ← CRing.add_assoc (CRing.neg q)]
            rw [hreg, ← CRing.right_distrib, ← CRing.right_distrib, hD00, hD01,
                CRing.one_mul, CRing.zero_mul, CRing.neg_zero, CRing.add_zero, CRing.add_right_neg]
          · have hfn : (fun r : Fin n => CRing.mul (A m1 r) (ZInv ⟨r.val, by omega⟩ ⟨jv, hjv⟩)) =
                       fun _ => CRing.zero := by
              funext r; simp [ZInv, r.isLt, hj, CRing.mul_zero]
            rw [hfn, sumFin_zero, CRing.zero_add]
            by_cases hjn : jv = n
            · subst jv
              simp [ZInv, Nat.lt_irrefl, hlt1, kron, hD00]
            · have hjn1 : jv = n + 1 := by omega
              subst jv
              have hne : (⟨n, hiv⟩ : Fin (n + 2)) ≠ ⟨n + 1, hjv⟩ := fun h => by
                have hv : n = n + 1 := congrArg Fin.val h; omega
              simp [ZInv, Nat.lt_irrefl, hlt1, hne, kron, hD01]
        · have hin1 : iv = n + 1 := by omega
          subst iv
          simp only [hZ_n1_left, hZ_n1n, hZ_n1n1]
          by_cases hj : jv < n
          · have hfn : (fun r : Fin n => CRing.mul (A m2 r) (ZInv ⟨r.val, by omega⟩ ⟨jv, hjv⟩)) =
                       (fun r : Fin n => CRing.mul (kron ⟨jv, hj⟩ r) (A m2 r)) := by
              funext r; simp only [ZInv, r.isLt, hj, ↓reduceDIte]
              rw [CRing.mul_comm]
              congr 1
              by_cases hrj : r = ⟨jv, hj⟩
              · subst hrj; simp [kron]
              · have hne : (⟨jv, hj⟩ : Fin n) ≠ r := fun h => hrj h.symm
                simp [kron, hrj, hne]
            rw [hfn, sumFin_kron_mul]
            simp only [ZInv, Nat.lt_irrefl, hlt1, hne1, hj, ↓reduceDIte, ↓reduceIte]
            have hij : (⟨n + 1, hiv⟩ : Fin (n + 2)) ≠ ⟨jv, hjv⟩ := fun h => by
              have hv : n + 1 = jv := congrArg Fin.val h; omega
            simp only [kron, hij, ↓reduceIte]
            let a1 := A m1 ⟨jv, hj⟩
            let a2 := A m2 ⟨jv, hj⟩
            change CRing.add (CRing.add a2 (CRing.mul (x m2) (CRing.neg (CRing.add (CRing.mul d00 a1) (CRing.mul d01 a2)))))
                             (CRing.mul (y m2) (CRing.neg (CRing.add (CRing.mul d10 a1) (CRing.mul d11 a2)))) = CRing.zero
            rw [CRing.mul_neg, CRing.mul_neg, CRing.left_distrib, CRing.left_distrib,
                CRing.neg_add, CRing.neg_add,
                ← CRing.mul_assoc (x m2) d00 a1, ← CRing.mul_assoc (x m2) d01 a2,
                ← CRing.mul_assoc (y m2) d10 a1, ← CRing.mul_assoc (y m2) d11 a2]
            have hreg : ∀ p q r s t : K,
                CRing.add (CRing.add p (CRing.add (CRing.neg q) (CRing.neg r)))
                          (CRing.add (CRing.neg s) (CRing.neg t)) =
                CRing.add (CRing.add p (CRing.neg (CRing.add r t))) (CRing.neg (CRing.add q s)) := by
              intro p q r s t
              rw [CRing.neg_add, CRing.neg_add, CRing.add_assoc p, CRing.add_assoc p]
              congr 1
              rw [CRing.add_comm (CRing.neg q) (CRing.neg r), CRing.add_assoc (CRing.neg r),
                  CRing.add_comm (CRing.neg s) (CRing.neg t),
                  ← CRing.add_assoc (CRing.neg q), CRing.add_comm (CRing.neg q) (CRing.neg t),
                  CRing.add_assoc (CRing.neg t), ← CRing.add_assoc (CRing.neg r)]
            rw [hreg, ← CRing.right_distrib, ← CRing.right_distrib, hD10, hD11,
                CRing.one_mul, CRing.zero_mul, CRing.neg_zero, CRing.add_zero, CRing.add_right_neg]
          · have hfn : (fun r : Fin n => CRing.mul (A m2 r) (ZInv ⟨r.val, by omega⟩ ⟨jv, hjv⟩)) =
                       fun _ => CRing.zero := by
              funext r; simp [ZInv, r.isLt, hj, CRing.mul_zero]
            rw [hfn, sumFin_zero, CRing.zero_add]
            by_cases hjn : jv = n
            · subst jv
              have hne : (⟨n + 1, hiv⟩ : Fin (n + 2)) ≠ ⟨n, hjv⟩ := fun h => by
                have hv : n + 1 = n := congrArg Fin.val h; omega
              simp [ZInv, Nat.lt_irrefl, hlt1, hne, kron, hD10]
            · have hjn1 : jv = n + 1 := by omega
              subst jv
              simp [ZInv, Nat.lt_irrefl, hlt1, kron, hD11]

    have hge := mat_rank_ge_of_right_inv tsZ ZInv hInv
    have hlen : tsZ.length = n + 1 := by simp [tsZ]
    omega

/-! ## 3. The Concise `4 × 4 × 6` Pencil `N_s` (`s = ±1`) and Its Rank-8 Lower Bound -/

/-- The concise `4 × 4 × 6` pencil `N_s` (`s = 1` for `st3_core`, `s = -1` for `wt3_core`):
  `N_s(x, y, z, w, t, u) = [[x+w, t, y, s*z], [0, x+u, 0, y], [0, 0, w, s*t], [0, 0, 0, w+u]]`. -/
def pencilN (s : Int) : Tensor3 Int 4 4 6 :=
  fun a b c =>
    match a.val, b.val, c.val with
    | 0, 0, 0 => 1 | 1, 1, 0 => 1
    | 0, 2, 1 => 1 | 1, 3, 1 => 1
    | 0, 3, 2 => s
    | 0, 0, 3 => 1 | 2, 2, 3 => 1 | 3, 3, 3 => 1
    | 0, 1, 4 => 1 | 2, 3, 4 => s
    | 1, 1, 5 => 1 | 3, 3, 5 => 1
    | _, _, _ => 0

/-- Helper: `intToRing K 2 = 1 + 1` in any `CRing K`. -/
private theorem intToRing_two {K : Type} [CRing K] :
    (intToRing K).toFun 2 = CRing.add (CRing.one : K) CRing.one := by
  change CRing.add (CRing.add CRing.zero CRing.one) CRing.one = CRing.add CRing.one CRing.one
  rw [CRing.zero_add]

/-- Any rank-1 matrix `u ⊗ v` satisfying the 10 linear equations defining the pencil `L = {N_s}`
must be a scalar multiple of `E_{0,3}` (all entries `(i, j) ≠ (0, 3)` vanish). -/
private theorem rank1_in_pencilN_eq_E03 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) {s : K} (hs : s ≠ CRing.zero)
    (u v : Fin 4 → K)
    (h10 : CRing.mul (u 1) (v 0) = CRing.zero)
    (h20 : CRing.mul (u 2) (v 0) = CRing.zero)
    (h30 : CRing.mul (u 3) (v 0) = CRing.zero)
    (h21 : CRing.mul (u 2) (v 1) = CRing.zero)
    (h31 : CRing.mul (u 3) (v 1) = CRing.zero)
    (h32 : CRing.mul (u 3) (v 2) = CRing.zero)
    (h12 : CRing.mul (u 1) (v 2) = CRing.zero)
    (hDiag : CRing.add (CRing.sub (CRing.sub (CRing.mul (u 0) (v 0)) (CRing.mul (u 1) (v 1)))
               (CRing.mul ((intToRing K).toFun 2) (CRing.mul (u 2) (v 2))))
               (CRing.mul (u 3) (v 3)) = CRing.zero)
    (hT : CRing.sub (CRing.mul s (CRing.mul (u 0) (v 1))) (CRing.mul (u 2) (v 3)) = CRing.zero)
    (hY : CRing.sub (CRing.mul (u 0) (v 2)) (CRing.mul (u 1) (v 3)) = CRing.zero) :
    CRing.mul (u 0) (v 0) = CRing.zero ∧
    CRing.mul (u 1) (v 1) = CRing.zero ∧
    CRing.mul (u 2) (v 2) = CRing.zero ∧
    CRing.mul (u 3) (v 3) = CRing.zero ∧
    CRing.mul (u 0) (v 1) = CRing.zero ∧
    CRing.mul (u 2) (v 3) = CRing.zero ∧
    CRing.mul (u 0) (v 2) = CRing.zero ∧
    CRing.mul (u 1) (v 3) = CRing.zero := by
  have h22 : CRing.mul (u 2) (v 2) = CRing.zero := Classical.byContradiction fun hne => by
    have hu2 : u 2 ≠ CRing.zero := fun h => hne (by rw [h, CRing.zero_mul])
    have hv2 : v 2 ≠ CRing.zero := fun h => hne (by rw [h, CRing.mul_zero])
    have hv0 : v 0 = CRing.zero := (mul_eq_zero_iff.mp h20).resolve_left hu2
    have hv1 : v 1 = CRing.zero := (mul_eq_zero_iff.mp h21).resolve_left hu2
    have hu1 : u 1 = CRing.zero := (mul_eq_zero_iff.mp h12).resolve_right hv2
    have hu3 : u 3 = CRing.zero := (mul_eq_zero_iff.mp h32).resolve_right hv2
    rw [hv0, hu1, hu3, CRing.mul_zero, CRing.zero_mul, CRing.zero_mul] at hDiag
    simp only [CRing.sub, CRing.neg_zero, CRing.add_zero, CRing.zero_add] at hDiag
    have h2z : CRing.mul ((intToRing K).toFun 2) (CRing.mul (u 2) (v 2)) = CRing.zero := by
      have := congrArg CRing.neg hDiag
      rw [CRing.neg_neg, CRing.neg_zero] at this
      exact this
    exact (mul_eq_zero_iff.mp h2z).elim h2 hne
  have h11 : CRing.mul (u 1) (v 1) = CRing.zero := Classical.byContradiction fun hne => by
    have hu1 : u 1 ≠ CRing.zero := fun h => hne (by rw [h, CRing.zero_mul])
    have hv1 : v 1 ≠ CRing.zero := fun h => hne (by rw [h, CRing.mul_zero])
    have hv0 : v 0 = CRing.zero := (mul_eq_zero_iff.mp h10).resolve_left hu1
    have hu3 : u 3 = CRing.zero := (mul_eq_zero_iff.mp h31).resolve_right hv1
    rw [hv0, hu3, h22, CRing.mul_zero, CRing.zero_mul, CRing.mul_zero] at hDiag
    simp only [CRing.sub, CRing.neg_zero, CRing.add_zero, CRing.zero_add] at hDiag
    have := congrArg CRing.neg hDiag
    rw [CRing.neg_neg, CRing.neg_zero] at this
    exact hne this
  have h00 : CRing.mul (u 0) (v 0) = CRing.zero := Classical.byContradiction fun hne => by
    have hv0 : v 0 ≠ CRing.zero := fun h => hne (by rw [h, CRing.mul_zero])
    have hu3 : u 3 = CRing.zero := (mul_eq_zero_iff.mp h30).resolve_right hv0
    rw [h11, h22, hu3, CRing.zero_mul, CRing.mul_zero] at hDiag
    simp only [CRing.sub, CRing.neg_zero, CRing.add_zero] at hDiag
    exact hne hDiag
  have h33 : CRing.mul (u 3) (v 3) = CRing.zero := by
    rw [h00, h11, h22, CRing.mul_zero] at hDiag
    simp only [CRing.sub, CRing.neg_zero, CRing.add_zero, CRing.zero_add] at hDiag
    exact hDiag
  have hTeq : CRing.mul s (CRing.mul (u 0) (v 1)) = CRing.mul (u 2) (v 3) :=
    sub_eq_zero_iff.mp hT
  have h01 : CRing.mul (u 0) (v 1) = CRing.zero := Classical.byContradiction fun hne => by
    have hv1 : v 1 ≠ CRing.zero := fun h => hne (by rw [h, CRing.mul_zero])
    have h23ne : CRing.mul (u 2) (v 3) ≠ CRing.zero := by
      rw [← hTeq]; exact CField.mul_ne_zero hs hne
    have hu2 : u 2 ≠ CRing.zero := fun h => h23ne (by rw [h, CRing.zero_mul])
    exact CField.mul_ne_zero hu2 hv1 h21
  have h23 : CRing.mul (u 2) (v 3) = CRing.zero := by
    rw [← hTeq, h01, CRing.mul_zero]
  have hYeq : CRing.mul (u 0) (v 2) = CRing.mul (u 1) (v 3) :=
    sub_eq_zero_iff.mp hY
  have h02 : CRing.mul (u 0) (v 2) = CRing.zero := Classical.byContradiction fun hne => by
    have hv2 : v 2 ≠ CRing.zero := fun h => hne (by rw [h, CRing.mul_zero])
    have h13ne : CRing.mul (u 1) (v 3) ≠ CRing.zero := by rw [← hYeq]; exact hne
    have hu1 : u 1 ≠ CRing.zero := fun h => h13ne (by rw [h, CRing.zero_mul])
    exact CField.mul_ne_zero hu1 hv2 h12
  have h13 : CRing.mul (u 1) (v 3) = CRing.zero := by
    rw [← hYeq, h02]
  exact ⟨h00, h11, h22, h33, h01, h23, h02, h13⟩

/-- **Main Lower-Bound Theorem for `pencilN s` (`s = ±1`)**:
Over EVERY field `[CField K]` of characteristic `≠ 2`, `RankGE K (liftInt K (pencilN s)) 8`. -/
theorem pencilN_charNe2_rank_ge_8 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) (s : Int) (hs : s = 1 ∨ s = -1) :
    RankGE K (liftInt K (pencilN s)) 8 := by
  intro r hr
  apply Classical.byContradiction
  intro hlt
  have hle7 : r ≤ 7 := by omega
  have hr7 : HasRank K (liftInt K (pencilN s)) 7 := hasRank_mono hr hle7
  obtain ⟨ts, hlen, hev⟩ := hr7
  -- Repackage the 7 rank-1 terms indexed by `Fin 7`
  let U : Fin 7 → Fin 4 → K := fun m => (ts[m.val]'(by omega)).u
  let V : Fin 7 → Fin 4 → K := fun m => (ts[m.val]'(by omega)).v
  let W : Fin 6 → Fin 7 → K := fun c m => (ts[m.val]'(by omega)).w c
  let M : Fin 7 → Fin 4 → Fin 4 → K := fun m a b => CRing.mul (U m a) (V m b)
  let sK : K := (intToRing K).toFun s
  have hsK_sq : CRing.mul sK sK = CRing.one := by
    rcases hs with rfl | rfl
    · change CRing.mul ((intToRing K).toFun (CRing.one : Int)) ((intToRing K).toFun (CRing.one : Int)) = CRing.one
      rw [(intToRing K).map_one, CRing.one_mul]
    · have hneg1 : (intToRing K).toFun (-1) = CRing.neg (CRing.one : K) := by
        have h0 : CRing.add ((intToRing K).toFun (-1)) ((intToRing K).toFun 1) = CRing.zero := by
          rw [← (intToRing K).map_add]; exact (intToRing K).map_zero
        have h1 : (intToRing K).toFun 1 = CRing.one := (intToRing K).map_one
        rw [h1] at h0
        exact CRing.eq_neg_of_add_eq_zero h0
      dsimp [sK]; rw [hneg1, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
  have hsK_ne : sK ≠ CRing.zero := by
    intro h0; rw [h0, CRing.zero_mul] at hsK_sq; exact CField.zero_ne_one hsK_sq

  -- Fundamental evaluation identity: `∑_m W c m * M m a b = liftInt K (pencilN s) a b c`
  have hSum : ∀ (c : Fin 6) (a b : Fin 4),
      sumFin (fun m : Fin 7 => CRing.mul (W c m) (M m a b)) = liftInt K (pencilN s) a b c := by
    intro c a b
    have h1 := hev a b c
    rw [evalTerms_eq_sumFin] at h1
    rw [← h1]
    have hcast : ∀ (n1 n2 : Nat) (h : n1 = n2) (f : Fin n1 → K),
        sumFin f = sumFin (fun i : Fin n2 => f ⟨i.val, by omega⟩) := by
      intro n1 n2 h f; subst h; rfl
    rw [hcast 7 ts.length hlen.symm]
    apply sumFin_congr; intro m
    dsimp [W, M, U, V]
    exact CRing.mul_comm _ _

  -- Evaluate `liftInt K (pencilN s)` helper via kernel `rfl`
  have hL : ∀ (a b : Fin 4) (c : Fin 6) (z : Int), pencilN s a b c = z →
      liftInt K (pencilN s) a b c = (intToRing K).toFun z :=
    fun _ _ _ _ h => congrArg (intToRing K).toFun h
  have hP : ∀ (a b : Fin 4) (c : Fin 6),
      liftInt K (pencilN s) a b c = (intToRing K).toFun (pencilN s a b c) := fun _ _ _ => rfl

  -- Define the 6 coordinate-recovery functionals giving a right inverse `A : Fin 7 → Fin 6 → K` of `W`
  let A : Fin 7 → Fin 6 → K := fun m c' =>
    match c'.val with
    | 0 => CRing.sub (M m 0 0) (M m 2 2)
    | 1 => M m 0 2
    | 2 => CRing.mul sK (M m 0 3)
    | 3 => M m 2 2
    | 4 => M m 0 1
    | _ => CRing.add (CRing.sub (M m 1 1) (M m 0 0)) (M m 2 2)

  have hWA : ∀ i j : Fin 6, sumFin (fun m : Fin 7 => CRing.mul (W i m) (A m j)) = kron i j := by
    intro i j
    have hsub : ∀ (a1 b1 a2 b2 : Fin 4),
        sumFin (fun m : Fin 7 => CRing.mul (W i m) (CRing.sub (M m a1 b1) (M m a2 b2))) =
        CRing.sub (liftInt K (pencilN s) a1 b1 i) (liftInt K (pencilN s) a2 b2 i) := by
      intro a1 b1 a2 b2
      have hfn : (fun m : Fin 7 => CRing.mul (W i m) (CRing.sub (M m a1 b1) (M m a2 b2))) =
                 (fun m : Fin 7 => CRing.add (CRing.mul (W i m) (M m a1 b1))
                                             (CRing.neg (CRing.mul (W i m) (M m a2 b2)))) := by
        funext m; unfold CRing.sub; rw [CRing.left_distrib, CRing.mul_neg]
      rw [hfn, sumFin_add, ← sumFin_neg, hSum, hSum]; rfl
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    have hjv : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 := by omega
    have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 := by omega
    rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
    · change sumFin (fun m : Fin 7 => CRing.mul (W ⟨iv, hi⟩ m) (CRing.sub (M m 0 0) (M m 2 2))) = _
      rw [hsub]
      rcases hiv with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero]
        simp [kron, CRing.sub, CRing.neg_zero, CRing.add_zero]
      · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
        simp [kron, CRing.sub, CRing.neg_zero, CRing.add_zero]
      · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
        simp [kron, CRing.sub, CRing.neg_zero, CRing.add_zero]
      · rw [hL _ _ _ 1 rfl, hL _ _ _ 1 rfl, intToRing_one]
        simp [kron, CRing.sub, CRing.add_right_neg]
      · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
        simp [kron, CRing.sub, CRing.neg_zero, CRing.add_zero]
      · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
        simp [kron, CRing.sub, CRing.neg_zero, CRing.add_zero]
    · change sumFin (fun m : Fin 7 => CRing.mul (W ⟨iv, hi⟩ m) (M m 0 2)) = _
      rw [hSum]
      rcases hiv with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 1 rfl, intToRing_one]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
    · change sumFin (fun m : Fin 7 => CRing.mul (W ⟨iv, hi⟩ m) (CRing.mul sK (M m 0 3))) = _
      have hfn : (fun m : Fin 7 => CRing.mul (W ⟨iv, hi⟩ m) (CRing.mul sK (M m 0 3))) =
                 (fun m : Fin 7 => CRing.mul sK (CRing.mul (W ⟨iv, hi⟩ m) (M m 0 3))) := by
        funext m; rw [← CRing.mul_assoc, CRing.mul_comm (W ⟨iv, hi⟩ m) sK, CRing.mul_assoc]
      rw [hfn, ← sumFin_mul_left, hSum]
      rcases hiv with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hL _ _ _ 0 rfl, intToRing_zero, CRing.mul_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero, CRing.mul_zero]; simp [kron]
      · rw [hL _ _ _ s rfl]; simp [kron, sK, hsK_sq]
      · rw [hL _ _ _ 0 rfl, intToRing_zero, CRing.mul_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero, CRing.mul_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero, CRing.mul_zero]; simp [kron]
    · change sumFin (fun m : Fin 7 => CRing.mul (W ⟨iv, hi⟩ m) (M m 2 2)) = _
      rw [hSum]
      rcases hiv with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 1 rfl, intToRing_one]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
    · change sumFin (fun m : Fin 7 => CRing.mul (W ⟨iv, hi⟩ m) (M m 0 1)) = _
      rw [hSum]
      rcases hiv with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
      · rw [hL _ _ _ 1 rfl, intToRing_one]; simp [kron]
      · rw [hL _ _ _ 0 rfl, intToRing_zero]; simp [kron]
    · change sumFin (fun m : Fin 7 => CRing.mul (W ⟨iv, hi⟩ m) (CRing.add (CRing.sub (M m 1 1) (M m 0 0)) (M m 2 2))) = _
      have hfn : (fun m : Fin 7 => CRing.mul (W ⟨iv, hi⟩ m) (CRing.add (CRing.sub (M m 1 1) (M m 0 0)) (M m 2 2))) =
                 (fun m : Fin 7 => CRing.add (CRing.mul (W ⟨iv, hi⟩ m) (CRing.sub (M m 1 1) (M m 0 0)))
                                             (CRing.mul (W ⟨iv, hi⟩ m) (M m 2 2))) := by
        funext m; exact CRing.left_distrib _ _ _
      rw [hfn, sumFin_add, hsub, hSum]
      rcases hiv with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hL _ _ _ 1 rfl, hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero]
        simp [kron, CRing.sub, CRing.add_right_neg, CRing.add_zero]
      · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
        simp [kron, CRing.sub, CRing.neg_zero, CRing.add_zero]
      · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
        simp [kron, CRing.sub, CRing.neg_zero, CRing.add_zero]
      · rw [hL _ _ _ 0 rfl, hL _ _ _ 1 rfl, hL _ _ _ 1 rfl, intToRing_one, intToRing_zero]
        simp [kron, CRing.sub, CRing.zero_add, CRing.add_left_neg]
      · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
        simp [kron, CRing.sub, CRing.neg_zero, CRing.add_zero]
      · rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero]
        simp [kron, CRing.sub, CRing.neg_zero, CRing.add_zero]

  -- The 10 kernel functionals on `Fin 7`
  let f10 : Fin 7 → K := fun m => M m 1 0
  let f20 : Fin 7 → K := fun m => M m 2 0
  let f30 : Fin 7 → K := fun m => M m 3 0
  let f21 : Fin 7 → K := fun m => M m 2 1
  let f31 : Fin 7 → K := fun m => M m 3 1
  let f32 : Fin 7 → K := fun m => M m 3 2
  let f12 : Fin 7 → K := fun m => M m 1 2
  let fDiag : Fin 7 → K := fun m =>
    CRing.add (CRing.sub (CRing.sub (M m 0 0) (M m 1 1))
      (CRing.mul ((intToRing K).toFun 2) (M m 2 2))) (M m 3 3)
  let fT : Fin 7 → K := fun m => CRing.sub (CRing.mul sK (M m 0 1)) (M m 2 3)
  let fY : Fin 7 → K := fun m => CRing.sub (M m 0 2) (M m 1 3)

  -- Prove all 10 lie in `ker W`
  have hKerZeroEntry : ∀ (a b : Fin 4), (∀ c : Fin 6, pencilN s a b c = 0) →
      ∀ c : Fin 6, sumFin (fun m : Fin 7 => CRing.mul (W c m) (M m a b)) = CRing.zero := by
    intro a b hz c; rw [hSum, hP, hz c, intToRing_zero]

  have hK10 : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (f10 m)) = CRing.zero :=
    hKerZeroEntry 1 0 (fun c => by rcases c with ⟨cv, hc⟩; match cv with | 0|1|2|3|4|5 => rfl | _+6 => omega)
  have hK20 : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (f20 m)) = CRing.zero :=
    hKerZeroEntry 2 0 (fun c => by rcases c with ⟨cv, hc⟩; match cv with | 0|1|2|3|4|5 => rfl | _+6 => omega)
  have hK30 : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (f30 m)) = CRing.zero :=
    hKerZeroEntry 3 0 (fun c => by rcases c with ⟨cv, hc⟩; match cv with | 0|1|2|3|4|5 => rfl | _+6 => omega)
  have hK21 : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (f21 m)) = CRing.zero :=
    hKerZeroEntry 2 1 (fun c => by rcases c with ⟨cv, hc⟩; match cv with | 0|1|2|3|4|5 => rfl | _+6 => omega)
  have hK31 : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (f31 m)) = CRing.zero :=
    hKerZeroEntry 3 1 (fun c => by rcases c with ⟨cv, hc⟩; match cv with | 0|1|2|3|4|5 => rfl | _+6 => omega)
  have hK32 : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (f32 m)) = CRing.zero :=
    hKerZeroEntry 3 2 (fun c => by rcases c with ⟨cv, hc⟩; match cv with | 0|1|2|3|4|5 => rfl | _+6 => omega)
  have hK12 : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (f12 m)) = CRing.zero :=
    hKerZeroEntry 1 2 (fun c => by rcases c with ⟨cv, hc⟩; match cv with | 0|1|2|3|4|5 => rfl | _+6 => omega)

  have hKDiag : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (fDiag m)) = CRing.zero := by
    intro c
    have hsplit : sumFin (fun m : Fin 7 => CRing.mul (W c m) (fDiag m)) =
        CRing.add (CRing.sub (CRing.sub (liftInt K (pencilN s) 0 0 c) (liftInt K (pencilN s) 1 1 c))
          (CRing.mul ((intToRing K).toFun 2) (liftInt K (pencilN s) 2 2 c)))
          (liftInt K (pencilN s) 3 3 c) := by
      have h1 : (fun m : Fin 7 => CRing.mul (W c m) (fDiag m)) =
                (fun m : Fin 7 => CRing.add
                  (CRing.add (CRing.add (CRing.mul (W c m) (M m 0 0)) (CRing.neg (CRing.mul (W c m) (M m 1 1))))
                             (CRing.neg (CRing.mul ((intToRing K).toFun 2) (CRing.mul (W c m) (M m 2 2)))))
                  (CRing.mul (W c m) (M m 3 3))) := by
        funext m; dsimp [fDiag]; unfold CRing.sub
        rw [CRing.left_distrib, CRing.left_distrib, CRing.left_distrib, CRing.mul_neg, CRing.mul_neg]
        have hm2 : CRing.mul (W c m) (CRing.mul ((intToRing K).toFun 2) (M m 2 2)) =
                   CRing.mul ((intToRing K).toFun 2) (CRing.mul (W c m) (M m 2 2)) := by
          rw [← CRing.mul_assoc, CRing.mul_comm (W c m), CRing.mul_assoc]
        rw [hm2]
      rw [h1, sumFin_add, sumFin_add, sumFin_add, ← sumFin_neg, ← sumFin_neg, ← sumFin_mul_left,
          hSum, hSum, hSum, hSum]; rfl
    rw [hsplit]
    rcases c with ⟨cv, hc⟩
    have : cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 ∨ cv = 4 ∨ cv = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hL _ _ _ 1 rfl, hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero]
      simp [CRing.sub, CRing.mul_zero, CRing.neg_zero, CRing.add_zero, CRing.add_right_neg]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
      simp [CRing.sub, CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
      simp [CRing.sub, CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, hL _ _ _ 1 rfl, hL _ _ _ 1 rfl, intToRing_one, intToRing_zero]
      simp only [CRing.sub, CRing.neg_zero, CRing.add_zero, CRing.mul_one]
      rw [intToRing_two, CRing.neg_add, CRing.add_assoc, CRing.add_assoc (CRing.neg CRing.one),
          CRing.add_left_neg, CRing.add_zero, CRing.add_right_neg]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]
      simp [CRing.sub, CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, hL _ _ _ 1 rfl, intToRing_one, intToRing_zero]
      simp [CRing.sub, CRing.mul_zero, CRing.neg_zero, CRing.add_zero, CRing.zero_add, CRing.add_left_neg]

  have hKT : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (fT m)) = CRing.zero := by
    intro c
    have h1 : (fun m : Fin 7 => CRing.mul (W c m) (fT m)) =
              (fun m : Fin 7 => CRing.add (CRing.mul sK (CRing.mul (W c m) (M m 0 1)))
                                          (CRing.neg (CRing.mul (W c m) (M m 2 3)))) := by
      funext m; dsimp [fT]; unfold CRing.sub
      rw [CRing.left_distrib, CRing.mul_neg, ← CRing.mul_assoc, CRing.mul_comm (W c m) sK, CRing.mul_assoc]
    rw [h1, sumFin_add, ← sumFin_mul_left, ← sumFin_neg, hSum, hSum]
    rcases c with ⟨cv, hc⟩
    have : cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 ∨ cv = 4 ∨ cv = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 1 rfl, hL _ _ _ s rfl, intToRing_one, CRing.mul_one]; exact CRing.add_right_neg sK
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.mul_zero, CRing.neg_zero, CRing.add_zero]

  have hKY : ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (fY m)) = CRing.zero := by
    intro c
    have h1 : (fun m : Fin 7 => CRing.mul (W c m) (fY m)) =
              (fun m : Fin 7 => CRing.add (CRing.mul (W c m) (M m 0 2))
                                          (CRing.neg (CRing.mul (W c m) (M m 1 3)))) := by
      funext m; dsimp [fY]; unfold CRing.sub; rw [CRing.left_distrib, CRing.mul_neg]
    rw [h1, sumFin_add, ← sumFin_neg, hSum, hSum]
    rcases c with ⟨cv, hc⟩
    have : cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 ∨ cv = 4 ∨ cv = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 1 rfl, hL _ _ _ 1 rfl, intToRing_one]; exact CRing.add_right_neg CRing.one
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.neg_zero, CRing.add_zero]
    · rw [hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_zero]; simp [CRing.neg_zero, CRing.add_zero]

  -- Helper: if ANY kernel functional `g` vanishes at `m` while being nonzero at `m0`,
  -- then ALL 10 kernel functionals vanish at `m`, so `M m` is a multiple of `E_{0,3}`.
  have hZeroAllOfKer : ∀ {g : Fin 7 → K} (_hg : ∀ c, sumFin (fun m => CRing.mul (W c m) (g m)) = CRing.zero)
      {m0 m : Fin 7}, g m0 ≠ CRing.zero → g m = CRing.zero →
      (∀ i j : Fin 4, (i, j) ≠ (0, 3) → M m i j = CRing.zero) := by
    intro g hg m0 m hnz hz
    have hkill : ∀ {f : Fin 7 → K}, (∀ c, sumFin (fun k => CRing.mul (W c k) (f k)) = CRing.zero) → f m = CRing.zero := by
      intro f hf
      have hp := kernel_prop_of_right_inv W A hWA hf hg m m0
      rw [hz, CRing.mul_zero] at hp
      exact (mul_eq_zero_iff.mp hp).resolve_right hnz
    have e10 := hkill hK10
    have e20 := hkill hK20
    have e30 := hkill hK30
    have e21 := hkill hK21
    have e31 := hkill hK31
    have e32 := hkill hK32
    have e12 := hkill hK12
    have eDiag := hkill hKDiag
    have eT := hkill hKT
    have eY := hkill hKY
    obtain ⟨e00, e11, e22, e33, e01, e23, e02, e13⟩ :=
      rank1_in_pencilN_eq_E03 h2 hsK_ne (U m) (V m) e10 e20 e30 e21 e31 e32 e12 eDiag eT eY
    intro i j hne
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 => exact e00 | 0, 1 => exact e01 | 0, 2 => exact e02
    | 0, 3 => exact absurd rfl hne
    | 1, 0 => exact e10 | 1, 1 => exact e11 | 1, 2 => exact e12 | 1, 3 => exact e13
    | 2, 0 => exact e20 | 2, 1 => exact e21 | 2, 2 => exact e22 | 2, 3 => exact e23
    | 3, 0 => exact e30 | 3, 1 => exact e31 | 3, 2 => exact e32 | 3, 3 => exact e33
    | _ + 4, _ => omega | _, _ + 4 => omega

  -- Step 1: Column 0 lower entries vanish (`M m 1 0 = M m 2 0 = M m 3 0 = 0`)
  have hCol0 : ∀ (i : Fin 4), i ≠ 0 → ∀ m : Fin 7, M m i 0 = CRing.zero :=
    Classical.byContradiction fun hex => by
    have hEx : ∃ i0 : Fin 4, i0 ≠ 0 ∧ ∃ m0 : Fin 7, M m0 i0 0 ≠ CRing.zero :=
      Classical.byContradiction fun h => hex fun i hi m =>
        Classical.byContradiction fun hne => h ⟨i, hi, m, hne⟩
    obtain ⟨i0, hi0, m0, hm0⟩ := hEx
    have hKi : ∀ i : Fin 4, i ≠ 0 → ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (M m i 0)) = CRing.zero := by
      intro i hi
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => exact absurd rfl hi
      | 1 => exact hK10
      | 2 => exact hK20
      | 3 => exact hK30
      | _ + 4 => omega
    let scale : Fin 4 → K := fun i => CRing.mul (M m0 i 0) (CField.inv (M m0 i0 0))
    have hRowProp : ∀ (m : Fin 7) (i : Fin 4), i ≠ 0 → ∀ j : Fin 4,
        M m i j = CRing.mul (scale i) (M m i0 j) := by
      intro m i hi j
      by_cases hv0 : V m 0 = CRing.zero
      · have hz0 : M m i0 0 = CRing.zero := by dsimp [M]; rw [hv0, CRing.mul_zero]
        have hAll := hZeroAllOfKer (hKi i0 hi0) hm0 hz0
        have hi_ne : (i, j) ≠ (0, 3) := fun h => hi (Prod.mk.inj h).1
        have hi0_ne : (i0, j) ≠ (0, 3) := fun h => hi0 (Prod.mk.inj h).1
        rw [hAll i j hi_ne, hAll i0 j hi0_ne, CRing.mul_zero]
      · have hp := kernel_prop_of_right_inv W A hWA (hKi i hi) (hKi i0 hi0) m m0
        have hu : U m i = CRing.mul (scale i) (U m i0) :=
          div_eq_of_cross_mul hv0 hm0 (by dsimp [M] at hp ⊢; exact hp)
        dsimp [M]; rw [hu, CRing.mul_assoc]
    have hSliceProp : ∀ (c : Fin 6) (i : Fin 4), i ≠ 0 → ∀ j : Fin 4,
        liftInt K (pencilN s) i j c = CRing.mul (scale i) (liftInt K (pencilN s) i0 j c) := by
      intro c i hi j
      rw [← hSum c i j, ← hSum c i0 j, sumFin_mul_left]
      apply sumFin_congr; intro m
      rw [hRowProp m i hi j, ← CRing.mul_assoc, CRing.mul_comm (W c m) (scale i), CRing.mul_assoc]
    have h1 := hSliceProp 5 1 (by decide) 1
    have h2' := hSliceProp 3 2 (by decide) 2
    rcases i0 with ⟨iv0, hiv0⟩
    have : iv0 = 0 ∨ iv0 = 1 ∨ iv0 = 2 ∨ iv0 = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd rfl hi0
    · rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero, CRing.mul_zero] at h2'
      exact CField.zero_ne_one h2'.symm
    · rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero, CRing.mul_zero] at h1
      exact CField.zero_ne_one h1.symm
    · rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero, CRing.mul_zero] at h1
      exact CField.zero_ne_one h1.symm

  -- Step 2: Row 3 left entries vanish (`M m 3 0 = M m 3 1 = M m 3 2 = 0`)
  have hRow3 : ∀ (j : Fin 4), j ≠ 3 → ∀ m : Fin 7, M m 3 j = CRing.zero :=
    Classical.byContradiction fun hex => by
    have hEx : ∃ j0 : Fin 4, j0 ≠ 3 ∧ ∃ m0 : Fin 7, M m0 3 j0 ≠ CRing.zero :=
      Classical.byContradiction fun h => hex fun j hj m =>
        Classical.byContradiction fun hne => h ⟨j, hj, m, hne⟩
    obtain ⟨j0, hj0, m0, hm0⟩ := hEx
    have hKj : ∀ j : Fin 4, j ≠ 3 → ∀ c : Fin 6, sumFin (fun m => CRing.mul (W c m) (M m 3 j)) = CRing.zero := by
      intro j hj
      rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 => exact hK30
      | 1 => exact hK31
      | 2 => exact hK32
      | 3 => exact absurd rfl hj
      | _ + 4 => omega
    let scale : Fin 4 → K := fun j => CRing.mul (M m0 3 j) (CField.inv (M m0 3 j0))
    have hColProp : ∀ (m : Fin 7) (j : Fin 4), j ≠ 3 → ∀ i : Fin 4,
        M m i j = CRing.mul (scale j) (M m i j0) := by
      intro m j hj i
      by_cases hu3 : U m 3 = CRing.zero
      · have hz0 : M m 3 j0 = CRing.zero := by dsimp [M]; rw [hu3, CRing.zero_mul]
        have hAll := hZeroAllOfKer (hKj j0 hj0) hm0 hz0
        have hj_ne : (i, j) ≠ (0, 3) := fun h => hj (Prod.mk.inj h).2
        have hj0_ne : (i, j0) ≠ (0, 3) := fun h => hj0 (Prod.mk.inj h).2
        rw [hAll i j hj_ne, hAll i j0 hj0_ne, CRing.mul_zero]
      · have hp := kernel_prop_of_right_inv W A hWA (hKj j hj) (hKj j0 hj0) m m0
        have hv : V m j = CRing.mul (scale j) (V m j0) :=
          div_eq_of_cross_mul hu3 hm0 (by
            dsimp [M] at hp ⊢
            rw [CRing.mul_comm (V m j) (U m 3), CRing.mul_comm (V m j0) (U m 3)]
            exact hp)
        dsimp [M]; rw [hv, ← CRing.mul_assoc, CRing.mul_comm (U m i) (scale j), CRing.mul_assoc]
    have hSliceProp : ∀ (c : Fin 6) (j : Fin 4), j ≠ 3 → ∀ i : Fin 4,
        liftInt K (pencilN s) i j c = CRing.mul (scale j) (liftInt K (pencilN s) i j0 c) := by
      intro c j hj i
      rw [← hSum c i j, ← hSum c i j0, sumFin_mul_left]
      apply sumFin_congr; intro m
      rw [hColProp m j hj i, ← CRing.mul_assoc, CRing.mul_comm (W c m) (scale j), CRing.mul_assoc]
    have h1 := hSliceProp 0 0 (by decide) 0
    have h2' := hSliceProp 5 1 (by decide) 1
    rcases j0 with ⟨jv0, hjv0⟩
    have : jv0 = 0 ∨ jv0 = 1 ∨ jv0 = 2 ∨ jv0 = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero, CRing.mul_zero] at h2'
      exact CField.zero_ne_one h2'.symm
    · rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero, CRing.mul_zero] at h1
      exact CField.zero_ne_one h1.symm
    · rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero, CRing.mul_zero] at h1
      exact CField.zero_ne_one h1.symm
    · exact absurd rfl hj0

  -- Step 3: Pick `mStar` with `M mStar 0 0 ≠ 0`; deduce `fDiag mStar ≠ 0`, `M m 2 1 = 0`, `M m 1 2 = 0`
  have hEx00 : ∃ mStar : Fin 7, M mStar 0 0 ≠ CRing.zero :=
    Classical.byContradiction fun hall => by
    have h0 : sumFin (fun m : Fin 7 => CRing.mul (W 0 m) (M m 0 0)) = CRing.zero := by
      have hfn : (fun m : Fin 7 => CRing.mul (W 0 m) (M m 0 0)) = fun _ => CRing.zero := by
        funext m
        have hm : M m 0 0 = CRing.zero := Classical.byContradiction fun hne => hall ⟨m, hne⟩
        rw [hm, CRing.mul_zero]
      rw [hfn, sumFin_zero]
    rw [hSum 0 0 0, hL _ _ _ 1 rfl, intToRing_one] at h0
    exact CField.zero_ne_one h0.symm
  obtain ⟨mStar, hmStar⟩ := hEx00
  have hvStar0 : V mStar 0 ≠ CRing.zero := fun h => hmStar (by dsimp [M]; rw [h, CRing.mul_zero])
  have huStar1 : U mStar 1 = CRing.zero := (mul_eq_zero_iff.mp (hCol0 1 (by decide) mStar)).resolve_right hvStar0
  have huStar2 : U mStar 2 = CRing.zero := (mul_eq_zero_iff.mp (hCol0 2 (by decide) mStar)).resolve_right hvStar0
  have huStar3 : U mStar 3 = CRing.zero := (mul_eq_zero_iff.mp (hCol0 3 (by decide) mStar)).resolve_right hvStar0

  have hfDiagStar : fDiag mStar = M mStar 0 0 := by
    dsimp [fDiag, M]
    rw [huStar1, huStar2, huStar3, CRing.zero_mul, CRing.zero_mul, CRing.zero_mul, CRing.mul_zero]
    simp [CRing.sub, CRing.neg_zero, CRing.add_zero]
  have hfDiagStarNe : fDiag mStar ≠ CRing.zero := by rw [hfDiagStar]; exact hmStar

  have hM21 : ∀ m : Fin 7, M m 2 1 = CRing.zero := by
    intro m
    have hp := kernel_prop_of_right_inv W A hWA hK21 hKDiag m mStar
    have hz : f21 mStar = CRing.zero := by dsimp [f21, M]; rw [huStar2, CRing.zero_mul]
    rw [hz, CRing.zero_mul] at hp
    exact (mul_eq_zero_iff.mp hp).resolve_right hfDiagStarNe

  have hM12 : ∀ m : Fin 7, M m 1 2 = CRing.zero := by
    intro m
    have hp := kernel_prop_of_right_inv W A hWA hK12 hKDiag m mStar
    have hz : f12 mStar = CRing.zero := by dsimp [f12, M]; rw [huStar1, CRing.zero_mul]
    rw [hz, CRing.zero_mul] at hp
    exact (mul_eq_zero_iff.mp hp).resolve_right hfDiagStarNe

  -- Step 4: Every `M m` satisfies `M m 0 1 = sK * alpha * (M m 0 0 - M m 1 1)`!
  let alpha : K := CRing.mul (fT mStar) (CField.inv (fDiag mStar))
  have hfT_eq : ∀ m : Fin 7, fT m = CRing.mul alpha (fDiag m) := by
    intro m
    have hp := kernel_prop_of_right_inv W A hWA hKT hKDiag m mStar
    have h1 := congrArg (fun z => CRing.mul z (CField.inv (fDiag mStar))) hp
    rw [CRing.mul_assoc, CField.mul_inv_cancel _ hfDiagStarNe, CRing.mul_one] at h1
    rw [h1]; dsimp [alpha]
    rw [CRing.mul_assoc (fT mStar) (fDiag m), CRing.mul_comm (fDiag m) (CField.inv (fDiag mStar)),
        ← CRing.mul_assoc]

  have hMaster : ∀ m : Fin 7,
      M m 0 1 = CRing.mul (CRing.mul sK alpha) (CRing.sub (M m 0 0) (M m 1 1)) := by
    intro m
    by_cases h00 : M m 0 0 ≠ CRing.zero
    · -- Case 1: `M m 0 0 ≠ 0`
      have hv0 : V m 0 ≠ CRing.zero := fun h => h00 (by dsimp [M]; rw [h, CRing.mul_zero])
      have hu1 : U m 1 = CRing.zero := (mul_eq_zero_iff.mp (hCol0 1 (by decide) m)).resolve_right hv0
      have hu2 : U m 2 = CRing.zero := (mul_eq_zero_iff.mp (hCol0 2 (by decide) m)).resolve_right hv0
      have hu3 : U m 3 = CRing.zero := (mul_eq_zero_iff.mp (hCol0 3 (by decide) m)).resolve_right hv0
      have hfd : fDiag m = M m 0 0 := by
        dsimp [fDiag, M]; rw [hu1, hu2, hu3, CRing.zero_mul, CRing.zero_mul, CRing.zero_mul, CRing.mul_zero]
        simp [CRing.sub, CRing.neg_zero, CRing.add_zero]
      have hft : fT m = CRing.mul sK (M m 0 1) := by
        dsimp [fT, M]; rw [hu2, CRing.zero_mul]; simp [CRing.sub, CRing.neg_zero, CRing.add_zero]
      have heq := hfT_eq m
      rw [hfd, hft] at heq
      have hm11 : M m 1 1 = CRing.zero := by dsimp [M]; rw [hu1, CRing.zero_mul]
      rw [hm11]; simp only [CRing.sub, CRing.neg_zero, CRing.add_zero]
      have hmul := congrArg (CRing.mul sK) heq
      rw [← CRing.mul_assoc, hsK_sq, CRing.one_mul, ← CRing.mul_assoc] at hmul
      exact hmul
    · have h00z : M m 0 0 = CRing.zero := Classical.byContradiction h00
      by_cases h11 : M m 1 1 ≠ CRing.zero
      · -- Case 2: `M m 1 1 ≠ 0`
        have hu1 : U m 1 ≠ CRing.zero := fun h => h11 (by dsimp [M]; rw [h, CRing.zero_mul])
        have hv1 : V m 1 ≠ CRing.zero := fun h => h11 (by dsimp [M]; rw [h, CRing.mul_zero])
        have hu2 : U m 2 = CRing.zero := (mul_eq_zero_iff.mp (hM21 m)).resolve_right hv1
        have hu3 : U m 3 = CRing.zero := (mul_eq_zero_iff.mp (hRow3 1 (by decide) m)).resolve_right hv1
        have hfd : fDiag m = CRing.neg (M m 1 1) := by
          dsimp [fDiag]; rw [h00z]
          have hm22 : M m 2 2 = CRing.zero := by dsimp [M]; rw [hu2, CRing.zero_mul]
          have hm33 : M m 3 3 = CRing.zero := by dsimp [M]; rw [hu3, CRing.zero_mul]
          rw [hm22, hm33, CRing.mul_zero]
          simp [CRing.sub, CRing.neg_zero, CRing.add_zero, CRing.zero_add]
        have hft : fT m = CRing.mul sK (M m 0 1) := by
          dsimp [fT, M]; rw [hu2, CRing.zero_mul]; simp [CRing.sub, CRing.neg_zero, CRing.add_zero]
        have heq := hfT_eq m
        rw [hfd, hft] at heq
        rw [h00z]; simp only [CRing.sub, CRing.zero_add]
        have hmul := congrArg (CRing.mul sK) heq
        rw [← CRing.mul_assoc, hsK_sq, CRing.one_mul, ← CRing.mul_assoc] at hmul
        exact hmul
      · have h11z : M m 1 1 = CRing.zero := Classical.byContradiction h11
        rw [h00z, h11z]; simp only [CRing.sub, CRing.neg_zero, CRing.add_zero, CRing.mul_zero]
        by_cases h22 : M m 2 2 ≠ CRing.zero
        · -- Case 3: `M m 2 2 ≠ 0`
          have hu2 : U m 2 ≠ CRing.zero := fun h => h22 (by dsimp [M]; rw [h, CRing.zero_mul])
          have hv1 : V m 1 = CRing.zero := (mul_eq_zero_iff.mp (hM21 m)).resolve_left hu2
          dsimp [M]; rw [hv1, CRing.mul_zero]
        · have h22z : M m 2 2 = CRing.zero := Classical.byContradiction h22
          by_cases h33 : M m 3 3 ≠ CRing.zero
          · -- Case 4: `M m 3 3 ≠ 0`
            have hu3 : U m 3 ≠ CRing.zero := fun h => h33 (by dsimp [M]; rw [h, CRing.zero_mul])
            have hv1 : V m 1 = CRing.zero := (mul_eq_zero_iff.mp (hRow3 1 (by decide) m)).resolve_left hu3
            dsimp [M]; rw [hv1, CRing.mul_zero]
          · -- Case 0: all diagonal entries vanish -> `fDiag m = 0` -> `M m` is a multiple of `E_{0,3}`
            have h33z : M m 3 3 = CRing.zero := Classical.byContradiction h33
            have hfdz : fDiag m = CRing.zero := by
              dsimp [fDiag]; rw [h00z, h11z, h22z, h33z, CRing.mul_zero]
              simp [CRing.sub, CRing.neg_zero, CRing.add_zero]
            exact hZeroAllOfKer hKDiag hfDiagStarNe hfdz 0 1 (by decide)

  -- Final contradiction on the `t`-slice (`c = 4`): `1 = S_4 0 1 = sK * alpha * (S_4 0 0 - S_4 1 1) = 0`!
  have hContra : liftInt K (pencilN s) 0 1 4 =
      CRing.mul (CRing.mul sK alpha)
        (CRing.sub (liftInt K (pencilN s) 0 0 4) (liftInt K (pencilN s) 1 1 4)) := by
    rw [← hSum 4 0 1, ← hSum 4 0 0, ← hSum 4 1 1]
    have hsub : CRing.sub (sumFin fun m : Fin 7 => CRing.mul (W 4 m) (M m 0 0))
                          (sumFin fun m : Fin 7 => CRing.mul (W 4 m) (M m 1 1)) =
                sumFin (fun m : Fin 7 => CRing.mul (W 4 m) (CRing.sub (M m 0 0) (M m 1 1))) := by
      unfold CRing.sub
      rw [sumFin_neg, ← sumFin_add]
      apply sumFin_congr; intro m
      rw [CRing.left_distrib, CRing.mul_neg]
    rw [hsub, sumFin_mul_left]
    apply sumFin_congr; intro m
    rw [hMaster m, ← CRing.mul_assoc, CRing.mul_comm (W 4 m) (CRing.mul sK alpha), CRing.mul_assoc]
  rw [hL _ _ _ 1 rfl, hL _ _ _ 0 rfl, hL _ _ _ 0 rfl, intToRing_one, intToRing_zero] at hContra
  simp only [CRing.sub, CRing.neg_zero, CRing.add_zero, CRing.mul_zero] at hContra
  exact CField.zero_ne_one hContra.symm

/-! ## 4. Bridge to `st3_core` / `wt3_core`, Integral 8-Dyad Witnesses & Full Closures -/

private def coreMapIdx : Fin 4 → Fin 6
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩

/-- Over ANY field `K` with `char K ≠ 2`, `R_K(st3_core) ≥ 8` (SAT-free). -/
theorem st3_core_charNe2_rank_ge_8 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K st3_core) 8 :=
  rankGE_reindex_int st3_core (pencilN 1) coreMapIdx coreMapIdx id
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (by decide)
    (pencilN_charNe2_rank_ge_8 h2 1 (Or.inl rfl))

/-- Over ANY field `K` with `char K ≠ 2`, `R_K(wt3_core) ≥ 8` (SAT-free). -/
theorem wt3_core_charNe2_rank_ge_8 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K wt3_core) 8 :=
  rankGE_reindex_int wt3_core (pencilN (-1)) coreMapIdx coreMapIdx id
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (by decide)
    (pencilN_charNe2_rank_ge_8 h2 (-1) (Or.inr rfl))

private def st3_core_z_r8_terms : List SparseTerm :=
[
  ⟨1, [(1, 1)], [(1, 1)], [(0, 1), (3, 1)]⟩,
  ⟨1, [(2, 1)], [(2, 1)], [(0, 1), (1, 1), (4, -1), (5, 1)]⟩,
  ⟨1, [(3, 1)], [(3, 1)], [(3, 1)]⟩,
  ⟨1, [(4, 1)], [(4, 1)], [(3, 1), (5, 1)]⟩,
  ⟨1, [(1, 1)], [(4, 1)], [(1, -1), (2, 1), (4, 1)]⟩,
  ⟨1, [(1, 1)], [(2, 1), (3, 1)], [(1, 1)]⟩,
  ⟨1, [(2, 1), (3, 1)], [(4, 1)], [(4, 1)]⟩,
  ⟨1, [(1, 1), (2, 1)], [(2, 1), (4, -1)], [(1, -1), (4, 1)]⟩
]

private def wt3_core_z_r8_terms : List SparseTerm :=
[
  ⟨1, [(1, 1)], [(1, 1)], [(0, 1), (3, 1)]⟩,
  ⟨1, [(2, 1)], [(2, 1)], [(0, 1), (1, 1), (4, -1), (5, 1)]⟩,
  ⟨1, [(3, 1)], [(3, 1)], [(3, 1)]⟩,
  ⟨1, [(4, 1)], [(4, 1)], [(3, 1), (5, 1)]⟩,
  ⟨1, [(1, 1)], [(4, 1)], [(1, -1), (2, -1), (4, 1)]⟩,
  ⟨1, [(1, 1)], [(2, 1), (3, 1)], [(1, 1)]⟩,
  ⟨1, [(2, 1), (3, -1)], [(4, 1)], [(4, 1)]⟩,
  ⟨1, [(1, 1), (2, 1)], [(2, 1), (4, -1)], [(1, -1), (4, 1)]⟩
]

/-- Explicit integral (`D = 1`) 8-dyad decomposition of `st3_core` over EVERY commutative ring `R`. -/
theorem st3_core_hasRank_8 {R : Type} [CRing R] : HasRank R (liftInt R st3_core) 8 :=
  hasRank_anyRing_of_sparse st3_core st3_core_z_r8_terms (by decide)

/-- Explicit integral (`D = 1`) 8-dyad decomposition of `wt3_core` over EVERY commutative ring `R`. -/
theorem wt3_core_hasRank_8 {R : Type} [CRing R] : HasRank R (liftInt R wt3_core) 8 :=
  hasRank_anyRing_of_sparse wt3_core wt3_core_z_r8_terms (by decide)

/-- Exact rank `R_K(st3_core) = 8` over EVERY field `K` with `char K ≠ 2` (SAT-free). -/
theorem st3_core_charNe2_exact_rank_8 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :
    HasRank K (liftInt K st3_core) 8 ∧ RankGE K (liftInt K st3_core) 8 :=
  ⟨st3_core_hasRank_8, st3_core_charNe2_rank_ge_8 h2⟩

/-- Exact rank `R_K(wt3_core) = 8` over EVERY field `K` with `char K ≠ 2` (SAT-free). -/
theorem wt3_core_charNe2_exact_rank_8 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :
    HasRank K (liftInt K wt3_core) 8 ∧ RankGE K (liftInt K wt3_core) 8 :=
  ⟨wt3_core_hasRank_8, wt3_core_charNe2_rank_ge_8 h2⟩

/-! ## 5. SAT-Free Headline Closures for `st3` (`= 10`) and `wt3` (`≥ 10`) -/

private theorem intToRing_F3_two_ne_zero' : (intToRing F3).toFun 2 ≠ CRing.zero := by
  rw [intToRing_F3_eq]; decide

/-- Over ANY field `K` with `char K ≠ 2`, `R_K(st3) ≥ 10` (SAT-free). -/
theorem st3_charNe2_rank_ge_10 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K st3) 10 :=
  st3_peel_to_st3_core (st3_core_charNe2_rank_ge_8 h2)

/-- Over `F3`, `R_{F3}(st3) ≥ 10` (SAT-free). -/
theorem st3_f3_rank_ge_10 : RankGE F3 (mapTensor intToF3 st3) 10 := by
  rw [← liftInt_F3_eq]; exact st3_charNe2_rank_ge_10 intToRing_F3_two_ne_zero'

/-- Over `Q`, `R_ℚ(st3) ≥ 10` (SAT-free). -/
theorem st3_Q_rank_ge_10 : RankGE Q (mapTensor intToQ st3) 10 := by
  rw [← liftInt_Q_eq]; exact st3_charNe2_rank_ge_10 (intToRing_Q_ne_zero 2 (by omega))

/-- Over `Int`, `R_ℤ(st3) ≥ 10` (SAT-free, via `intToF3`). -/
theorem st3_int_rank_ge_10 : RankGE Int st3 10 :=
  rank_ge_of_hom intToF3 st3_f3_rank_ge_10

/-- **SAT-Free Exact Rank Closure (`st3_charNe2_exact_rank_10`)**:
For EVERY field `K` with `char K ≠ 2`, `R_K(st3) = 10`. -/
theorem st3_charNe2_exact_rank_10 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :
    HasRank K (liftInt K st3) 10 ∧ RankGE K (liftInt K st3) 10 :=
  ⟨st3_charNe2_hasRank_10 h2, st3_charNe2_rank_ge_10 h2⟩

/-- **SAT-Free Exact `F3` Rank Closure (`st3_f3_exact_rank_10`)**: `R_{F3}(st3) = 10`. -/
theorem st3_f3_exact_rank_10 :
    HasRank F3 (mapTensor intToF3 st3) 10 ∧ RankGE F3 (mapTensor intToF3 st3) 10 :=
  ⟨st3_f3_hasRank_10, st3_f3_rank_ge_10⟩

/-- **SAT-Free Exact `Q` Rank Closure (`st3_Q_exact_rank_10`)**: `R_ℚ(st3) = 10`. -/
theorem st3_Q_exact_rank_10 :
    HasRank Q (mapTensor intToQ st3) 10 ∧ RankGE Q (mapTensor intToQ st3) 10 :=
  ⟨st3_Q_hasRank_10, st3_Q_rank_ge_10⟩

/-- **SAT-Free All-`char ≠ 2` Lower Bound (`wt3_charNe2_rank_ge_10`)**:
For EVERY field `K` with `char K ≠ 2`, `R_K(wt3) ≥ 10`. -/
theorem wt3_charNe2_rank_ge_10 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K wt3) 10 :=
  wt3_peel_to_wt3_core (wt3_core_charNe2_rank_ge_8 h2)

/-- **SAT-Free `F3` Lower Bound (`wt3_f3_rank_ge_10`)**: `R_{F3}(wt3) ≥ 10`. -/
theorem wt3_f3_rank_ge_10 : RankGE F3 (mapTensor intToF3 wt3) 10 := by
  rw [← liftInt_F3_eq]; exact wt3_charNe2_rank_ge_10 intToRing_F3_two_ne_zero'

/-- **SAT-Free `Q` Lower Bound (`wt3_Q_rank_ge_10`)**: `R_ℚ(wt3) ≥ 10`. -/
theorem wt3_Q_rank_ge_10 : RankGE Q (mapTensor intToQ wt3) 10 := by
  rw [← liftInt_Q_eq]; exact wt3_charNe2_rank_ge_10 (intToRing_Q_ne_zero 2 (by omega))

/-- **SAT-Free Integer Lower Bound (`wt3_int_rank_ge_10`)**: `R_ℤ(wt3) ≥ 10`. -/
theorem wt3_int_rank_ge_10 : RankGE Int wt3 10 :=
  rank_ge_of_hom intToF3 wt3_f3_rank_ge_10

end StructuredMM.LowerBounds
