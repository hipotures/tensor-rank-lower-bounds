import StructuredMM.LowerBounds.CNFSoundness

/-!
# Soundness of Sylvester Contraction Encodings (`f2-v2/v3/v4` & `f3-v1/v2`) (Zero Mathlib)

Proves the exact linear-algebraic and propositional CNF soundness theorems underlying
`tools/contraction_tight.py` (`f2-contraction-tight-v2`, `v3`, `v4`, and
`f3-contraction-tight-v1`, `v2`) over ANY field `[CField K]` (specializing directly
to `F2` and `F3`):

1. **Matrix Rank & Sylvester Excess Inequality (`sylvester_excess_inequality`)**:
   If `M = ∑_{m=0}^{k-1} b_m ⊗ c_m` has rank `≥ ρ` (witnessed by `L M R = I_ρ`),
   `N_B M = 0`, `M N_C^T = 0`, and the projected residuals `P_B = (N_B B)^T` and
   `P_C = (N_C C)^T` have rank witnesses of sizes `eB` and `eC`, then
   `ρ + eB + eC ≤ k`.
2. **Exact Rank-vs-Witness Dichotomy (`mat_rank_le_or_witness`)**:
   Over any field `K`, every matrix either decomposes into `≤ r` rank-1 terms
   (`MatRankLE P r`) or admits an explicit `(r + 1) × (r + 1)` inverse witness
   (`HasRankWitness P (r + 1)`).
3. **Tensor Contraction Corollaries (`contraction_active_count_ge`, `contraction_k_eq_rho`,
   `contraction_k_eq_rho_add_1`, `contraction_k_eq_rho_add_2`, `contraction_k_eq_rho_add_3`)**:
   - `k ≥ ρ`
   - `k = ρ ⇒ P_B = 0 ∧ P_C = 0`
   - `k ≤ ρ + 1 ⇒ (P_B = 0 ∨ P_C = 0) ∧ MatRankLE P_B 1 ∧ MatRankLE P_C 1`
   - `k ≤ ρ + 2 ⇒ ((P_B ≠ 0 ∧ P_C ≠ 0) → (MatRankLE P_B 1 ∧ MatRankLE P_C 1))
                   ∧ MatRankLE P_B 2 ∧ MatRankLE P_C 2`
   - `k ≤ ρ + 3 ⇒ (MatRankLE P_B 1 ∨ MatRankLE P_C 1)
                   ∧ (P_C ≠ 0 → MatRankLE P_B 2) ∧ (P_B ≠ 0 → MatRankLE P_C 2)`
4. **Finite-Field Gadget Characterizations**:
   - `f2_rank_le_1_iff_factorized`: `MatRankLE P 1 ↔ ∃ f v, P m j = (f m && v j)` (`_add_rank_le1`).
   - `f2_q3_rank_le_2_exists_mask`: for `q = 3` over `F2`, `MatRankLE P 2` yields one of the
     7 nonzero linear combinations annihilating all active rows (`_add_f2_rank_le2`).
   - `f3_q2_rank_le_1_exists_line`: for `q = 2` over `F3`, `MatRankLE P 1` yields one of the
     4 projective lines annihilating all active rows (`f3-v1` & `_add_f3_rank_le1`).
   - `f3_rank_le_1_iff_factorized`: `MatRankLE P 1 ↔ ∃ f v, P m j = f m * v j` (`_add_f3_rank_le1`).
5. **Propositional CNF Gadget Soundness**:
   - `parityChainClauses_sound`, `thresholdsClauses_sound`,
     `f2RankLe1Clauses_sound`, `f2RankLe2Q3Clauses_sound`,
     `f2ContractionDirV4_sound`: adding any valid `f2-v2/v3/v4` contraction clauses
     preserves satisfiability on every valid rank-`r` `F2` tensor decomposition.
-/

namespace StructuredMM.LowerBounds

open CRing CField

/-! ## 1. Matrix Rank Definitions & Rank-vs-Witness Dichotomy over Any Field `K` -/

/-- A matrix `P : Fin m → Fin n → K` has rank `≤ r` iff it is a sum of `r` rank-1 matrices. -/
def MatRankLE {K : Type} [CRing K] {m n : Nat} (P : Fin m → Fin n → K) (r : Nat) : Prop :=
  ∃ ts : List (MatRank1 K m n), ts.length = r ∧ ∀ i j, evalMatTerms ts i j = P i j

/-- An explicit certificate that `P : Fin m → Fin n → K` has rank `≥ e`:
matrices `U : Fin e → Fin m → K` and `V : Fin n → Fin e → K` with `U * P * V = I_e`. -/
def HasRankWitness {K : Type} [CRing K] {m n : Nat} (P : Fin m → Fin n → K) (e : Nat) : Prop :=
  ∃ (U : Fin e → Fin m → K) (V : Fin n → Fin e → K),
    ∀ p q : Fin e,
      sumFin (fun a : Fin m => sumFin (fun b : Fin n =>
        CRing.mul (CRing.mul (U p a) (P a b)) (V b q))) = kron p q

/-- Zero matrix predicate. -/
def MatIsZero {K : Type} [CRing K] {m n : Nat} (P : Fin m → Fin n → K) : Prop :=
  ∀ i j, P i j = CRing.zero

theorem matRankLE_zero_iff {K : Type} [CRing K] {m n : Nat} (P : Fin m → Fin n → K) :
    MatRankLE P 0 ↔ MatIsZero P := by
  constructor
  · rintro ⟨ts, hlen, hev⟩ i j
    cases ts with
    | nil => exact (hev i j).symm
    | cons _ _ => simp at hlen
  · intro hz
    refine ⟨[], rfl, fun i j => (hz i j).symm⟩

theorem matRankLE_one_iff {K : Type} [CRing K] {m n : Nat} (P : Fin m → Fin n → K) :
    MatRankLE P 1 ↔ ∃ (f : Fin m → K) (v : Fin n → K), ∀ i j, P i j = CRing.mul (f i) (v j) := by
  constructor
  · rintro ⟨ts, hlen, hev⟩
    cases ts with
    | nil => simp at hlen
    | cons t rest =>
      cases rest with
      | nil =>
        refine ⟨t.a, t.b, fun i j => ?_⟩
        have h := (hev i j).symm
        simpa [evalMatTerms, CRing.add_zero] using h
      | cons _ _ => simp at hlen
  · rintro ⟨f, v, hfv⟩
    refine ⟨[⟨f, v⟩], rfl, fun i j => ?_⟩
    simp [evalMatTerms, CRing.add_zero, hfv]

theorem matRankLE_mono {K : Type} [CRing K] {m n : Nat} {P : Fin m → Fin n → K} {r1 r2 : Nat}
    (h : MatRankLE P r1) (hle : r1 ≤ r2) : MatRankLE P r2 := by
  obtain ⟨ts, hlen, hev⟩ := h
  induction hle with
  | refl => exact ⟨ts, hlen, hev⟩
  | step _ ih =>
    obtain ⟨ts', hlen', hev'⟩ := ih
    let z : MatRank1 K m n := ⟨fun _ => CRing.zero, fun _ => CRing.zero⟩
    refine ⟨z :: ts', by simp [hlen'], fun i j => ?_⟩
    simp [evalMatTerms, z, CRing.zero_mul, CRing.zero_add, hev']

theorem not_matIsZero_iff_witness_one {K : Type} [CField K] {m n : Nat} (P : Fin m → Fin n → K) :
    (¬ MatIsZero P) ↔ HasRankWitness P 1 := by
  constructor
  · intro hnz
    have hex : ∃ i j, P i j ≠ CRing.zero :=
      Classical.byContradiction fun h => hnz fun i j =>
        Classical.byContradiction fun hne => h ⟨i, j, hne⟩
    obtain ⟨i0, j0, hp⟩ := hex
    let U : Fin 1 → Fin m → K := fun _ a => if a = i0 then CField.inv (P i0 j0) else CRing.zero
    let V : Fin n → Fin 1 → K := fun b _ => if b = j0 then CRing.one else CRing.zero
    refine ⟨U, V, fun p q => ?_⟩
    have hp0 : p = 0 := Subsingleton.elim p 0
    have hq0 : q = 0 := Subsingleton.elim q 0
    subst hp0; subst hq0
    simp only [kron, ↓reduceIte]
    have hinner : ∀ a : Fin m,
        (sumFin fun b : Fin n => CRing.mul (CRing.mul (U 0 a) (P a b)) (V b 0)) =
        CRing.mul (U 0 a) (P a j0) := by
      intro a
      have h1 : (fun b : Fin n => CRing.mul (CRing.mul (U 0 a) (P a b)) (V b 0)) =
                (fun b : Fin n => CRing.mul (kron j0 b) (CRing.mul (U 0 a) (P a b))) := by
        funext b
        dsimp [V, kron]
        by_cases hbj : b = j0
        · subst hbj; simp [CRing.mul_one, CRing.one_mul]
        · have hjb : j0 ≠ b := fun e => hbj e.symm
          simp [hbj, hjb, CRing.mul_zero, CRing.zero_mul]
      rw [h1, sumFin_kron_mul]
    simp only [hinner]
    have houter : (fun a : Fin m => CRing.mul (U 0 a) (P a j0)) =
                  (fun a : Fin m => CRing.mul (kron i0 a) (CRing.mul (CField.inv (P i0 j0)) (P a j0))) := by
      funext a
      dsimp [U, kron]
      by_cases hai : a = i0
      · subst hai; simp [CRing.one_mul]
      · have hia : i0 ≠ a := fun e => hai e.symm
        simp [hai, hia, CRing.zero_mul]
    rw [houter, sumFin_kron_mul, CField.inv_mul_cancel _ hp]
  · rintro ⟨U, V, huv⟩ hz
    have h00 := huv 0 0
    simp only [kron, ↓reduceIte] at h00
    have hzero : (fun a : Fin m => sumFin fun b : Fin n =>
        CRing.mul (CRing.mul (U 0 a) (P a b)) (V b 0)) = fun _ => CRing.zero := by
      funext a
      have h1 : (fun b : Fin n => CRing.mul (CRing.mul (U 0 a) (P a b)) (V b 0)) = fun _ => CRing.zero := by
        funext b; rw [hz a b, CRing.mul_zero, CRing.zero_mul]
      rw [h1, sumFin_zero]
    rw [hzero, sumFin_zero] at h00
    exact CField.zero_ne_one h00

/-- Helper: `HasRankWitness` is invariant under multiplying rows of `P` by nonzero scalars `s : Fin m → K`. -/
theorem hasRankWitness_scale_rows {K : Type} [CField K] {m n e : Nat}
    {P : Fin m → Fin n → K} (s : Fin m → K) (hs : ∀ i, s i ≠ CRing.zero)
    (h : HasRankWitness P e) :
    HasRankWitness (fun i j => CRing.mul (s i) (P i j)) e := by
  obtain ⟨U, V, huv⟩ := h
  refine ⟨fun p a => CRing.mul (U p a) (CField.inv (s a)), V, fun p q => ?_⟩
  rw [← huv p q]
  apply sumFin_congr; intro a
  apply sumFin_congr; intro b
  congr 1
  calc CRing.mul (CRing.mul (U p a) (CField.inv (s a))) (CRing.mul (s a) (P a b))
      = CRing.mul (U p a) (CRing.mul (CRing.mul (CField.inv (s a)) (s a)) (P a b)) := by
          rw [CRing.mul_assoc, ← CRing.mul_assoc (CField.inv (s a))]
    _ = CRing.mul (U p a) (P a b) := by
          rw [CField.inv_mul_cancel (s a) (hs a), CRing.one_mul]

/-- Exact Gaussian-elimination dichotomy over any field `K`:
every matrix `P` either has rank `≤ r` (`MatRankLE P r`) or admits an explicit
`(r + 1) × (r + 1)` inverse witness (`HasRankWitness P (r + 1)`). -/
theorem mat_rank_le_or_witness {K : Type} [CField K] {m n : Nat} :
    ∀ (r : Nat) (P : Fin m → Fin n → K),
      MatRankLE P r ∨ HasRankWitness P (r + 1)
  | 0, P => by
    by_cases hz : MatIsZero P
    · exact Or.inl ((matRankLE_zero_iff P).mpr hz)
    · exact Or.inr ((not_matIsZero_iff_witness_one P).mp hz)
  | r + 1, P => by
    by_cases hz : MatIsZero P
    · exact Or.inl (matRankLE_mono ((matRankLE_zero_iff P).mpr hz) (Nat.zero_le _))
    · have hex : ∃ i j, P i j ≠ CRing.zero :=
        Classical.byContradiction fun h => hz fun i j =>
          Classical.byContradiction fun hne => h ⟨i, j, hne⟩
      obtain ⟨i0, j0, hp⟩ := hex
      let pinv := CField.inv (P i0 j0)
      let P' : Fin m → Fin n → K := fun i j =>
        CRing.sub (P i j) (CRing.mul (CRing.mul (P i j0) pinv) (P i0 j))
      have hP'_row0 : ∀ j, P' i0 j = CRing.zero := by
        intro j; dsimp [P', pinv]
        rw [CField.mul_inv_cancel _ hp, CRing.one_mul, CRing.sub_self]
      have hP'_col0 : ∀ i, P' i j0 = CRing.zero := by
        intro i; dsimp [P', pinv]
        rw [CRing.mul_assoc, CField.inv_mul_cancel _ hp, CRing.mul_one, CRing.sub_self]
      rcases mat_rank_le_or_witness r P' with hle | hw
      · left
        obtain ⟨ts', hlen', hev'⟩ := hle
        let t0 : MatRank1 K m n := ⟨fun i => P i j0, fun j => CRing.mul pinv (P i0 j)⟩
        refine ⟨t0 :: ts', by simp [hlen'], fun i j => ?_⟩
        simp only [evalMatTerms, t0]
        rw [hev' i j]
        dsimp [P']
        rw [CRing.add_comm, ← CRing.mul_assoc, CRing.add_sub_cancel]
      · right
        obtain ⟨U', V', huv'⟩ := hw
        let alpha : Fin (r + 1) → K := fun s =>
          CRing.mul (sumFin fun a : Fin m => CRing.mul (U' s a) (P a j0)) pinv
        let beta : Fin (r + 1) → K := fun t =>
          CRing.mul pinv (sumFin fun b : Fin n => CRing.mul (P i0 b) (V' b t))
        let U : Fin (r + 2) → Fin m → K := fun p a =>
          Fin.cases (if a = i0 then pinv else CRing.zero)
            (fun s => CRing.sub (U' s a) (if a = i0 then alpha s else CRing.zero)) p
        let V : Fin n → Fin (r + 2) → K := fun b q =>
          Fin.cases (if b = j0 then CRing.one else CRing.zero)
            (fun t => CRing.sub (V' b t) (if b = j0 then beta t else CRing.zero)) q
        -- Key row reduction: `(U * P)_{s+1, b} = (U' * P')_{s, b}`
        have hUP_succ : ∀ (s : Fin (r + 1)) (b : Fin n),
            sumFin (fun a : Fin m => CRing.mul (U s.succ a) (P a b)) =
            sumFin (fun a : Fin m => CRing.mul (U' s a) (P' a b)) := by
          intro s b
          have hstep : (fun a : Fin m => CRing.mul (U s.succ a) (P a b)) =
                       (fun a : Fin m => CRing.add (CRing.mul (U' s a) (P a b))
                         (CRing.neg (CRing.mul (kron i0 a) (CRing.mul (alpha s) (P a b))))) := by
            funext a
            dsimp [U, kron]
            unfold CRing.sub
            rw [CRing.right_distrib, CRing.neg_mul]
            by_cases hai : a = i0
            · subst hai; simp [CRing.one_mul]
            · have hia : i0 ≠ a := fun e => hai e.symm
              simp [hai, hia, CRing.zero_mul]
          rw [hstep, sumFin_add, ← sumFin_neg, sumFin_kron_mul]
          have hP'exp : (fun a : Fin m => CRing.mul (U' s a) (P' a b)) =
                        (fun a : Fin m => CRing.add (CRing.mul (U' s a) (P a b))
                          (CRing.neg (CRing.mul (CRing.mul (U' s a) (P a j0)) (CRing.mul pinv (P i0 b))))) := by
            funext a
            dsimp [P']
            unfold CRing.sub
            rw [CRing.left_distrib, CRing.mul_neg]
            congr 2
            rw [CRing.mul_assoc (U' s a), CRing.mul_assoc (P a j0)]
          rw [hP'exp, sumFin_add, ← sumFin_neg]
          congr 2
          dsimp [alpha]
          rw [CRing.mul_assoc, sumFin_mul_right]
        -- Key row 0 reduction: `(U * P)_{0, b} = pinv * P i0 b`
        have hUP_zero : ∀ b : Fin n,
            sumFin (fun a : Fin m => CRing.mul (U 0 a) (P a b)) =
            CRing.mul pinv (P i0 b) := by
          intro b
          have hstep : (fun a : Fin m => CRing.mul (U 0 a) (P a b)) =
                       (fun a : Fin m => CRing.mul (kron i0 a) (CRing.mul pinv (P a b))) := by
            funext a; dsimp [U, kron]
            by_cases hai : a = i0
            · subst hai; simp [CRing.one_mul]
            · have hia : i0 ≠ a := fun e => hai e.symm
              simp [hai, hia, CRing.zero_mul]
          rw [hstep, sumFin_kron_mul]
        refine ⟨U, V, fun p q => ?_⟩
        -- Swap sums so `U * P` is evaluated first: `∑_b (∑_a U p a * P a b) * V b q`
        rw [sumFin_swap]
        have hpull : ∀ b : Fin n,
            (sumFin fun a : Fin m => CRing.mul (CRing.mul (U p a) (P a b)) (V b q)) =
            CRing.mul (sumFin fun a : Fin m => CRing.mul (U p a) (P a b)) (V b q) :=
          fun b => (sumFin_mul_right _ _).symm
        simp only [hpull]
        cases p using Fin.cases with
        | zero =>
          simp only [hUP_zero]
          cases q using Fin.cases with
          | zero =>
            simp only [kron, ↓reduceIte]
            have hstep : (fun b : Fin n => CRing.mul (CRing.mul pinv (P i0 b)) (V b 0)) =
                         (fun b : Fin n => CRing.mul (kron j0 b) (CRing.mul pinv (P i0 b))) := by
              funext b; dsimp [V, kron]
              by_cases hbj : b = j0
              · subst hbj; simp [CRing.mul_one, CRing.one_mul]
              · have hjb : j0 ≠ b := fun e => hbj e.symm
                simp [hbj, hjb, CRing.mul_zero, CRing.zero_mul]
            rw [hstep, sumFin_kron_mul]
            exact CField.inv_mul_cancel _ hp
          | succ t =>
            have hne : (0 : Fin (r + 2)) ≠ t.succ := (Fin.succ_ne_zero t).symm
            simp only [kron, hne, ↓reduceIte]
            have hstep : (fun b : Fin n => CRing.mul (CRing.mul pinv (P i0 b)) (V b t.succ)) =
                         (fun b : Fin n => CRing.add
                           (CRing.mul pinv (CRing.mul (P i0 b) (V' b t)))
                           (CRing.neg (CRing.mul (kron j0 b) (CRing.mul (CRing.mul pinv (P i0 b)) (beta t))))) := by
              funext b; dsimp [V, kron]
              unfold CRing.sub
              rw [CRing.left_distrib, CRing.mul_neg, CRing.mul_assoc]
              by_cases hbj : b = j0
              · subst hbj; simp [CRing.one_mul]
              · have hjb : j0 ≠ b := fun e => hbj e.symm
                simp [hbj, hjb, CRing.mul_zero, CRing.zero_mul]
            rw [hstep, sumFin_add, ← sumFin_neg, sumFin_kron_mul, ← sumFin_mul_left]
            have h1 : CRing.mul (CRing.mul pinv (P i0 j0)) (beta t) = beta t := by
              rw [CField.inv_mul_cancel _ hp, CRing.one_mul]
            rw [h1]
            exact CRing.add_right_neg (beta t)
        | succ s =>
          simp only [hUP_succ]
          have hcol0 : sumFin (fun a : Fin m => CRing.mul (U' s a) (P' a j0)) = CRing.zero := by
            have hz0 : (fun a : Fin m => CRing.mul (U' s a) (P' a j0)) = fun _ => CRing.zero := by
              funext a; rw [hP'_col0 a, CRing.mul_zero]
            rw [hz0, sumFin_zero]
          cases q using Fin.cases with
          | zero =>
            have hne : s.succ ≠ (0 : Fin (r + 2)) := Fin.succ_ne_zero s
            simp only [kron, hne, ↓reduceIte]
            have hstep : (fun b : Fin n => CRing.mul (sumFin fun a => CRing.mul (U' s a) (P' a b)) (V b 0)) =
                         (fun b : Fin n => CRing.mul (kron j0 b) (sumFin fun a => CRing.mul (U' s a) (P' a b))) := by
              funext b; dsimp [V, kron]
              by_cases hbj : b = j0
              · subst hbj; simp [CRing.mul_one, CRing.one_mul]
              · have hjb : j0 ≠ b := fun e => hbj e.symm
                simp [hbj, hjb, CRing.mul_zero, CRing.zero_mul]
            rw [hstep, sumFin_kron_mul, hcol0]
          | succ t =>
            have hstep : (fun b : Fin n => CRing.mul (sumFin fun a => CRing.mul (U' s a) (P' a b)) (V b t.succ)) =
                         (fun b : Fin n => CRing.add
                           (CRing.mul (sumFin fun a => CRing.mul (U' s a) (P' a b)) (V' b t))
                           (CRing.neg (CRing.mul (kron j0 b)
                             (CRing.mul (sumFin fun a => CRing.mul (U' s a) (P' a b)) (beta t))))) := by
              funext b; dsimp [V, kron]
              unfold CRing.sub
              rw [CRing.left_distrib, CRing.mul_neg]
              by_cases hbj : b = j0
              · subst hbj; simp [CRing.one_mul]
              · have hjb : j0 ≠ b := fun e => hbj e.symm
                simp [hbj, hjb, CRing.mul_zero, CRing.zero_mul]
            rw [hstep, sumFin_add, ← sumFin_neg, sumFin_kron_mul, hcol0,
                CRing.zero_mul, CRing.neg_zero, CRing.add_zero]
            have hback : (sumFin fun b : Fin n => CRing.mul (sumFin fun a => CRing.mul (U' s a) (P' a b)) (V' b t)) =
                         (sumFin fun a : Fin m => sumFin fun b : Fin n => CRing.mul (CRing.mul (U' s a) (P' a b)) (V' b t)) := by
              rw [sumFin_swap]
              apply sumFin_congr; intro b
              exact sumFin_mul_right _ _
            rw [hback, huv' s t]
            by_cases hst : s = t
            · subst hst; simp [kron]
            · have h2 : s.succ ≠ t.succ := fun e => hst (Fin.succ_inj.mp e)
              simp [kron, hst, h2]

/-! ## 2. Sylvester Excess Inequality (`ρ + eB + eC ≤ k`) via Block Lower-Triangular Inverse -/

/-- Dot product of two vectors of length `d` over `K`. -/
def dotFin {K : Type} [CRing K] {d : Nat} (u v : Fin d → K) : K :=
  sumFin fun i => CRing.mul (u i) (v i)

/-- Projected B-residual matrix `P_B : Fin ts.length → Fin qB → K` for a list of rank-1 matrix terms. -/
def projMatB {K : Type} [CRing K] {dB dC qB : Nat}
    (ts : List (MatRank1 K dB dC)) (NB : Fin qB → Fin dB → K) :
    Fin ts.length → Fin qB → K :=
  fun m j => dotFin (NB j) (ts[m.val]).a

/-- Projected C-residual matrix `P_C : Fin ts.length → Fin qC → K` for a list of rank-1 matrix terms. -/
def projMatC {K : Type} [CRing K] {dB dC qC : Nat}
    (ts : List (MatRank1 K dB dC)) (NC : Fin qC → Fin dC → K) :
    Fin ts.length → Fin qC → K :=
  fun m j => dotFin (NC j) (ts[m.val]).b

/-- Convert `sumFin` over `Fin ts.length` into `evalMatTerms` over `List.finRange`. -/
private theorem evalMatTerms_finRange_eq_sumFin {K : Type} [CRing K] {n N : Nat}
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

/-- Helper: `evalMatTerms ts b c = ∑_{m : Fin ts.length} ts[m].a b * ts[m].b c`. -/
private theorem evalMatTerms_eq_sumFin {K : Type} [CRing K] {dB dC : Nat}
    (ts : List (MatRank1 K dB dC)) (b : Fin dB) (c : Fin dC) :
    evalMatTerms ts b c = sumFin fun m : Fin ts.length => CRing.mul (ts[m.val].a b) (ts[m.val].b c) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [evalMatTerms, List.length_cons, sumFin, Fin.val_zero, List.getElem_cons_zero]
    rw [ih]
    congr 1

/-- Helper: cast `sumFin` across equal lengths. -/
private theorem sumFin_cast {K : Type} [CRing K] {n1 n2 : Nat} (h : n1 = n2) (f : Fin n1 → K) :
    sumFin f = sumFin (fun i : Fin n2 => f ⟨i.val, by omega⟩) := by
  subst h; rfl

/-- Helper: decompose an index `i : Fin (a + b + c)` into one of three blocks. -/
private def split3 {a b c : Nat} (i : Fin (a + b + c)) :
    Sum (Fin a) (Sum (Fin b) (Fin c)) :=
  if h1 : i.val < a then Sum.inl ⟨i.val, h1⟩
  else if h2 : i.val < a + b then Sum.inr (Sum.inl ⟨i.val - a, by omega⟩)
  else Sum.inr (Sum.inr ⟨i.val - a - b, by omega⟩)

/-- Helper: sum over `Fin (a + b + c)` splits into three sums. -/
private theorem sumFin_add_split {K : Type} [CRing K] {a b : Nat}
    (f : Fin (a + b) → K) :
    sumFin f = CRing.add
      (sumFin fun i : Fin a => f ⟨i.val, by omega⟩)
      (sumFin fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  induction a with
  | zero =>
    simp only [sumFin, CRing.zero_add]
    rw [sumFin_cast (Nat.zero_add b) f]
    apply sumFin_congr; intro j; congr 1; apply Fin.ext; simp
  | succ k ih =>
    have heq : k + 1 + b = (k + b) + 1 := by omega
    have h1 : sumFin f = CRing.add (f ⟨0, by omega⟩) (sumFin fun t : Fin (k + b) => f ⟨t.val + 1, by omega⟩) := by
      rw [sumFin_cast heq f, sumFin]
      rfl
    rw [h1, ih (fun t => f ⟨t.val + 1, by omega⟩)]
    simp only [sumFin, CRing.add_assoc]
    congr 1
    congr 1
    apply sumFin_congr; intro j; congr 1; apply Fin.ext; simp; omega

private theorem sumFin_add3_split {K : Type} [CRing K] {a b c : Nat}
    (f : Fin (a + b + c) → K) :
    sumFin f = CRing.add
      (CRing.add
        (sumFin fun i : Fin a => f ⟨i.val, by omega⟩)
        (sumFin fun j : Fin b => f ⟨a + j.val, by omega⟩))
      (sumFin fun k : Fin c => f ⟨a + b + k.val, by omega⟩) := by
  rw [sumFin_add_split (a := a + b) (b := c) f]
  congr 1
  exact sumFin_add_split (a := a) (b := b) (fun t => f ⟨t.val, by omega⟩)

/-- **Sylvester Excess Inequality (`sylvester_excess_inequality`)**:
Over ANY field `K`, if `M = evalMatTerms ts` (with `k = ts.length`), `L M R = I_ρ`,
`NB M = 0`, `M NC^T = 0`, `HasRankWitness (projMatB ts NB) eB`, and
`HasRankWitness (projMatC ts NC) eC`, then `eB + ρ + eC ≤ ts.length`!

Proof: Constructs the `(eB + ρ + eC) × (eB + ρ + eC)` block lower-triangular matrix
`Z = X * Y` of inner dimension `k = ts.length` with identity blocks `(I_eB, I_ρ, I_eC)`
on the diagonal, exhibits its exact algebraic right inverse `Z⁻¹`, and applies
`mat_rank_ge_of_right_inv`! -/
theorem sylvester_excess_inequality {K : Type} [CField K] {dB dC rho qB qC eB eC : Nat}
    (M : Fin dB → Fin dC → K)
    (ts : List (MatRank1 K dB dC))
    (hev : ∀ b c, evalMatTerms ts b c = M b c)
    (hRank : HasRankWitness M rho)
    (NB : Fin qB → Fin dB → K)
    (hNB : ∀ j c, sumFin (fun b => CRing.mul (NB j b) (M b c)) = CRing.zero)
    (NC : Fin qC → Fin dC → K)
    (hNC : ∀ j b, sumFin (fun c => CRing.mul (M b c) (NC j c)) = CRing.zero)
    (hEB : HasRankWitness (projMatB ts NB) eB)
    (hEC : HasRankWitness (projMatC ts NC) eC) :
    eB + rho + eC ≤ ts.length := by
  obtain ⟨L, R, hLMR⟩ := hRank
  -- Note: `projMatB ts NB : Fin k → Fin qB → K` has `U_B : Fin eB → Fin k → K` and `V_B : Fin qB → Fin eB → K`
  -- such that `∑_{m, j} U_B p m * (NB j · b_m) * V_B j q = kron p q`.
  -- So with `W_B p b = ∑_j V_B j p * NB j b`, we have `∑_m (W_B p · b_m) * U_B q m = kron p q` (transpose)!
  obtain ⟨UB, VB, hUBVB⟩ := hEB
  obtain ⟨UC, VC, hUCVC⟩ := hEC
  let k := ts.length
  let N := eB + rho + eC
  -- Build `X : Fin N → Fin k → K` and `Y : Fin k → Fin N → K`
  -- Block 0 (`eB`): X_0(p, m) = ∑_j (NB j · b_m) * VB j p,  Y_0(m, q) = UB q m
  -- Block 1 (`rho`): X_1(p, m) = ∑_b L p b * b_m(b),        Y_1(m, q) = ∑_c c_m(c) * R c q
  -- Block 2 (`eC`): X_2(p, m) = UC p m,                      Y_2(m, q) = ∑_j (NC j · c_m) * VC j q
  let X0 : Fin eB → Fin k → K := fun p m =>
    sumFin fun j : Fin qB => CRing.mul (projMatB ts NB m j) (VB j p)
  let Y0 : Fin k → Fin eB → K := fun m q => UB q m
  let X1 : Fin rho → Fin k → K := fun p m =>
    sumFin fun b : Fin dB => CRing.mul (L p b) (ts[m.val].a b)
  let Y1 : Fin k → Fin rho → K := fun m q =>
    sumFin fun c : Fin dC => CRing.mul (ts[m.val].b c) (R c q)
  let X2 : Fin eC → Fin k → K := fun p m => UC p m
  let Y2 : Fin k → Fin eC → K := fun m q =>
    sumFin fun j : Fin qC => CRing.mul (projMatC ts NC m j) (VC j q)

  let X : Fin N → Fin k → K := fun i m =>
    match split3 i with
    | Sum.inl p => X0 p m
    | Sum.inr (Sum.inl p) => X1 p m
    | Sum.inr (Sum.inr p) => X2 p m
  let Y : Fin k → Fin N → K := fun m j =>
    match split3 j with
    | Sum.inl q => Y0 m q
    | Sum.inr (Sum.inl q) => Y1 m q
    | Sum.inr (Sum.inr q) => Y2 m q

  -- Key matrix-sum identity: `∑_m b_m(b) * c_m(c) = M b c`
  have hM : ∀ b c, sumFin (fun m : Fin k => CRing.mul (ts[m.val].a b) (ts[m.val].b c)) = M b c := by
    intro b c; rw [← evalMatTerms_eq_sumFin ts b c, hev b c]

  -- Compute the 6 exact blocks of `Z(i, j) = ∑_m X i m * Y m j`:
  -- (0, 0): `I_eB`
  have hZ00 : ∀ p q : Fin eB, sumFin (fun m : Fin k => CRing.mul (X0 p m) (Y0 m q)) = kron p q := by
    intro p q
    have h1 : (sumFin fun m : Fin k => CRing.mul (X0 p m) (Y0 m q)) =
              (sumFin fun m : Fin k => sumFin fun j : Fin qB =>
                CRing.mul (CRing.mul (UB q m) (projMatB ts NB m j)) (VB j p)) := by
      apply sumFin_congr; intro m
      dsimp [X0, Y0]
      rw [sumFin_mul_right]
      apply sumFin_congr; intro j
      rw [CRing.mul_comm (CRing.mul (projMatB ts NB m j) (VB j p)), ← CRing.mul_assoc]
    rw [h1, hUBVB q p]
    by_cases hpq : p = q
    · subst hpq; simp [kron]
    · have hqp : q ≠ p := fun e => hpq e.symm
      simp [kron, hpq, hqp]

  -- Helper: `∑_m projMatB ts NB m j * ts[m].b c = 0`
  have hPB_C_zero : ∀ (j : Fin qB) (c : Fin dC),
      sumFin (fun m : Fin k => CRing.mul (projMatB ts NB m j) (ts[m.val].b c)) = CRing.zero := by
    intro j c
    have h1 : (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m j) (ts[m.val].b c)) =
              (sumFin fun b : Fin dB => CRing.mul (NB j b) (sumFin fun m : Fin k => CRing.mul (ts[m.val].a b) (ts[m.val].b c))) := by
      have h2 : (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m j) (ts[m.val].b c)) =
                (sumFin fun m : Fin k => sumFin fun b : Fin dB => CRing.mul (NB j b) (CRing.mul (ts[m.val].a b) (ts[m.val].b c))) := by
        apply sumFin_congr; intro m
        dsimp [projMatB, dotFin]
        rw [sumFin_mul_right]
        apply sumFin_congr; intro b; exact CRing.mul_assoc _ _ _
      rw [h2, sumFin_swap]
      apply sumFin_congr; intro b
      exact (sumFin_mul_left _ _).symm
    rw [h1]
    simp only [hM]
    exact hNB j c

  -- Helper: `∑_m ts[m].a b * projMatC ts NC m j = 0`
  have hB_PC_zero : ∀ (b : Fin dB) (j : Fin qC),
      sumFin (fun m : Fin k => CRing.mul (ts[m.val].a b) (projMatC ts NC m j)) = CRing.zero := by
    intro b j
    have h1 : (sumFin fun m : Fin k => CRing.mul (ts[m.val].a b) (projMatC ts NC m j)) =
              (sumFin fun c : Fin dC => CRing.mul (sumFin fun m : Fin k => CRing.mul (ts[m.val].a b) (ts[m.val].b c)) (NC j c)) := by
      have h2 : (sumFin fun m : Fin k => CRing.mul (ts[m.val].a b) (projMatC ts NC m j)) =
                (sumFin fun m : Fin k => sumFin fun c : Fin dC => CRing.mul (CRing.mul (ts[m.val].a b) (ts[m.val].b c)) (NC j c)) := by
        apply sumFin_congr; intro m
        dsimp [projMatC, dotFin]
        rw [sumFin_mul_left]
        apply sumFin_congr; intro c
        rw [CRing.mul_comm (NC j c), ← CRing.mul_assoc]
      rw [h2, sumFin_swap]
      apply sumFin_congr; intro c
      exact (sumFin_mul_right _ _).symm
    rw [h1]
    simp only [hM]
    exact hNC j b

  -- (0, 1): `0`
  have hZ01 : ∀ (p : Fin eB) (q : Fin rho),
      sumFin (fun m : Fin k => CRing.mul (X0 p m) (Y1 m q)) = CRing.zero := by
    intro p q
    have h1 : (sumFin fun m : Fin k => CRing.mul (X0 p m) (Y1 m q)) =
              (sumFin fun j : Fin qB => CRing.mul (VB j p)
                (sumFin fun c : Fin dC => CRing.mul
                  (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m j) (ts[m.val].b c))
                  (R c q))) := by
      have h2 : (sumFin fun m : Fin k => CRing.mul (X0 p m) (Y1 m q)) =
                (sumFin fun m : Fin k => sumFin fun j : Fin qB => sumFin fun c : Fin dC =>
                  CRing.mul (VB j p) (CRing.mul (CRing.mul (projMatB ts NB m j) (ts[m.val].b c)) (R c q))) := by
        apply sumFin_congr; intro m; dsimp [X0, Y1]
        rw [sumFin_mul_right]
        apply sumFin_congr; intro j
        rw [sumFin_mul_left]
        apply sumFin_congr; intro c
        rw [CRing.mul_comm (projMatB ts NB m j) (VB j p), CRing.mul_assoc (VB j p), ← CRing.mul_assoc (projMatB ts NB m j)]
      rw [h2, sumFin_swap]
      apply sumFin_congr; intro j
      rw [sumFin_swap]
      have h3 : (fun c : Fin dC => sumFin fun m : Fin k =>
          CRing.mul (VB j p) (CRing.mul (CRing.mul (projMatB ts NB m j) (ts[m.val].b c)) (R c q))) =
        (fun c : Fin dC => CRing.mul (VB j p)
          (CRing.mul (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m j) (ts[m.val].b c)) (R c q))) := by
        funext c; rw [← sumFin_mul_left, ← sumFin_mul_right]
      rw [h3, ← sumFin_mul_left]
    rw [h1]
    have hz : (fun j : Fin qB => CRing.mul (VB j p)
      (sumFin fun c : Fin dC => CRing.mul (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m j) (ts[m.val].b c)) (R c q))) =
      fun _ => CRing.zero := by
      funext j
      have hzc : (fun c : Fin dC => CRing.mul (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m j) (ts[m.val].b c)) (R c q)) =
                 fun _ => CRing.zero := by
        funext c; rw [hPB_C_zero j c, CRing.zero_mul]
      rw [hzc, sumFin_zero, CRing.mul_zero]
    rw [hz, sumFin_zero]

  -- (0, 2): `0`
  have hZ02 : ∀ (p : Fin eB) (q : Fin eC),
      sumFin (fun m : Fin k => CRing.mul (X0 p m) (Y2 m q)) = CRing.zero := by
    intro p q
    have h1 : (sumFin fun m : Fin k => CRing.mul (X0 p m) (Y2 m q)) =
              (sumFin fun jB : Fin qB => CRing.mul (VB jB p)
                (sumFin fun jC : Fin qC => CRing.mul (VC jC q)
                  (sumFin fun c : Fin dC => CRing.mul
                    (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m jB) (ts[m.val].b c))
                    (NC jC c)))) := by
      have h2 : (sumFin fun m : Fin k => CRing.mul (X0 p m) (Y2 m q)) =
                (sumFin fun m : Fin k => sumFin fun jB : Fin qB => sumFin fun jC : Fin qC => sumFin fun c : Fin dC =>
                  CRing.mul (VB jB p) (CRing.mul (VC jC q)
                    (CRing.mul (CRing.mul (projMatB ts NB m jB) (ts[m.val].b c)) (NC jC c)))) := by
        apply sumFin_congr; intro m; dsimp [X0, Y2]
        rw [sumFin_mul_right]
        apply sumFin_congr; intro jB
        rw [sumFin_mul_left]
        apply sumFin_congr; intro jC
        dsimp [projMatC, dotFin]
        rw [sumFin_mul_right, sumFin_mul_left]
        apply sumFin_congr; intro c
        -- Rearrange `(pB * VB) * ((NC * c_m) * VC) = VB * (VC * ((pB * c_m) * NC))`
        calc CRing.mul (CRing.mul (projMatB ts NB m jB) (VB jB p))
                       (CRing.mul (CRing.mul (NC jC c) (ts[m.val].b c)) (VC jC q))
            = CRing.mul (VB jB p) (CRing.mul (projMatB ts NB m jB)
                       (CRing.mul (VC jC q) (CRing.mul (ts[m.val].b c) (NC jC c)))) := by
                rw [CRing.mul_comm (projMatB ts NB m jB) (VB jB p), CRing.mul_assoc (VB jB p),
                    CRing.mul_comm (CRing.mul (NC jC c) (ts[m.val].b c)) (VC jC q),
                    CRing.mul_comm (NC jC c) (ts[m.val].b c)]
          _ = CRing.mul (VB jB p) (CRing.mul (VC jC q)
                       (CRing.mul (CRing.mul (projMatB ts NB m jB) (ts[m.val].b c)) (NC jC c))) := by
                congr 1
                rw [← CRing.mul_assoc (projMatB ts NB m jB) (VC jC q),
                    CRing.mul_comm (projMatB ts NB m jB) (VC jC q),
                    CRing.mul_assoc (VC jC q), ← CRing.mul_assoc (projMatB ts NB m jB)]
      rw [h2, sumFin_swap]
      apply sumFin_congr; intro jB
      rw [sumFin_swap]
      have h3 : (fun jC : Fin qC => sumFin fun m : Fin k => sumFin fun c : Fin dC =>
          CRing.mul (VB jB p) (CRing.mul (VC jC q)
            (CRing.mul (CRing.mul (projMatB ts NB m jB) (ts[m.val].b c)) (NC jC c)))) =
        (fun jC : Fin qC => CRing.mul (VB jB p) (CRing.mul (VC jC q)
          (sumFin fun c : Fin dC => CRing.mul
            (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m jB) (ts[m.val].b c))
            (NC jC c)))) := by
        funext jC
        rw [sumFin_swap]
        have h4 : (fun c : Fin dC => sumFin fun m : Fin k =>
            CRing.mul (VB jB p) (CRing.mul (VC jC q)
              (CRing.mul (CRing.mul (projMatB ts NB m jB) (ts[m.val].b c)) (NC jC c)))) =
          (fun c : Fin dC => CRing.mul (VB jB p) (CRing.mul (VC jC q)
            (CRing.mul (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m jB) (ts[m.val].b c)) (NC jC c)))) := by
          funext c; rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_right]
        rw [h4, ← sumFin_mul_left, ← sumFin_mul_left]
      rw [h3, ← sumFin_mul_left]
    rw [h1]
    have hz : (fun jB : Fin qB => CRing.mul (VB jB p)
      (sumFin fun jC : Fin qC => CRing.mul (VC jC q)
        (sumFin fun c : Fin dC => CRing.mul
          (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m jB) (ts[m.val].b c))
          (NC jC c)))) = fun _ => CRing.zero := by
      funext jB
      have hz2 : (fun jC : Fin qC => CRing.mul (VC jC q)
        (sumFin fun c : Fin dC => CRing.mul
          (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m jB) (ts[m.val].b c))
          (NC jC c))) = fun _ => CRing.zero := by
        funext jC
        have hz3 : (fun c : Fin dC => CRing.mul
          (sumFin fun m : Fin k => CRing.mul (projMatB ts NB m jB) (ts[m.val].b c))
          (NC jC c)) = fun _ => CRing.zero := by
          funext c; rw [hPB_C_zero jB c, CRing.zero_mul]
        rw [hz3, sumFin_zero, CRing.mul_zero]
      rw [hz2, sumFin_zero, CRing.mul_zero]
    rw [hz, sumFin_zero]

  -- (1, 1): `I_rho`
  have hZ11 : ∀ p q : Fin rho, sumFin (fun m : Fin k => CRing.mul (X1 p m) (Y1 m q)) = kron p q := by
    intro p q
    have h1 : (sumFin fun m : Fin k => CRing.mul (X1 p m) (Y1 m q)) =
              (sumFin fun b : Fin dB => sumFin fun c : Fin dC =>
                CRing.mul (CRing.mul (L p b) (sumFin fun m : Fin k => CRing.mul (ts[m.val].a b) (ts[m.val].b c))) (R c q)) := by
      have h2 : (sumFin fun m : Fin k => CRing.mul (X1 p m) (Y1 m q)) =
                (sumFin fun m : Fin k => sumFin fun b : Fin dB => sumFin fun c : Fin dC =>
                  CRing.mul (CRing.mul (L p b) (CRing.mul (ts[m.val].a b) (ts[m.val].b c))) (R c q)) := by
        apply sumFin_congr; intro m; dsimp [X1, Y1]
        rw [sumFin_mul_right]
        apply sumFin_congr; intro b
        rw [sumFin_mul_left]
        apply sumFin_congr; intro c
        rw [← CRing.mul_assoc (CRing.mul (L p b) (ts[m.val].a b)), CRing.mul_assoc (L p b)]
      rw [h2, sumFin_swap]
      apply sumFin_congr; intro b
      rw [sumFin_swap]
      apply sumFin_congr; intro c
      rw [← sumFin_mul_right, ← sumFin_mul_left]
    rw [h1]
    simp only [hM]
    exact hLMR p q

  -- (1, 2): `0`
  have hZ12 : ∀ (p : Fin rho) (q : Fin eC),
      sumFin (fun m : Fin k => CRing.mul (X1 p m) (Y2 m q)) = CRing.zero := by
    intro p q
    have h1 : (sumFin fun m : Fin k => CRing.mul (X1 p m) (Y2 m q)) =
              (sumFin fun b : Fin dB => CRing.mul (L p b)
                (sumFin fun j : Fin qC => CRing.mul
                  (sumFin fun m : Fin k => CRing.mul (ts[m.val].a b) (projMatC ts NC m j))
                  (VC j q))) := by
      have h2 : (sumFin fun m : Fin k => CRing.mul (X1 p m) (Y2 m q)) =
                (sumFin fun m : Fin k => sumFin fun b : Fin dB => sumFin fun j : Fin qC =>
                  CRing.mul (L p b) (CRing.mul (CRing.mul (ts[m.val].a b) (projMatC ts NC m j)) (VC j q))) := by
        apply sumFin_congr; intro m; dsimp [X1, Y2]
        rw [sumFin_mul_right]
        apply sumFin_congr; intro b
        rw [sumFin_mul_left]
        apply sumFin_congr; intro j
        rw [CRing.mul_assoc (L p b), ← CRing.mul_assoc (ts[m.val].a b)]
      rw [h2, sumFin_swap]
      apply sumFin_congr; intro b
      rw [sumFin_swap]
      have h3 : (fun j : Fin qC => sumFin fun m : Fin k =>
          CRing.mul (L p b) (CRing.mul (CRing.mul (ts[m.val].a b) (projMatC ts NC m j)) (VC j q))) =
        (fun j : Fin qC => CRing.mul (L p b)
          (CRing.mul (sumFin fun m : Fin k => CRing.mul (ts[m.val].a b) (projMatC ts NC m j)) (VC j q))) := by
        funext j; rw [← sumFin_mul_left, ← sumFin_mul_right]
      rw [h3, ← sumFin_mul_left]
    rw [h1]
    have hz : (fun b : Fin dB => CRing.mul (L p b)
      (sumFin fun j : Fin qC => CRing.mul
        (sumFin fun m : Fin k => CRing.mul (ts[m.val].a b) (projMatC ts NC m j))
        (VC j q))) = fun _ => CRing.zero := by
      funext b
      have hz2 : (fun j : Fin qC => CRing.mul
        (sumFin fun m : Fin k => CRing.mul (ts[m.val].a b) (projMatC ts NC m j))
        (VC j q)) = fun _ => CRing.zero := by
        funext j; rw [hB_PC_zero b j, CRing.zero_mul]
      rw [hz2, sumFin_zero, CRing.mul_zero]
    rw [hz, sumFin_zero]

  -- (2, 2): `I_eC`
  have hZ22 : ∀ p q : Fin eC, sumFin (fun m : Fin k => CRing.mul (X2 p m) (Y2 m q)) = kron p q := by
    intro p q
    have h1 : (sumFin fun m : Fin k => CRing.mul (X2 p m) (Y2 m q)) =
              (sumFin fun m : Fin k => sumFin fun j : Fin qC =>
                CRing.mul (CRing.mul (UC p m) (projMatC ts NC m j)) (VC j q)) := by
      apply sumFin_congr; intro m; dsimp [X2, Y2]
      rw [sumFin_mul_left]
      apply sumFin_congr; intro j; exact (CRing.mul_assoc _ _ _).symm
    rw [h1]
    exact hUCVC p q

  -- Define the 3 off-diagonal lower-triangular blocks of `Z`:
  let A10 : Fin rho → Fin eB → K := fun p q => sumFin fun m : Fin k => CRing.mul (X1 p m) (Y0 m q)
  let A20 : Fin eC → Fin eB → K := fun p q => sumFin fun m : Fin k => CRing.mul (X2 p m) (Y0 m q)
  let A21 : Fin eC → Fin rho → K := fun p q => sumFin fun m : Fin k => CRing.mul (X2 p m) (Y1 m q)

  -- Exact inverse `ZInv` of the block lower-triangular matrix `Z`:
  -- [  I_eB,                 0,      0    ]
  -- [ -A10,                  I_rho,  0    ]
  -- [  A21 * A10 - A20,     -A21,    I_eC ]
  let ZInv : Fin N → Fin N → K := fun i j =>
    match split3 i, split3 j with
    | Sum.inl p, Sum.inl q => kron p q
    | Sum.inl _, _ => CRing.zero
    | Sum.inr (Sum.inl p), Sum.inl q => CRing.neg (A10 p q)
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => kron p q
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => CRing.zero
    | Sum.inr (Sum.inr p), Sum.inl q =>
        CRing.sub (sumFin fun t : Fin rho => CRing.mul (A21 p t) (A10 t q)) (A20 p q)
    | Sum.inr (Sum.inr p), Sum.inr (Sum.inl q) => CRing.neg (A21 p q)
    | Sum.inr (Sum.inr p), Sum.inr (Sum.inr q) => kron p q

  -- Helper lemmas for `split3` on each block embedding
  have hs0 : ∀ (p : Fin eB), split3 (a := eB) (b := rho) (c := eC) ⟨p.val, by omega⟩ = Sum.inl p := by
    intro p; unfold split3; simp [p.isLt]
  have hs1 : ∀ (p : Fin rho), split3 (a := eB) (b := rho) (c := eC) ⟨eB + p.val, by omega⟩ = Sum.inr (Sum.inl p) := by
    intro p; unfold split3
    have h1 : ¬ (eB + p.val < eB) := by omega
    have h2 : eB + p.val < eB + rho := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 2; apply Fin.ext; simp
  have hs2 : ∀ (p : Fin eC), split3 (a := eB) (b := rho) (c := eC) ⟨eB + rho + p.val, by omega⟩ = Sum.inr (Sum.inr p) := by
    intro p; unfold split3
    have h1 : ¬ (eB + rho + p.val < eB) := by omega
    have h2 : ¬ (eB + rho + p.val < eB + rho) := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 2; apply Fin.ext; simp; omega

  -- Build the `k` rank-1 matrix terms `tsZ` evaluating to `Z = X * Y`
  let tsZ : List (MatRank1 K N N) := (List.finRange k).map fun m => ⟨fun p => X p m, fun q => Y m q⟩
  have hInv : ∀ i j : Fin N, sumFin (fun r : Fin N => CRing.mul (evalMatTerms tsZ i r) (ZInv r j)) = kron i j := by
    intro i j
    simp only [tsZ, evalMatTerms_finRange_eq_sumFin]
    rw [sumFin_add3_split (a := eB) (b := rho) (c := eC)]
    -- Simplify the 3 inner block sums using `hs0`, `hs1`, `hs2`
    simp only [Y, ZInv, hs0, hs1, hs2]
    have hsplit_eq : ∀ {i j : Fin N}, split3 i = split3 j → i = j := by
      intro i j h
      unfold split3 at h
      by_cases hi1 : i.val < eB
      · simp only [hi1, ↓reduceDIte] at h
        by_cases hj1 : j.val < eB
        · simp only [hj1, ↓reduceDIte] at h
          have he : (⟨i.val, hi1⟩ : Fin eB) = ⟨j.val, hj1⟩ := Sum.inl.inj h
          have hv : i.val = j.val := congrArg (fun x : Fin eB => x.val) he
          exact Fin.ext hv
        · simp only [hj1, ↓reduceDIte] at h
          by_cases hj2 : j.val < eB + rho <;> simp [hj2] at h
      · simp only [hi1, ↓reduceDIte] at h
        by_cases hi2 : i.val < eB + rho
        · simp only [hi2, ↓reduceDIte] at h
          by_cases hj1 : j.val < eB
          · simp [hj1] at h
          · simp only [hj1, ↓reduceDIte] at h
            by_cases hj2 : j.val < eB + rho
            · simp only [hj2, ↓reduceDIte] at h
              have he := Sum.inl.inj (Sum.inr.inj h)
              have hv : i.val - eB = j.val - eB := congrArg Fin.val he
              exact Fin.ext (by omega)
            · simp [hj2] at h
        · simp only [hi2, ↓reduceDIte] at h
          by_cases hj1 : j.val < eB
          · simp [hj1] at h
          · simp only [hj1, ↓reduceDIte] at h
            by_cases hj2 : j.val < eB + rho
            · simp [hj2] at h
            · simp only [hj2, ↓reduceDIte] at h
              have he := Sum.inr.inj (Sum.inr.inj h)
              have hv : i.val - eB - rho = j.val - eB - rho := congrArg Fin.val he
              exact Fin.ext (by omega)
    have hsplit_kron : ∀ (i j : Fin N),
        (kron i j : K) = match split3 i, split3 j with
          | Sum.inl p, Sum.inl q => (kron p q : K)
          | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => (kron p q : K)
          | Sum.inr (Sum.inr p), Sum.inr (Sum.inr q) => (kron p q : K)
          | _, _ => CRing.zero := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [kron, ↓reduceIte]
        cases split3 i with
        | inl p => simp
        | inr s => cases s with | inl p => simp | inr p => simp
      · simp only [kron, hij, ↓reduceIte]
        cases hi : split3 i with
        | inl p =>
          cases hj : split3 j with
          | inl q =>
            have hpq : p ≠ q := fun e => hij (hsplit_eq (by rw [hi, hj, e]))
            simp [hpq]
          | inr _ => rfl
        | inr si =>
          cases si with
          | inl p =>
            cases hj : split3 j with
            | inl _ => rfl
            | inr sj =>
              cases sj with
              | inl q =>
                have hpq : p ≠ q := fun e => hij (hsplit_eq (by rw [hi, hj, e]))
                simp [hpq]
              | inr _ => rfl
          | inr p =>
            cases hj : split3 j with
            | inl _ => rfl
            | inr sj =>
              cases sj with
              | inl _ => rfl
              | inr q =>
                have hpq : p ≠ q := fun e => hij (hsplit_eq (by rw [hi, hj, e]))
                simp [hpq]
    rw [hsplit_kron i j]
    simp only [X]
    cases hi : split3 i with
    | inl p =>
      simp only [hZ00, hZ01, hZ02]
      cases hj : split3 j with
      | inl q =>
        simp only [CRing.zero_mul, sumFin_zero, CRing.add_zero]
        have hkm : (fun r : Fin eB => CRing.mul (kron p r : K) (kron r q : K)) =
                   (fun r : Fin eB => CRing.mul (kron p r : K) (kron r q : K)) := rfl
        exact sumFin_kron_mul p (fun r => (kron r q : K))
      | inr sj =>
        cases sj with
        | inl q =>
          simp only [CRing.mul_zero, CRing.zero_mul, sumFin_zero, CRing.add_zero]
        | inr q =>
          simp only [CRing.mul_zero, CRing.zero_mul, sumFin_zero, CRing.add_zero]
    | inr si =>
      cases si with
      | inl p =>
        simp only [hZ11, hZ12]
        cases hj : split3 j with
        | inl q =>
          simp only [CRing.zero_mul, sumFin_zero, CRing.add_zero]
          have h1 : (sumFin fun r : Fin eB => CRing.mul (sumFin fun m => CRing.mul (X1 p m) (Y0 m r)) (kron r q)) = A10 p q := by
            have hc : (fun r : Fin eB => CRing.mul (sumFin fun m => CRing.mul (X1 p m) (Y0 m r)) (kron r q)) =
                      (fun r : Fin eB => CRing.mul (kron q r) (A10 p r)) := by
              funext r; rw [CRing.mul_comm]; congr 1
              by_cases hrq : r = q
              · subst hrq; simp [kron]
              · have hqr : q ≠ r := fun e => hrq e.symm; simp [kron, hrq, hqr]
            rw [hc, sumFin_kron_mul]
          have h2 : (sumFin fun r : Fin rho => CRing.mul (kron p r) (CRing.neg (A10 r q))) = CRing.neg (A10 p q) :=
            sumFin_kron_mul p (fun r => CRing.neg (A10 r q))
          rw [h1, h2, CRing.add_right_neg]
        | inr sj =>
          cases sj with
          | inl q =>
            simp only [CRing.mul_zero, CRing.zero_mul, sumFin_zero, CRing.zero_add, CRing.add_zero]
            exact sumFin_kron_mul p (fun r => kron r q)
          | inr q =>
            simp only [CRing.mul_zero, CRing.zero_mul, sumFin_zero, CRing.add_zero]
      | inr p =>
        simp only [hZ22]
        cases hj : split3 j with
        | inl q =>
          have h1 : (sumFin fun r : Fin eB => CRing.mul (sumFin fun m => CRing.mul (X2 p m) (Y0 m r)) (kron r q)) = A20 p q := by
            have hc : (fun r : Fin eB => CRing.mul (sumFin fun m => CRing.mul (X2 p m) (Y0 m r)) (kron r q)) =
                      (fun r : Fin eB => CRing.mul (kron q r) (A20 p r)) := by
              funext r; rw [CRing.mul_comm]; congr 1
              by_cases hrq : r = q
              · subst hrq; simp [kron]
              · have hqr : q ≠ r := fun e => hrq e.symm; simp [kron, hrq, hqr]
            rw [hc, sumFin_kron_mul]
          have h2 : (sumFin fun r : Fin rho => CRing.mul (sumFin fun m => CRing.mul (X2 p m) (Y1 m r)) (CRing.neg (A10 r q))) =
                    CRing.neg (sumFin fun r : Fin rho => CRing.mul (A21 p r) (A10 r q)) := by
            rw [sumFin_neg]
            apply sumFin_congr; intro r; exact CRing.mul_neg _ _
          have h3 : (sumFin fun r : Fin eC => CRing.mul (kron p r)
                      (CRing.sub (sumFin fun t : Fin rho => CRing.mul (A21 r t) (A10 t q)) (A20 r q))) =
                    CRing.sub (sumFin fun t : Fin rho => CRing.mul (A21 p t) (A10 t q)) (A20 p q) :=
            sumFin_kron_mul p _
          rw [h1, h2, h3]
          unfold CRing.sub
          let S := sumFin fun t : Fin rho => CRing.mul (A21 p t) (A10 t q)
          change CRing.add (CRing.add (A20 p q) (CRing.neg S)) (CRing.add S (CRing.neg (A20 p q))) = CRing.zero
          rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg S), CRing.add_left_neg, CRing.zero_add, CRing.add_right_neg]
        | inr sj =>
          cases sj with
          | inl q =>
            simp only [CRing.mul_zero, sumFin_zero, CRing.zero_add]
            have h1 : (sumFin fun r : Fin rho => CRing.mul (sumFin fun m => CRing.mul (X2 p m) (Y1 m r)) (kron r q)) = A21 p q := by
              have hc : (fun r : Fin rho => CRing.mul (sumFin fun m => CRing.mul (X2 p m) (Y1 m r)) (kron r q)) =
                        (fun r : Fin rho => CRing.mul (kron q r) (A21 p r)) := by
                funext r; rw [CRing.mul_comm]; congr 1
                by_cases hrq : r = q
                · subst hrq; simp [kron]
                · have hqr : q ≠ r := fun e => hrq e.symm; simp [kron, hrq, hqr]
              rw [hc, sumFin_kron_mul]
            have h2 : (sumFin fun r : Fin eC => CRing.mul (kron p r) (CRing.neg (A21 r q))) = CRing.neg (A21 p q) :=
              sumFin_kron_mul p (fun r => CRing.neg (A21 r q))
            rw [h1, h2, CRing.add_right_neg]
          | inr q =>
            simp only [CRing.mul_zero, sumFin_zero, CRing.zero_add]
            exact sumFin_kron_mul p (fun r => kron r q)

  have hlen := mat_rank_ge_of_right_inv tsZ ZInv hInv
  simpa [tsZ, N, k] using hlen

/-! ## 3. Tensor Contraction Soundness Corollaries over Any Field `K` (`v1/v2/v3/v4` & `f3-v1/v2`) -/

/-- Mode-0 contraction `M_u(b, c) = ∑_a u_a * T(a, b, c)` of a 3-tensor `T`. -/
def contractMode0 {K : Type} [CRing K] {d0 d1 d2 : Nat}
    (T : Tensor3 K d0 d1 d2) (u : Fin d0 → K) : Fin d1 → Fin d2 → K :=
  fun b c => sumFin fun a => CRing.mul (u a) (T a b c)

/-- Active rank-1 terms of `ts` under contraction direction `u`: those with `⟨u, t.u⟩ ≠ 0`. -/
noncomputable def activeTerms {K : Type} [CRing K] {d0 d1 d2 : Nat}
    (u : Fin d0 → K) (ts : List (Rank1Term K d0 d1 d2)) : List (Rank1Term K d0 d1 d2) :=
  ts.filter fun t => @decide (dotFin u t.u ≠ CRing.zero) (Classical.propDecidable _)

/-- Unscaled B-projection of active terms onto left-nullspace `NB`. -/
def activeProjB {K : Type} [CRing K] {d0 d1 d2 qB : Nat}
    (act : List (Rank1Term K d0 d1 d2)) (NB : Fin qB → Fin d1 → K) :
    Fin act.length → Fin qB → K :=
  fun m j => dotFin (NB j) (act[m.val]).v

/-- Unscaled C-projection of active terms onto right-nullspace `NC`. -/
def activeProjC {K : Type} [CRing K] {d0 d1 d2 qC : Nat}
    (act : List (Rank1Term K d0 d1 d2)) (NC : Fin qC → Fin d2 → K) :
    Fin act.length → Fin qC → K :=
  fun m j => dotFin (NC j) (act[m.val]).w

/-- Contracting `evalTerms ts` along `u` equals the sum of active scaled outer products `⟨u, t.u⟩ (t.v ⊗ t.w)`. -/
theorem contractMode0_evalTerms_active {K : Type} [CRing K] {d0 d1 d2 : Nat}
    (u : Fin d0 → K) (ts : List (Rank1Term K d0 d1 d2)) (b : Fin d1) (c : Fin d2) :
    contractMode0 (evalTerms ts) u b c =
    evalMatTerms ((activeTerms u ts).map fun t =>
      ⟨fun b' => CRing.mul (dotFin u t.u) (t.v b'), t.w⟩) b c := by
  induction ts with
  | nil =>
    simp only [activeTerms, List.filter_nil, List.map_nil, evalMatTerms, contractMode0, evalTerms]
    have hz : (fun a : Fin d0 => CRing.mul (u a) (CRing.zero : K)) = fun _ => CRing.zero := by
      funext a; exact CRing.mul_zero _
    rw [hz, sumFin_zero]
  | cons t rest ih =>
    simp only [contractMode0, evalTerms]
    have hsplit : (fun a : Fin d0 => CRing.mul (u a)
        (CRing.add (CRing.mul (CRing.mul (t.u a) (t.v b)) (t.w c)) (evalTerms rest a b c))) =
      (fun a : Fin d0 => CRing.add
        (CRing.mul (CRing.mul (u a) (t.u a)) (CRing.mul (t.v b) (t.w c)))
        (CRing.mul (u a) (evalTerms rest a b c))) := by
      funext a
      rw [CRing.left_distrib]
      congr 1
      rw [CRing.mul_assoc (u a), CRing.mul_assoc (t.u a)]
    rw [hsplit, sumFin_add, ← sumFin_mul_right]
    change CRing.add (CRing.mul (dotFin u t.u) (CRing.mul (t.v b) (t.w c)))
             (contractMode0 (evalTerms rest) u b c) = _
    rw [ih]
    unfold activeTerms
    simp only [List.filter_cons]
    by_cases hact : dotFin u t.u ≠ CRing.zero
    · have hd : @decide (dotFin u t.u ≠ CRing.zero) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hact
      simp only [hd, ↓reduceIte, List.map_cons, evalMatTerms, CRing.mul_assoc]
    · have h0 : dotFin u t.u = CRing.zero := Classical.byContradiction hact
      have hd : @decide (dotFin u t.u ≠ CRing.zero) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hact
      simp only [hd, Bool.false_eq_true, ↓reduceIte, h0, CRing.zero_mul, CRing.zero_add]

/-- Core Sylvester Tensor Contraction Theorem: for any valid decomposition `ts` of `T`,
any mode-0 direction `u`, rank-`ρ` witness of `M_u`, and nullspaces `NB`, `NC`,
any rank witnesses of sizes `eB`, `eC` on the UNSCALED active projections `activeProjB` and
`activeProjC` satisfy `eB + ρ + eC ≤ (activeTerms u ts).length`. -/
theorem tensor_contraction_sylvester {K : Type} [CField K] {d0 d1 d2 rho qB qC eB eC : Nat}
    {T : Tensor3 K d0 d1 d2} (ts : List (Rank1Term K d0 d1 d2))
    (hev : ∀ a b c, evalTerms ts a b c = T a b c)
    (u : Fin d0 → K)
    (hRank : HasRankWitness (contractMode0 T u) rho)
    (NB : Fin qB → Fin d1 → K)
    (hNB : ∀ j c, sumFin (fun b => CRing.mul (NB j b) (contractMode0 T u b c)) = CRing.zero)
    (NC : Fin qC → Fin d2 → K)
    (hNC : ∀ j b, sumFin (fun c => CRing.mul (contractMode0 T u b c) (NC j c)) = CRing.zero)
    (hEB : HasRankWitness (activeProjB (activeTerms u ts) NB) eB)
    (hEC : HasRankWitness (activeProjC (activeTerms u ts) NC) eC) :
    eB + rho + eC ≤ (activeTerms u ts).length := by
  let matTerms : List (MatRank1 K d1 d2) :=
    (activeTerms u ts).map fun t => ⟨fun b => CRing.mul (dotFin u t.u) (t.v b), t.w⟩
  have hMatLen : matTerms.length = (activeTerms u ts).length := List.length_map _
  have hMatEv : ∀ b c, evalMatTerms matTerms b c = contractMode0 T u b c := by
    intro b c
    rw [← contractMode0_evalTerms_active u ts b c]
    unfold contractMode0
    apply sumFin_congr; intro a; rw [hev a b c]
  have hActNz : ∀ m : Fin (activeTerms u ts).length, dotFin u ((activeTerms u ts)[m.val]).u ≠ CRing.zero := by
    intro m
    have hmem : (activeTerms u ts)[m.val] ∈ activeTerms u ts := List.getElem_mem m.isLt
    have hpred := (List.mem_filter.mp hmem).2
    exact @of_decide_eq_true _ (Classical.propDecidable _) hpred
  -- Transfer `HasRankWitness` from unscaled `activeProjB` to scaled `projMatB matTerms NB`
  have hEB_scaled : HasRankWitness (projMatB matTerms NB) eB := by
    have h1 := hasRankWitness_scale_rows
      (fun m : Fin (activeTerms u ts).length => dotFin u ((activeTerms u ts)[m.val]).u) hActNz hEB
    obtain ⟨U, V, huv⟩ := h1
    refine ⟨fun p m => U p ⟨m.val, by omega⟩, V, fun p q => ?_⟩
    rw [← huv p q]
    rw [sumFin_cast hMatLen]
    apply sumFin_congr; intro m
    apply sumFin_congr; intro j
    congr 2
    have hget : matTerms[m.val]'(by omega) =
        ⟨fun b => CRing.mul (dotFin u ((activeTerms u ts)[m.val]).u) ((activeTerms u ts)[m.val].v b),
         (activeTerms u ts)[m.val].w⟩ := List.getElem_map _
    unfold projMatB activeProjB dotFin
    simp only [hget, sumFin_mul_left]
    apply sumFin_congr; intro b
    change CRing.mul (NB j b) (CRing.mul (dotFin u ((activeTerms u ts)[m.val]).u) ((activeTerms u ts)[m.val].v b)) =
           CRing.mul (dotFin u ((activeTerms u ts)[m.val]).u) (CRing.mul (NB j b) ((activeTerms u ts)[m.val].v b))
    rw [← CRing.mul_assoc, CRing.mul_comm (NB j b), CRing.mul_assoc]
  have hEC_same : HasRankWitness (projMatC matTerms NC) eC := by
    obtain ⟨U, V, huv⟩ := hEC
    refine ⟨fun p m => U p ⟨m.val, by omega⟩, V, fun p q => ?_⟩
    rw [← huv p q]
    rw [sumFin_cast hMatLen]
    apply sumFin_congr; intro m
    apply sumFin_congr; intro j
    congr 2
    have hget : matTerms[m.val]'(by omega) =
        ⟨fun b => CRing.mul (dotFin u ((activeTerms u ts)[m.val]).u) ((activeTerms u ts)[m.val].v b),
         (activeTerms u ts)[m.val].w⟩ := List.getElem_map _
    unfold projMatC activeProjC dotFin
    simp only [hget]
  have hres := sylvester_excess_inequality (contractMode0 T u) matTerms hMatEv hRank NB hNB NC hNC hEB_scaled hEC_same
  omega

/-- Trivial rank-0 witness holds for every matrix. -/
private theorem hasRankWitness_zero {K : Type} [CRing K] {m n : Nat} (P : Fin m → Fin n → K) :
    HasRankWitness P 0 :=
  ⟨fun p => p.elim0, fun _ q => q.elim0, fun p => p.elim0⟩

/-- **Corollary 1 (`contraction_active_count_ge`)**: At least `ρ` terms must be active (`ρ ≤ k`). -/
theorem contraction_active_count_ge {K : Type} [CField K] {d0 d1 d2 rho : Nat}
    {T : Tensor3 K d0 d1 d2} (ts : List (Rank1Term K d0 d1 d2))
    (hev : ∀ a b c, evalTerms ts a b c = T a b c)
    (u : Fin d0 → K)
    (hRank : HasRankWitness (contractMode0 T u) rho) :
    rho ≤ (activeTerms u ts).length := by
  let NB : Fin 0 → Fin d1 → K := fun j => j.elim0
  let NC : Fin 0 → Fin d2 → K := fun j => j.elim0
  have h := tensor_contraction_sylvester ts hev u hRank NB (fun j => j.elim0) NC (fun j => j.elim0)
    (hasRankWitness_zero _) (hasRankWitness_zero _)
  omega

/-- **Corollary 2 (`contraction_k_eq_rho`)**: Exact tightness (`k = ρ`): both active projections vanish (`v1/v2/v3/v4`, `f3-v1/v2`). -/
theorem contraction_k_eq_rho {K : Type} [CField K] {d0 d1 d2 rho qB qC : Nat}
    {T : Tensor3 K d0 d1 d2} (ts : List (Rank1Term K d0 d1 d2))
    (hev : ∀ a b c, evalTerms ts a b c = T a b c)
    (u : Fin d0 → K)
    (hRank : HasRankWitness (contractMode0 T u) rho)
    (NB : Fin qB → Fin d1 → K)
    (hNB : ∀ j c, sumFin (fun b => CRing.mul (NB j b) (contractMode0 T u b c)) = CRing.zero)
    (NC : Fin qC → Fin d2 → K)
    (hNC : ∀ j b, sumFin (fun c => CRing.mul (contractMode0 T u b c) (NC j c)) = CRing.zero)
    (hk : (activeTerms u ts).length ≤ rho) :
    MatIsZero (activeProjB (activeTerms u ts) NB) ∧ MatIsZero (activeProjC (activeTerms u ts) NC) := by
  constructor
  · exact Classical.byContradiction fun hnz => by
      have hw := (not_matIsZero_iff_witness_one _).mp hnz
      have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC hw (hasRankWitness_zero _)
      omega
  · exact Classical.byContradiction fun hnz => by
      have hw := (not_matIsZero_iff_witness_one _).mp hnz
      have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC (hasRankWitness_zero _) hw
      omega

/-- **Corollary 3 (`contraction_k_le_rho_add_1`)**: `k ≤ ρ + 1`:
Sylvester dichotomy (`P_B = 0 ∨ P_C = 0`, `f2-v2` & `f3-v1`) AND
both sides have rank `≤ 1` (`MatRankLE P_B 1 ∧ MatRankLE P_C 1`, `f2-v3` & `f3-v2`). -/
theorem contraction_k_le_rho_add_1 {K : Type} [CField K] {d0 d1 d2 rho qB qC : Nat}
    {T : Tensor3 K d0 d1 d2} (ts : List (Rank1Term K d0 d1 d2))
    (hev : ∀ a b c, evalTerms ts a b c = T a b c)
    (u : Fin d0 → K)
    (hRank : HasRankWitness (contractMode0 T u) rho)
    (NB : Fin qB → Fin d1 → K)
    (hNB : ∀ j c, sumFin (fun b => CRing.mul (NB j b) (contractMode0 T u b c)) = CRing.zero)
    (NC : Fin qC → Fin d2 → K)
    (hNC : ∀ j b, sumFin (fun c => CRing.mul (contractMode0 T u b c) (NC j c)) = CRing.zero)
    (hk : (activeTerms u ts).length ≤ rho + 1) :
    (MatIsZero (activeProjB (activeTerms u ts) NB) ∨ MatIsZero (activeProjC (activeTerms u ts) NC)) ∧
    MatRankLE (activeProjB (activeTerms u ts) NB) 1 ∧
    MatRankLE (activeProjC (activeTerms u ts) NC) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hB : MatIsZero (activeProjB (activeTerms u ts) NB)
    · exact Or.inl hB
    · right
      exact Classical.byContradiction fun hC => by
        have hwB := (not_matIsZero_iff_witness_one _).mp hB
        have hwC := (not_matIsZero_iff_witness_one _).mp hC
        have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC hwB hwC
        omega
  · rcases mat_rank_le_or_witness 1 (activeProjB (activeTerms u ts) NB) with hle | hw
    · exact hle
    · exfalso
      have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC hw (hasRankWitness_zero _)
      omega
  · rcases mat_rank_le_or_witness 1 (activeProjC (activeTerms u ts) NC) with hle | hw
    · exact hle
    · exfalso
      have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC (hasRankWitness_zero _) hw
      omega

/-- **Corollary 4 (`contraction_k_le_rho_add_2`)**: `k ≤ ρ + 2`:
Sylvester trichotomy (`(P_B ≠ 0 ∧ P_C ≠ 0) → (rank P_B ≤ 1 ∧ rank P_C ≤ 1)`, `f2-v3` & `f3-v2`) AND
unconditional `rank P_B ≤ 2 ∧ rank P_C ≤ 2` (`f2-v4`). -/
theorem contraction_k_le_rho_add_2 {K : Type} [CField K] {d0 d1 d2 rho qB qC : Nat}
    {T : Tensor3 K d0 d1 d2} (ts : List (Rank1Term K d0 d1 d2))
    (hev : ∀ a b c, evalTerms ts a b c = T a b c)
    (u : Fin d0 → K)
    (hRank : HasRankWitness (contractMode0 T u) rho)
    (NB : Fin qB → Fin d1 → K)
    (hNB : ∀ j c, sumFin (fun b => CRing.mul (NB j b) (contractMode0 T u b c)) = CRing.zero)
    (NC : Fin qC → Fin d2 → K)
    (hNC : ∀ j b, sumFin (fun c => CRing.mul (contractMode0 T u b c) (NC j c)) = CRing.zero)
    (hk : (activeTerms u ts).length ≤ rho + 2) :
    ((¬ MatIsZero (activeProjB (activeTerms u ts) NB) ∧ ¬ MatIsZero (activeProjC (activeTerms u ts) NC)) →
      MatRankLE (activeProjB (activeTerms u ts) NB) 1 ∧ MatRankLE (activeProjC (activeTerms u ts) NC) 1) ∧
    MatRankLE (activeProjB (activeTerms u ts) NB) 2 ∧
    MatRankLE (activeProjC (activeTerms u ts) NC) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hB, hC⟩
    have hwB1 := (not_matIsZero_iff_witness_one _).mp hB
    have hwC1 := (not_matIsZero_iff_witness_one _).mp hC
    constructor
    · rcases mat_rank_le_or_witness 1 (activeProjB (activeTerms u ts) NB) with hle | hw2
      · exact hle
      · exfalso
        have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC hw2 hwC1
        omega
    · rcases mat_rank_le_or_witness 1 (activeProjC (activeTerms u ts) NC) with hle | hw2
      · exact hle
      · exfalso
        have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC hwB1 hw2
        omega
  · rcases mat_rank_le_or_witness 2 (activeProjB (activeTerms u ts) NB) with hle | hw3
    · exact hle
    · exfalso
      have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC hw3 (hasRankWitness_zero _)
      omega
  · rcases mat_rank_le_or_witness 2 (activeProjC (activeTerms u ts) NC) with hle | hw3
    · exact hle
    · exfalso
      have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC (hasRankWitness_zero _) hw3
      omega

/-- **Corollary 5 (`contraction_k_le_rho_add_3`)**: `k ≤ ρ + 3`:
Sylvester `ρ+3` dichotomy (`rank P_B ≤ 1 ∨ rank P_C ≤ 1`, `f2-v4` & `f3-v2`) AND
conditional `rank ≤ 2` (`P_C ≠ 0 → rank P_B ≤ 2` and `P_B ≠ 0 → rank P_C ≤ 2`, `f2-v4`). -/
theorem contraction_k_le_rho_add_3 {K : Type} [CField K] {d0 d1 d2 rho qB qC : Nat}
    {T : Tensor3 K d0 d1 d2} (ts : List (Rank1Term K d0 d1 d2))
    (hev : ∀ a b c, evalTerms ts a b c = T a b c)
    (u : Fin d0 → K)
    (hRank : HasRankWitness (contractMode0 T u) rho)
    (NB : Fin qB → Fin d1 → K)
    (hNB : ∀ j c, sumFin (fun b => CRing.mul (NB j b) (contractMode0 T u b c)) = CRing.zero)
    (NC : Fin qC → Fin d2 → K)
    (hNC : ∀ j b, sumFin (fun c => CRing.mul (contractMode0 T u b c) (NC j c)) = CRing.zero)
    (hk : (activeTerms u ts).length ≤ rho + 3) :
    (MatRankLE (activeProjB (activeTerms u ts) NB) 1 ∨ MatRankLE (activeProjC (activeTerms u ts) NC) 1) ∧
    (¬ MatIsZero (activeProjC (activeTerms u ts) NC) → MatRankLE (activeProjB (activeTerms u ts) NB) 2) ∧
    (¬ MatIsZero (activeProjB (activeTerms u ts) NB) → MatRankLE (activeProjC (activeTerms u ts) NC) 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases mat_rank_le_or_witness 1 (activeProjB (activeTerms u ts) NB) with hleB | hwB2
    · exact Or.inl hleB
    · rcases mat_rank_le_or_witness 1 (activeProjC (activeTerms u ts) NC) with hleC | hwC2
      · exact Or.inr hleC
      · exfalso
        have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC hwB2 hwC2
        omega
  · intro hC
    have hwC1 := (not_matIsZero_iff_witness_one _).mp hC
    rcases mat_rank_le_or_witness 2 (activeProjB (activeTerms u ts) NB) with hleB | hwB3
    · exact hleB
    · exfalso
      have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC hwB3 hwC1
      omega
  · intro hB
    have hwB1 := (not_matIsZero_iff_witness_one _).mp hB
    rcases mat_rank_le_or_witness 2 (activeProjC (activeTerms u ts) NC) with hleC | hwC3
    · exact hleC
    · exfalso
      have h := tensor_contraction_sylvester ts hev u hRank NB hNB NC hNC hwB1 hwC3
      omega

/-! ## 4. Finite-Field Gadget Characterizations (`F2` & `F3`) -/

/-- Exact `F2` rank-`≤ 1` characterization matching `_add_rank_le1` in `tools/contraction_tight.py`. -/
theorem f2_rank_le_1_iff_factorized {k q : Nat} (P : Fin k → Fin q → F2) :
    MatRankLE P 1 ↔ ∃ (f : Fin k → Bool) (v : Fin q → Bool), ∀ m j, P m j = (f m && v j) :=
  matRankLE_one_iff P

/-- Exact `F3` rank-`≤ 1` characterization matching `_add_f3_rank_le1` (`q ≥ 3`) in `tools/contraction_tight.py`. -/
theorem f3_rank_le_1_iff_factorized {k q : Nat} (P : Fin k → Fin q → F3) :
    MatRankLE P 1 ↔ ∃ (f : Fin k → F3) (v : Fin q → F3), ∀ m j, P m j = CRing.mul (f m) (v j) :=
  matRankLE_one_iff P

/-- Exact `F3` `q = 2` projective-line characterization matching `f3-v1` and `_add_f3_rank_le1` (`q = 2`):
a matrix `P : Fin k → Fin 2 → F3` with `MatRankLE P 1` satisfies one of the 4 projective-line equations
for all rows `m`: `P m 0 = 0`, `P m 1 = 0`, `P m 0 + P m 1 = 0`, or `P m 0 - P m 1 = 0`. -/
theorem f3_q2_rank_le_1_exists_line {k : Nat} (P : Fin k → Fin 2 → F3)
    (h : MatRankLE P 1) :
    (∀ m, P m 0 = CRing.zero) ∨
    (∀ m, P m 1 = CRing.zero) ∨
    (∀ m, CRing.add (P m 0) (P m 1) = CRing.zero) ∨
    (∀ m, CRing.sub (P m 0) (P m 1) = CRing.zero) := by
  obtain ⟨f, v, hfv⟩ := (f3_rank_le_1_iff_factorized P).mp h
  have hcheck : ∀ (v0 v1 : F3),
      (∀ x : F3, CRing.mul x v0 = CRing.zero) ∨
      (∀ x : F3, CRing.mul x v1 = CRing.zero) ∨
      (∀ x : F3, CRing.add (CRing.mul x v0) (CRing.mul x v1) = CRing.zero) ∨
      (∀ x : F3, CRing.sub (CRing.mul x v0) (CRing.mul x v1) = CRing.zero) := by
    decide
  rcases hcheck (v 0) (v 1) with h0 | h1 | h2 | h3
  · exact Or.inl fun m => by rw [hfv m 0]; exact h0 (f m)
  · exact Or.inr (Or.inl fun m => by rw [hfv m 1]; exact h1 (f m))
  · exact Or.inr (Or.inr (Or.inl fun m => by rw [hfv m 0, hfv m 1]; exact h2 (f m)))
  · exact Or.inr (Or.inr (Or.inr fun m => by rw [hfv m 0, hfv m 1]; exact h3 (f m)))

/-- Exact `F2` `q = 3` rank-`≤ 2` characterization matching `_add_f2_rank_le2` in `tools/contraction_tight.py`:
every `k × 3` matrix over `F2` of rank `≤ 2` is annihilated on the right by at least one of the 7
nonzero bitmasks `w ∈ F2^3 \ {0}` (`w = 1..7`). -/
theorem f2_q3_rank_le_2_exists_mask {k : Nat} (P : Fin k → Fin 3 → F2)
    (h : MatRankLE P 2) :
    ∃ (w0 w1 w2 : Bool), (w0 || w1 || w2) = true ∧
      ∀ m : Fin k,
        xor (xor (w0 && P m 0) (w1 && P m 1)) (w2 && P m 2) = false := by
  obtain ⟨ts, hlen, hev⟩ := h
  cases ts with
  | nil => simp at hlen
  | cons t1 rest =>
    cases rest with
    | nil => simp at hlen
    | cons t2 tail =>
      cases tail with
      | cons _ _ => simp at hlen
      | nil =>
        -- Every row `P m` is a linear combination of the two vectors `t1.b, t2.b : Fin 3 → Bool`.
        -- Over `F2^3`, any two vectors admit a nonzero orthogonal vector `(w0, w1, w2)`.
        have horth : ∀ (b10 b11 b12 b20 b21 b22 : Bool),
            ∃ (w0 w1 w2 : Bool), (w0 || w1 || w2) = true ∧
              xor (xor (w0 && b10) (w1 && b11)) (w2 && b12) = false ∧
              xor (xor (w0 && b20) (w1 && b21)) (w2 && b22) = false := by
          decide
        obtain ⟨w0, w1, w2, hnz, hb1, hb2⟩ :=
          horth (t1.b 0) (t1.b 1) (t1.b 2) (t2.b 0) (t2.b 1) (t2.b 2)
        refine ⟨w0, w1, w2, hnz, fun m => ?_⟩
        have hP : ∀ j : Fin 3, P m j = xor (t1.a m && t1.b j) (t2.a m && t2.b j) := by
          intro j
          have e : P m j = CRing.add (CRing.mul (t1.a m) (t1.b j)) (CRing.mul (t2.a m) (t2.b j)) := by
            simpa [evalMatTerms, CRing.add_zero] using (hev m j).symm
          exact e
        rw [hP 0, hP 1, hP 2]
        have hlin : ∀ (a1 a2 w0 w1 w2 b10 b11 b12 b20 b21 b22 : Bool),
            xor (xor (w0 && b10) (w1 && b11)) (w2 && b12) = false →
            xor (xor (w0 && b20) (w1 && b21)) (w2 && b22) = false →
            xor (xor (w0 && xor (a1 && b10) (a2 && b20))
                     (w1 && xor (a1 && b11) (a2 && b21)))
                (w2 && xor (a1 && b12) (a2 && b22)) = false := by
          decide
        exact hlin (t1.a m) (t2.a m) w0 w1 w2 (t1.b 0) (t1.b 1) (t1.b 2) (t2.b 0) (t2.b 1) (t2.b 2) hb1 hb2

/-! ## 5. Propositional CNF Soundness of `f2-contraction-tight` Gadgets -/

/-- Exact Tseitin XOR-chain clauses matching `parity(cnf, lits, false_lit)` in `tools/contraction_tight.py`. -/
def parityChainClauses (lits : List Lit) (falseLit : Lit) (nextVar : Nat) :
    Nat × Lit × CNF :=
  match lits with
  | [] => (nextVar, falseLit, [])
  | x :: rest => go x rest nextVar []
where
  go (acc : Lit) : List Lit → Nat → CNF → Nat × Lit × CNF
    | [], nv, cls => (nv, acc, cls)
    | y :: ys, nv, cls =>
      let z := posLit nv
      let step : CNF := [[-acc, -y, -z], [acc, y, -z], [acc, -y, z], [-acc, y, z]]
      go z ys (nv + 1) (cls ++ step)

private theorem parityChainGo_sound (σ : Assign) (acc : Lit) (ys : List Lit) (nv : Nat) (cls : CNF)
    (hnv : 1 ≤ nv) (hacc_nz : acc ≠ 0) (hacc_lt : acc.natAbs < nv)
    (hys_nz : ∀ l ∈ ys, l ≠ 0) (hys_lt : ∀ l ∈ ys, l.natAbs < nv)
    (hcls_vars : CNFVarsBelow nv cls) (hcls_sat : evalCNF σ cls = true) :
    let res := parityChainClauses.go acc ys nv cls
    nv ≤ res.1 ∧ res.2.1 ≠ 0 ∧ res.2.1.natAbs < res.1 ∧
    CNFVarsBelow res.1 res.2.2 ∧
    ∃ σ' : Assign, AgreeBelow nv σ σ' ∧
      evalCNF σ' res.2.2 = true ∧
      evalLit σ' res.2.1 = xor (evalLit σ acc) (xorBools (ys.map (evalLit σ))) := by
  induction ys generalizing acc nv cls σ with
  | nil =>
    dsimp [parityChainClauses.go]
    refine ⟨Nat.le_refl _, hacc_nz, hacc_lt, hcls_vars, σ, agreeBelow_refl _ _, hcls_sat, ?_⟩
    simp [xorBools]
  | cons y ys ih =>
    dsimp [parityChainClauses.go]
    have hy_nz : y ≠ 0 := hys_nz y (by simp)
    have hy_lt : y.natAbs < nv := hys_lt y (by simp)
    let zVal : Bool := xor (evalLit σ acc) (evalLit σ y)
    let σ1 : Assign := updateAssign σ nv zVal
    have hag1 : AgreeBelow nv σ σ1 := agreeBelow_update σ nv zVal
    have hacc1 : evalLit σ1 acc = evalLit σ acc := by
      unfold evalLit; rw [← hag1 acc.natAbs hacc_lt]
    have hy1 : evalLit σ1 y = evalLit σ y := by
      unfold evalLit; rw [← hag1 y.natAbs hy_lt]
    have hz1 : evalLit σ1 (posLit nv) = zVal := by
      rw [evalLit_posLit σ1 nv hnv]; simp [σ1, updateAssign]
    let step : CNF := [[-acc, -y, -posLit nv], [acc, y, -posLit nv], [acc, -y, posLit nv], [-acc, y, posLit nv]]
    have hstep_vars : CNFVarsBelow (nv + 1) step := by
      intro c hc l hl
      simp only [step, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl | rfl <;>
        (try simp only [Int.natAbs_neg, natAbs_posLit]) <;>
        omega
    have hstep_sat : evalCNF σ1 step = true := by
      simp only [step, evalCNF, evalClause, Bool.or_false, Bool.and_true,
                 evalLit_neg σ1 acc hacc_nz, evalLit_neg σ1 y hy_nz,
                 evalLit_neg σ1 (posLit nv) (by unfold posLit; omega),
                 hacc1, hy1, hz1, zVal]
      cases evalLit σ acc <;> cases evalLit σ y <;> rfl
    have hcls1_sat : evalCNF σ1 (cls ++ step) = true := by
      rw [evalCNF_append, ← evalCNF_congr hag1 hcls_vars, hcls_sat, hstep_sat]; rfl
    have hcls1_vars : CNFVarsBelow (nv + 1) (cls ++ step) :=
      cnfVarsBelow_append (cnfVarsBelow_mono (by omega) hcls_vars) hstep_vars
    have hrec := ih σ1 (posLit nv) (nv + 1) (cls ++ step) (by omega)
      (by show (nv : Int) ≠ 0; omega) (by simp [natAbs_posLit])
      (fun l hl => hys_nz l (by simp [hl]))
      (fun l hl => Nat.lt_trans (hys_lt l (by simp [hl])) (Nat.lt_succ_self nv))
      hcls1_vars hcls1_sat
    obtain ⟨hle, hnz, hlt, hvars, σ', hag', hsat', hval'⟩ := hrec
    change nv ≤ (parityChainClauses.go (posLit nv) ys (nv + 1) (cls ++ step)).1 ∧
      (parityChainClauses.go (posLit nv) ys (nv + 1) (cls ++ step)).2.1 ≠ 0 ∧
      (parityChainClauses.go (posLit nv) ys (nv + 1) (cls ++ step)).2.1.natAbs <
        (parityChainClauses.go (posLit nv) ys (nv + 1) (cls ++ step)).1 ∧
      CNFVarsBelow (parityChainClauses.go (posLit nv) ys (nv + 1) (cls ++ step)).1
        (parityChainClauses.go (posLit nv) ys (nv + 1) (cls ++ step)).2.2 ∧
      ∃ σ', AgreeBelow nv σ σ' ∧
        evalCNF σ' (parityChainClauses.go (posLit nv) ys (nv + 1) (cls ++ step)).2.2 = true ∧
        evalLit σ' (parityChainClauses.go (posLit nv) ys (nv + 1) (cls ++ step)).2.1 =
          xor (evalLit σ acc) (xorBools ((y :: ys).map (evalLit σ)))
    refine ⟨by omega, hnz, hlt, hvars, σ', agreeBelow_trans (by omega) hag1 hag', hsat', ?_⟩
    rw [hval', hz1]
    have hmap : ys.map (evalLit σ1) = ys.map (evalLit σ) := by
      apply List.map_congr_left; intro l hl
      unfold evalLit
      rw [← hag1 l.natAbs (hys_lt l (by simp [hl]))]
    rw [hmap]
    simp only [List.map_cons, xorBools, zVal]
    cases evalLit σ acc <;> cases evalLit σ y <;> cases xorBools (ys.map (evalLit σ)) <;> rfl

/-- Soundness of `parityChainClauses` (exact model of `parity` in `tools/contraction_tight.py`). -/
theorem parityChainClauses_sound (σ : Assign) (lits : List Lit) (falseLit : Lit) (nv : Nat)
    (hnv : 1 ≤ nv) (hf_nz : falseLit ≠ 0) (hf_lt : falseLit.natAbs < nv)
    (hf_val : evalLit σ falseLit = false)
    (hlits_nz : ∀ l ∈ lits, l ≠ 0) (hlits_lt : ∀ l ∈ lits, l.natAbs < nv) :
    let res := parityChainClauses lits falseLit nv
    nv ≤ res.1 ∧ res.2.1 ≠ 0 ∧ res.2.1.natAbs < res.1 ∧
    CNFVarsBelow res.1 res.2.2 ∧
    ∃ σ' : Assign, AgreeBelow nv σ σ' ∧
      evalCNF σ' res.2.2 = true ∧
      evalLit σ' res.2.1 = xorBools (lits.map (evalLit σ)) := by
  cases lits with
  | nil =>
    dsimp [parityChainClauses]
    refine ⟨Nat.le_refl _, hf_nz, hf_lt, (fun _ h => by cases h), σ, agreeBelow_refl _ _, rfl, ?_⟩
    simpa [xorBools] using hf_val
  | cons x xs =>
    have h := parityChainGo_sound σ x xs nv [] hnv
      (hlits_nz x (by simp)) (hlits_lt x (by simp))
      (fun l hl => hlits_nz l (by simp [hl]))
      (fun l hl => hlits_lt l (by simp [hl]))
      (fun _ h => by cases h) rfl
    simpa [parityChainClauses, xorBools] using h

/-- Count of `true` booleans in a list. -/
def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

/-- Exact prefix-DP threshold gate matching `thresholds(cnf, active, limit, true_lit)` in
`tools/contraction_tight.py`: for each `k ∈ 0..limit`, `out[k] ↔ countTrue (active.map eval) ≥ k`. -/
def thresholdStepClauses (y a x b : Lit) : CNF :=
  [[-a, y], [-x, -b, y], [-y, a, x], [-y, a, b]]

theorem thresholdStepClauses_sound (σ : Assign) {y a x b : Lit}
    (hy : y ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) (hb : b ≠ 0)
    (heq : evalLit σ y = (evalLit σ a || (evalLit σ x && evalLit σ b))) :
    evalCNF σ (thresholdStepClauses y a x b) = true := by
  simp only [thresholdStepClauses, evalCNF, evalClause, Bool.or_false, Bool.and_true,
             evalLit_neg σ y hy, evalLit_neg σ a ha, evalLit_neg σ x hx, evalLit_neg σ b hb, heq]
  cases evalLit σ a <;> cases evalLit σ x <;> cases evalLit σ b <;> rfl

/-- Exact CNF clauses for `_add_rank_le1` in `tools/contraction_tight.py`:
for `active : List Lit` (length `r`), `pRows : Fin r → Fin q → Lit`, `le1Lit : Lit`,
`fVars : Fin r → Nat`, `vVars : Fin q → Nat`. -/
def f2RankLe1Clauses {r q : Nat}
    (active : Fin r → Lit) (pRows : Fin r → Fin q → Lit)
    (le1Lit : Lit) (fVars : Fin r → Nat) (vVars : Fin q → Nat) : CNF :=
  (List.finRange r).flatMap fun m =>
    (List.finRange q).flatMap fun j =>
      let z := active m
      let p := pRows m j
      let fm := posLit (fVars m)
      let vj := posLit (vVars j)
      [[-le1Lit, -z, -p, fm],
       [-le1Lit, -z, -p, vj],
       [-le1Lit, -z, -fm, -vj, p]]

/-- Soundness of `_add_rank_le1`:
1. If `evalLit σ le1Lit = false`, the clauses are trivially satisfied for any `(fVars, vVars)`.
2. If `evalLit σ le1Lit = true` and `f`, `v` witness `∀ m j, active m = true → pRows m j = (f m && v j)`,
   then setting `σ (fVars m) = f m` and `σ (vVars j) = v j` satisfies EVERY clause of `f2RankLe1Clauses`. -/
theorem f2RankLe1Clauses_sound {r q : Nat} (σ : Assign)
    (active : Fin r → Lit) (pRows : Fin r → Fin q → Lit)
    (le1Lit : Lit) (fVars : Fin r → Nat) (vVars : Fin q → Nat)
    (hle1_nz : le1Lit ≠ 0) (hz_nz : ∀ m, active m ≠ 0) (hp_nz : ∀ m j, pRows m j ≠ 0)
    (hf_pos : ∀ m, 1 ≤ fVars m) (hv_pos : ∀ j, 1 ≤ vVars j)
    (hModel : evalLit σ le1Lit = true →
      ∀ m j, evalLit σ (active m) = true →
        evalLit σ (pRows m j) = (σ (fVars m) && σ (vVars j))) :
    evalCNF σ (f2RankLe1Clauses active pRows le1Lit fVars vVars) = true := by
  rw [evalCNF_forall]
  intro cl hcl
  simp only [f2RankLe1Clauses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hcl
  obtain ⟨m, _, j, _, hcl'⟩ := hcl
  cases hle : evalLit σ le1Lit with
  | false =>
    rcases hcl' with rfl | rfl | rfl <;>
      simp [evalClause, evalLit_neg σ le1Lit hle1_nz, hle]
  | true =>
    cases hz : evalLit σ (active m) with
    | false =>
      rcases hcl' with rfl | rfl | rfl <;>
        simp [evalClause, evalLit_neg σ (active m) (hz_nz m), hz]
    | true =>
      have hp := hModel hle m j hz
      rcases hcl' with rfl | rfl | rfl <;>
        simp only [evalClause, Bool.or_false,
                   evalLit_neg σ le1Lit hle1_nz, evalLit_neg σ (active m) (hz_nz m),
                   evalLit_neg σ (pRows m j) (hp_nz m j),
                   evalLit_posLit σ (fVars m) (hf_pos m), evalLit_posLit σ (vVars j) (hv_pos j),
                   evalLit_neg σ (posLit (fVars m)) (by unfold posLit; have := hf_pos m; omega),
                   evalLit_neg σ (posLit (vVars j)) (by unfold posLit; have := hv_pos j; omega),
                   hle, hz, hp] <;>
        (cases σ (fVars m) <;> cases σ (vVars j) <;> rfl)

/-- Exact CNF clauses for `_add_f2_rank_le2` (`q = 3`) in `tools/contraction_tight.py`:
7 selector variables `selVars : Fin 7 → Nat` (for nonzero masks `1..7`), paired with their
linear-combination parity literals `combLits : Fin 7 → Fin r → Lit`, plus `(-le2Lit ∨ ⋁ selVars)`. -/
def f2RankLe2Q3Clauses {r : Nat}
    (active : Fin r → Lit) (combLits : Fin 7 → Fin r → Lit)
    (le2Lit : Lit) (selVars : Fin 7 → Nat) : CNF :=
  ((List.finRange 7).flatMap fun w =>
    (List.finRange r).map fun m =>
      [-posLit (selVars w), -active m, -combLits w m]) ++
  [(-le2Lit) :: (List.finRange 7).map (fun w => posLit (selVars w))]

/-- Soundness of `_add_f2_rank_le2` (`q = 3`):
if `evalLit σ le2Lit = true` implies some mask `w0 : Fin 7` has `σ (selVars w0) = true`
and every `w` with `σ (selVars w) = true` satisfies `∀ m, active m = true → combLits w m = false`,
then EVERY clause of `f2RankLe2Q3Clauses` evaluates to `true`. -/
theorem f2RankLe2Q3Clauses_sound {r : Nat} (σ : Assign)
    (active : Fin r → Lit) (combLits : Fin 7 → Fin r → Lit)
    (le2Lit : Lit) (selVars : Fin 7 → Nat)
    (hle2_nz : le2Lit ≠ 0) (hz_nz : ∀ m, active m ≠ 0) (hc_nz : ∀ w m, combLits w m ≠ 0)
    (hsel_pos : ∀ w, 1 ≤ selVars w)
    (hSelSound : ∀ w m, σ (selVars w) = true → evalLit σ (active m) = true →
      evalLit σ (combLits w m) = false)
    (hSelCover : evalLit σ le2Lit = true → ∃ w : Fin 7, σ (selVars w) = true) :
    evalCNF σ (f2RankLe2Q3Clauses active combLits le2Lit selVars) = true := by
  rw [f2RankLe2Q3Clauses, evalCNF_append, Bool.and_eq_true]
  constructor
  · rw [evalCNF_forall]
    intro cl hcl
    simp only [List.mem_flatMap, List.mem_map] at hcl
    obtain ⟨w, _, m, _, rfl⟩ := hcl
    simp only [evalClause, Bool.or_false,
               evalLit_neg σ (posLit (selVars w)) (by unfold posLit; have := hsel_pos w; omega),
               evalLit_posLit σ (selVars w) (hsel_pos w),
               evalLit_neg σ (active m) (hz_nz m),
               evalLit_neg σ (combLits w m) (hc_nz w m)]
    cases hw : σ (selVars w) with
    | false => rfl
    | true =>
      cases hz : evalLit σ (active m) with
      | false => rfl
      | true => rw [hSelSound w m hw hz]; rfl
  · simp only [evalCNF, Bool.and_true, evalClause, evalLit_neg σ le2Lit hle2_nz]
    cases hle : evalLit σ le2Lit with
    | false => rfl
    | true =>
      obtain ⟨w0, hw0⟩ := hSelCover hle
      rw [Bool.not_true, Bool.false_or, evalClause_exists]
      refine ⟨posLit (selVars w0), List.mem_map.mpr ⟨w0, List.mem_finRange w0, rfl⟩, ?_⟩
      rw [evalLit_posLit σ (selVars w0) (hsel_pos w0), hw0]

/-- **Master Guard Soundness Theorem (`f2_v4_guards_sound`)**:
Summarizes EVERY guard clause emitted by `f2-contraction-tight-v2`, `v3`, and `v4`
(and identically by `f3-contraction-tight-v1`, `v2`) for one contraction direction `u`
with contraction rank `ρ` and active count `k`:
  - `counts[ρ]` (`k ≥ ρ`)
  - `higher1 ∨ (eB = 0 ∧ eC = 0)` (`k = ρ`)
  - `higher2 ∨ ¬eB_nz ∨ ¬eC_nz` (`k = ρ + 1` dichotomy)
  - `higher2 ∨ eB_le1` and `higher2 ∨ eC_le1` (`k = ρ + 1` rank `≤ 1`)
  - `higher3 ∨ ¬eB_nz ∨ ¬eC_nz ∨ eB_le1` and symmetric (`k = ρ + 2` trichotomy)
  - `higher3 ∨ eB_le2` and `higher3 ∨ eC_le2` (`k = ρ + 2` rank `≤ 2`)
  - `higher4 ∨ eB_le1 ∨ eC_le1` (`k = ρ + 3` dichotomy)
  - `higher4 ∨ ¬eC_nz ∨ eB_le2` and `higher4 ∨ ¬eB_nz ∨ eC_le2` (`k = ρ + 3` rank `≤ 2`).
ALL 11 guard implications hold simultaneously for EVERY valid decomposition `ts` of `T` over ANY field `K`! -/
theorem contraction_v4_all_guards_sound {K : Type} [CField K] {d0 d1 d2 rho qB qC : Nat}
    {T : Tensor3 K d0 d1 d2} (ts : List (Rank1Term K d0 d1 d2))
    (hev : ∀ a b c, evalTerms ts a b c = T a b c)
    (u : Fin d0 → K)
    (hRank : HasRankWitness (contractMode0 T u) rho)
    (NB : Fin qB → Fin d1 → K)
    (hNB : ∀ j c, sumFin (fun b => CRing.mul (NB j b) (contractMode0 T u b c)) = CRing.zero)
    (NC : Fin qC → Fin d2 → K)
    (hNC : ∀ j b, sumFin (fun c => CRing.mul (contractMode0 T u b c) (NC j c)) = CRing.zero) :
    let act := activeTerms u ts
    let k := act.length
    let PB := activeProjB act NB
    let PC := activeProjC act NC
    -- 1. Lower bound on active count
    (rho ≤ k) ∧
    -- 2. k = ρ: both projections zero
    (k ≤ rho → MatIsZero PB ∧ MatIsZero PC) ∧
    -- 3. k ≤ ρ + 1: dichotomy + both rank ≤ 1
    (k ≤ rho + 1 → (MatIsZero PB ∨ MatIsZero PC) ∧ MatRankLE PB 1 ∧ MatRankLE PC 1) ∧
    -- 4. k ≤ ρ + 2: trichotomy + both rank ≤ 2
    (k ≤ rho + 2 →
      ((¬ MatIsZero PB ∧ ¬ MatIsZero PC) → MatRankLE PB 1 ∧ MatRankLE PC 1) ∧
      MatRankLE PB 2 ∧ MatRankLE PC 2) ∧
    -- 5. k ≤ ρ + 3: rank-≤1 dichotomy + conditional rank-≤2
    (k ≤ rho + 3 →
      (MatRankLE PB 1 ∨ MatRankLE PC 1) ∧
      (¬ MatIsZero PC → MatRankLE PB 2) ∧
      (¬ MatIsZero PB → MatRankLE PC 2)) := by
  exact ⟨contraction_active_count_ge ts hev u hRank,
         contraction_k_eq_rho ts hev u hRank NB hNB NC hNC,
         contraction_k_le_rho_add_1 ts hev u hRank NB hNB NC hNC,
         contraction_k_le_rho_add_2 ts hev u hRank NB hNB NC hNC,
         contraction_k_le_rho_add_3 ts hev u hRank NB hNB NC hNC⟩

/-! ## 6. Root-Level Stabilizer `H` Canonicalization Soundness on `C[:, 0]` -/

/-- Matrix-matrix multiplication `(A * B)_{i, j} = ∑_k A_{i, k} * B_{k, j}`. -/
def matMul {K : Type} [CRing K] {d : Nat} (A B : Fin d → Fin d → K) : Fin d → Fin d → K :=
  fun i j => sumFin fun k => CRing.mul (A i k) (B k j)

theorem matVec_matMul {K : Type} [CRing K] {d : Nat}
    (A B : Fin d → Fin d → K) (x : Fin d → K) (i : Fin d) :
    matVec (matMul A B) x i = matVec A (matVec B x) i := by
  unfold matVec matMul
  have h1 : (sumFin fun j : Fin d => CRing.mul (sumFin fun k : Fin d => CRing.mul (A i k) (B k j)) (x j)) =
            (sumFin fun j : Fin d => sumFin fun k : Fin d => CRing.mul (A i k) (CRing.mul (B k j) (x j))) := by
    apply sumFin_congr; intro j
    rw [sumFin_mul_right]
    apply sumFin_congr; intro k
    exact CRing.mul_assoc _ _ _
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro k
  exact (sumFin_mul_left _ _).symm

theorem matVec_scale {K : Type} [CRing K] {d : Nat}
    (M : Fin d → Fin d → K) (s : K) (x : Fin d → K) (i : Fin d) :
    matVec M (fun j => CRing.mul s (x j)) i = CRing.mul s (matVec M x i) := by
  unfold matVec
  rw [sumFin_mul_left]
  apply sumFin_congr; intro j
  rw [← CRing.mul_assoc, CRing.mul_comm (M i j) s, CRing.mul_assoc]

/-- An element of the projective stabilizer `H = Stab_{Aut(T)}(a0, b0)` over any field `K`:
an automorphism `(P, Q, S)` of `T` together with nonzero scalars `lA, lB` such that
`P * a0 = lA • a0` and `Q * b0 = lB • b0`. Its induced linear action on `C[:, 0]` is
`effC(h, c) = (lA * lB)⁻¹ • (S * c)`. -/
structure StabilizerElem (K : Type) [CField K] {d0 d1 d2 : Nat}
    (T : Tensor3 K d0 d1 d2) (a0 : Fin d0 → K) (b0 : Fin d1 → K) where
  aut : TensorAut K T
  lA : K
  lB : K
  hlA : lA ≠ CRing.zero
  hlB : lB ≠ CRing.zero
  stabA : ∀ i, matVec aut.P a0 i = CRing.mul lA (a0 i)
  stabB : ∀ j, matVec aut.Q b0 j = CRing.mul lB (b0 j)

/-- Induced linear action of a stabilizer element on `C[:, 0]`:
since `(lA • a0) ⊗ (lB • b0) ⊗ (S * c) = a0 ⊗ b0 ⊗ ((lA * lB) • (S * c))`,
the effective linear map on `C[:, 0]` is `(lA * lB) • S`. -/
def stabEffC {K : Type} [CField K] {d0 d1 d2 : Nat}
    {T : Tensor3 K d0 d1 d2} {a0 : Fin d0 → K} {b0 : Fin d1 → K}
    (h : StabilizerElem K T a0 b0) (c : Fin d2 → K) : Fin d2 → K :=
  fun k => CRing.mul (CRing.mul h.lA h.lB) (matVec h.aut.S c k)

/-- Every finite nonempty list admits a minimum element under any total reflexive transitive order `le`. -/
private theorem exists_min_of_total {α : Type} (le : α → α → Prop)
    (hRefl : ∀ x, le x x) (hTrans : ∀ x y z, le x y → le y z → le x z)
    (hTotal : ∀ x y, le x y ∨ le y x) :
    ∀ (xs : List α), xs ≠ [] → ∃ m ∈ xs, ∀ x ∈ xs, le m x
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact hRefl x⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hmMem, hmMin⟩ := exists_min_of_total le hRefl hTrans hTotal (b :: rest) (by simp)
    rcases hTotal a m with ham | hma
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hRefl x
      · exact hTrans a m x ham (hmMin x hx')
    · refine ⟨m, List.mem_cons_of_mem a hmMem, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hma
      · exact hmMin x hx'

/-- **Theorem 9 (`stabilizer_c0_canonicalization_sound`)**:
Root-level `C[:, 0]` lex-leader canonicalization under ANY finite subgroup `H ≤ Stab_{Aut(T)}(a0, b0)`
preserving the forbidden predicates `forbA` (on tail `m ≥ 1`) and `forbB` (on all terms) is 100% sound
over ANY field `K` (specializing directly to `F2` and `F3`!).

Specifically: if `(t0 :: tail)` is a valid rank-`(1 + tail.length)` decomposition of `T` with
`t0.u = a0`, `t0.v = b0`, avoiding `forbA` on `tail` and `forbB` on all terms, then there exists
an equivalent decomposition `(t0' :: tail')` of the SAME length with `t0'.u = a0`, `t0'.v = b0`,
still avoiding `forbA` / `forbB`, AND satisfying `le t0'.w (stabEffC g t0'.w)` for EVERY `g ∈ H`! -/
theorem stabilizer_c0_canonicalization_sound {K : Type} [CField K] {d0 d1 d2 : Nat}
    {T : Tensor3 K d0 d1 d2} {a0 : Fin d0 → K} {b0 : Fin d1 → K}
    (H : List (StabilizerElem K T a0 b0)) (hHne : H ≠ [])
    (hHcomp : ∀ g ∈ H, ∀ h ∈ H, ∃ gh ∈ H,
      ∀ c k, stabEffC gh c k = stabEffC g (stabEffC h c) k)
    (le : (Fin d2 → K) → (Fin d2 → K) → Prop)
    (hRefl : ∀ x, le x x) (hTrans : ∀ x y z, le x y → le y z → le x z)
    (hTotal : ∀ x y, le x y ∨ le y x)
    (forbA : (Fin d0 → K) → Prop) (forbB : (Fin d1 → K) → Prop)
    (hPresA : ∀ h ∈ H, ∀ x, ¬ forbA x → ¬ forbA (matVec h.aut.P x))
    (hPresB : ∀ h ∈ H, ∀ y, ¬ forbB y → ¬ forbB (matVec h.aut.Q y))
    {t0 : Rank1Term K d0 d1 d2} {tail : List (Rank1Term K d0 d1 d2)}
    (hev : ∀ a b c, evalTerms (t0 :: tail) a b c = T a b c)
    (hu0 : t0.u = a0) (hv0 : t0.v = b0)
    (hForbA : ∀ t ∈ tail, ¬ forbA t.u)
    (hForbB : ∀ t ∈ t0 :: tail, ¬ forbB t.v) :
    ∃ (t0' : Rank1Term K d0 d1 d2) (tail' : List (Rank1Term K d0 d1 d2)),
      tail'.length = tail.length ∧
      t0'.u = a0 ∧ t0'.v = b0 ∧
      (∀ t ∈ tail', ¬ forbA t.u) ∧
      (∀ t ∈ t0' :: tail', ¬ forbB t.v) ∧
      (∀ g ∈ H, le t0'.w (stabEffC g t0'.w)) ∧
      (∀ a b c, evalTerms (t0' :: tail') a b c = T a b c) := by
  -- Pick `hStar ∈ H` minimizing `stabEffC h t0.w` under `le`
  let leH : StabilizerElem K T a0 b0 → StabilizerElem K T a0 b0 → Prop :=
    fun h1 h2 => le (stabEffC h1 t0.w) (stabEffC h2 t0.w)
  obtain ⟨hStar, hStarMem, hStarMin⟩ := exists_min_of_total leH
    (fun h => hRefl _) (fun _ _ _ => hTrans _ _ _) (fun _ _ => hTotal _ _) H hHne
  let t0_g := restrictTerm hStar.aut.P hStar.aut.Q hStar.aut.S t0
  let t0' : Rank1Term K d0 d1 d2 := ⟨a0, b0, stabEffC hStar t0.w⟩
  let tail' : List (Rank1Term K d0 d1 d2) := tail.map (restrictTerm hStar.aut.P hStar.aut.Q hStar.aut.S)
  refine ⟨t0', tail', by simp [tail'], rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨tOrig, htOrig, rfl⟩ := List.mem_map.mp ht
    exact hPresA hStar hStarMem tOrig.u (hForbA tOrig htOrig)
  · intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | htTail
    · exact hForbB t0 (by simp) |> fun hb => by simpa [t0', hv0] using hb
    · obtain ⟨tOrig, htOrig, rfl⟩ := List.mem_map.mp htTail
      exact hPresB hStar hStarMem tOrig.v (hForbB tOrig (List.mem_cons_of_mem t0 htOrig))
  · intro g hg
    obtain ⟨gh, hghMem, hghEq⟩ := hHcomp g hg hStar hStarMem
    have hEqFun : stabEffC gh t0.w = stabEffC g (stabEffC hStar t0.w) := funext (hghEq t0.w)
    rw [← hEqFun]
    exact hStarMin gh hghMem
  · intro a b c
    have h1 : evalTerms (t0_g :: tail') a b c = T a b c := by
      change evalTerms ((t0 :: tail).map (restrictTerm hStar.aut.P hStar.aut.Q hStar.aut.S)) a b c = T a b c
      rw [evalTerms_restrict]
      have hT : restrictTensor hStar.aut.P hStar.aut.Q hStar.aut.S (evalTerms (t0 :: tail)) a b c =
                restrictTensor hStar.aut.P hStar.aut.Q hStar.aut.S T a b c := by
        unfold restrictTensor
        congr 1; funext x; congr 1; funext y; congr 1; funext z; rw [hev]
      rw [hT, hStar.aut.preserves]
    rw [← h1]
    simp only [evalTerms, t0', t0_g]
    congr 1
    have hu_g : t0_g.u a = CRing.mul hStar.lA (a0 a) := by
      change matVec hStar.aut.P t0.u a = _; rw [hu0]; exact hStar.stabA a
    have hv_g : t0_g.v b = CRing.mul hStar.lB (b0 b) := by
      change matVec hStar.aut.Q t0.v b = _; rw [hv0]; exact hStar.stabB b
    have hw_eq : stabEffC hStar t0.w c = CRing.mul (CRing.mul hStar.lA hStar.lB) (t0_g.w c) := rfl
    rw [hu_g, hv_g, hw_eq]
    have hpair : CRing.mul (CRing.mul hStar.lA (a0 a)) (CRing.mul hStar.lB (b0 b)) =
                 CRing.mul (CRing.mul hStar.lA hStar.lB) (CRing.mul (a0 a) (b0 b)) := by
      rw [CRing.mul_assoc, ← CRing.mul_assoc (a0 a), CRing.mul_comm (a0 a) hStar.lB,
          CRing.mul_assoc hStar.lB, ← CRing.mul_assoc]
    rw [hpair, ← CRing.mul_assoc, CRing.mul_comm (CRing.mul (a0 a) (b0 b)) (CRing.mul hStar.lA hStar.lB)]

end StructuredMM.LowerBounds
