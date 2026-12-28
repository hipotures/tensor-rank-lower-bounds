import StructuredMM.LowerBounds.Certificates
import StructuredMM.LowerBounds.ContractionSoundness

/-!
# Ternary Rank Lower Bound `R_{F3}(ss3), R_{F3}(sw3), R_{F3}(ww3) ≥ 13` (Pure Algebraic + Projective-Plane Route)

Zero-Mathlib, pure Lean 4.36.0 kernel formalization proving:
- `ss3_f3_rank_ge_13 : RankGE F3 (mapTensor intToF3 ss3) 13`
- `sw3_f3_rank_ge_13 : RankGE F3 (mapTensor intToF3 sw3) 13`
- `ww3_f3_rank_ge_13 : RankGE F3 (mapTensor intToF3 ww3) 13`
together with the integer corollaries `ss3_int_rank_ge_13`, `sw3_int_rank_ge_13`, `ww3_int_rank_ge_13`.

Architecture (pure algebraic slice classification — zero 14,000-pair tables!):
1. Elementary linear algebra over any `[CField K]`: linear independence, `exists_indep_ker_of_eqs`,
   `left_inv_imp_right_inv`, `square_inv_of_witness`, and the `3 × 3` cross-product lemma
   `perp_of_indep2_dim_le_1`.
2. Unified `3 × 3` structured matrix spaces `Mat3(s)` (`s = 1` for `Sym_3`, `s = -1` for
   `Diag_3 ⊕ Skew_3`) and orthogonal complements `N(s)` (`Skew_3` / symmetric hollow) over any
   field `K` with `char K ≠ 2`: surjectivity of evaluation, rank-1 uniqueness, and `dim(N(s) ∩ ker w) ≤ 1`.
3. Complete algebraic slice classification and 4-term pair exclusion for `ss3`, `sw3`, and `ww3`
   over ANY field `K` with `char K ≠ 2`:
   - `sliceMat_rank_ge_3`: every nonzero slice has rank `≥ 3`.
   - `sliceMat_rank_3_classify`: every nonzero `X` with `MatRankLE (sliceMat sa sb X) 3` is either
     rank-1 (`u ⊗ v^t`) or (when `sa * sb = -1`) a nonzero scalar `λ I_3`.
   - `sliceMat_pair_not_span4`: no two linearly independent rank-3 slices lie in the span of 4 rank-1 matrices.
4. Systematic-generator pivoting + 9-into-7 pigeonhole over `F3`:
   `f3_rank_ge_13_of_slice_contract`, instantiated for `ss3`, `sw3`, and `ww3`.
-/

namespace StructuredMM.LowerBounds

open CRing CField

/-! ## 1. Elementary Linear Algebra over Any Field `[CField K]` -/

/-- Linear independence of `m` vectors in `K^n`. -/
def LinIndep {K : Type} [CRing K] {m n : Nat} (v : Fin m → (Fin n → K)) : Prop :=
  ∀ c : Fin m → K, (∀ j : Fin n, sumFin (fun i => CRing.mul (c i) (v i j)) = CRing.zero) →
    ∀ i : Fin m, c i = CRing.zero

/-- Linear independence of a pair of vectors in `K^n`. -/
def LinIndep2 {K : Type} [CRing K] {n : Nat} (x y : Fin n → K) : Prop :=
  ∀ a b : K, (∀ j : Fin n, CRing.add (CRing.mul a (x j)) (CRing.mul b (y j)) = CRing.zero) →
    a = CRing.zero ∧ b = CRing.zero

private theorem f_mul_eq_zero_iff {K : Type} [CField K] {a b : K} :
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

private theorem f_sub_eq_zero_iff {R : Type} [CRing R] {a b : R} :
    CRing.sub a b = CRing.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => CRing.add x b) h
    rw [CRing.add_sub_cancel, CRing.zero_add] at h1
    exact h1
  · rintro rfl; exact CRing.sub_self a

private theorem sumFin_cast' {K : Type} [CRing K] {n1 n2 : Nat} (h : n1 = n2) (f : Fin n1 → K) :
    sumFin f = sumFin (fun i : Fin n2 => f ⟨i.val, by omega⟩) := by
  subst h; rfl

private theorem sumFin_split_last' {K : Type} [CRing K] {n : Nat} (f : Fin (n + 1) → K) :
    sumFin f = CRing.add (sumFin fun i : Fin n => f ⟨i.val, by omega⟩) (f ⟨n, by omega⟩) := by
  induction n with
  | zero =>
    change CRing.add (f ⟨0, by omega⟩) CRing.zero = CRing.add CRing.zero (f ⟨0, by omega⟩)
    rw [CRing.add_zero, CRing.zero_add]
  | succ k ih =>
    change CRing.add (f 0) (sumFin fun i : Fin (k + 1) => f i.succ) =
           CRing.add (CRing.add (f ⟨0, by omega⟩) (sumFin fun i : Fin k => f ⟨i.val + 1, by omega⟩)) (f ⟨k + 1, by omega⟩)
    rw [ih (fun i => f i.succ), CRing.add_assoc]; rfl

/-- Helper: skipping index `i0 : Fin (m + 1)` splits a sum over `Fin (m + 1)`. -/
private def skipIdx {m : Nat} (i0 : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < i0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i := by
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private theorem fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i : Fin 6, P i := by
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

private theorem sumFin_skipIdx {K : Type} [CRing K] :
    ∀ {m : Nat} (i0 : Fin (m + 1)) (f : Fin (m + 1) → K),
      sumFin f = CRing.add (f i0) (sumFin fun i : Fin m => f (skipIdx i0 i))
  | 0, i0, f => by
    have h0 : i0 = 0 := Fin.ext (by omega)
    subst h0; simp [sumFin]
  | m + 1, i0, f => by
    cases i0 using Fin.cases with
    | zero =>
      change CRing.add (f 0) (sumFin fun i : Fin (m + 1) => f i.succ) =
             CRing.add (f 0) (sumFin fun i : Fin (m + 1) => f (skipIdx 0 i))
      apply congrArg (CRing.add (f 0))
      apply sumFin_congr; intro i
      exact congrArg f (Fin.ext (by simp [skipIdx]))
    | succ i0' =>
      change CRing.add (f 0) (sumFin fun i : Fin (m + 1) => f i.succ) =
             CRing.add (f i0'.succ) (CRing.add (f (skipIdx i0'.succ 0))
               (sumFin fun i : Fin m => f (skipIdx i0'.succ i.succ)))
      rw [sumFin_skipIdx i0' (fun i => f i.succ)]
      rw [← CRing.add_assoc, CRing.add_comm (f 0) (f i0'.succ), CRing.add_assoc]
      congr 1
      have h0 : skipIdx i0'.succ (0 : Fin (m + 1)) = 0 := by
        apply Fin.ext; simp [skipIdx]
      rw [h0]
      congr 1
      apply sumFin_congr; intro i
      have hs : skipIdx i0'.succ i.succ = (skipIdx i0' i).succ := by
        apply Fin.ext
        by_cases h : i.val < i0'.val
        · have h' : i.val + 1 < i0'.val + 1 := by omega
          simp [skipIdx, h, h']
        · have h' : ¬ (i.val + 1 < i0'.val + 1) := by omega
          simp [skipIdx, h, h']
      rw [hs]

/-- Fundamental finite-dimensional kernel lemma:
For ANY `k ≤ n` linear forms `L : Fin k → (Fin n → K)`, there exist `n - k` linearly independent
vectors in `K^n` annihilated by all `k` forms. -/
theorem exists_indep_ker_of_eqs {K : Type} [CField K] {n : Nat} :
    ∀ {k : Nat} (_hkn : k ≤ n) (L : Fin k → (Fin n → K)),
      ∃ v : Fin (n - k) → (Fin n → K), LinIndep v ∧ ∀ r i, dotFin (L r) (v i) = CRing.zero
  | 0, _, _ => by
    refine ⟨fun i j => kron i j, ?_, fun r => Fin.elim0 r⟩
    intro c hc i
    have hi : sumFin (fun p : Fin n => CRing.mul (c p) (kron p i)) = CRing.zero := hc i
    have h1 : (fun p : Fin n => CRing.mul (c p) (kron (R := K) p i)) =
              (fun p : Fin n => CRing.mul (kron (R := K) i p) (c p)) := by
      funext p
      rw [CRing.mul_comm]
      congr 1
      by_cases h : p = i
      · subst h; simp [kron]
      · have h' : i ≠ p := fun e => h e.symm
        simp [kron, h, h']
    rw [h1, sumFin_kron_mul] at hi
    exact hi
  | k + 1, hkn, L => by
    obtain ⟨w, hw, hwK⟩ := exists_indep_ker_of_eqs (k := k) (by omega) (fun r => L ⟨r.val, by omega⟩)
    let m := n - (k + 1)
    have hnk : n - k = m + 1 := by omega
    let w' : Fin (m + 1) → (Fin n → K) := fun i => w ⟨i.val, by omega⟩
    have hw' : LinIndep w' := by
      intro c hc i
      have h1 : ∀ j, sumFin (fun p : Fin (n - k) => CRing.mul (c ⟨p.val, by omega⟩) (w p j)) = CRing.zero := by
        intro j
        rw [← hc j, sumFin_cast' hnk.symm]
      exact hw (fun p => c ⟨p.val, by omega⟩) h1 ⟨i.val, by omega⟩
    let α : Fin (m + 1) → K := fun i => dotFin (L ⟨k, by omega⟩) (w' i)
    by_cases hall : ∀ i : Fin (m + 1), α i = CRing.zero
    · refine ⟨fun i => w' ⟨i.val, by omega⟩, ?_, ?_⟩
      · intro c hc i
        let c' : Fin (m + 1) → K := fun p => if hp : p.val < m then c ⟨p.val, hp⟩ else CRing.zero
        have hc' : ∀ j, sumFin (fun p : Fin (m + 1) => CRing.mul (c' p) (w' p j)) = CRing.zero := by
          intro j
          rw [sumFin_split_last']
          have hlast : c' ⟨m, by omega⟩ = CRing.zero := by simp [c']
          rw [hlast, CRing.zero_mul, CRing.add_zero]
          rw [← hc j]
          apply sumFin_congr; intro p
          simp [c', p.isLt]
        have h0 := hw' c' hc' ⟨i.val, by omega⟩
        have him : i.val < m := i.isLt
        simp only [c', him, ↓reduceDIte] at h0
        exact h0
      · intro r i
        by_cases hr : r.val < k
        · have hreq : r = ⟨(⟨r.val, hr⟩ : Fin k).val, by omega⟩ := Fin.ext rfl
          rw [hreq]; exact hwK ⟨r.val, hr⟩ ⟨i.val, by omega⟩
        · have hreq : r = ⟨k, by omega⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
          rw [hreq]; exact hall ⟨i.val, by omega⟩
    · have hex : ∃ i0 : Fin (m + 1), α i0 ≠ CRing.zero :=
        Classical.byContradiction fun h => hall fun i =>
          Classical.byContradiction fun hne => h ⟨i, hne⟩
      obtain ⟨i0, hi0⟩ := hex
      let coef : Fin m → K := fun i => CRing.mul (α (skipIdx i0 i)) (CField.inv (α i0))
      let v : Fin m → (Fin n → K) := fun i j =>
        CRing.sub (w' (skipIdx i0 i) j) (CRing.mul (coef i) (w' i0 j))
      refine ⟨v, ?_, ?_⟩
      · intro c hc i
        let c0 : K := CRing.neg (sumFin fun t : Fin m => CRing.mul (c t) (coef t))
        let c' : Fin (m + 1) → K := fun p =>
          if h1 : p.val < i0.val then c ⟨p.val, by omega⟩
          else if h2 : p.val = i0.val then c0
          else c ⟨p.val - 1, by omega⟩
        have hc'i0 : c' i0 = c0 := by simp [c']
        have hc'skip : ∀ t : Fin m, c' (skipIdx i0 t) = c t := by
          intro t
          by_cases ht : t.val < i0.val
          · simp [c', skipIdx, ht]
          · have hlt : ¬ (t.val + 1 < i0.val) := by omega
            have hne : ¬ (t.val + 1 = i0.val) := by omega
            simp [c', skipIdx, ht, hlt, hne]
        have hc' : ∀ j, sumFin (fun p : Fin (m + 1) => CRing.mul (c' p) (w' p j)) = CRing.zero := by
          intro j
          rw [sumFin_skipIdx i0, hc'i0]
          have hskip : (sumFin fun t : Fin m => CRing.mul (c' (skipIdx i0 t)) (w' (skipIdx i0 t) j)) =
                       (sumFin fun t : Fin m => CRing.mul (c t) (w' (skipIdx i0 t) j)) := by
            apply sumFin_congr; intro t; rw [hc'skip t]
          rw [hskip, ← hc j]
          have hvexp : (sumFin fun t : Fin m => CRing.mul (c t) (v t j)) =
                       CRing.add (sumFin fun t : Fin m => CRing.mul (c t) (w' (skipIdx i0 t) j))
                                 (CRing.mul c0 (w' i0 j)) := by
            dsimp only [v, c0]
            rw [CRing.neg_mul, sumFin_mul_right, sumFin_neg, ← sumFin_add]
            apply sumFin_congr; intro t
            unfold CRing.sub
            rw [CRing.left_distrib, CRing.mul_neg, ← CRing.mul_assoc]
          rw [hvexp, CRing.add_comm]
        have h0 := hw' c' hc' (skipIdx i0 i)
        rw [hc'skip i] at h0
        exact h0
      · intro r i
        have hdot : dotFin (L r) (v i) =
            CRing.sub (dotFin (L r) (w' (skipIdx i0 i))) (CRing.mul (coef i) (dotFin (L r) (w' i0))) := by
          dsimp [dotFin, v]
          unfold CRing.sub
          rw [sumFin_mul_left, sumFin_neg, ← sumFin_add]
          apply sumFin_congr; intro j
          rw [CRing.left_distrib, CRing.mul_neg]
          congr 2
          rw [← CRing.mul_assoc, CRing.mul_comm (L r j) (coef i), CRing.mul_assoc]
        rw [hdot]
        by_cases hr : r.val < k
        · have hreq : r = ⟨(⟨r.val, hr⟩ : Fin k).val, by omega⟩ := Fin.ext rfl
          rw [hreq]
          have h1 := hwK ⟨r.val, hr⟩ ⟨(skipIdx i0 i).val, by omega⟩
          have h2 := hwK ⟨r.val, hr⟩ ⟨i0.val, by omega⟩
          change CRing.sub (dotFin (L ⟨(⟨r.val, hr⟩ : Fin k).val, _⟩) (w ⟨(skipIdx i0 i).val, _⟩))
                           (CRing.mul (coef i) (dotFin (L ⟨(⟨r.val, hr⟩ : Fin k).val, _⟩) (w ⟨i0.val, _⟩))) = CRing.zero
          rw [h1, h2, CRing.mul_zero, CRing.sub_self]
        · have hreq : r = ⟨k, by omega⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
          rw [hreq]
          change CRing.sub (α (skipIdx i0 i)) (CRing.mul (CRing.mul (α (skipIdx i0 i)) (CField.inv (α i0))) (α i0)) = CRing.zero
          rw [CRing.mul_assoc, CField.inv_mul_cancel (α i0) hi0, CRing.mul_one, CRing.sub_self]

/-- Any `k < n` homogeneous linear equations in `n` variables have a nonzero solution. -/
theorem exists_nonzero_ker_of_lt {K : Type} [CField K] {n k : Nat} (hkn : k < n)
    (L : Fin k → (Fin n → K)) :
    ∃ v : Fin n → K, VecNonzero v ∧ ∀ r : Fin k, dotFin (L r) v = CRing.zero := by
  obtain ⟨vs, hind, hker⟩ := exists_indep_ker_of_eqs (by omega : k ≤ n) L
  let i0 : Fin (n - k) := ⟨0, by omega⟩
  refine ⟨vs i0, ?_, fun r => hker r i0⟩
  apply Classical.byContradiction
  intro hnz
  have hz : ∀ j : Fin n, vs i0 j = CRing.zero := fun j =>
    Classical.byContradiction fun hne => hnz ⟨j, hne⟩
  have h1 : ∀ j : Fin n, sumFin (fun i : Fin (n - k) => CRing.mul (kron i0 i) (vs i j)) = CRing.zero := by
    intro j; rw [sumFin_kron_mul, hz j]
  have h0 := hind (kron i0) h1 i0
  simp only [kron, ↓reduceIte] at h0
  exact CField.zero_ne_one h0.symm

/-- `LinIndep` of `n` vectors in `K^n` implies they span all of `K^n`. -/
theorem linIndep_span_all {K : Type} [CField K] {n : Nat} {v : Fin n → (Fin n → K)}
    (hv : LinIndep v) (w : Fin n → K) :
    ∃ c : Fin n → K, ∀ j : Fin n, sumFin (fun i => CRing.mul (c i) (v i j)) = w j := by
  let L : Fin n → (Fin (n + 1) → K) := fun j i =>
    if hi : i.val < n then v ⟨i.val, hi⟩ j else w j
  obtain ⟨u, hunz, huker⟩ := exists_nonzero_ker_of_lt (n := n + 1) (k := n) (by omega) L
  have hun : u ⟨n, by omega⟩ ≠ CRing.zero := by
    intro hz
    have h0 : ∀ i : Fin n, u ⟨i.val, by omega⟩ = CRing.zero := by
      apply hv (fun i => u ⟨i.val, by omega⟩)
      intro j
      have hj := huker j
      dsimp [dotFin] at hj
      rw [sumFin_split_last'] at hj
      have hlast : CRing.mul (L j ⟨n, by omega⟩) (u ⟨n, by omega⟩) = CRing.zero := by
        rw [hz, CRing.mul_zero]
      rw [hlast, CRing.add_zero] at hj
      rw [← hj]
      apply sumFin_congr; intro i
      simp [L, i.isLt, CRing.mul_comm]
    obtain ⟨p, hp⟩ := hunz
    by_cases hpn : p.val < n
    · exact hp (h0 ⟨p.val, hpn⟩)
    · have hp' : p = ⟨n, by omega⟩ := Fin.ext (by dsimp only; have := p.isLt; omega)
      rw [hp'] at hp; exact hp hz
  let s := CRing.neg (CField.inv (u ⟨n, by omega⟩))
  refine ⟨fun i => CRing.mul s (u ⟨i.val, by omega⟩), fun j => ?_⟩
  have hj := huker j
  dsimp [dotFin] at hj
  rw [sumFin_split_last'] at hj
  have h1 : sumFin (fun i : Fin n => CRing.mul (u ⟨i.val, by omega⟩) (v i j)) =
            CRing.neg (CRing.mul (u ⟨n, by omega⟩) (w j)) := by
    apply CRing.eq_neg_of_add_eq_zero
    rw [← hj]
    congr 1
    · apply sumFin_congr; intro i; simp [L, i.isLt, CRing.mul_comm]
    · simp [L, CRing.mul_comm]
  have h2 : sumFin (fun i : Fin n => CRing.mul (CRing.mul s (u ⟨i.val, by omega⟩)) (v i j)) =
            CRing.mul s (sumFin fun i : Fin n => CRing.mul (u ⟨i.val, by omega⟩) (v i j)) := by
    rw [sumFin_mul_left]; apply sumFin_congr; intro i; exact CRing.mul_assoc _ _ _
  rw [h2, h1]; dsimp [s]
  rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, ← CRing.mul_assoc,
      CField.inv_mul_cancel _ hun, CRing.one_mul]

/-- For square matrices over a field `K`, a left inverse is also a right inverse. -/
theorem left_inv_imp_right_inv {K : Type} [CField K] {n : Nat}
    {A B : Fin n → Fin n → K}
    (hAB : ∀ i j : Fin n, sumFin (fun k => CRing.mul (A i k) (B k j)) = kron i j) :
    ∀ i j : Fin n, sumFin (fun k => CRing.mul (B i k) (A k j)) = kron i j := by
  have hBcol : LinIndep (fun j k => B k j) := by
    intro c hc i
    have h1 : sumFin (fun k => CRing.mul (A i k) (sumFin fun j => CRing.mul (c j) (B k j))) = CRing.zero := by
      have hz : (fun k => CRing.mul (A i k) (sumFin fun j => CRing.mul (c j) (B k j))) = fun _ => CRing.zero := by
        funext k; rw [hc k, CRing.mul_zero]
      rw [hz, sumFin_zero]
    have h2 : sumFin (fun k => CRing.mul (A i k) (sumFin fun j => CRing.mul (c j) (B k j))) = c i := by
      have hexp : (fun k => CRing.mul (A i k) (sumFin fun j => CRing.mul (c j) (B k j))) =
                  (fun k => sumFin fun j => CRing.mul (CRing.mul (A i k) (B k j)) (c j)) := by
        funext k; rw [sumFin_mul_left]
        apply sumFin_congr; intro j
        rw [← CRing.mul_assoc, CRing.mul_comm (A i k) (c j), CRing.mul_assoc, CRing.mul_comm (c j)]
      rw [hexp, sumFin_swap]
      have h3 : (fun j => sumFin fun k => CRing.mul (CRing.mul (A i k) (B k j)) (c j)) =
                (fun j => CRing.mul (kron i j) (c j)) := by
        funext j; rw [← sumFin_mul_right, hAB i j]
      rw [h3, sumFin_kron_mul]
    rw [h2] at h1; exact h1
  have hExC : ∀ j : Fin n, ∃ cj : Fin n → K, ∀ i : Fin n, sumFin (fun k => CRing.mul (cj k) (B i k)) = kron i j :=
    fun j => linIndep_span_all hBcol (fun i => kron i j)
  let C : Fin n → Fin n → K := fun k j => Classical.choose (hExC j) k
  have hBC : ∀ i j : Fin n, sumFin (fun k => CRing.mul (B i k) (C k j)) = kron i j := by
    intro i j
    have h := Classical.choose_spec (hExC j) i
    rw [← h]; apply sumFin_congr; intro k; exact CRing.mul_comm _ _
  have hAC : ∀ i j : Fin n, A i j = C i j := by
    intro i j
    have h1 : sumFin (fun p => CRing.mul (A i p) (sumFin fun k => CRing.mul (B p k) (C k j))) =
              sumFin (fun k => CRing.mul (sumFin fun p => CRing.mul (A i p) (B p k)) (C k j)) := by
      have hl : (fun p => CRing.mul (A i p) (sumFin fun k => CRing.mul (B p k) (C k j))) =
                (fun p => sumFin fun k => CRing.mul (CRing.mul (A i p) (B p k)) (C k j)) := by
        funext p; rw [sumFin_mul_left]; apply sumFin_congr; intro k; exact (CRing.mul_assoc _ _ _).symm
      rw [hl, sumFin_swap]
      apply sumFin_congr; intro k; exact (sumFin_mul_right _ _).symm
    have hL : sumFin (fun p => CRing.mul (A i p) (sumFin fun k => CRing.mul (B p k) (C k j))) = A i j := by
      have hf : (fun p => CRing.mul (A i p) (sumFin fun k => CRing.mul (B p k) (C k j))) =
                (fun p => CRing.mul (kron j p) (A i p)) := by
        funext p; rw [hBC p j, CRing.mul_comm]; congr 1
        by_cases h : p = j
        · subst h; simp [kron]
        · have h' : j ≠ p := fun e => h e.symm
          simp [kron, h, h']
      rw [hf, sumFin_kron_mul]
    have hR : sumFin (fun k => CRing.mul (sumFin fun p => CRing.mul (A i p) (B p k)) (C k j)) = C i j := by
      have hf : (fun k => CRing.mul (sumFin fun p => CRing.mul (A i p) (B p k)) (C k j)) =
                (fun k => CRing.mul (kron i k) (C k j)) := by
        funext k; rw [hAB i k]
      rw [hf, sumFin_kron_mul]
    rw [hL, hR] at h1; exact h1
  intro i j
  rw [← hBC i j]; apply sumFin_congr; intro k; rw [hAC k j]

/-- An `n × n` matrix with `HasRankWitness X n` has a two-sided inverse `M` for `X^t`. -/
theorem square_transpose_inv_of_witness {K : Type} [CField K] {n : Nat}
    {X : Fin n → Fin n → K} (h : HasRankWitness X n) :
    ∃ M : Fin n → Fin n → K,
      (∀ i j : Fin n, sumFin (fun k => CRing.mul (X k i) (M k j)) = kron i j) ∧
      (∀ i j : Fin n, sumFin (fun k => CRing.mul (M i k) (X j k)) = kron i j) := by
  obtain ⟨U, V, huv⟩ := h
  let XV : Fin n → Fin n → K := fun a q => sumFin fun b => CRing.mul (X a b) (V b q)
  have hUXV : ∀ p q, sumFin (fun a => CRing.mul (U p a) (XV a q)) = kron p q := by
    intro p q; rw [← huv p q]; apply sumFin_congr; intro a
    dsimp [XV]; rw [sumFin_mul_left]; apply sumFin_congr; intro b; exact (CRing.mul_assoc _ _ _).symm
  have hXVU := left_inv_imp_right_inv hUXV
  let VU : Fin n → Fin n → K := fun b j => sumFin fun k => CRing.mul (V b k) (U k j)
  have hXVU' : ∀ i j, sumFin (fun b => CRing.mul (X i b) (VU b j)) = kron i j := by
    intro i j; rw [← hXVU i j]; dsimp [XV, VU]
    have h1 : (fun k => CRing.mul (sumFin fun b => CRing.mul (X i b) (V b k)) (U k j)) =
              (fun k => sumFin fun b => CRing.mul (X i b) (CRing.mul (V b k) (U k j))) := by
      funext k; rw [sumFin_mul_right]; apply sumFin_congr; intro b; exact CRing.mul_assoc _ _ _
    rw [h1, sumFin_swap]
    apply sumFin_congr; intro b; exact sumFin_mul_left (X i b) (fun k => CRing.mul (V b k) (U k j))
  let M : Fin n → Fin n → K := fun i j => VU j i
  have hMXt : ∀ i j, sumFin (fun k => CRing.mul (M i k) (X j k)) = kron i j := by
    intro i j
    have h1 := hXVU' j i
    have hk : kron (R := K) j i = kron i j := by
      by_cases hij : i = j
      · subst hij; simp [kron]
      · have hji : j ≠ i := fun e => hij e.symm
        simp [kron, hij, hji]
    rw [hk] at h1; rw [← h1]
    apply sumFin_congr; intro k; dsimp [M]; exact CRing.mul_comm _ _
  have hXtM : ∀ i j, sumFin (fun k => CRing.mul (X k i) (M k j)) = kron i j :=
    left_inv_imp_right_inv (A := M) (B := fun k j => X j k) hMXt
  exact ⟨M, hXtM, hMXt⟩

/-- `MatRankLE M k` implies `ker_R(M)` contains `n - k` linearly independent vectors. -/
theorem matRankLE_imp_indep_kerR {K : Type} [CField K] {m n k : Nat} (hkn : k ≤ n)
    {M : Fin m → Fin n → K} (h : MatRankLE M k) :
    ∃ B : Fin (n - k) → (Fin n → K), LinIndep B ∧
      ∀ t i, sumFin (fun j => CRing.mul (M i j) (B t j)) = CRing.zero := by
  obtain ⟨ts, hlen, hev⟩ := h
  let L : Fin k → (Fin n → K) := fun r => (ts[r.val]'(by omega)).b
  obtain ⟨B, hBind, hBker⟩ := exists_indep_ker_of_eqs hkn L
  refine ⟨B, hBind, fun t i => ?_⟩
  have hEq : (fun j : Fin n => CRing.mul (M i j) (B t j)) =
             (fun j : Fin n => CRing.mul (evalMatTerms ts i j) (B t j)) := by
    funext j; rw [hev i j]
  rw [hEq]
  have hSum : ∀ (ls : List (MatRank1 K m n)),
      (∀ t' ∈ ls, dotFin t'.b (B t) = CRing.zero) →
      sumFin (fun j : Fin n => CRing.mul (evalMatTerms ls i j) (B t j)) = CRing.zero := by
    intro ls; induction ls with
    | nil =>
      intro _; simp only [evalMatTerms]
      have hz : (fun j : Fin n => CRing.mul (CRing.zero : K) (B t j)) = fun _ => CRing.zero := by
        funext j; exact CRing.zero_mul _
      rw [hz, sumFin_zero]
    | cons x xs ih =>
      intro hmem
      simp only [evalMatTerms]
      have hsp : (fun j : Fin n => CRing.mul (CRing.add (CRing.mul (x.a i) (x.b j)) (evalMatTerms xs i j)) (B t j)) =
                 (fun j : Fin n => CRing.add (CRing.mul (x.a i) (CRing.mul (x.b j) (B t j)))
                                             (CRing.mul (evalMatTerms xs i j) (B t j))) := by
        funext j; rw [CRing.right_distrib, CRing.mul_assoc]
      rw [hsp, sumFin_add, ← sumFin_mul_left]
      have hx0 : dotFin x.b (B t) = CRing.zero := hmem x (by simp)
      dsimp [dotFin] at hx0
      rw [hx0, CRing.mul_zero, CRing.zero_add]
      exact ih (fun y hy => hmem y (by simp [hy]))
  apply hSum ts
  intro x hx
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
  exact hBker ⟨idx, by omega⟩ t

/-- `MatRankLE M k` implies `ker_L(M)` contains `m - k` linearly independent vectors. -/
theorem matRankLE_imp_indep_kerL {K : Type} [CField K] {m n k : Nat} (hkm : k ≤ m)
    {M : Fin m → Fin n → K} (h : MatRankLE M k) :
    ∃ A : Fin (m - k) → (Fin m → K), LinIndep A ∧
      ∀ t j, sumFin (fun i => CRing.mul (A t i) (M i j)) = CRing.zero := by
  have hT : MatRankLE (fun j i => M i j) k := by
    obtain ⟨ts, hlen, hev⟩ := h
    refine ⟨ts.map fun t => ⟨t.b, t.a⟩, by simp [hlen], fun j i => ?_⟩
    have hm : ∀ ls : List (MatRank1 K m n),
        evalMatTerms (ls.map fun t => ⟨t.b, t.a⟩) j i = evalMatTerms ls i j := by
      intro ls; induction ls with
      | nil => rfl
      | cons x xs ih => simp [evalMatTerms, ih, CRing.mul_comm (x.b j) (x.a i)]
    rw [hm ts, hev i j]
  obtain ⟨A, hAind, hAker⟩ := matRankLE_imp_indep_kerR hkm hT
  refine ⟨A, hAind, fun t j => ?_⟩
  rw [← hAker t j]; apply sumFin_congr; intro i; exact CRing.mul_comm _ _

/-- If two `6 × 6` matrices `M1, M2` both lie in the span of 4 rank-1 matrices `a_r ⊗ b_r`,
then `ker_R(M1) ∩ ker_R(M2)` and `ker_L(M1) ∩ ker_L(M2)` each contain 2 linearly independent vectors. -/
theorem pair_span4_indep_common_kers {K : Type} [CField K]
    {M1 M2 : Fin 6 → Fin 6 → K}
    (a b : Fin 4 → (Fin 6 → K)) (c1 c2 : Fin 4 → K)
    (h1 : ∀ i j, M1 i j = sumFin fun r : Fin 4 => CRing.mul (c1 r) (CRing.mul (a r i) (b r j)))
    (h2 : ∀ i j, M2 i j = sumFin fun r : Fin 4 => CRing.mul (c2 r) (CRing.mul (a r i) (b r j))) :
    (∃ B : Fin 2 → (Fin 6 → K), LinIndep B ∧
      (∀ t i, sumFin (fun j => CRing.mul (M1 i j) (B t j)) = CRing.zero) ∧
      (∀ t i, sumFin (fun j => CRing.mul (M2 i j) (B t j)) = CRing.zero)) ∧
    (∃ A : Fin 2 → (Fin 6 → K), LinIndep A ∧
      (∀ t j, sumFin (fun i => CRing.mul (A t i) (M1 i j)) = CRing.zero) ∧
      (∀ t j, sumFin (fun i => CRing.mul (A t i) (M2 i j)) = CRing.zero)) := by
  constructor
  · obtain ⟨B, hBind, hBker⟩ := exists_indep_ker_of_eqs (n := 6) (k := 4) (by decide) b
    refine ⟨B, hBind, ?_, ?_⟩
    · intro t i
      have hfn : (fun j => CRing.mul (M1 i j) (B t j)) =
                 (fun j => sumFin fun r : Fin 4 => CRing.mul (CRing.mul (c1 r) (a r i)) (CRing.mul (b r j) (B t j))) := by
        funext j; rw [h1 i j, sumFin_mul_right]
        apply sumFin_congr; intro r; rw [CRing.mul_assoc, CRing.mul_assoc, ← CRing.mul_assoc (c1 r)]
      rw [hfn, sumFin_swap]
      have hz : (fun r : Fin 4 => sumFin fun j => CRing.mul (CRing.mul (c1 r) (a r i)) (CRing.mul (b r j) (B t j))) =
                fun _ => CRing.zero := by
        funext r; rw [← sumFin_mul_left]
        have hk := hBker r t; dsimp [dotFin] at hk; rw [hk, CRing.mul_zero]
      rw [hz, sumFin_zero]
    · intro t i
      have hfn : (fun j => CRing.mul (M2 i j) (B t j)) =
                 (fun j => sumFin fun r : Fin 4 => CRing.mul (CRing.mul (c2 r) (a r i)) (CRing.mul (b r j) (B t j))) := by
        funext j; rw [h2 i j, sumFin_mul_right]
        apply sumFin_congr; intro r; rw [CRing.mul_assoc, CRing.mul_assoc, ← CRing.mul_assoc (c2 r)]
      rw [hfn, sumFin_swap]
      have hz : (fun r : Fin 4 => sumFin fun j => CRing.mul (CRing.mul (c2 r) (a r i)) (CRing.mul (b r j) (B t j))) =
                fun _ => CRing.zero := by
        funext r; rw [← sumFin_mul_left]
        have hk := hBker r t; dsimp [dotFin] at hk; rw [hk, CRing.mul_zero]
      rw [hz, sumFin_zero]
  · obtain ⟨A, hAind, hAker⟩ := exists_indep_ker_of_eqs (n := 6) (k := 4) (by decide) a
    refine ⟨A, hAind, ?_, ?_⟩
    · intro t j
      have hfn : (fun i => CRing.mul (A t i) (M1 i j)) =
                 (fun i => sumFin fun r : Fin 4 => CRing.mul (CRing.mul (c1 r) (b r j)) (CRing.mul (a r i) (A t i))) := by
        funext i; rw [h1 i j, sumFin_mul_left]
        apply sumFin_congr; intro r
        calc CRing.mul (A t i) (CRing.mul (c1 r) (CRing.mul (a r i) (b r j)))
            = CRing.mul (c1 r) (CRing.mul (A t i) (CRing.mul (a r i) (b r j))) := by
                rw [← CRing.mul_assoc, CRing.mul_comm (A t i) (c1 r), CRing.mul_assoc]
          _ = CRing.mul (CRing.mul (c1 r) (b r j)) (CRing.mul (a r i) (A t i)) := by
                rw [CRing.mul_comm (a r i) (b r j), ← CRing.mul_assoc (A t i) (b r j),
                    CRing.mul_comm (A t i) (b r j), CRing.mul_assoc (b r j),
                    ← CRing.mul_assoc (c1 r) (b r j), CRing.mul_comm (A t i) (a r i)]
      rw [hfn, sumFin_swap]
      have hz : (fun r : Fin 4 => sumFin fun i => CRing.mul (CRing.mul (c1 r) (b r j)) (CRing.mul (a r i) (A t i))) =
                fun _ => CRing.zero := by
        funext r; rw [← sumFin_mul_left]
        have hk := hAker r t; dsimp [dotFin] at hk; rw [hk, CRing.mul_zero]
      rw [hz, sumFin_zero]
    · intro t j
      have hfn : (fun i => CRing.mul (A t i) (M2 i j)) =
                 (fun i => sumFin fun r : Fin 4 => CRing.mul (CRing.mul (c2 r) (b r j)) (CRing.mul (a r i) (A t i))) := by
        funext i; rw [h2 i j, sumFin_mul_left]
        apply sumFin_congr; intro r
        calc CRing.mul (A t i) (CRing.mul (c2 r) (CRing.mul (a r i) (b r j)))
            = CRing.mul (c2 r) (CRing.mul (A t i) (CRing.mul (a r i) (b r j))) := by
                rw [← CRing.mul_assoc, CRing.mul_comm (A t i) (c2 r), CRing.mul_assoc]
          _ = CRing.mul (CRing.mul (c2 r) (b r j)) (CRing.mul (a r i) (A t i)) := by
                rw [CRing.mul_comm (a r i) (b r j), ← CRing.mul_assoc (A t i) (b r j),
                    CRing.mul_comm (A t i) (b r j), CRing.mul_assoc (b r j),
                    ← CRing.mul_assoc (c2 r) (b r j), CRing.mul_comm (A t i) (a r i)]
      rw [hfn, sumFin_swap]
      have hz : (fun r : Fin 4 => sumFin fun i => CRing.mul (CRing.mul (c2 r) (b r j)) (CRing.mul (a r i) (A t i))) =
                fun _ => CRing.zero := by
        funext r; rw [← sumFin_mul_left]
        have hk := hAker r t; dsimp [dotFin] at hk; rw [hk, CRing.mul_zero]
      rw [hz, sumFin_zero]

/-- Cross product in `K^3`: every vector orthogonal to two linearly independent vectors `p1, p2 ∈ K^3`
is a scalar multiple of `u = p1 × p2 ≠ 0`. -/
def cross3 {K : Type} [CRing K] (p1 p2 : Fin 3 → K) : Fin 3 → K := fun i =>
  match i.val with
  | 0 => CRing.sub (CRing.mul (p1 1) (p2 2)) (CRing.mul (p1 2) (p2 1))
  | 1 => CRing.sub (CRing.mul (p1 2) (p2 0)) (CRing.mul (p1 0) (p2 2))
  | _ => CRing.sub (CRing.mul (p1 0) (p2 1)) (CRing.mul (p1 1) (p2 0))

private theorem sumFin3_eq {K : Type} [CRing K] (f : Fin 3 → K) :
    sumFin f = CRing.add (f 0) (CRing.add (f 1) (f 2)) := by
  change CRing.add (f 0) (CRing.add (f 1) (CRing.add (f 2) CRing.zero)) = _
  rw [CRing.add_zero]

theorem perp_of_indep2_dim_le_1 {K : Type} [CField K] {p1 p2 : Fin 3 → K}
    (hind : LinIndep2 p1 p2) :
    ∃ u : Fin 3 → K, VecNonzero u ∧
      ∀ r : Fin 3 → K, dotFin r p1 = CRing.zero → dotFin r p2 = CRing.zero →
        ∃ lam : K, ∀ i : Fin 3, r i = CRing.mul lam (u i) := by
  let u := cross3 p1 p2
  have hunz : VecNonzero u := by
    apply Classical.byContradiction
    intro hz
    have h0 : CRing.mul (p1 1) (p2 2) = CRing.mul (p1 2) (p2 1) :=
      f_sub_eq_zero_iff.mp (Classical.byContradiction fun hne => hz ⟨0, hne⟩)
    have h1 : CRing.mul (p1 2) (p2 0) = CRing.mul (p1 0) (p2 2) :=
      f_sub_eq_zero_iff.mp (Classical.byContradiction fun hne => hz ⟨1, hne⟩)
    have h2 : CRing.mul (p1 0) (p2 1) = CRing.mul (p1 1) (p2 0) :=
      f_sub_eq_zero_iff.mp (Classical.byContradiction fun hne => hz ⟨2, hne⟩)
    have hp1nz : VecNonzero p1 := by
      apply Classical.byContradiction; intro h
      have h0' := hind CRing.one CRing.zero (fun j => by
        have hp : p1 j = CRing.zero := Classical.byContradiction fun hne => h ⟨j, hne⟩
        rw [hp, CRing.mul_zero, CRing.zero_mul, CRing.add_zero])
      exact CField.zero_ne_one h0'.1.symm
    obtain ⟨k, hk⟩ := hp1nz
    let lam := CRing.mul (p2 k) (CField.inv (p1 k))
    have hdep : ∀ j : Fin 3, CRing.add (CRing.mul lam (p1 j)) (CRing.mul (CRing.neg CRing.one) (p2 j)) = CRing.zero := by
      intro j
      have hcross : CRing.mul (p2 k) (p1 j) = CRing.mul (p1 k) (p2 j) := by
        rcases k with ⟨kv, hkv⟩; rcases j with ⟨jv, hjv⟩
        have hkv' : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
        have hjv' : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
        rcases hkv' with rfl | rfl | rfl <;> rcases hjv' with rfl | rfl | rfl
        · exact CRing.mul_comm _ _
        · exact (CRing.mul_comm _ _).trans h2.symm
        · exact (CRing.mul_comm _ _).trans h1
        · exact (CRing.mul_comm _ _).trans h2
        · exact CRing.mul_comm _ _
        · exact (CRing.mul_comm _ _).trans h0.symm
        · exact (CRing.mul_comm _ _).trans h1.symm
        · exact (CRing.mul_comm _ _).trans h0
        · exact CRing.mul_comm _ _
      have heq : CRing.mul lam (p1 j) = p2 j := by
        dsimp [lam]
        rw [CRing.mul_assoc, CRing.mul_comm (CField.inv (p1 k)) (p1 j), ← CRing.mul_assoc,
            hcross, CRing.mul_comm (p1 k) (p2 j), CRing.mul_assoc, CField.mul_inv_cancel _ hk, CRing.mul_one]
      rw [heq, CRing.neg_mul, CRing.one_mul, CRing.add_right_neg]
    have hcontra := (hind lam (CRing.neg CRing.one) hdep).2
    have h1z := congrArg CRing.neg hcontra
    rw [CRing.neg_neg, CRing.neg_zero] at h1z
    exact CField.zero_ne_one h1z.symm
  obtain ⟨k, huk⟩ := hunz
  refine ⟨u, ⟨k, huk⟩, fun r hr1 hr2 => ?_⟩
  -- Key Lagrange identity: for any `i, j : Fin 3`, `r i * u j = r j * u i`
  have hLagr : ∀ i j : Fin 3, CRing.mul (r i) (u j) = CRing.mul (r j) (u i) := by
    dsimp [dotFin] at hr1 hr2
    rw [sumFin3_eq] at hr1 hr2
    -- Helper: `(r a * p1 a + r b * p1 b + r c * p1 c) * p2 b - (r a * p2 a + r b * p2 b + r c * p2 c) * p1 b = 0`
    -- simplifies to `r a * (p1 a * p2 b - p1 b * p2 a) = r c * (p1 b * p2 c - p1 c * p2 b)`!
    have hPair : ∀ x0 x1 x2 y0 y1 y2 z0 z1 z2 : K,
        CRing.add (CRing.mul z0 x0) (CRing.add (CRing.mul z1 x1) (CRing.mul z2 x2)) = CRing.zero →
        CRing.add (CRing.mul z0 y0) (CRing.add (CRing.mul z1 y1) (CRing.mul z2 y2)) = CRing.zero →
        CRing.mul z0 (CRing.sub (CRing.mul x0 y1) (CRing.mul x1 y0)) =
        CRing.mul z2 (CRing.sub (CRing.mul x1 y2) (CRing.mul x2 y1)) := by
      intro x0 x1 x2 y0 y1 y2 z0 z1 z2 h1 h2
      have h1' : CRing.mul (CRing.add (CRing.mul z0 x0) (CRing.add (CRing.mul z1 x1) (CRing.mul z2 x2))) y1 = CRing.zero := by
        rw [h1, CRing.zero_mul]
      have h2' : CRing.mul (CRing.add (CRing.mul z0 y0) (CRing.add (CRing.mul z1 y1) (CRing.mul z2 y2))) x1 = CRing.zero := by
        rw [h2, CRing.zero_mul]
      have hdiff : CRing.sub (CRing.mul (CRing.add (CRing.mul z0 x0) (CRing.add (CRing.mul z1 x1) (CRing.mul z2 x2))) y1)
                             (CRing.mul (CRing.add (CRing.mul z0 y0) (CRing.add (CRing.mul z1 y1) (CRing.mul z2 y2))) x1) = CRing.zero := by
        rw [h1', h2', CRing.sub_self]
      rw [CRing.right_distrib, CRing.right_distrib, CRing.right_distrib, CRing.right_distrib] at hdiff
      -- Cancel the middle term `(z1 * x1) * y1 = (z1 * y1) * x1`
      have hmid : CRing.mul (CRing.mul z1 x1) y1 = CRing.mul (CRing.mul z1 y1) x1 := by
        rw [CRing.mul_assoc, CRing.mul_comm x1 y1, ← CRing.mul_assoc]
      have hsimp : ∀ a1 a2 b1 b2 m : K,
          CRing.sub (CRing.add a1 (CRing.add m b1)) (CRing.add a2 (CRing.add m b2)) =
          CRing.add (CRing.sub a1 a2) (CRing.sub b1 b2) := by
        intro a1 a2 b1 b2 m
        unfold CRing.sub
        rw [CRing.neg_add, CRing.neg_add]
        -- Rearrange `(a1 + (m + b1)) + (-a2 + (-m + -b2)) = (a1 + -a2) + (b1 + -b2)`
        have hstep1 : CRing.add (CRing.add a1 (CRing.add m b1)) (CRing.add (CRing.neg a2) (CRing.add (CRing.neg m) (CRing.neg b2))) =
                      CRing.add (CRing.add a1 (CRing.neg a2)) (CRing.add (CRing.add m b1) (CRing.add (CRing.neg m) (CRing.neg b2))) := by
          rw [CRing.add_assoc a1, ← CRing.add_assoc (CRing.add m b1),
              CRing.add_comm (CRing.add m b1) (CRing.neg a2), CRing.add_assoc (CRing.neg a2), ← CRing.add_assoc a1]
        rw [hstep1]; congr 1
        rw [CRing.add_assoc m, ← CRing.add_assoc b1 (CRing.neg m), CRing.add_comm b1 (CRing.neg m),
            CRing.add_assoc (CRing.neg m), ← CRing.add_assoc m (CRing.neg m), CRing.add_right_neg, CRing.zero_add]
      rw [hmid, hsimp] at hdiff
      have hsub1 : CRing.sub (CRing.mul (CRing.mul z0 x0) y1) (CRing.mul (CRing.mul z0 y0) x1) =
                   CRing.mul z0 (CRing.sub (CRing.mul x0 y1) (CRing.mul x1 y0)) := by
        unfold CRing.sub; rw [CRing.left_distrib, CRing.mul_neg, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_comm y0 x1]
      have hsub2 : CRing.sub (CRing.mul (CRing.mul z2 x2) y1) (CRing.mul (CRing.mul z2 y2) x1) =
                   CRing.neg (CRing.mul z2 (CRing.sub (CRing.mul x1 y2) (CRing.mul x2 y1))) := by
        unfold CRing.sub; rw [CRing.left_distrib, CRing.mul_neg, CRing.neg_add, CRing.neg_neg,
                              CRing.add_comm, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_comm y2 x1]
      rw [hsub1, hsub2] at hdiff
      exact f_sub_eq_zero_iff.mp hdiff
    have h02 : CRing.mul (r 0) (u 2) = CRing.mul (r 2) (u 0) :=
      hPair (p1 0) (p1 1) (p1 2) (p2 0) (p2 1) (p2 2) (r 0) (r 1) (r 2) hr1 hr2
    have h10 : CRing.mul (r 1) (u 0) = CRing.mul (r 0) (u 1) := by
      apply hPair (p1 1) (p1 2) (p1 0) (p2 1) (p2 2) (p2 0) (r 1) (r 2) (r 0)
      · rw [CRing.add_comm (CRing.mul (r 0) (p1 0)), CRing.add_assoc] at hr1; exact hr1
      · rw [CRing.add_comm (CRing.mul (r 0) (p2 0)), CRing.add_assoc] at hr2; exact hr2
    have h21 : CRing.mul (r 2) (u 1) = CRing.mul (r 1) (u 2) := by
      apply hPair (p1 2) (p1 0) (p1 1) (p2 2) (p2 0) (p2 1) (r 2) (r 0) (r 1)
      · rw [CRing.add_comm (CRing.mul (r 1) (p1 1)), ← CRing.add_assoc, CRing.add_comm _ (CRing.mul (r 2) (p1 2)), CRing.add_assoc] at hr1
        exact hr1
      · rw [CRing.add_comm (CRing.mul (r 1) (p2 1)), ← CRing.add_assoc, CRing.add_comm _ (CRing.mul (r 2) (p2 2)), CRing.add_assoc] at hr2
        exact hr2
    intro i j
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    have hjv : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    rcases hiv with rfl | rfl | rfl <;> rcases hjv with rfl | rfl | rfl
    · rfl
    · exact h10.symm
    · exact h02
    · exact h10
    · rfl
    · exact h21.symm
    · exact h02.symm
    · exact h21
    · rfl
  refine ⟨CRing.mul (r k) (CField.inv (u k)), fun i => ?_⟩
  have h1 := congrArg (fun z => CRing.mul z (CField.inv (u k))) (hLagr i k)
  rw [CRing.mul_assoc, CField.mul_inv_cancel (u k) huk, CRing.mul_one] at h1
  rw [h1, CRing.mul_assoc, CRing.mul_comm (u i) (CField.inv (u k)), ← CRing.mul_assoc]

/-! ## 2. Unified `3 × 3` Structured Matrix Spaces `Mat3(s)` and `N(s)` (`char ≠ 2`) -/

/-- Unpack a 6-vector `(a00, a01, a02, a11, a12, a22)` into a `3 × 3` matrix with lower sign `s ∈ {1, -1}`. -/
def unpack6 {K : Type} [CRing K] (s : K) (a : Fin 6 → K) : Fin 3 → Fin 3 → K := fun i j =>
  match i.val, j.val with
  | 0, 0 => a ⟨0, by decide⟩
  | 0, 1 => a ⟨1, by decide⟩
  | 0, 2 => a ⟨2, by decide⟩
  | 1, 0 => CRing.mul s (a ⟨1, by decide⟩)
  | 1, 1 => a ⟨3, by decide⟩
  | 1, 2 => a ⟨4, by decide⟩
  | 2, 0 => CRing.mul s (a ⟨2, by decide⟩)
  | 2, 1 => CRing.mul s (a ⟨4, by decide⟩)
  | _, _ => a ⟨5, by decide⟩

/-- Pack the 6 upper-triangular entries of a `3 × 3` matrix into `Fin 6 → K`. -/
def pack6 {K : Type} (A : Fin 3 → Fin 3 → K) : Fin 6 → K := fun idx =>
  match idx.val with
  | 0 => A 0 0
  | 1 => A 0 1
  | 2 => A 0 2
  | 3 => A 1 1
  | 4 => A 1 2
  | _ => A 2 2

/-- Structured matrix predicate: `A i j = s * A j i` for all `i ≠ j`. -/
def IsStruct {K : Type} [CRing K] (s : K) (A : Fin 3 → Fin 3 → K) : Prop :=
  ∀ i j : Fin 3, i ≠ j → A i j = CRing.mul s (A j i)

/-- Orthogonal complement `N(s)`: zero diagonal and `D i j + s * D j i = 0`. -/
def IsNullSpace {K : Type} [CRing K] (s : K) (D : Fin 3 → Fin 3 → K) : Prop :=
  (∀ i : Fin 3, D i i = CRing.zero) ∧
  (∀ i j : Fin 3, CRing.add (D i j) (CRing.mul s (D j i)) = CRing.zero)

private theorem unpack6_isStruct {K : Type} [CRing K] {s : K} (hs : CRing.mul s s = CRing.one)
    (a : Fin 6 → K) : IsStruct s (unpack6 s a) := by
  intro i j hne
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  have hjv : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
  rcases hiv with rfl | rfl | rfl <;> rcases hjv with rfl | rfl | rfl
  · exact absurd rfl hne
  · change a 1 = CRing.mul s (CRing.mul s (a 1)); rw [← CRing.mul_assoc, hs, CRing.one_mul]
  · change a 2 = CRing.mul s (CRing.mul s (a 2)); rw [← CRing.mul_assoc, hs, CRing.one_mul]
  · rfl
  · exact absurd rfl hne
  · change a 4 = CRing.mul s (CRing.mul s (a 4)); rw [← CRing.mul_assoc, hs, CRing.one_mul]
  · rfl
  · rfl
  · exact absurd rfl hne

private theorem unpack6_pack6 {K : Type} [CRing K] {s : K} {A : Fin 3 → Fin 3 → K}
    (hA : IsStruct s A) : ∀ i j : Fin 3, unpack6 s (pack6 A) i j = A i j := by
  intro i j
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  have hjv : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
  rcases hiv with rfl | rfl | rfl <;> rcases hjv with rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact (hA 1 0 (by decide)).symm
  · rfl
  · rfl
  · exact (hA 2 0 (by decide)).symm
  · exact (hA 2 1 (by decide)).symm
  · rfl

private theorem unpack6_zero_iff {K : Type} [CRing K] {s : K} {a : Fin 6 → K} :
    (∀ i j, unpack6 s a i j = CRing.zero) ↔ (∀ idx, a idx = CRing.zero) := by
  constructor
  · intro h idx
    rcases idx with ⟨iv, hi⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h 0 0
    · exact h 0 1
    · exact h 0 2
    · exact h 1 1
    · exact h 1 2
    · exact h 2 2
  · intro h i j
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    have hjv : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    rcases hiv with rfl | rfl | rfl <;> rcases hjv with rfl | rfl | rfl <;>
      simp [unpack6, h, CRing.mul_zero]

private theorem unpack6_linComb {K : Type} [CRing K] {m : Nat} (s : K)
    (c : Fin m → K) (a : Fin m → (Fin 6 → K)) (i j : Fin 3) :
    unpack6 s (fun idx => sumFin fun t => CRing.mul (c t) (a t idx)) i j =
    sumFin fun t => CRing.mul (c t) (unpack6 s (a t) i j) := by
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  have hjv : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
  rcases hiv with rfl | rfl | rfl <;> rcases hjv with rfl | rfl | rfl <;>
    (try rfl) <;>
    (change CRing.mul s (sumFin _) = _; rw [sumFin_mul_left]; apply sumFin_congr; intro t;
     change CRing.mul s (CRing.mul (c t) _) = CRing.mul (c t) (CRing.mul s _);
     rw [← CRing.mul_assoc, CRing.mul_comm s (c t), CRing.mul_assoc])

/-- Surjectivity of `B ↦ B v` for `B ∈ Mat3(s)` (`s^2 = 1`) and any `v ≠ 0`. -/
theorem eval_struct_surjective {K : Type} [CField K] {s : K} (hs : CRing.mul s s = CRing.one)
    {v : Fin 3 → K} (hv : VecNonzero v) (y : Fin 3 → K) :
    ∃ b : Fin 6 → K, ∀ i : Fin 3, sumFin (fun j => CRing.mul (unpack6 s b i j) (v j)) = y i := by
  obtain ⟨k, hvk⟩ := hv
  let iv := CField.inv (v k)
  let B : Fin 3 → Fin 3 → K := fun i j =>
    if i = k then
      if j = k then
        CRing.mul iv (CRing.sub (y k) (sumFin fun p : Fin 3 =>
          if p = k then CRing.zero else CRing.mul (CRing.mul s (CRing.mul (y p) iv)) (v p)))
      else CRing.mul s (CRing.mul (y j) iv)
    else
      if j = k then CRing.mul (y i) iv else CRing.zero
  have hBst : IsStruct s B := by
    intro i j hne
    dsimp [B]
    by_cases hik : i = k
    · have hjk : j ≠ k := fun h => hne (hik.trans h.symm)
      simp [hik, hjk]
    · by_cases hjk : j = k
      · simp only [hik, hjk, ↓reduceIte]
        rw [← CRing.mul_assoc, hs, CRing.one_mul]
      · simp [hik, hjk, CRing.mul_zero]
  refine ⟨pack6 B, fun i => ?_⟩
  have heq : (fun j => CRing.mul (unpack6 s (pack6 B) i j) (v j)) = (fun j => CRing.mul (B i j) (v j)) := by
    funext j; rw [unpack6_pack6 hBst i j]
  rw [heq]
  by_cases hik : i = k
  · subst hik
    have hsplit : (fun j : Fin 3 => CRing.mul (B i j) (v j)) =
                  (fun j : Fin 3 => CRing.add
                    (CRing.mul (kron i j) (CRing.mul (B i i) (v i)))
                    (if j = i then CRing.zero else CRing.mul (CRing.mul s (CRing.mul (y j) iv)) (v j))) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [kron, CRing.one_mul, CRing.add_zero]
      · have hij : i ≠ j := fun e => hji e.symm
        simp [B, hji, hij, kron, CRing.zero_mul, CRing.zero_add]
    rw [hsplit, sumFin_add, sumFin_kron_mul]
    dsimp [B]; simp only [↓reduceIte]
    rw [CRing.mul_comm iv, CRing.mul_assoc, CField.inv_mul_cancel (v i) hvk, CRing.mul_one, CRing.add_sub_cancel]
  · have hfn : (fun j : Fin 3 => CRing.mul (B i j) (v j)) =
               (fun j : Fin 3 => CRing.mul (kron k j) (CRing.mul (CRing.mul (y i) iv) (v j))) := by
      funext j
      by_cases hjk : j = k
      · subst hjk; simp [B, hik, kron, CRing.one_mul]
      · have hkj : k ≠ j := fun e => hjk e.symm
        simp [B, hik, hjk, hkj, kron, CRing.zero_mul]
    rw [hfn, sumFin_kron_mul, CRing.mul_assoc, CField.inv_mul_cancel (v k) hvk, CRing.mul_one]

/-- Rank-1 uniqueness in `Mat3(s)`: any two structured matrices of the form `r₁ ⊗ w^t`, `r₂ ⊗ w^t`
with fixed nonzero `w` are linearly dependent. -/
theorem rank1_struct_dep {K : Type} [CField K] {s : K} {w : Fin 3 → K} (hw : VecNonzero w)
    {b1 b2 : Fin 6 → K} {r1 r2 : Fin 3 → K}
    (h1 : ∀ i j, unpack6 s b1 i j = CRing.mul (r1 i) (w j))
    (h2 : ∀ i j, unpack6 s b2 i j = CRing.mul (r2 i) (w j))
    (hs : CRing.mul s s = CRing.one) :
    ∃ c1 c2 : K, (c1 ≠ CRing.zero ∨ c2 ≠ CRing.zero) ∧
      ∀ idx : Fin 6, CRing.add (CRing.mul c1 (b1 idx)) (CRing.mul c2 (b2 idx)) = CRing.zero := by
  obtain ⟨k, hwk⟩ := hw
  have hDet : ∀ (b : Fin 6 → K) (r : Fin 3 → K),
      (∀ i j, unpack6 s b i j = CRing.mul (r i) (w j)) →
      ∀ i : Fin 3, r i = CRing.mul (r k) (if i = k then CRing.one else CRing.mul s (CRing.mul (w i) (CField.inv (w k)))) := by
    intro b r hr i
    by_cases hik : i = k
    · subst hik; simp [CRing.mul_one]
    · simp only [hik, ↓reduceIte]
      have hst := unpack6_isStruct hs b i k hik
      rw [hr i k, hr k i] at hst
      have hmul := congrArg (fun z => CRing.mul z (CField.inv (w k))) hst
      rw [CRing.mul_assoc (r i), CField.mul_inv_cancel (w k) hwk, CRing.mul_one] at hmul
      rw [hmul, ← CRing.mul_assoc s (r k) (w i), CRing.mul_comm s (r k),
          CRing.mul_assoc (r k) s (w i), CRing.mul_assoc (r k), CRing.mul_assoc s]
  by_cases hr1k : r1 k = CRing.zero
  · refine ⟨CRing.one, CRing.zero, Or.inl CField.zero_ne_one.symm, fun idx => ?_⟩
    rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero]
    exact (unpack6_zero_iff (s := s)).mp (fun i j => by
      rw [h1 i j, hDet b1 r1 h1 i, hr1k, CRing.zero_mul, CRing.zero_mul]) idx
  · refine ⟨r2 k, CRing.neg (r1 k), Or.inr (fun h => hr1k (by have := congrArg CRing.neg h; rw [CRing.neg_neg, CRing.neg_zero] at this; exact this)), fun idx => ?_⟩
    have hMat : ∀ i j : Fin 3,
        unpack6 s (fun p => CRing.add (CRing.mul (r2 k) (b1 p)) (CRing.mul (CRing.neg (r1 k)) (b2 p))) i j = CRing.zero := by
      intro i j
      have hlin := unpack6_linComb s (fun t : Fin 2 => if t = 0 then r2 k else CRing.neg (r1 k))
        (fun t : Fin 2 => if t = 0 then b1 else b2) i j
      have hsum2 : ∀ (f : Fin 2 → K), sumFin f = CRing.add (f 0) (f 1) := fun f => by
        change CRing.add (f 0) (CRing.add (f 1) CRing.zero) = _; rw [CRing.add_zero]
      have harg : (fun p => CRing.add (CRing.mul (r2 k) (b1 p)) (CRing.mul (CRing.neg (r1 k)) (b2 p))) =
                  (fun p => sumFin fun t : Fin 2 => CRing.mul (if t = 0 then r2 k else CRing.neg (r1 k)) ((if t = 0 then b1 else b2) p)) := by
        funext p; rw [hsum2]; rfl
      rw [harg, hlin, hsum2]
      change CRing.add (CRing.mul (r2 k) (unpack6 s b1 i j)) (CRing.mul (CRing.neg (r1 k)) (unpack6 s b2 i j)) = CRing.zero
      rw [h1 i j, h2 i j, hDet b1 r1 h1 i, hDet b2 r2 h2 i]
      rw [CRing.neg_mul, ← CRing.mul_assoc, ← CRing.mul_assoc, ← CRing.mul_assoc, ← CRing.mul_assoc,
          CRing.mul_comm (r2 k) (r1 k), ← CRing.mul_assoc (r1 k) (r2 k), CRing.add_right_neg]
    exact (unpack6_zero_iff (s := s)).mp hMat idx

/-- Dimension of `{D ∈ N(s) : D w = 0}` is at most 1 for any nonzero `w ∈ K^3`. -/
theorem nullSpace_ker_dep {K : Type} [CField K] {s : K} (hs : CRing.mul s s = CRing.one)
    {w : Fin 3 → K} (hw : VecNonzero w)
    {D1 D2 : Fin 3 → Fin 3 → K}
    (hN1 : IsNullSpace s D1) (hN2 : IsNullSpace s D2)
    (hw1 : ∀ i, sumFin (fun j => CRing.mul (D1 i j) (w j)) = CRing.zero)
    (hw2 : ∀ i, sumFin (fun j => CRing.mul (D2 i j) (w j)) = CRing.zero) :
    ∃ c1 c2 : K, (c1 ≠ CRing.zero ∨ c2 ≠ CRing.zero) ∧
      ∀ i j, CRing.add (CRing.mul c1 (D1 i j)) (CRing.mul c2 (D2 i j)) = CRing.zero := by
  -- Helper: a matrix in `N(s)` is determined by `(D 0 1, D 0 2, D 1 2)`
  have hLower : ∀ (D : Fin 3 → Fin 3 → K), IsNullSpace s D →
      D 1 0 = CRing.neg (CRing.mul s (D 0 1)) ∧
      D 2 0 = CRing.neg (CRing.mul s (D 0 2)) ∧
      D 2 1 = CRing.neg (CRing.mul s (D 1 2)) := by
    intro D hD
    refine ⟨?_, ?_, ?_⟩
    · exact CRing.eq_neg_of_add_eq_zero (hD.2 1 0)
    · exact CRing.eq_neg_of_add_eq_zero (hD.2 2 0)
    · exact CRing.eq_neg_of_add_eq_zero (hD.2 2 1)
  -- Helper: if `D ∈ N(s)` and `D w = 0`, extract equations for `x = D 0 1, y = D 0 2, z = D 1 2`
  have hEqs : ∀ (D : Fin 3 → Fin 3 → K), IsNullSpace s D →
      (∀ i, sumFin (fun j => CRing.mul (D i j) (w j)) = CRing.zero) →
      CRing.add (CRing.mul (D 0 1) (w 1)) (CRing.mul (D 0 2) (w 2)) = CRing.zero ∧
      CRing.add (CRing.neg (CRing.mul (CRing.mul s (D 0 1)) (w 0))) (CRing.mul (D 1 2) (w 2)) = CRing.zero ∧
      CRing.add (CRing.neg (CRing.mul (CRing.mul s (D 0 2)) (w 0))) (CRing.neg (CRing.mul (CRing.mul s (D 1 2)) (w 1))) = CRing.zero := by
    intro D hD hDw
    obtain ⟨h10, h20, h21⟩ := hLower D hD
    have e0 := hDw 0; rw [sumFin3_eq, hD.1 0, CRing.zero_mul, CRing.zero_add] at e0
    have e1 := hDw 1; rw [sumFin3_eq, hD.1 1, CRing.zero_mul, CRing.zero_add, h10, CRing.neg_mul] at e1
    have e2 := hDw 2; rw [sumFin3_eq, hD.1 2, CRing.zero_mul, CRing.add_zero, h20, h21, CRing.neg_mul, CRing.neg_mul] at e2
    exact ⟨e0, e1, e2⟩
  -- Reduce checking `c1 * D1 + c2 * D2 = 0` everywhere to checking `(0,1), (0,2), (1,2)`
  have hCheck3 : ∀ (c1 c2 : K),
      CRing.add (CRing.mul c1 (D1 0 1)) (CRing.mul c2 (D2 0 1)) = CRing.zero →
      CRing.add (CRing.mul c1 (D1 0 2)) (CRing.mul c2 (D2 0 2)) = CRing.zero →
      CRing.add (CRing.mul c1 (D1 1 2)) (CRing.mul c2 (D2 1 2)) = CRing.zero →
      ∀ i j : Fin 3, CRing.add (CRing.mul c1 (D1 i j)) (CRing.mul c2 (D2 i j)) = CRing.zero := by
    intro c1 c2 h01 h02 h12 i j
    obtain ⟨a10, a20, a21⟩ := hLower D1 hN1
    obtain ⟨b10, b20, b21⟩ := hLower D2 hN2
    have hnegS : ∀ u v : K, CRing.add (CRing.mul c1 u) (CRing.mul c2 v) = CRing.zero →
        CRing.add (CRing.mul c1 (CRing.neg (CRing.mul s u))) (CRing.mul c2 (CRing.neg (CRing.mul s v))) = CRing.zero := by
      intro u v huv
      rw [CRing.mul_neg, CRing.mul_neg, ← CRing.mul_assoc, CRing.mul_comm c1 s, CRing.mul_assoc,
          ← CRing.mul_assoc c2 s, CRing.mul_comm c2 s, CRing.mul_assoc, ← CRing.neg_add,
          ← CRing.left_distrib, huv, CRing.mul_zero, CRing.neg_zero]
    revert i j
    refine fin3_cases ?_ ?_ ?_
    · refine fin3_cases ?_ ?_ ?_
      · rw [hN1.1 0, hN2.1 0, CRing.mul_zero, CRing.mul_zero, CRing.add_zero]
      · exact h01
      · exact h02
    · refine fin3_cases ?_ ?_ ?_
      · rw [a10, b10]; exact hnegS _ _ h01
      · rw [hN1.1 1, hN2.1 1, CRing.mul_zero, CRing.mul_zero, CRing.add_zero]
      · exact h12
    · refine fin3_cases ?_ ?_ ?_
      · rw [a20, b20]; exact hnegS _ _ h02
      · rw [a21, b21]; exact hnegS _ _ h12
      · rw [hN1.1 2, hN2.1 2, CRing.mul_zero, CRing.mul_zero, CRing.add_zero]
  obtain ⟨e10, e11, e12⟩ := hEqs D1 hN1 hw1
  obtain ⟨e20, e21, e22⟩ := hEqs D2 hN2 hw2
  -- Case split on which coordinate of `w` is nonzero!
  by_cases hw2z : w 2 ≠ CRing.zero
  · -- `w 2 ≠ 0`: both `D 0 2` and `D 1 2` are fixed multiples of `D 0 1`
    have hrel : ∀ (D : Fin 3 → Fin 3 → K),
        CRing.add (CRing.mul (D 0 1) (w 1)) (CRing.mul (D 0 2) (w 2)) = CRing.zero →
        CRing.add (CRing.neg (CRing.mul (CRing.mul s (D 0 1)) (w 0))) (CRing.mul (D 1 2) (w 2)) = CRing.zero →
        D 0 2 = CRing.mul (D 0 1) (CRing.neg (CRing.mul (w 1) (CField.inv (w 2)))) ∧
        D 1 2 = CRing.mul (D 0 1) (CRing.mul s (CRing.mul (w 0) (CField.inv (w 2)))) := by
      intro D ha hb
      constructor
      · have ha' : CRing.add (CRing.mul (D 0 2) (w 2)) (CRing.mul (D 0 1) (w 1)) = CRing.zero := by
          rw [CRing.add_comm]; exact ha
        have h1 := CRing.eq_neg_of_add_eq_zero ha'
        have h2 := congrArg (fun z => CRing.mul z (CField.inv (w 2))) h1
        rw [CRing.mul_assoc, CField.mul_inv_cancel (w 2) hw2z, CRing.mul_one, CRing.neg_mul,
            CRing.mul_assoc, ← CRing.mul_neg] at h2
        exact h2
      · have hb' : CRing.add (CRing.mul (D 1 2) (w 2)) (CRing.neg (CRing.mul (CRing.mul s (D 0 1)) (w 0))) = CRing.zero := by
          rw [CRing.add_comm]; exact hb
        have h1 := CRing.eq_neg_of_add_eq_zero hb'
        rw [CRing.neg_neg] at h1
        have h2 := congrArg (fun z => CRing.mul z (CField.inv (w 2))) h1
        rw [CRing.mul_assoc, CField.mul_inv_cancel (w 2) hw2z, CRing.mul_one] at h2
        rw [h2, CRing.mul_comm s (D 0 1), CRing.mul_assoc (D 0 1), CRing.mul_assoc (D 0 1), CRing.mul_assoc s]
    obtain ⟨r1a, r1b⟩ := hrel D1 e10 e11
    obtain ⟨r2a, r2b⟩ := hrel D2 e20 e21
    by_cases h1x : D1 0 1 = CRing.zero
    · refine ⟨CRing.one, CRing.zero, Or.inl CField.zero_ne_one.symm, hCheck3 _ _ ?_ ?_ ?_⟩
      · rw [h1x, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
      · rw [r1a, h1x, CRing.zero_mul, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
      · rw [r1b, h1x, CRing.zero_mul, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
    · refine ⟨D2 0 1, CRing.neg (D1 0 1), Or.inr (fun h => h1x (by have := congrArg CRing.neg h; rw [CRing.neg_neg, CRing.neg_zero] at this; exact this)),
        hCheck3 _ _ ?_ ?_ ?_⟩
      · rw [CRing.neg_mul, CRing.mul_comm (D2 0 1) (D1 0 1), CRing.add_right_neg]
      · rw [r1a, r2a, CRing.neg_mul, ← CRing.mul_assoc, ← CRing.mul_assoc, CRing.mul_comm (D2 0 1) (D1 0 1), CRing.add_right_neg]
      · rw [r1b, r2b, CRing.neg_mul, ← CRing.mul_assoc (D2 0 1) (D1 0 1), CRing.mul_comm (D2 0 1) (D1 0 1),
            ← CRing.mul_assoc (D1 0 1) (D2 0 1), CRing.add_right_neg]
  · have hw20 : w 2 = CRing.zero := Classical.byContradiction hw2z
    by_cases hw1z : w 1 ≠ CRing.zero
    · -- `w 2 = 0, w 1 ≠ 0`: `D 0 1 = 0`, and `D 1 2` is a fixed multiple of `D 0 2`
      have hrel : ∀ (D : Fin 3 → Fin 3 → K),
          CRing.add (CRing.mul (D 0 1) (w 1)) (CRing.mul (D 0 2) (w 2)) = CRing.zero →
          CRing.add (CRing.neg (CRing.mul (CRing.mul s (D 0 2)) (w 0))) (CRing.neg (CRing.mul (CRing.mul s (D 1 2)) (w 1))) = CRing.zero →
          D 0 1 = CRing.zero ∧
          D 1 2 = CRing.mul (D 0 2) (CRing.neg (CRing.mul (w 0) (CField.inv (w 1)))) := by
        intro D ha hc
        rw [hw20, CRing.mul_zero, CRing.add_zero] at ha
        refine ⟨(f_mul_eq_zero_iff.mp ha).resolve_right hw1z, ?_⟩
        have hc' : CRing.add (CRing.neg (CRing.mul (CRing.mul s (D 1 2)) (w 1))) (CRing.neg (CRing.mul (CRing.mul s (D 0 2)) (w 0))) = CRing.zero := by
          rw [CRing.add_comm]; exact hc
        have h1 := CRing.eq_neg_of_add_eq_zero hc'
        have h2 := congrArg CRing.neg h1
        rw [CRing.neg_neg, CRing.neg_neg] at h2
        have h3 := congrArg (fun z => CRing.mul s (CRing.mul z (CField.inv (w 1)))) h2
        rw [CRing.mul_assoc (CRing.mul s (D 1 2)), CField.mul_inv_cancel (w 1) hw1z, CRing.mul_one,
            ← CRing.mul_assoc s s (D 1 2), hs, CRing.one_mul] at h3
        rw [h3, CRing.neg_mul, CRing.mul_neg, CRing.mul_assoc (CRing.mul s (D 0 2)),
            ← CRing.mul_assoc s (CRing.mul s (D 0 2)), ← CRing.mul_assoc s s (D 0 2),
            hs, CRing.one_mul, ← CRing.mul_neg]
      obtain ⟨r1a, r1b⟩ := hrel D1 e10 e12
      obtain ⟨r2a, r2b⟩ := hrel D2 e20 e22
      by_cases h1y : D1 0 2 = CRing.zero
      · refine ⟨CRing.one, CRing.zero, Or.inl CField.zero_ne_one.symm, hCheck3 _ _ ?_ ?_ ?_⟩
        · rw [r1a, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
        · rw [h1y, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
        · rw [r1b, h1y, CRing.zero_mul, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
      · refine ⟨D2 0 2, CRing.neg (D1 0 2), Or.inr (fun h => h1y (by have := congrArg CRing.neg h; rw [CRing.neg_neg, CRing.neg_zero] at this; exact this)),
          hCheck3 _ _ ?_ ?_ ?_⟩
        · rw [r1a, r2a, CRing.mul_zero, CRing.mul_zero, CRing.add_zero]
        · rw [CRing.neg_mul, CRing.mul_comm (D2 0 2) (D1 0 2), CRing.add_right_neg]
        · rw [r1b, r2b, CRing.neg_mul, ← CRing.mul_assoc, ← CRing.mul_assoc, CRing.mul_comm (D2 0 2) (D1 0 2), CRing.add_right_neg]
    · have hw10 : w 1 = CRing.zero := Classical.byContradiction hw1z
      have hw0z : w 0 ≠ CRing.zero := by
        obtain ⟨k, hwk⟩ := hw
        rcases k with ⟨kv, hk⟩
        have : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact hwk
        · exact absurd hw10 hwk
        · exact absurd hw20 hwk
      have hsne : s ≠ CRing.zero := fun h => by rw [h, CRing.zero_mul] at hs; exact CField.zero_ne_one hs
      -- `w 1 = w 2 = 0, w 0 ≠ 0`: `D 0 1 = 0` and `D 0 2 = 0`, only `D 1 2` survives!
      have hkill : ∀ (D : Fin 3 → Fin 3 → K),
          CRing.add (CRing.neg (CRing.mul (CRing.mul s (D 0 1)) (w 0))) (CRing.mul (D 1 2) (w 2)) = CRing.zero →
          CRing.add (CRing.neg (CRing.mul (CRing.mul s (D 0 2)) (w 0))) (CRing.neg (CRing.mul (CRing.mul s (D 1 2)) (w 1))) = CRing.zero →
          D 0 1 = CRing.zero ∧ D 0 2 = CRing.zero := by
        intro D hb hc
        rw [hw20, CRing.mul_zero, CRing.add_zero] at hb
        rw [hw10, CRing.mul_zero, CRing.neg_zero, CRing.add_zero] at hc
        have hb' := congrArg CRing.neg hb; rw [CRing.neg_neg, CRing.neg_zero] at hb'
        have hc' := congrArg CRing.neg hc; rw [CRing.neg_neg, CRing.neg_zero] at hc'
        exact ⟨(f_mul_eq_zero_iff.mp ((f_mul_eq_zero_iff.mp hb').resolve_right hw0z)).resolve_left hsne,
               (f_mul_eq_zero_iff.mp ((f_mul_eq_zero_iff.mp hc').resolve_right hw0z)).resolve_left hsne⟩
      obtain ⟨r1a, r1b⟩ := hkill D1 e11 e12
      obtain ⟨r2a, r2b⟩ := hkill D2 e21 e22
      by_cases h1z : D1 1 2 = CRing.zero
      · refine ⟨CRing.one, CRing.zero, Or.inl CField.zero_ne_one.symm, hCheck3 _ _ ?_ ?_ ?_⟩
        · rw [r1a, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
        · rw [r1b, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
        · rw [h1z, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
      · refine ⟨D2 1 2, CRing.neg (D1 1 2), Or.inr (fun h => h1z (by have := congrArg CRing.neg h; rw [CRing.neg_neg, CRing.neg_zero] at this; exact this)),
          hCheck3 _ _ ?_ ?_ ?_⟩
        · rw [r1a, r2a, CRing.mul_zero, CRing.mul_zero, CRing.add_zero]
        · rw [r1b, r2b, CRing.mul_zero, CRing.mul_zero, CRing.add_zero]
        · rw [CRing.neg_mul, CRing.mul_comm (D2 1 2) (D1 1 2), CRing.add_right_neg]

/-! ## 3. Unified Slice Matrix `sliceMat sa sb X`, Rank Classification & Pair Exclusion (`char ≠ 2`) -/

/-- The `6 × 6` bilinear slice `C_X(A, B) = tr(X^t A B)` for `A ∈ Mat3(sa), B ∈ Mat3(sb)`. -/
def sliceMat {K : Type} [CRing K] (sa sb : K) (X : Fin 3 → Fin 3 → K) : Fin 6 → Fin 6 → K :=
  fun α β =>
    sumFin fun i : Fin 3 => sumFin fun j : Fin 3 => sumFin fun k : Fin 3 =>
      CRing.mul (X i k) (CRing.mul (unpack6 sa (kron α) i j) (unpack6 sb (kron β) j k))

/-- Bilinear pairing identity: `a^t (sliceMat sa sb X) b = tr(X^t (unpack6 sa a) (unpack6 sb b))`. -/
private theorem sliceMat_bilinear {K : Type} [CRing K] (sa sb : K) (X : Fin 3 → Fin 3 → K)
    (a b : Fin 6 → K) :
    sumFin (fun α : Fin 6 => sumFin fun β : Fin 6 =>
      CRing.mul (a α) (CRing.mul (sliceMat sa sb X α β) (b β))) =
    sumFin fun i : Fin 3 => sumFin fun j : Fin 3 => sumFin fun k : Fin 3 =>
      CRing.mul (X i k) (CRing.mul (unpack6 sa a i j) (unpack6 sb b j k)) := by
  have hunpack : ∀ (s : K) (v : Fin 6 → K) (p q : Fin 3),
      unpack6 s v p q = sumFin fun γ : Fin 6 => CRing.mul (v γ) (unpack6 s (kron γ) p q) := by
    intro s v p q
    have h1 := unpack6_linComb s v (fun γ => kron γ) p q
    rw [← h1]
    congr 1; funext idx
    have hk : (fun γ : Fin 6 => CRing.mul (v γ) (kron (R := K) γ idx)) =
              (fun γ : Fin 6 => CRing.mul (kron (R := K) idx γ) (v γ)) := by
      funext γ; rw [CRing.mul_comm]; congr 1
      by_cases h : γ = idx
      · subst h; simp [kron]
      · have h' : idx ≠ γ := fun e => h e.symm
        simp [kron, h, h']
    rw [hk, sumFin_kron_mul]
  -- Expand RHS using `hunpack` and swap sums to match LHS
  have hR : (sumFin fun i : Fin 3 => sumFin fun j : Fin 3 => sumFin fun k : Fin 3 =>
      CRing.mul (X i k) (CRing.mul (unpack6 sa a i j) (unpack6 sb b j k))) =
      (sumFin fun i : Fin 3 => sumFin fun j : Fin 3 => sumFin fun k : Fin 3 =>
        sumFin fun α : Fin 6 => sumFin fun β : Fin 6 =>
          CRing.mul (CRing.mul (a α) (b β))
            (CRing.mul (X i k) (CRing.mul (unpack6 sa (kron α) i j) (unpack6 sb (kron β) j k)))) := by
    apply sumFin_congr; intro i; apply sumFin_congr; intro j; apply sumFin_congr; intro k
    rw [hunpack sa a i j, hunpack sb b j k, sumFin_mul_right, sumFin_mul_left]
    apply sumFin_congr; intro α
    rw [sumFin_mul_left, sumFin_mul_left]
    apply sumFin_congr; intro β
    calc CRing.mul (X i k) (CRing.mul (CRing.mul (a α) (unpack6 sa (kron α) i j)) (CRing.mul (b β) (unpack6 sb (kron β) j k)))
        = CRing.mul (X i k) (CRing.mul (CRing.mul (a α) (b β)) (CRing.mul (unpack6 sa (kron α) i j) (unpack6 sb (kron β) j k))) := by
            congr 1
            rw [CRing.mul_assoc (a α), ← CRing.mul_assoc (unpack6 sa (kron α) i j) (b β),
                CRing.mul_comm (unpack6 sa (kron α) i j) (b β), CRing.mul_assoc (b β), ← CRing.mul_assoc (a α)]
      _ = CRing.mul (CRing.mul (a α) (b β)) (CRing.mul (X i k) (CRing.mul (unpack6 sa (kron α) i j) (unpack6 sb (kron β) j k))) := by
            rw [← CRing.mul_assoc, CRing.mul_comm (X i k), CRing.mul_assoc]
  rw [hR]
  -- Pull `α, β` to the outside by swapping sums
  have hSwap1 : ∀ (f : Fin 3 → Fin 3 → Fin 3 → Fin 6 → Fin 6 → K),
      (sumFin fun i => sumFin fun j => sumFin fun k => sumFin fun α => sumFin fun β => f i j k α β) =
      (sumFin fun α => sumFin fun β => sumFin fun i => sumFin fun j => sumFin fun k => f i j k α β) := by
    intro f
    have s1 : (sumFin fun i => sumFin fun j => sumFin fun k => sumFin fun α => sumFin fun β => f i j k α β) =
              (sumFin fun i => sumFin fun j => sumFin fun α => sumFin fun k => sumFin fun β => f i j k α β) := by
      apply sumFin_congr; intro i; apply sumFin_congr; intro j; exact sumFin_swap _
    have s2 : (sumFin fun i => sumFin fun j => sumFin fun α => sumFin fun k => sumFin fun β => f i j k α β) =
              (sumFin fun i => sumFin fun α => sumFin fun j => sumFin fun k => sumFin fun β => f i j k α β) := by
      apply sumFin_congr; intro i; exact sumFin_swap _
    have s3 : (sumFin fun i => sumFin fun α => sumFin fun j => sumFin fun k => sumFin fun β => f i j k α β) =
              (sumFin fun α => sumFin fun i => sumFin fun j => sumFin fun k => sumFin fun β => f i j k α β) :=
      sumFin_swap _
    have s4 : (sumFin fun α => sumFin fun i => sumFin fun j => sumFin fun k => sumFin fun β => f i j k α β) =
              (sumFin fun α => sumFin fun i => sumFin fun j => sumFin fun β => sumFin fun k => f i j k α β) := by
      apply sumFin_congr; intro α; apply sumFin_congr; intro i; apply sumFin_congr; intro j; exact sumFin_swap _
    have s5 : (sumFin fun α => sumFin fun i => sumFin fun j => sumFin fun β => sumFin fun k => f i j k α β) =
              (sumFin fun α => sumFin fun i => sumFin fun β => sumFin fun j => sumFin fun k => f i j k α β) := by
      apply sumFin_congr; intro α; apply sumFin_congr; intro i; exact sumFin_swap _
    have s6 : (sumFin fun α => sumFin fun i => sumFin fun β => sumFin fun j => sumFin fun k => f i j k α β) =
              (sumFin fun α => sumFin fun β => sumFin fun i => sumFin fun j => sumFin fun k => f i j k α β) := by
      apply sumFin_congr; intro α; exact sumFin_swap _
    rw [s1, s2, s3, s4, s5, s6]
  rw [hSwap1]
  apply sumFin_congr; intro α; apply sumFin_congr; intro β
  dsimp [sliceMat]
  have hpull : ∀ i : Fin 3,
      (sumFin fun j : Fin 3 => sumFin fun k : Fin 3 =>
        CRing.mul (CRing.mul (a α) (b β))
          (CRing.mul (X i k) (CRing.mul (unpack6 sa (kron α) i j) (unpack6 sb (kron β) j k)))) =
      CRing.mul (CRing.mul (a α) (b β))
        (sumFin fun j : Fin 3 => sumFin fun k : Fin 3 =>
          CRing.mul (X i k) (CRing.mul (unpack6 sa (kron α) i j) (unpack6 sb (kron β) j k))) := by
    intro i; rw [sumFin_mul_left]; apply sumFin_congr; intro j; exact (sumFin_mul_left _ _).symm
  simp only [hpull]
  rw [← sumFin_mul_left]
  rw [CRing.mul_assoc (a α), CRing.mul_comm (b β)]

/-- Exact characterization of the right kernel of `sliceMat sa sb X`:
`b ∈ ker_R(sliceMat sa sb X) ↔ (unpack6 sb b) * X^t ∈ N(sa)`. -/
private theorem sliceMat_kerR_iff {K : Type} [CRing K] {sa sb : K} (hsa : CRing.mul sa sa = CRing.one)
    (X : Fin 3 → Fin 3 → K) (b : Fin 6 → K) :
    (∀ α : Fin 6, sumFin (fun β => CRing.mul (sliceMat sa sb X α β) (b β)) = CRing.zero) ↔
    IsNullSpace sa (fun j i => sumFin fun k => CRing.mul (unpack6 sb b j k) (X i k)) := by
  let D : Fin 3 → Fin 3 → K := fun j i => sumFin fun k => CRing.mul (unpack6 sb b j k) (X i k)
  have hRow : ∀ α : Fin 6,
      sumFin (fun β => CRing.mul (sliceMat sa sb X α β) (b β)) =
      sumFin fun i : Fin 3 => sumFin fun j : Fin 3 => CRing.mul (unpack6 sa (kron α) i j) (D j i) := by
    intro α
    have h1 := sliceMat_bilinear sa sb X (kron α) b
    have hL : (sumFin fun α' : Fin 6 => sumFin fun β : Fin 6 =>
        CRing.mul (kron α α') (CRing.mul (sliceMat sa sb X α' β) (b β))) =
        sumFin fun β : Fin 6 => CRing.mul (sliceMat sa sb X α β) (b β) := by
      have hf : (fun α' : Fin 6 => sumFin fun β : Fin 6 => CRing.mul (kron α α') (CRing.mul (sliceMat sa sb X α' β) (b β))) =
                (fun α' : Fin 6 => CRing.mul (kron α α') (sumFin fun β : Fin 6 => CRing.mul (sliceMat sa sb X α' β) (b β))) := by
        funext α'; exact (sumFin_mul_left _ _).symm
      rw [hf, sumFin_kron_mul]
    rw [hL] at h1; rw [h1]
    apply sumFin_congr; intro i; apply sumFin_congr; intro j
    dsimp [D]; rw [sumFin_mul_left]; apply sumFin_congr; intro k
    rw [CRing.mul_comm (X i k), CRing.mul_assoc]
  -- Evaluate `hRow α` on each of the 6 basis elements `α = 0..5`!
  have hEval0 : sumFin (fun i : Fin 3 => sumFin fun j : Fin 3 => CRing.mul (unpack6 sa (kron 0) i j) (D j i)) = D 0 0 := by
    rw [sumFin3_eq, sumFin3_eq, sumFin3_eq, sumFin3_eq]
    simp [unpack6, kron, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.add_zero]
  have hEval3 : sumFin (fun i : Fin 3 => sumFin fun j : Fin 3 => CRing.mul (unpack6 sa (kron 3) i j) (D j i)) = D 1 1 := by
    rw [sumFin3_eq, sumFin3_eq, sumFin3_eq, sumFin3_eq]
    simp [unpack6, kron, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.add_zero, CRing.zero_add]
  have hEval5 : sumFin (fun i : Fin 3 => sumFin fun j : Fin 3 => CRing.mul (unpack6 sa (kron 5) i j) (D j i)) = D 2 2 := by
    rw [sumFin3_eq, sumFin3_eq, sumFin3_eq, sumFin3_eq]
    simp [unpack6, kron, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.add_zero, CRing.zero_add]
  have hEval1 : sumFin (fun i : Fin 3 => sumFin fun j : Fin 3 => CRing.mul (unpack6 sa (kron 1) i j) (D j i)) =
      CRing.add (D 1 0) (CRing.mul sa (D 0 1)) := by
    rw [sumFin3_eq, sumFin3_eq, sumFin3_eq, sumFin3_eq]
    simp [unpack6, kron, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one, CRing.add_zero, CRing.zero_add]
  have hEval2 : sumFin (fun i : Fin 3 => sumFin fun j : Fin 3 => CRing.mul (unpack6 sa (kron 2) i j) (D j i)) =
      CRing.add (D 2 0) (CRing.mul sa (D 0 2)) := by
    rw [sumFin3_eq, sumFin3_eq, sumFin3_eq, sumFin3_eq]
    simp [unpack6, kron, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one, CRing.add_zero, CRing.zero_add]
  have hEval4 : sumFin (fun i : Fin 3 => sumFin fun j : Fin 3 => CRing.mul (unpack6 sa (kron 4) i j) (D j i)) =
      CRing.add (D 2 1) (CRing.mul sa (D 1 2)) := by
    rw [sumFin3_eq, sumFin3_eq, sumFin3_eq, sumFin3_eq]
    simp [unpack6, kron, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one, CRing.add_zero, CRing.zero_add]
  constructor
  · intro hker
    have h0 := hker 0; rw [hRow 0, hEval0] at h0
    have h1 := hker 1; rw [hRow 1, hEval1] at h1
    have h2 := hker 2; rw [hRow 2, hEval2] at h2
    have h3 := hker 3; rw [hRow 3, hEval3] at h3
    have h4 := hker 4; rw [hRow 4, hEval4] at h4
    have h5 := hker 5; rw [hRow 5, hEval5] at h5
    have hflip : ∀ u v : K, CRing.add u (CRing.mul sa v) = CRing.zero → CRing.add v (CRing.mul sa u) = CRing.zero := by
      intro u v huv
      have hm := congrArg (CRing.mul sa) huv
      rw [CRing.left_distrib, ← CRing.mul_assoc, hsa, CRing.one_mul, CRing.mul_zero, CRing.add_comm] at hm
      exact hm
    constructor
    · refine fin3_cases h0 h3 h5
    · refine fin3_cases ?_ ?_ ?_
      · refine fin3_cases ?_ ?_ ?_
        · change CRing.add (D 0 0) (CRing.mul sa (D 0 0)) = CRing.zero
          rw [h0, CRing.mul_zero, CRing.add_zero]
        · exact hflip _ _ h1
        · exact hflip _ _ h2
      · refine fin3_cases ?_ ?_ ?_
        · exact h1
        · change CRing.add (D 1 1) (CRing.mul sa (D 1 1)) = CRing.zero
          rw [h3, CRing.mul_zero, CRing.add_zero]
        · exact hflip _ _ h4
      · refine fin3_cases ?_ ?_ ?_
        · exact h2
        · exact h4
        · change CRing.add (D 2 2) (CRing.mul sa (D 2 2)) = CRing.zero
          rw [h5, CRing.mul_zero, CRing.add_zero]
  · intro hN α
    rw [hRow α]
    revert α
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hEval0]; exact hN.1 0
    · rw [hEval1]; exact hN.2 1 0
    · rw [hEval2]; exact hN.2 2 0
    · rw [hEval3]; exact hN.1 1
    · rw [hEval4]; exact hN.2 2 1
    · rw [hEval5]; exact hN.1 2

/-- For a rank-1 parameter `X = u ⊗ v^t` (`u ≠ 0, v ≠ 0`), `sliceMat sa sb X` has rank `≥ 3`,
`ker_R = {b | (unpack6 sb b) v = 0}`, and `ker_L = {a | (unpack6 sa a)^t u = 0}`. -/
private theorem sliceMat_rank1_props {K : Type} [CField K]
    {sa sb : K} (hsa : CRing.mul sa sa = CRing.one) (hsb : CRing.mul sb sb = CRing.one)
    {u v : Fin 3 → K} (hu : VecNonzero u) (hv : VecNonzero v) :
    (¬ MatRankLE (sliceMat sa sb (fun i k => CRing.mul (u i) (v k))) 2) ∧
    (∀ b : Fin 6 → K,
      (∀ α, sumFin (fun β => CRing.mul (sliceMat sa sb (fun i k => CRing.mul (u i) (v k)) α β) (b β)) = CRing.zero) →
      ∀ j : Fin 3, sumFin (fun k => CRing.mul (unpack6 sb b j k) (v k)) = CRing.zero) ∧
    (∀ a : Fin 6 → K,
      (∀ β, sumFin (fun α => CRing.mul (a α) (sliceMat sa sb (fun i k => CRing.mul (u i) (v k)) α β)) = CRing.zero) →
      ∀ j : Fin 3, sumFin (fun i => CRing.mul (unpack6 sa a i j) (u i)) = CRing.zero) := by
  let X : Fin 3 → Fin 3 → K := fun i k => CRing.mul (u i) (v k)
  -- Factor `a^t C_X b = dotFin (A^t u) (B v)`
  have hFactor : ∀ a b : Fin 6 → K,
      sumFin (fun α : Fin 6 => sumFin fun β : Fin 6 => CRing.mul (a α) (CRing.mul (sliceMat sa sb X α β) (b β))) =
      sumFin fun j : Fin 3 =>
        CRing.mul (sumFin fun i : Fin 3 => CRing.mul (unpack6 sa a i j) (u i))
                  (sumFin fun k : Fin 3 => CRing.mul (unpack6 sb b j k) (v k)) := by
    intro a b
    rw [sliceMat_bilinear]
    rw [sumFin_swap]
    apply sumFin_congr; intro j
    rw [sumFin_mul_right]
    apply sumFin_congr; intro i
    rw [sumFin_mul_left]
    apply sumFin_congr; intro k
    dsimp [X]
    calc CRing.mul (CRing.mul (u i) (v k)) (CRing.mul (unpack6 sa a i j) (unpack6 sb b j k))
        = CRing.mul (CRing.mul (u i) (unpack6 sa a i j)) (CRing.mul (v k) (unpack6 sb b j k)) := by
            rw [CRing.mul_assoc (u i), ← CRing.mul_assoc (v k) (unpack6 sa a i j),
                CRing.mul_comm (v k) (unpack6 sa a i j), CRing.mul_assoc (unpack6 sa a i j),
                ← CRing.mul_assoc (u i)]
      _ = CRing.mul (CRing.mul (unpack6 sa a i j) (u i)) (CRing.mul (unpack6 sb b j k) (v k)) := by
            rw [CRing.mul_comm (u i), CRing.mul_comm (v k)]
  -- Note `(unpack6 sa a)^t = unpack6 sa (transpose6 sa a)` where off-diag is multiplied by `sa`
  let tr6 : (Fin 6 → K) → (Fin 6 → K) := fun a idx =>
    match idx.val with
    | 0 => a 0 | 1 => CRing.mul sa (a 1) | 2 => CRing.mul sa (a 2)
    | 3 => a 3 | 4 => CRing.mul sa (a 4) | _ => a 5
  have htr6 : ∀ (a : Fin 6 → K) (i j : Fin 3), unpack6 sa (tr6 a) i j = unpack6 sa a j i := by
    intro a i j
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    have hjv : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    rcases hiv with rfl | rfl | rfl <;> rcases hjv with rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · change CRing.mul sa (CRing.mul sa (a 1)) = a 1; rw [← CRing.mul_assoc, hsa, CRing.one_mul]
    · rfl
    · rfl
    · change CRing.mul sa (CRing.mul sa (a 2)) = a 2; rw [← CRing.mul_assoc, hsa, CRing.one_mul]
    · change CRing.mul sa (CRing.mul sa (a 4)) = a 4; rw [← CRing.mul_assoc, hsa, CRing.one_mul]
    · rfl
  have hSurjA : ∀ y : Fin 3 → K, ∃ a : Fin 6 → K, ∀ j : Fin 3,
      sumFin (fun i : Fin 3 => CRing.mul (unpack6 sa a i j) (u i)) = y j := by
    intro y
    obtain ⟨a0, ha0⟩ := eval_struct_surjective hsa hu y
    refine ⟨tr6 a0, fun j => ?_⟩
    rw [← ha0 j]; apply sumFin_congr; intro i; rw [htr6]
  have hSurjB : ∀ y : Fin 3 → K, ∃ b : Fin 6 → K, ∀ j : Fin 3,
      sumFin (fun k : Fin 3 => CRing.mul (unpack6 sb b j k) (v k)) = y j :=
    fun y => eval_struct_surjective hsb hv y
  refine ⟨?_, ?_, ?_⟩
  · -- Construct explicit `3 × 3` witness `L * C_X * R = I_3`, contradicting `MatRankLE C_X 2`
    intro hle2
    let L : Fin 3 → Fin 6 → K := fun p => Classical.choose (hSurjA (kron p))
    let R : Fin 6 → Fin 3 → K := fun β q => Classical.choose (hSurjB (kron q)) β
    have hL : ∀ p j, sumFin (fun i => CRing.mul (unpack6 sa (L p) i j) (u i)) = kron p j :=
      fun p => Classical.choose_spec (hSurjA (kron p))
    have hR : ∀ q j, sumFin (fun k => CRing.mul (unpack6 sb (fun β => R β q) j k) (v k)) = kron q j :=
      fun q => Classical.choose_spec (hSurjB (kron q))
    have hWit : HasRankWitness (sliceMat sa sb X) 3 := by
      refine ⟨L, R, fun p q => ?_⟩
      have h1 := hFactor (L p) (fun β => R β q)
      have hLhs : (sumFin fun α : Fin 6 => sumFin fun β : Fin 6 =>
          CRing.mul (CRing.mul (L p α) (sliceMat sa sb X α β)) (R β q)) =
          (sumFin fun α : Fin 6 => sumFin fun β : Fin 6 =>
          CRing.mul (L p α) (CRing.mul (sliceMat sa sb X α β) (R β q))) := by
        apply sumFin_congr; intro α; apply sumFin_congr; intro β; exact CRing.mul_assoc _ _ _
      rw [hLhs, h1]
      have hf : (fun j : Fin 3 => CRing.mul (sumFin fun i => CRing.mul (unpack6 sa (L p) i j) (u i))
                  (sumFin fun k => CRing.mul (unpack6 sb (fun β => R β q) j k) (v k))) =
                (fun j : Fin 3 => CRing.mul (kron p j) (kron q j)) := by
        funext j; rw [hL p j, hR q j]
      rw [hf, sumFin_kron_mul]
      by_cases hpq : p = q
      · subst hpq; simp [kron]
      · have hqp : q ≠ p := fun e => hpq e.symm
        simp [kron, hpq, hqp]
    obtain ⟨ts, hlen, hev⟩ := hle2
    obtain ⟨U, V, huv⟩ := hWit
    -- `U * C_X * V = I_3` contradicts `ts.length = 2` via `identity_rank_ge`
    let ts3 : List (MatRank1 K 3 3) := ts.map fun t =>
      ⟨fun p => sumFin fun α => CRing.mul (U p α) (t.a α),
       fun q => sumFin fun β => CRing.mul (t.b β) (V β q)⟩
    have hId : ∀ p q : Fin 3, evalMatTerms ts3 p q = kron p q := by
      intro p q
      have hm : ∀ ls : List (MatRank1 K 6 6),
          evalMatTerms (ls.map fun t => ⟨fun p' => sumFin fun α => CRing.mul (U p' α) (t.a α),
                                         fun q' => sumFin fun β => CRing.mul (t.b β) (V β q')⟩) p q =
          sumFin fun α : Fin 6 => sumFin fun β : Fin 6 =>
            CRing.mul (CRing.mul (U p α) (evalMatTerms ls α β)) (V β q) := by
        intro ls; induction ls with
        | nil =>
          simp only [List.map_nil, evalMatTerms]
          have hz : (fun α : Fin 6 => sumFin fun β : Fin 6 => CRing.mul (CRing.mul (U p α) (CRing.zero : K)) (V β q)) =
                    fun _ => CRing.zero := by
            funext α
            have hz' : (fun β : Fin 6 => CRing.mul (CRing.mul (U p α) (CRing.zero : K)) (V β q)) = fun _ => CRing.zero := by
              funext β; rw [CRing.mul_zero, CRing.zero_mul]
            rw [hz', sumFin_zero]
          rw [hz, sumFin_zero]
        | cons t ls ih =>
          simp only [List.map_cons, evalMatTerms]
          rw [ih]
          have hsp : (fun α : Fin 6 => sumFin fun β : Fin 6 =>
              CRing.mul (CRing.mul (U p α) (CRing.add (CRing.mul (t.a α) (t.b β)) (evalMatTerms ls α β))) (V β q)) =
              (fun α : Fin 6 => CRing.add
                (sumFin fun β : Fin 6 => CRing.mul (CRing.mul (U p α) (CRing.mul (t.a α) (t.b β))) (V β q))
                (sumFin fun β : Fin 6 => CRing.mul (CRing.mul (U p α) (evalMatTerms ls α β)) (V β q))) := by
            funext α; rw [← sumFin_add]; apply sumFin_congr; intro β
            rw [CRing.left_distrib, CRing.right_distrib]
          rw [hsp, sumFin_add]; congr 1
          rw [sumFin_mul_right]; apply sumFin_congr; intro α
          rw [sumFin_mul_left]; apply sumFin_congr; intro β
          rw [← CRing.mul_assoc (CRing.mul (U p α) (t.a α)), CRing.mul_assoc (U p α)]
      rw [hm ts]
      have heq : (fun α => sumFin fun β => CRing.mul (CRing.mul (U p α) (evalMatTerms ts α β)) (V β q)) =
                 (fun α => sumFin fun β => CRing.mul (CRing.mul (U p α) (sliceMat sa sb X α β)) (V β q)) := by
        funext α; apply sumFin_congr; intro β; rw [hev α β]
      rw [heq, huv p q]
    have hge := identity_rank_ge ts3 hId
    have hlen3 : ts3.length = 2 := by simp [ts3, hlen]
    omega
  · intro b hb j
    obtain ⟨a, ha⟩ := hSurjA (kron j)
    have h1 := hFactor a b
    have hL0 : sumFin (fun α : Fin 6 => sumFin fun β : Fin 6 => CRing.mul (a α) (CRing.mul (sliceMat sa sb X α β) (b β))) = CRing.zero := by
      have hz : (fun α : Fin 6 => sumFin fun β : Fin 6 => CRing.mul (a α) (CRing.mul (sliceMat sa sb X α β) (b β))) = fun _ => CRing.zero := by
        funext α; rw [← sumFin_mul_left, hb α, CRing.mul_zero]
      rw [hz, sumFin_zero]
    rw [hL0] at h1
    have hR : (fun j' : Fin 3 => CRing.mul (sumFin fun i => CRing.mul (unpack6 sa a i j') (u i))
                (sumFin fun k => CRing.mul (unpack6 sb b j' k) (v k))) =
              (fun j' : Fin 3 => CRing.mul (kron j j') (sumFin fun k => CRing.mul (unpack6 sb b j' k) (v k))) := by
      funext j'; rw [ha j']
    rw [hR, sumFin_kron_mul] at h1
    exact h1.symm
  · intro a ha j
    obtain ⟨b, hb⟩ := hSurjB (kron j)
    have h1 := hFactor a b
    have hL0 : sumFin (fun α : Fin 6 => sumFin fun β : Fin 6 => CRing.mul (a α) (CRing.mul (sliceMat sa sb X α β) (b β))) = CRing.zero := by
      rw [sumFin_swap]
      have hz : (fun β : Fin 6 => sumFin fun α : Fin 6 => CRing.mul (a α) (CRing.mul (sliceMat sa sb X α β) (b β))) = fun _ => CRing.zero := by
        funext β
        have hp : (fun α : Fin 6 => CRing.mul (a α) (CRing.mul (sliceMat sa sb X α β) (b β))) =
                  (fun α : Fin 6 => CRing.mul (CRing.mul (a α) (sliceMat sa sb X α β)) (b β)) := by
          funext α; exact (CRing.mul_assoc _ _ _).symm
        rw [hp, ← sumFin_mul_right, ha β, CRing.zero_mul]
      rw [hz, sumFin_zero]
    rw [hL0] at h1
    have hR : (fun j' : Fin 3 => CRing.mul (sumFin fun i => CRing.mul (unpack6 sa a i j') (u i))
                (sumFin fun k => CRing.mul (unpack6 sb b j' k) (v k))) =
              (fun j' : Fin 3 => CRing.mul (kron j j') (sumFin fun i => CRing.mul (unpack6 sa a i j') (u i))) := by
      funext j'; rw [hb j', CRing.mul_comm]
    rw [hR, sumFin_kron_mul] at h1
    exact h1.symm

/-- **Rank-2 Parameter Theorem**: If `rank(X) = 2`, then `¬ MatRankLE (sliceMat sa sb X) 3` (slice rank ≥ 4). -/
private theorem sliceMat_rank2_not_le3 {K : Type} [CField K]
    {sa sb : K} (hsa : CRing.mul sa sa = CRing.one) (hsb : CRing.mul sb sb = CRing.one)
    {X : Fin 3 → Fin 3 → K} (hNot1 : ¬ MatRankLE X 1) (hLe2 : MatRankLE X 2) :
    ¬ MatRankLE (sliceMat sa sb X) 3 := by
  intro hle3
  -- From `MatRankLE X 2` and `¬ MatRankLE X 1`, write `X = p1 ⊗ q1 + p2 ⊗ q2` with `p1, p2` and `q1, q2` independent
  obtain ⟨tsX, hlenX, hevX⟩ := hLe2
  match tsX, hlenX with
  | [t1, t2], _ =>
    have hX : ∀ i k, X i k = CRing.add (CRing.mul (t1.a i) (t1.b k)) (CRing.mul (t2.a i) (t2.b k)) := by
      intro i k; have h := (hevX i k).symm; simpa [evalMatTerms, CRing.add_zero] using h
    have hpInd : LinIndep2 t1.a t2.a := by
      intro c1 c2 hc
      by_cases hc1 : c1 = CRing.zero
      · refine ⟨hc1, Classical.byContradiction fun hc2 => hNot1 ?_⟩
        have ht2 : ∀ i, t2.a i = CRing.zero := fun i => by
          have hi := hc i; rw [hc1, CRing.zero_mul, CRing.zero_add] at hi
          exact (f_mul_eq_zero_iff.mp hi).resolve_left hc2
        exact (matRankLE_one_iff X).mpr ⟨t1.a, t1.b, fun i k => by rw [hX i k, ht2 i, CRing.zero_mul, CRing.add_zero]⟩
      · exfalso; apply hNot1
        let lam := CRing.neg (CRing.mul c2 (CField.inv c1))
        have ht1 : ∀ i, t1.a i = CRing.mul lam (t2.a i) := fun i => by
          have hi := CRing.eq_neg_of_add_eq_zero (hc i)
          have hm := congrArg (CRing.mul (CField.inv c1)) hi
          rw [← CRing.mul_assoc, CField.inv_mul_cancel c1 hc1, CRing.one_mul, CRing.mul_neg,
              ← CRing.mul_assoc, CRing.mul_comm (CField.inv c1) c2, ← CRing.neg_mul] at hm
          exact hm
        exact (matRankLE_one_iff X).mpr ⟨t2.a, fun k => CRing.add (CRing.mul lam (t1.b k)) (t2.b k), fun i k => by
          rw [hX i k, ht1 i, CRing.left_distrib]
          congr 1; rw [CRing.mul_comm lam (t2.a i), CRing.mul_assoc]⟩
    have hqInd : LinIndep2 t1.b t2.b := by
      intro c1 c2 hc
      by_cases hc1 : c1 = CRing.zero
      · refine ⟨hc1, Classical.byContradiction fun hc2 => hNot1 ?_⟩
        have ht2 : ∀ k, t2.b k = CRing.zero := fun k => by
          have hk := hc k; rw [hc1, CRing.zero_mul, CRing.zero_add] at hk
          exact (f_mul_eq_zero_iff.mp hk).resolve_left hc2
        exact (matRankLE_one_iff X).mpr ⟨t1.a, t1.b, fun i k => by rw [hX i k, ht2 k, CRing.mul_zero, CRing.add_zero]⟩
      · exfalso; apply hNot1
        let lam := CRing.neg (CRing.mul c2 (CField.inv c1))
        have ht1 : ∀ k, t1.b k = CRing.mul lam (t2.b k) := fun k => by
          have hk := CRing.eq_neg_of_add_eq_zero (hc k)
          have hm := congrArg (CRing.mul (CField.inv c1)) hk
          rw [← CRing.mul_assoc, CField.inv_mul_cancel c1 hc1, CRing.one_mul, CRing.mul_neg,
              ← CRing.mul_assoc, CRing.mul_comm (CField.inv c1) c2, ← CRing.neg_mul] at hm
          exact hm
        exact (matRankLE_one_iff X).mpr ⟨fun i => CRing.add (CRing.mul lam (t1.a i)) (t2.a i), t2.b, fun i k => by
          rw [hX i k, ht1 k, CRing.right_distrib]
          congr 1; rw [CRing.mul_comm lam (t2.b k), ← CRing.mul_assoc, CRing.mul_comm _ lam, ← CRing.mul_assoc]⟩
    -- Obtain `u ≠ 0` killing `p1, p2` (so `X^t u = 0`) and `w ≠ 0` spanning `{q1, q2}^⊥`
    obtain ⟨u, hu, huKer⟩ := exists_nonzero_ker_of_lt (n := 3) (k := 2) (by decide)
      (fun r : Fin 2 => if r = 0 then t1.a else t2.a)
    have hXtu : ∀ k : Fin 3, sumFin (fun i => CRing.mul (X i k) (u i)) = CRing.zero := by
      intro k
      have hfn : (fun i => CRing.mul (X i k) (u i)) =
                 (fun i => CRing.add (CRing.mul (t1.b k) (CRing.mul (t1.a i) (u i)))
                                     (CRing.mul (t2.b k) (CRing.mul (t2.a i) (u i)))) := by
        funext i; rw [hX i k, CRing.right_distrib]
        congr 1
        · rw [CRing.mul_comm (t1.a i) (t1.b k), CRing.mul_assoc]
        · rw [CRing.mul_comm (t2.a i) (t2.b k), CRing.mul_assoc]
      rw [hfn, sumFin_add, ← sumFin_mul_left, ← sumFin_mul_left]
      have h0 := huKer 0; have h1 := huKer 1
      dsimp [dotFin] at h0 h1
      rw [h0, h1, CRing.mul_zero, CRing.mul_zero, CRing.add_zero]
    obtain ⟨w, hw, hwSpan⟩ := perp_of_indep2_dim_le_1 hqInd
    -- From `MatRankLE (sliceMat sa sb X) 3`, get 3 linearly independent vectors `B 0, B 1, B 2 ∈ ker_R`
    obtain ⟨B, hBind, hBker⟩ := matRankLE_imp_indep_kerR (by decide : 3 ≤ 6) hle3
    let D : Fin 3 → Fin 3 → Fin 3 → K := fun t j i =>
      sumFin fun k => CRing.mul (unpack6 sb (B t) j k) (X i k)
    have hDN : ∀ t : Fin 3, IsNullSpace sa (D t) := fun t => (sliceMat_kerR_iff hsa X (B t)).mp (hBker t)
    have hDu : ∀ t : Fin 3, ∀ j : Fin 3, sumFin (fun i => CRing.mul (D t j i) (u i)) = CRing.zero := by
      intro t j
      dsimp [D]
      have h1 : (fun i => CRing.mul (sumFin fun k => CRing.mul (unpack6 sb (B t) j k) (X i k)) (u i)) =
                (fun i => sumFin fun k => CRing.mul (unpack6 sb (B t) j k) (CRing.mul (X i k) (u i))) := by
        funext i; rw [sumFin_mul_right]; apply sumFin_congr; intro k; exact CRing.mul_assoc _ _ _
      rw [h1, sumFin_swap]
      have hz : (fun k => sumFin fun i => CRing.mul (unpack6 sb (B t) j k) (CRing.mul (X i k) (u i))) = fun _ => CRing.zero := by
        funext k; rw [← sumFin_mul_left, hXtu k, CRing.mul_zero]
      rw [hz, sumFin_zero]
    -- Since `{D ∈ N(sa) : D u = 0}` has dim ≤ 1, construct two linearly independent `B'_0, B'_1` in `span(B)` with `B'_r X^t = 0`
    have hTwoKer : ∃ (b0 b1 : Fin 6 → K),
        LinIndep2 b0 b1 ∧
        (∀ j i, sumFin (fun k => CRing.mul (unpack6 sb b0 j k) (X i k)) = CRing.zero) ∧
        (∀ j i, sumFin (fun k => CRing.mul (unpack6 sb b1 j k) (X i k)) = CRing.zero) := by
      -- Pairwise dependencies of `(D 0, D 1)` and `(D 0, D 2)`
      by_cases hD0z : ∀ j i, D 0 j i = CRing.zero
      · obtain ⟨c1, c2, hcne, hdep⟩ := nullSpace_ker_dep hsa hu (hDN 1) (hDN 2) (hDu 1) (hDu 2)
        refine ⟨B 0, fun idx => CRing.add (CRing.mul c1 (B 1 idx)) (CRing.mul c2 (B 2 idx)), ?_, hD0z, ?_⟩
        · intro a b hab
          let cf : Fin 3 → K := fun t => match t.val with | 0 => a | 1 => CRing.mul b c1 | _ => CRing.mul b c2
          have h0 : ∀ idx, sumFin (fun t : Fin 3 => CRing.mul (cf t) (B t idx)) = CRing.zero := by
            intro idx; rw [sumFin3_eq]
            change CRing.add (CRing.mul a (B 0 idx))
                     (CRing.add (CRing.mul (CRing.mul b c1) (B 1 idx)) (CRing.mul (CRing.mul b c2) (B 2 idx))) = CRing.zero
            rw [← hab idx, CRing.left_distrib, CRing.mul_assoc, CRing.mul_assoc]
          have hc0 := hBind cf h0 0
          have hc1 := hBind cf h0 1
          have hc2 := hBind cf h0 2
          dsimp [cf] at hc0 hc1 hc2
          refine ⟨hc0, hcne.elim (fun h1 => (f_mul_eq_zero_iff.mp hc1).resolve_right h1)
                                 (fun h2 => (f_mul_eq_zero_iff.mp hc2).resolve_right h2)⟩
        · intro j i
          have hlin : ∀ k, unpack6 sb (fun idx => CRing.add (CRing.mul c1 (B 1 idx)) (CRing.mul c2 (B 2 idx))) j k =
                           CRing.add (CRing.mul c1 (unpack6 sb (B 1) j k)) (CRing.mul c2 (unpack6 sb (B 2) j k)) := by
            intro k
            have hl := unpack6_linComb sb (fun t : Fin 2 => if t = 0 then c1 else c2)
              (fun t : Fin 2 => if t = 0 then B 1 else B 2) j k
            have hsum2 : ∀ (f : Fin 2 → K), sumFin f = CRing.add (f 0) (f 1) := fun f => by
              change CRing.add (f 0) (CRing.add (f 1) CRing.zero) = _; rw [CRing.add_zero]
            have harg : (fun idx => CRing.add (CRing.mul c1 (B 1 idx)) (CRing.mul c2 (B 2 idx))) =
                        (fun idx => sumFin fun t : Fin 2 => CRing.mul (if t = 0 then c1 else c2) ((if t = 0 then B 1 else B 2) idx)) := by
              funext idx; rw [hsum2]; rfl
            rw [harg, hl, hsum2]; rfl
          have hfn : (fun k => CRing.mul (unpack6 sb (fun idx => CRing.add (CRing.mul c1 (B 1 idx)) (CRing.mul c2 (B 2 idx))) j k) (X i k)) =
                     (fun k => CRing.add (CRing.mul c1 (CRing.mul (unpack6 sb (B 1) j k) (X i k)))
                                         (CRing.mul c2 (CRing.mul (unpack6 sb (B 2) j k) (X i k)))) := by
            funext k; rw [hlin k, CRing.right_distrib, CRing.mul_assoc, CRing.mul_assoc]
          rw [hfn, sumFin_add, ← sumFin_mul_left, ← sumFin_mul_left]
          exact hdep j i
      · obtain ⟨c1, d1, hne1, hdep1⟩ := nullSpace_ker_dep hsa hu (hDN 0) (hDN 1) (hDu 0) (hDu 1)
        obtain ⟨c2, d2, hne2, hdep2⟩ := nullSpace_ker_dep hsa hu (hDN 0) (hDN 2) (hDu 0) (hDu 2)
        have hd1ne : d1 ≠ CRing.zero := by
          intro hd1z; apply hD0z; intro j i
          have h := hdep1 j i; rw [hd1z, CRing.zero_mul, CRing.add_zero] at h
          exact (f_mul_eq_zero_iff.mp h).resolve_left (hne1.resolve_right (fun h0 => h0 hd1z))
        have hd2ne : d2 ≠ CRing.zero := by
          intro hd2z; apply hD0z; intro j i
          have h := hdep2 j i; rw [hd2z, CRing.zero_mul, CRing.add_zero] at h
          exact (f_mul_eq_zero_iff.mp h).resolve_left (hne2.resolve_right (fun h0 => h0 hd2z))
        let b0 : Fin 6 → K := fun idx => CRing.add (CRing.mul c1 (B 0 idx)) (CRing.mul d1 (B 1 idx))
        let b1 : Fin 6 → K := fun idx => CRing.add (CRing.mul c2 (B 0 idx)) (CRing.mul d2 (B 2 idx))
        have hlin2 : ∀ (p q : K) (x y : Fin 6 → K) (j k : Fin 3),
            unpack6 sb (fun idx => CRing.add (CRing.mul p (x idx)) (CRing.mul q (y idx))) j k =
            CRing.add (CRing.mul p (unpack6 sb x j k)) (CRing.mul q (unpack6 sb y j k)) := by
          intro p q x y j k
          have hl := unpack6_linComb sb (fun t : Fin 2 => if t = 0 then p else q)
            (fun t : Fin 2 => if t = 0 then x else y) j k
          have hsum2 : ∀ (f : Fin 2 → K), sumFin f = CRing.add (f 0) (f 1) := fun f => by
            change CRing.add (f 0) (CRing.add (f 1) CRing.zero) = _; rw [CRing.add_zero]
          have harg : (fun idx => CRing.add (CRing.mul p (x idx)) (CRing.mul q (y idx))) =
                      (fun idx => sumFin fun t : Fin 2 => CRing.mul (if t = 0 then p else q) ((if t = 0 then x else y) idx)) := by
            funext idx; rw [hsum2]; rfl
          rw [harg, hl, hsum2]; rfl
        refine ⟨b0, b1, ?_, ?_, ?_⟩
        · intro a b hab
          let cf : Fin 3 → K := fun t => match t.val with
            | 0 => CRing.add (CRing.mul a c1) (CRing.mul b c2)
            | 1 => CRing.mul a d1
            | _ => CRing.mul b d2
          have h0 : ∀ idx, sumFin (fun t : Fin 3 => CRing.mul (cf t) (B t idx)) = CRing.zero := by
            intro idx; rw [sumFin3_eq]
            change CRing.add (CRing.mul (CRing.add (CRing.mul a c1) (CRing.mul b c2)) (B 0 idx))
                     (CRing.add (CRing.mul (CRing.mul a d1) (B 1 idx)) (CRing.mul (CRing.mul b d2) (B 2 idx))) = CRing.zero
            rw [← hab idx]; dsimp [b0, b1]
            rw [CRing.left_distrib, CRing.left_distrib, CRing.right_distrib,
                CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc]
            rw [CRing.add_assoc, ← CRing.add_assoc (CRing.mul b (CRing.mul c2 (B 0 idx))),
                CRing.add_comm (CRing.mul b (CRing.mul c2 (B 0 idx))) (CRing.mul a (CRing.mul d1 (B 1 idx))),
                CRing.add_assoc (CRing.mul a (CRing.mul d1 (B 1 idx))), ← CRing.add_assoc]
          have hc1 := hBind cf h0 1
          have hc2 := hBind cf h0 2
          dsimp [cf] at hc1 hc2
          exact ⟨(f_mul_eq_zero_iff.mp hc1).resolve_right hd1ne, (f_mul_eq_zero_iff.mp hc2).resolve_right hd2ne⟩
        · intro j i
          have hfn : (fun k => CRing.mul (unpack6 sb b0 j k) (X i k)) =
                     (fun k => CRing.add (CRing.mul c1 (CRing.mul (unpack6 sb (B 0) j k) (X i k)))
                                         (CRing.mul d1 (CRing.mul (unpack6 sb (B 1) j k) (X i k)))) := by
            funext k; dsimp [b0]; rw [hlin2, CRing.right_distrib, CRing.mul_assoc, CRing.mul_assoc]
          rw [hfn, sumFin_add, ← sumFin_mul_left, ← sumFin_mul_left]
          exact hdep1 j i
        · intro j i
          have hfn : (fun k => CRing.mul (unpack6 sb b1 j k) (X i k)) =
                     (fun k => CRing.add (CRing.mul c2 (CRing.mul (unpack6 sb (B 0) j k) (X i k)))
                                         (CRing.mul d2 (CRing.mul (unpack6 sb (B 2) j k) (X i k)))) := by
            funext k; dsimp [b1]; rw [hlin2, CRing.right_distrib, CRing.mul_assoc, CRing.mul_assoc]
          rw [hfn, sumFin_add, ← sumFin_mul_left, ← sumFin_mul_left]
          exact hdep2 j i
    -- Each row of `b0` and `b1` kills `X^t`, hence kills `q1, q2`, hence is a multiple of `w`!
    obtain ⟨b0, b1, hbInd, hb0K, hb1K⟩ := hTwoKer
    have hRowMult : ∀ (b : Fin 6 → K),
        (∀ j i, sumFin (fun k => CRing.mul (unpack6 sb b j k) (X i k)) = CRing.zero) →
        ∃ r : Fin 3 → K, ∀ j k, unpack6 sb b j k = CRing.mul (r j) (w k) := by
      intro b hbK
      have hEx : ∀ j : Fin 3, ∃ lam : K, ∀ k : Fin 3, unpack6 sb b j k = CRing.mul lam (w k) := by
        intro j
        have hp : ∀ i : Fin 3,
            CRing.add (CRing.mul (dotFin (fun k => unpack6 sb b j k) t1.b) (t1.a i))
                      (CRing.mul (dotFin (fun k => unpack6 sb b j k) t2.b) (t2.a i)) = CRing.zero := by
          intro i
          rw [← hbK j i]
          have hfn : (fun k => CRing.mul (unpack6 sb b j k) (X i k)) =
                     (fun k => CRing.add (CRing.mul (CRing.mul (unpack6 sb b j k) (t1.b k)) (t1.a i))
                                         (CRing.mul (CRing.mul (unpack6 sb b j k) (t2.b k)) (t2.a i))) := by
            funext k; rw [hX i k, CRing.left_distrib]
            congr 1
            · rw [CRing.mul_comm (t1.a i) (t1.b k), ← CRing.mul_assoc]
            · rw [CRing.mul_comm (t2.a i) (t2.b k), ← CRing.mul_assoc]
          rw [hfn, sumFin_add, ← sumFin_mul_right, ← sumFin_mul_right]; rfl
        obtain ⟨h1, h2⟩ := hpInd _ _ hp
        exact hwSpan (fun k => unpack6 sb b j k) h1 h2
      exact ⟨fun j => Classical.choose (hEx j), fun j k => Classical.choose_spec (hEx j) k⟩
    obtain ⟨r0, hr0⟩ := hRowMult b0 hb0K
    obtain ⟨r1, hr1⟩ := hRowMult b1 hb1K
    obtain ⟨c0, c1, hcne, hdep⟩ := rank1_struct_dep hw hr0 hr1 hsb
    obtain ⟨hc0, hc1⟩ := hbInd c0 c1 hdep
    exact hcne.elim (fun h => h hc0) (fun h => h hc1)

/-- **Invertible Parameter Theorem**: If `X` is invertible (`HasRankWitness X 3`) over a field of
`char ≠ 2`:
1. `¬ MatRankLE (sliceMat sa sb X) 2` (slice rank ≥ 3).
2. If `MatRankLE (sliceMat sa sb X) 3`, then `sa * sb = -1` (allowing both `(+1,-1)` and `(-1,+1)`) and `X = λ I_3` (`λ ≠ 0`). -/
private theorem sliceMat_rank3_props {K : Type} [CField K]
    {sa sb : K} (hsa : sa = CRing.one ∨ sa = CRing.neg CRing.one)
    (hsb : sb = CRing.one ∨ sb = CRing.neg CRing.one)
    {X : Fin 3 → Fin 3 → K} (hWit : HasRankWitness X 3) :
    (¬ MatRankLE (sliceMat sa sb X) 2) ∧
    (MatRankLE (sliceMat sa sb X) 3 →
      CRing.mul sa sb = CRing.neg CRing.one ∧
      ∃ lam : K, lam ≠ CRing.zero ∧ ∀ i j : Fin 3, X i j = CRing.mul lam (kron i j)) := by
  have hsa_sq : CRing.mul sa sa = CRing.one := by
    rcases hsa with rfl | rfl
    · exact CRing.one_mul _
    · rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
  have hsb_sq : CRing.mul sb sb = CRing.one := by
    rcases hsb with rfl | rfl
    · exact CRing.one_mul _
    · rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
  obtain ⟨M, hXtM, hMXt⟩ := square_transpose_inv_of_witness hWit
  -- Bijection `B ↦ D = B * X^t` from `ker_R` into `N(sa)` (with inverse `D ↦ D * M`)
  let toD : (Fin 6 → K) → (Fin 3 → Fin 3 → K) := fun b j i =>
    sumFin fun k => CRing.mul (unpack6 sb b j k) (X i k)
  let coordsN : (Fin 3 → Fin 3 → K) → (Fin 3 → K) := fun D p =>
    match p.val with | 0 => D 0 1 | 1 => D 0 2 | _ => D 1 2
  have hInj : ∀ b : Fin 6 → K,
      (∀ α, sumFin (fun β => CRing.mul (sliceMat sa sb X α β) (b β)) = CRing.zero) →
      (∀ p : Fin 3, coordsN (toD b) p = CRing.zero) →
      ∀ idx : Fin 6, b idx = CRing.zero := by
    intro b hb hcz
    have hN : IsNullSpace sa (toD b) := (sliceMat_kerR_iff hsa_sq X b).mp hb
    have hDz : ∀ j i : Fin 3, toD b j i = CRing.zero := by
      intro j i
      have h01 : toD b 0 1 = CRing.zero := hcz 0
      have h02 : toD b 0 2 = CRing.zero := hcz 1
      have h12 : toD b 1 2 = CRing.zero := hcz 2
      have h10 : toD b 1 0 = CRing.zero := by
        have h := hN.2 1 0; rw [h01, CRing.mul_zero, CRing.add_zero] at h; exact h
      have h20 : toD b 2 0 = CRing.zero := by
        have h := hN.2 2 0; rw [h02, CRing.mul_zero, CRing.add_zero] at h; exact h
      have h21 : toD b 2 1 = CRing.zero := by
        have h := hN.2 2 1; rw [h12, CRing.mul_zero, CRing.add_zero] at h; exact h
      revert j i
      refine fin3_cases ?_ ?_ ?_
      · exact fin3_cases (hN.1 0) h01 h02
      · exact fin3_cases h10 (hN.1 1) h12
      · exact fin3_cases h20 h21 (hN.1 2)
    -- Multiply `toD b = B * X^t = 0` on the right by `M` to get `B = 0`!
    have hBz : ∀ j l : Fin 3, unpack6 sb b j l = CRing.zero := by
      intro j l
      have h0 : sumFin (fun i => CRing.mul (toD b j i) (M i l)) = CRing.zero := by
        have hz : (fun i => CRing.mul (toD b j i) (M i l)) = fun _ => CRing.zero := by
          funext i; rw [hDz j i, CRing.zero_mul]
        rw [hz, sumFin_zero]
      have h1 : sumFin (fun i => CRing.mul (toD b j i) (M i l)) = unpack6 sb b j l := by
        dsimp [toD]
        have he : (fun i => CRing.mul (sumFin fun k => CRing.mul (unpack6 sb b j k) (X i k)) (M i l)) =
                  (fun i => sumFin fun k => CRing.mul (unpack6 sb b j k) (CRing.mul (X i k) (M i l))) := by
          funext i; rw [sumFin_mul_right]; apply sumFin_congr; intro k; exact CRing.mul_assoc _ _ _
        rw [he, sumFin_swap]
        have hf : (fun k => sumFin fun i => CRing.mul (unpack6 sb b j k) (CRing.mul (X i k) (M i l))) =
                  (fun k => CRing.mul (kron l k) (unpack6 sb b j k)) := by
          funext k; rw [← sumFin_mul_left, hXtM k l, CRing.mul_comm]
          congr 1; by_cases hkl : k = l
          · subst hkl; simp [kron]
          · have hlk : l ≠ k := fun e => hkl e.symm
            simp [kron, hkl, hlk]
        rw [hf, sumFin_kron_mul]
      rw [h1] at h0; exact h0
    exact (unpack6_zero_iff (s := sb)).mp hBz

  -- Linearity of `b ↦ toD b`
  have hToD_lin : ∀ {m : Nat} (c : Fin m → K) (B : Fin m → (Fin 6 → K)) (j i : Fin 3),
      toD (fun idx => sumFin fun t => CRing.mul (c t) (B t idx)) j i =
      sumFin fun t => CRing.mul (c t) (toD (B t) j i) := by
    intro m c B j i
    dsimp [toD]
    have h1 : (fun k => CRing.mul (unpack6 sb (fun idx => sumFin fun t => CRing.mul (c t) (B t idx)) j k) (X i k)) =
              (fun k => sumFin fun t => CRing.mul (c t) (CRing.mul (unpack6 sb (B t) j k) (X i k))) := by
      funext k; rw [unpack6_linComb, sumFin_mul_right]
      apply sumFin_congr; intro t; exact CRing.mul_assoc _ _ _
    rw [h1, sumFin_swap]
    apply sumFin_congr; intro t; exact (sumFin_mul_left _ _).symm

  constructor
  · -- Part 1: `¬ MatRankLE (sliceMat sa sb X) 2`
    intro hle2
    obtain ⟨B, hBind, hBker⟩ := matRankLE_imp_indep_kerR (by decide : 2 ≤ 6) hle2
    -- 4 vectors `coordsN (toD (B t))` in `K^3` must be linearly dependent!
    obtain ⟨c, hcnz, hcker⟩ := exists_nonzero_ker_of_lt (n := 4) (k := 3) (by decide)
      (fun p t => coordsN (toD (B t)) p)
    let bComb : Fin 6 → K := fun idx => sumFin fun t : Fin 4 => CRing.mul (c t) (B t idx)
    have hbCombKer : ∀ α, sumFin (fun β => CRing.mul (sliceMat sa sb X α β) (bComb β)) = CRing.zero := by
      intro α
      have h1 : (fun β => CRing.mul (sliceMat sa sb X α β) (bComb β)) =
                (fun β => sumFin fun t : Fin 4 => CRing.mul (c t) (CRing.mul (sliceMat sa sb X α β) (B t β))) := by
        funext β; dsimp [bComb]; rw [sumFin_mul_left]
        apply sumFin_congr; intro t; rw [← CRing.mul_assoc, CRing.mul_comm _ (c t), CRing.mul_assoc]
      rw [h1, sumFin_swap]
      have hz : (fun t : Fin 4 => sumFin fun β => CRing.mul (c t) (CRing.mul (sliceMat sa sb X α β) (B t β))) = fun _ => CRing.zero := by
        funext t; rw [← sumFin_mul_left, hBker t α, CRing.mul_zero]
      rw [hz, sumFin_zero]
    have hbCombCz : ∀ p : Fin 3, coordsN (toD bComb) p = CRing.zero := by
      intro p
      have h1 := hcker p; dsimp [dotFin] at h1
      rcases p with ⟨pv, hp⟩
      have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · change toD bComb 0 1 = CRing.zero; rw [hToD_lin, ← h1]; apply sumFin_congr; intro t; exact CRing.mul_comm _ _
      · change toD bComb 0 2 = CRing.zero; rw [hToD_lin, ← h1]; apply sumFin_congr; intro t; exact CRing.mul_comm _ _
      · change toD bComb 1 2 = CRing.zero; rw [hToD_lin, ← h1]; apply sumFin_congr; intro t; exact CRing.mul_comm _ _
    have hb0 := hInj bComb hbCombKer hbCombCz
    obtain ⟨t0, ht0⟩ := hcnz
    exact ht0 (hBind c hb0 t0)
  · -- Part 2: `MatRankLE (sliceMat sa sb X) 3` forces `sa * sb = -1` (either `(+1,-1)` or `(-1,+1)`) and `X = λ I_3`
    intro hle3
    obtain ⟨B, hBind, hBker⟩ := matRankLE_imp_indep_kerR (by decide : 3 ≤ 6) hle3
    -- Show `t ↦ coordsN (toD (B t))` is `LinIndep` in `K^3`
    have hDind : LinIndep (fun t : Fin 3 => coordsN (toD (B t))) := by
      intro c hc t
      let bComb : Fin 6 → K := fun idx => sumFin fun r : Fin 3 => CRing.mul (c r) (B r idx)
      have hbCombKer : ∀ α, sumFin (fun β => CRing.mul (sliceMat sa sb X α β) (bComb β)) = CRing.zero := by
        intro α
        have h1 : (fun β => CRing.mul (sliceMat sa sb X α β) (bComb β)) =
                  (fun β => sumFin fun r : Fin 3 => CRing.mul (c r) (CRing.mul (sliceMat sa sb X α β) (B r β))) := by
          funext β; dsimp [bComb]; rw [sumFin_mul_left]
          apply sumFin_congr; intro r; rw [← CRing.mul_assoc, CRing.mul_comm _ (c r), CRing.mul_assoc]
        rw [h1, sumFin_swap]
        have hz : (fun r : Fin 3 => sumFin fun β => CRing.mul (c r) (CRing.mul (sliceMat sa sb X α β) (B r β))) = fun _ => CRing.zero := by
          funext r; rw [← sumFin_mul_left, hBker r α, CRing.mul_zero]
        rw [hz, sumFin_zero]
      have hbCombCz : ∀ p : Fin 3, coordsN (toD bComb) p = CRing.zero := by
        intro p
        rcases p with ⟨pv, hp⟩
        have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · change toD bComb 0 1 = CRing.zero; rw [hToD_lin]; exact hc 0
        · change toD bComb 0 2 = CRing.zero; rw [hToD_lin]; exact hc 1
        · change toD bComb 1 2 = CRing.zero; rw [hToD_lin]; exact hc 2
      exact hBind c (hInj bComb hbCombKer hbCombCz) t
    -- Therefore EVERY `D ∈ N(sa)` satisfies `IsStruct sb (D * M)`!
    have hDM_struct : ∀ D : Fin 3 → Fin 3 → K, IsNullSpace sa D →
        IsStruct sb (fun j l => sumFin fun i => CRing.mul (D j i) (M i l)) := by
      intro D hND
      obtain ⟨c, hc⟩ := linIndep_span_all hDind (coordsN D)
      let bComb : Fin 6 → K := fun idx => sumFin fun t : Fin 3 => CRing.mul (c t) (B t idx)
      have hbCombKer : ∀ α, sumFin (fun β => CRing.mul (sliceMat sa sb X α β) (bComb β)) = CRing.zero := by
        intro α
        have h1 : (fun β => CRing.mul (sliceMat sa sb X α β) (bComb β)) =
                  (fun β => sumFin fun t : Fin 3 => CRing.mul (c t) (CRing.mul (sliceMat sa sb X α β) (B t β))) := by
          funext β; dsimp [bComb]; rw [sumFin_mul_left]
          apply sumFin_congr; intro t; rw [← CRing.mul_assoc, CRing.mul_comm _ (c t), CRing.mul_assoc]
        rw [h1, sumFin_swap]
        have hz : (fun t : Fin 3 => sumFin fun β => CRing.mul (c t) (CRing.mul (sliceMat sa sb X α β) (B t β))) = fun _ => CRing.zero := by
          funext t; rw [← sumFin_mul_left, hBker t α, CRing.mul_zero]
        rw [hz, sumFin_zero]
      have hNcomb : IsNullSpace sa (toD bComb) := (sliceMat_kerR_iff hsa_sq X bComb).mp hbCombKer
      have hDeq : ∀ j i : Fin 3, D j i = toD bComb j i := by
        have h01 : toD bComb 0 1 = D 0 1 := by rw [hToD_lin]; exact hc 0
        have h02 : toD bComb 0 2 = D 0 2 := by rw [hToD_lin]; exact hc 1
        have h12 : toD bComb 1 2 = D 1 2 := by rw [hToD_lin]; exact hc 2
        have h10 : toD bComb 1 0 = D 1 0 := by
          rw [CRing.eq_neg_of_add_eq_zero (hNcomb.2 1 0), CRing.eq_neg_of_add_eq_zero (hND.2 1 0), h01]
        have h20 : toD bComb 2 0 = D 2 0 := by
          rw [CRing.eq_neg_of_add_eq_zero (hNcomb.2 2 0), CRing.eq_neg_of_add_eq_zero (hND.2 2 0), h02]
        have h21 : toD bComb 2 1 = D 2 1 := by
          rw [CRing.eq_neg_of_add_eq_zero (hNcomb.2 2 1), CRing.eq_neg_of_add_eq_zero (hND.2 2 1), h12]
        refine fin3_cases ?_ ?_ ?_
        · exact fin3_cases (by rw [hND.1 0, hNcomb.1 0]) h01.symm h02.symm
        · exact fin3_cases h10.symm (by rw [hND.1 1, hNcomb.1 1]) h12.symm
        · exact fin3_cases h20.symm h21.symm (by rw [hND.1 2, hNcomb.1 2])
      -- `D * M = (toD bComb) * M = unpack6 sb bComb`, which satisfies `IsStruct sb`!
      have hDM_eq : ∀ j l : Fin 3, sumFin (fun i => CRing.mul (D j i) (M i l)) = unpack6 sb bComb j l := by
        intro j l
        have h1 : (fun i => CRing.mul (D j i) (M i l)) = (fun i => CRing.mul (toD bComb j i) (M i l)) := by
          funext i; rw [hDeq j i]
        rw [h1]; dsimp [toD]
        have he : (fun i => CRing.mul (sumFin fun k => CRing.mul (unpack6 sb bComb j k) (X i k)) (M i l)) =
                  (fun i => sumFin fun k => CRing.mul (unpack6 sb bComb j k) (CRing.mul (X i k) (M i l))) := by
          funext i; rw [sumFin_mul_right]; apply sumFin_congr; intro k; exact CRing.mul_assoc _ _ _
        rw [he, sumFin_swap]
        have hf : (fun k => sumFin fun i => CRing.mul (unpack6 sb bComb j k) (CRing.mul (X i k) (M i l))) =
                  (fun k => CRing.mul (kron l k) (unpack6 sb bComb j k)) := by
          funext k; rw [← sumFin_mul_left, hXtM k l, CRing.mul_comm]
          congr 1; by_cases hkl : k = l
          · subst hkl; simp [kron]
          · have hlk : l ≠ k := fun e => hkl e.symm
            simp [kron, hkl, hlk]
        rw [hf, sumFin_kron_mul]
      intro j l hjl
      dsimp only
      rw [hDM_eq j l, hDM_eq l j]
      exact unpack6_isStruct hsb_sq bComb j l hjl

    -- Test `hDM_struct` on the 3 basis elements `E_{ab} - sa * E_{ba} ∈ N(sa)`
    let basisN : Fin 3 → Fin 3 → (Fin 3 → Fin 3 → K) := fun a b r c =>
      CRing.sub (CRing.mul (kron a r) (kron b c)) (CRing.mul sa (CRing.mul (kron b r) (kron a c)))
    have hBasisN : ∀ a b : Fin 3, a ≠ b → IsNullSpace sa (basisN a b) := by
      intro a b hab
      constructor
      · intro r; dsimp [basisN]
        by_cases har : a = r
        · subst har; simp [kron, hab.symm, CRing.mul_zero, CRing.zero_mul, CRing.sub_self]
        · by_cases hbr : b = r
          · subst hbr; simp [kron, hab, CRing.mul_zero, CRing.zero_mul, CRing.sub_self]
          · simp [kron, har, hbr, CRing.mul_zero, CRing.sub_self]
      · intro r c; dsimp [basisN]; unfold CRing.sub
        rw [CRing.left_distrib, CRing.mul_neg, ← CRing.mul_assoc sa sa, hsa_sq, CRing.one_mul]
        -- `(δ_ar δ_bc - sa δ_br δ_ac) + (sa δ_ac δ_br - δ_bc δ_ar) = 0`
        have m1 : CRing.mul (kron (R := K) a c) (kron b r) = CRing.mul (kron b r) (kron a c) := CRing.mul_comm _ _
        have m2 : CRing.mul (kron (R := K) b c) (kron a r) = CRing.mul (kron a r) (kron b c) := CRing.mul_comm _ _
        rw [m1, m2]
        rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg (CRing.mul sa _)),
            CRing.add_left_neg, CRing.zero_add, CRing.add_right_neg]
    have hBasisMul : ∀ (a b j l : Fin 3),
        sumFin (fun i => CRing.mul (basisN a b j i) (M i l)) =
        CRing.sub (CRing.mul (kron a j) (M b l)) (CRing.mul sa (CRing.mul (kron b j) (M a l))) := by
      intro a b j l
      dsimp [basisN]
      have hfn : (fun i : Fin 3 => CRing.mul (CRing.sub (CRing.mul (kron a j) (kron b i))
                    (CRing.mul sa (CRing.mul (kron b j) (kron a i)))) (M i l)) =
                 (fun i : Fin 3 => CRing.add
                    (CRing.mul (kron a j) (CRing.mul (kron b i) (M i l)))
                    (CRing.neg (CRing.mul (CRing.mul sa (kron b j)) (CRing.mul (kron a i) (M i l))))) := by
        funext i; unfold CRing.sub
        rw [CRing.right_distrib, CRing.neg_mul, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc, ← CRing.mul_assoc sa]
      rw [hfn, sumFin_add, ← sumFin_neg, ← sumFin_mul_left, ← sumFin_mul_left,
          sumFin_kron_mul, sumFin_kron_mul, CRing.mul_assoc sa]
      rfl

    -- Step A: All off-diagonal entries of `M` vanish!
    have hM_offdiag : ∀ k j : Fin 3, k ≠ j → M k j = CRing.zero := by
      intro k j hkj
      -- Pick `i : Fin 3` distinct from `k` and `j`
      have hExI : ∃ i : Fin 3, i ≠ k ∧ i ≠ j := by
        revert k j hkj
        refine fin3_cases ?_ ?_ ?_
        · exact fin3_cases (fun h => absurd rfl h) (fun _ => ⟨2, by decide, by decide⟩) (fun _ => ⟨1, by decide, by decide⟩)
        · exact fin3_cases (fun _ => ⟨2, by decide, by decide⟩) (fun h => absurd rfl h) (fun _ => ⟨0, by decide, by decide⟩)
        · exact fin3_cases (fun _ => ⟨1, by decide, by decide⟩) (fun _ => ⟨0, by decide, by decide⟩) (fun h => absurd rfl h)
      obtain ⟨i, hik, hij⟩ := hExI
      have hst := hDM_struct (basisN i k) (hBasisN i k hik) i j hij
      dsimp only at hst
      rw [hBasisMul, hBasisMul] at hst
      have hki : k ≠ i := fun e => hik e.symm
      have hkj' : k ≠ j := hkj
      simp only [kron, hki, hij, hkj', ↓reduceIte, CRing.one_mul, CRing.zero_mul,
                 CRing.mul_zero, CRing.sub, CRing.neg_zero, CRing.add_zero] at hst
      exact hst

    -- Step B: Diagonal entries satisfy `M j j = -sa * sb * M i i` for all `i ≠ j`!
    have hM_diag : ∀ i j : Fin 3, i ≠ j → M j j = CRing.neg (CRing.mul (CRing.mul sa sb) (M i i)) := by
      intro i j hij
      have hst := hDM_struct (basisN i j) (hBasisN i j hij) i j hij
      dsimp only at hst
      rw [hBasisMul, hBasisMul] at hst
      have hji : j ≠ i := fun e => hij e.symm
      simp only [kron, hij, hji, ↓reduceIte, CRing.one_mul, CRing.zero_mul, CRing.mul_zero,
                 CRing.sub, CRing.neg_zero, CRing.add_zero, CRing.zero_add] at hst
      rw [hst, CRing.mul_neg, ← CRing.mul_assoc, CRing.mul_comm sb sa]

    -- Show `M 0 0 ≠ 0` (since `M` is diagonal and invertible)
    have hM00_ne : M 0 0 ≠ CRing.zero := by
      intro h0
      have h1 := hMXt 0 0
      rw [sumFin3_eq, h0, hM_offdiag 0 1 (by decide), hM_offdiag 0 2 (by decide),
          CRing.zero_mul, CRing.zero_mul, CRing.zero_mul, CRing.add_zero, CRing.add_zero] at h1
      simp only [kron, ↓reduceIte] at h1
      exact CField.zero_ne_one h1

    have hNegSaSb : CRing.neg (CRing.mul sa sb) = CRing.one := by
      have h01 := hM_diag 0 1 (by decide)
      have h02 := hM_diag 0 2 (by decide)
      have hraw := hM_diag 1 2 (by decide)
      rw [h01, h02, CRing.mul_neg, CRing.neg_neg, ← CRing.mul_assoc] at hraw
      have hprod : CRing.mul (CRing.mul sa sb) (CRing.mul sa sb) = CRing.one := by
        rw [CRing.mul_assoc sa, ← CRing.mul_assoc sb sa, CRing.mul_comm sb sa,
            CRing.mul_assoc sa sb, ← CRing.mul_assoc sa sa, hsa_sq, CRing.one_mul, hsb_sq]
      rw [hprod, CRing.one_mul, ← CRing.neg_mul] at hraw
      have hmul := congrArg (fun z => CRing.mul z (CField.inv (M 0 0))) hraw
      rw [CRing.mul_assoc, CField.mul_inv_cancel _ hM00_ne, CRing.mul_one] at hmul
      exact hmul
    have hSaSb : CRing.mul sa sb = CRing.neg CRing.one := by
      have := congrArg CRing.neg hNegSaSb; rw [CRing.neg_neg] at this; exact this
    -- Now `M` is scalar `M i j = M 0 0 * kron i j`, so `X = (M 0 0)⁻¹ * I_3`!
    have hM_scalar : ∀ i j : Fin 3, M i j = CRing.mul (M 0 0) (kron i j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [kron, ↓reduceIte, CRing.mul_one]
        revert i
        refine fin3_cases rfl ?_ ?_
        · rw [hM_diag 0 1 (by decide), ← CRing.neg_mul, hNegSaSb, CRing.one_mul]
        · rw [hM_diag 0 2 (by decide), ← CRing.neg_mul, hNegSaSb, CRing.one_mul]
      · simp only [kron, hij, ↓reduceIte, CRing.mul_zero]
        exact hM_offdiag i j hij
    refine ⟨hSaSb, CField.inv (M 0 0), CField.inv_ne_zero hM00_ne, fun i j => ?_⟩
    have h1 := hMXt j i
    have hfn : (fun k => CRing.mul (M j k) (X i k)) = (fun k => CRing.mul (kron j k) (CRing.mul (M 0 0) (X i k))) := by
      funext k; rw [hM_scalar j k, CRing.mul_assoc, CRing.mul_comm (kron j k), ← CRing.mul_assoc, CRing.mul_comm (M 0 0), CRing.mul_comm _ (kron j k)]
    rw [hfn, sumFin_kron_mul] at h1
    have h2' := congrArg (CRing.mul (CField.inv (M 0 0))) h1
    rw [← CRing.mul_assoc, CField.inv_mul_cancel _ hM00_ne, CRing.one_mul] at h2'
    rw [h2']; congr 1
    by_cases hij : i = j
    · subst hij; simp [kron]
    · have hji : j ≠ i := fun e => hij e.symm
      simp [kron, hij, hji]

/-- **Unified Slice Lower Bound**: Every nonzero `3 × 3` parameter `X` gives a slice
`sliceMat sa sb X` of rank `≥ 3` (`¬ MatRankLE (sliceMat sa sb X) 2`). -/
theorem sliceMat_rank_ge_3 {K : Type} [CField K]
    {sa sb : K} (hsa : sa = CRing.one ∨ sa = CRing.neg CRing.one)
    (hsb : sb = CRing.one ∨ sb = CRing.neg CRing.one)
    {X : Fin 3 → Fin 3 → K} (hXnz : ¬ MatIsZero X) :
    ¬ MatRankLE (sliceMat sa sb X) 2 := by
  have hsa_sq : CRing.mul sa sa = CRing.one := by
    rcases hsa with rfl | rfl
    · exact CRing.one_mul _
    · rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
  have hsb_sq : CRing.mul sb sb = CRing.one := by
    rcases hsb with rfl | rfl
    · exact CRing.one_mul _
    · rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
  rcases mat_rank_le_or_witness 1 X with hle1 | hw2
  · obtain ⟨u, v, huv⟩ := (matRankLE_one_iff X).mp hle1
    have hu : VecNonzero u := Classical.byContradiction fun h => hXnz fun i j => by
      have hui : u i = CRing.zero := Classical.byContradiction fun hne => h ⟨i, hne⟩
      rw [huv i j, hui, CRing.zero_mul]
    have hv : VecNonzero v := Classical.byContradiction fun h => hXnz fun i j => by
      have hvj : v j = CRing.zero := Classical.byContradiction fun hne => h ⟨j, hne⟩
      rw [huv i j, hvj, CRing.mul_zero]
    have hEq : X = fun i k => CRing.mul (u i) (v k) := funext fun i => funext fun k => huv i k
    rw [hEq]
    exact (sliceMat_rank1_props hsa_sq hsb_sq hu hv).1
  · rcases mat_rank_le_or_witness 2 X with hle2 | hw3
    · intro hle2C
      have hNot1 : ¬ MatRankLE X 1 := by
        intro h1
        obtain ⟨ts, hlen, hev⟩ := h1
        obtain ⟨U, V, huv⟩ := hw2
        let ts2 : List (MatRank1 K 2 2) := ts.map fun t =>
          ⟨fun p => sumFin fun a => CRing.mul (U p a) (t.a a),
           fun q => sumFin fun b => CRing.mul (t.b b) (V b q)⟩
        have hId : ∀ p q : Fin 2, evalMatTerms ts2 p q = kron p q := by
          intro p q
          have hm : ∀ ls : List (MatRank1 K 3 3),
              evalMatTerms (ls.map fun t => ⟨fun p' => sumFin fun a => CRing.mul (U p' a) (t.a a),
                                             fun q' => sumFin fun b => CRing.mul (t.b b) (V b q')⟩) p q =
              sumFin fun a : Fin 3 => sumFin fun b : Fin 3 =>
                CRing.mul (CRing.mul (U p a) (evalMatTerms ls a b)) (V b q) := by
            intro ls; induction ls with
            | nil =>
              simp only [List.map_nil, evalMatTerms]
              have hz : (fun a : Fin 3 => sumFin fun b : Fin 3 => CRing.mul (CRing.mul (U p a) (CRing.zero : K)) (V b q)) = fun _ => CRing.zero := by
                funext a
                have hz' : (fun b : Fin 3 => CRing.mul (CRing.mul (U p a) (CRing.zero : K)) (V b q)) = fun _ => CRing.zero := by
                  funext b; rw [CRing.mul_zero, CRing.zero_mul]
                rw [hz', sumFin_zero]
              rw [hz, sumFin_zero]
            | cons t ls ih =>
              simp only [List.map_cons, evalMatTerms]
              rw [ih]
              have hsp : (fun a : Fin 3 => sumFin fun b : Fin 3 =>
                  CRing.mul (CRing.mul (U p a) (CRing.add (CRing.mul (t.a a) (t.b b)) (evalMatTerms ls a b))) (V b q)) =
                  (fun a : Fin 3 => CRing.add
                    (sumFin fun b : Fin 3 => CRing.mul (CRing.mul (U p a) (CRing.mul (t.a a) (t.b b))) (V b q))
                    (sumFin fun b : Fin 3 => CRing.mul (CRing.mul (U p a) (evalMatTerms ls a b)) (V b q))) := by
                funext a; rw [← sumFin_add]; apply sumFin_congr; intro b
                rw [CRing.left_distrib, CRing.right_distrib]
              rw [hsp, sumFin_add]; congr 1
              rw [sumFin_mul_right]; apply sumFin_congr; intro a
              rw [sumFin_mul_left]; apply sumFin_congr; intro b
              rw [← CRing.mul_assoc (CRing.mul (U p a) (t.a a)), CRing.mul_assoc (U p a)]
          rw [hm ts]
          have heq : (fun a => sumFin fun b => CRing.mul (CRing.mul (U p a) (evalMatTerms ts a b)) (V b q)) =
                     (fun a => sumFin fun b => CRing.mul (CRing.mul (U p a) (X a b)) (V b q)) := by
            funext a; apply sumFin_congr; intro b; rw [hev a b]
          rw [heq, huv p q]
        have hge := identity_rank_ge ts2 hId
        have hlen2 : ts2.length = 1 := by simp [ts2, hlen]
        omega
      exact sliceMat_rank2_not_le3 hsa_sq hsb_sq hNot1 hle2 (matRankLE_mono hle2C (by decide))
    · exact (sliceMat_rank3_props hsa hsb hw3).1

/-- **Unified Slice Classification**: Any nonzero `X` with `MatRankLE (sliceMat sa sb X) 3`
is either rank-1 (`u ⊗ v^t`) or (when `sa * sb = -1`) a nonzero scalar `λ I_3`. -/
theorem sliceMat_rank_3_classify {K : Type} [CField K]
    {sa sb : K} (hsa : sa = CRing.one ∨ sa = CRing.neg CRing.one)
    (hsb : sb = CRing.one ∨ sb = CRing.neg CRing.one)
    {X : Fin 3 → Fin 3 → K} (hXnz : ¬ MatIsZero X) (hle3 : MatRankLE (sliceMat sa sb X) 3) :
    (∃ (u v : Fin 3 → K), VecNonzero u ∧ VecNonzero v ∧ ∀ i k, X i k = CRing.mul (u i) (v k)) ∨
    (CRing.mul sa sb = CRing.neg CRing.one ∧
      ∃ lam : K, lam ≠ CRing.zero ∧ ∀ i k, X i k = CRing.mul lam (kron i k)) := by
  have hsa_sq : CRing.mul sa sa = CRing.one := by
    rcases hsa with rfl | rfl
    · exact CRing.one_mul _
    · rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
  have hsb_sq : CRing.mul sb sb = CRing.one := by
    rcases hsb with rfl | rfl
    · exact CRing.one_mul _
    · rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
  rcases mat_rank_le_or_witness 1 X with hle1 | hw2
  · left
    obtain ⟨u, v, huv⟩ := (matRankLE_one_iff X).mp hle1
    have hu : VecNonzero u := Classical.byContradiction fun h => hXnz fun i j => by
      have hui : u i = CRing.zero := Classical.byContradiction fun hne => h ⟨i, hne⟩
      rw [huv i j, hui, CRing.zero_mul]
    have hv : VecNonzero v := Classical.byContradiction fun h => hXnz fun i j => by
      have hvj : v j = CRing.zero := Classical.byContradiction fun hne => h ⟨j, hne⟩
      rw [huv i j, hvj, CRing.mul_zero]
    exact ⟨u, v, hu, hv, huv⟩
  · rcases mat_rank_le_or_witness 2 X with hle2 | hw3
    · exfalso
      have hNot1 : ¬ MatRankLE X 1 := by
        intro h1
        obtain ⟨ts, hlen, hev⟩ := h1
        obtain ⟨U, V, huv⟩ := hw2
        let ts2 : List (MatRank1 K 2 2) := ts.map fun t =>
          ⟨fun p => sumFin fun a => CRing.mul (U p a) (t.a a),
           fun q => sumFin fun b => CRing.mul (t.b b) (V b q)⟩
        have hId : ∀ p q : Fin 2, evalMatTerms ts2 p q = kron p q := by
          intro p q
          have hm : ∀ ls : List (MatRank1 K 3 3),
              evalMatTerms (ls.map fun t => ⟨fun p' => sumFin fun a => CRing.mul (U p' a) (t.a a),
                                             fun q' => sumFin fun b => CRing.mul (t.b b) (V b q')⟩) p q =
              sumFin fun a : Fin 3 => sumFin fun b : Fin 3 =>
                CRing.mul (CRing.mul (U p a) (evalMatTerms ls a b)) (V b q) := by
            intro ls; induction ls with
            | nil =>
              simp only [List.map_nil, evalMatTerms]
              have hz : (fun a : Fin 3 => sumFin fun b : Fin 3 => CRing.mul (CRing.mul (U p a) (CRing.zero : K)) (V b q)) = fun _ => CRing.zero := by
                funext a
                have hz' : (fun b : Fin 3 => CRing.mul (CRing.mul (U p a) (CRing.zero : K)) (V b q)) = fun _ => CRing.zero := by
                  funext b; rw [CRing.mul_zero, CRing.zero_mul]
                rw [hz', sumFin_zero]
              rw [hz, sumFin_zero]
            | cons t ls ih =>
              simp only [List.map_cons, evalMatTerms]
              rw [ih]
              have hsp : (fun a : Fin 3 => sumFin fun b : Fin 3 =>
                  CRing.mul (CRing.mul (U p a) (CRing.add (CRing.mul (t.a a) (t.b b)) (evalMatTerms ls a b))) (V b q)) =
                  (fun a : Fin 3 => CRing.add
                    (sumFin fun b : Fin 3 => CRing.mul (CRing.mul (U p a) (CRing.mul (t.a a) (t.b b))) (V b q))
                    (sumFin fun b : Fin 3 => CRing.mul (CRing.mul (U p a) (evalMatTerms ls a b)) (V b q))) := by
                funext a; rw [← sumFin_add]; apply sumFin_congr; intro b
                rw [CRing.left_distrib, CRing.right_distrib]
              rw [hsp, sumFin_add]; congr 1
              rw [sumFin_mul_right]; apply sumFin_congr; intro a
              rw [sumFin_mul_left]; apply sumFin_congr; intro b
              rw [← CRing.mul_assoc (CRing.mul (U p a) (t.a a)), CRing.mul_assoc (U p a)]
          rw [hm ts]
          have heq : (fun a => sumFin fun b => CRing.mul (CRing.mul (U p a) (evalMatTerms ts a b)) (V b q)) =
                     (fun a => sumFin fun b => CRing.mul (CRing.mul (U p a) (X a b)) (V b q)) := by
            funext a; apply sumFin_congr; intro b; rw [hev a b]
          rw [heq, huv p q]
        have hge := identity_rank_ge ts2 hId
        have hlen2 : ts2.length = 1 := by simp [ts2, hlen]
        omega
      exact sliceMat_rank2_not_le3 hsa_sq hsb_sq hNot1 hle2 hle3
    · exact Or.inr ((sliceMat_rank3_props hsa hsb hw3).2 hle3)

/-- **Unified Pair Exclusion Theorem**:
No two linearly independent `3 × 3` parameters `X, Y` can both have rank-3 slices
lying in the span of the same 4 rank-1 matrices! -/
theorem sliceMat_pair_not_span4 {K : Type} [CField K]
    {sa sb : K} (hsa : sa = CRing.one ∨ sa = CRing.neg CRing.one)
    (hsb : sb = CRing.one ∨ sb = CRing.neg CRing.one)
    {X Y : Fin 3 → Fin 3 → K}
    (hIndXY : ∀ c1 c2 : K, (∀ i k, CRing.add (CRing.mul c1 (X i k)) (CRing.mul c2 (Y i k)) = CRing.zero) →
      c1 = CRing.zero ∧ c2 = CRing.zero)
    (a b : Fin 4 → (Fin 6 → K)) (cx cy : Fin 4 → K)
    (hXspan : ∀ α β, sliceMat sa sb X α β = sumFin fun r : Fin 4 => CRing.mul (cx r) (CRing.mul (a r α) (b r β)))
    (hYspan : ∀ α β, sliceMat sa sb Y α β = sumFin fun r : Fin 4 => CRing.mul (cy r) (CRing.mul (a r α) (b r β)))
    (hXle3 : MatRankLE (sliceMat sa sb X) 3)
    (hYle3 : MatRankLE (sliceMat sa sb Y) 3) : False := by
  have hsa_sq : CRing.mul sa sa = CRing.one := by
    rcases hsa with rfl | rfl
    · exact CRing.one_mul _
    · rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
  have hsb_sq : CRing.mul sb sb = CRing.one := by
    rcases hsb with rfl | rfl
    · exact CRing.one_mul _
    · rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
  have hXnz : ¬ MatIsZero X := fun hz =>
    CField.zero_ne_one (hIndXY CRing.one CRing.zero (fun i k => by rw [hz i k, CRing.mul_zero, CRing.zero_mul, CRing.add_zero])).1.symm
  have hYnz : ¬ MatIsZero Y := fun hz =>
    CField.zero_ne_one (hIndXY CRing.zero CRing.one (fun i k => by rw [hz i k, CRing.zero_mul, CRing.mul_zero, CRing.add_zero])).2.symm
  obtain ⟨⟨B, hBind, hBX, hBY⟩, ⟨A, hAind, hAX, hAY⟩⟩ := pair_span4_indep_common_kers a b cx cy hXspan hYspan
  have hSum2 : ∀ (f : Fin 2 → K), sumFin f = CRing.add (f 0) (f 1) := fun f => by
    change CRing.add (f 0) (CRing.add (f 1) CRing.zero) = _; rw [CRing.add_zero]
  have hB2 : LinIndep2 (B 0) (B 1) := by
    intro c0 c1 hc
    have h0 := hBind (fun t => if t = 0 then c0 else c1) (fun j => by rw [hSum2]; exact hc j)
    exact ⟨h0 0, h0 1⟩
  have hA2 : LinIndep2 (A 0) (A 1) := by
    intro c0 c1 hc
    have h0 := hAind (fun t => if t = 0 then c0 else c1) (fun j => by rw [hSum2]; exact hc j)
    exact ⟨h0 0, h0 1⟩
  -- Helper: handle the scalar-vs-rank-1 case cleanly (symmetric in X and Y!)
  have hScalarVsRank1 : ∀ (lam : K), lam ≠ CRing.zero →
      ∀ (u v : Fin 3 → K), VecNonzero u → VecNonzero v →
      (∀ t α, sumFin (fun β => CRing.mul (sliceMat sa sb (fun i k => CRing.mul lam (kron i k)) α β) (B t β)) = CRing.zero) →
      (∀ t α, sumFin (fun β => CRing.mul (sliceMat sa sb (fun i k => CRing.mul (u i) (v k)) α β) (B t β)) = CRing.zero) →
      False := by
    intro lam hlam u v hu hv hBI hBUV
    have hBN : ∀ t : Fin 2, IsNullSpace sa (unpack6 sb (B t)) := by
      intro t
      have hN := (sliceMat_kerR_iff hsa_sq (fun i k => CRing.mul lam (kron i k)) (B t)).mp (hBI t)
      have hmul : ∀ j i : Fin 3, sumFin (fun k => CRing.mul (unpack6 sb (B t) j k) (CRing.mul lam (kron i k))) =
                                 CRing.mul lam (unpack6 sb (B t) j i) := by
        intro j i
        have hf : (fun k => CRing.mul (unpack6 sb (B t) j k) (CRing.mul lam (kron i k))) =
                  (fun k => CRing.mul (kron i k) (CRing.mul lam (unpack6 sb (B t) j k))) := by
          funext k; rw [CRing.mul_comm lam (kron i k), ← CRing.mul_assoc, CRing.mul_comm _ (kron i k), CRing.mul_assoc, CRing.mul_comm _ lam]
        rw [hf, sumFin_kron_mul]
      constructor
      · intro i
        have hi := hN.1 i; dsimp only at hi; rw [hmul i i] at hi
        exact (f_mul_eq_zero_iff.mp hi).resolve_left hlam
      · intro i j
        have hij := hN.2 i j; dsimp only at hij; rw [hmul i j, hmul j i] at hij
        rw [← CRing.mul_assoc sa lam, CRing.mul_comm sa lam, CRing.mul_assoc lam sa, ← CRing.left_distrib] at hij
        exact (f_mul_eq_zero_iff.mp hij).resolve_left hlam
    have hBv : ∀ t : Fin 2, ∀ j : Fin 3, sumFin (fun k => CRing.mul (unpack6 sb (B t) j k) (v k)) = CRing.zero :=
      fun t => (sliceMat_rank1_props hsa_sq hsb_sq hu hv).2.1 (B t) (hBUV t)
    obtain ⟨c0, c1, hcne, hdep⟩ := nullSpace_ker_dep hsa_sq hv (hBN 0) (hBN 1) (hBv 0) (hBv 1)
    have hBdep : ∀ idx : Fin 6, CRing.add (CRing.mul c0 (B 0 idx)) (CRing.mul c1 (B 1 idx)) = CRing.zero := by
      apply (unpack6_zero_iff (s := sb)).mp
      intro j k
      have hl := unpack6_linComb sb (fun t : Fin 2 => if t = 0 then c0 else c1) B j k
      have harg : (fun idx => CRing.add (CRing.mul c0 (B 0 idx)) (CRing.mul c1 (B 1 idx))) =
                  (fun idx => sumFin fun t : Fin 2 => CRing.mul (if t = 0 then c0 else c1) (B t idx)) := by
        funext idx; rw [hSum2]; rfl
      rw [harg, hl, hSum2]; exact hdep j k
    obtain ⟨hc0, hc1⟩ := hB2 c0 c1 hBdep
    exact hcne.elim (fun h => h hc0) (fun h => h hc1)

  -- Now classify both `X` and `Y`!
  rcases sliceMat_rank_3_classify hsa hsb hXnz hXle3 with ⟨u1, v1, hu1, hv1, hX1⟩ | ⟨_, lam1, hlam1, hXsc⟩
  · rcases sliceMat_rank_3_classify hsa hsb hYnz hYle3 with ⟨u2, v2, hu2, hv2, hY1⟩ | ⟨_, lam2, hlam2, hYsc⟩
    · -- Both `X = u1 ⊗ v1` and `Y = u2 ⊗ v2` are rank 1!
      have hXeq : X = fun i k => CRing.mul (u1 i) (v1 k) := funext fun i => funext fun k => hX1 i k
      have hYeq : Y = fun i k => CRing.mul (u2 i) (v2 k) := funext fun i => funext fun k => hY1 i k
      -- Either `v1, v2` are linearly independent, OR `u1, u2` are linearly independent!
      by_cases hvInd : LinIndep2 v1 v2
      · obtain ⟨w, hw, hwSpan⟩ := perp_of_indep2_dim_le_1 hvInd
        have hRowB : ∀ t : Fin 2, ∃ r : Fin 3 → K, ∀ j k, unpack6 sb (B t) j k = CRing.mul (r j) (w k) := by
          intro t
          have h1 : ∀ j, dotFin (fun k => unpack6 sb (B t) j k) v1 = CRing.zero := by
            rw [hXeq] at hBX; exact (sliceMat_rank1_props hsa_sq hsb_sq hu1 hv1).2.1 (B t) (hBX t)
          have h2' : ∀ j, dotFin (fun k => unpack6 sb (B t) j k) v2 = CRing.zero := by
            rw [hYeq] at hBY; exact (sliceMat_rank1_props hsa_sq hsb_sq hu2 hv2).2.1 (B t) (hBY t)
          exact ⟨fun j => Classical.choose (hwSpan _ (h1 j) (h2' j)),
                 fun j k => Classical.choose_spec (hwSpan _ (h1 j) (h2' j)) k⟩
        obtain ⟨r0, hr0⟩ := hRowB 0
        obtain ⟨r1, hr1⟩ := hRowB 1
        obtain ⟨c0, c1, hcne, hdep⟩ := rank1_struct_dep hw hr0 hr1 hsb_sq
        obtain ⟨hc0, hc1⟩ := hB2 c0 c1 hdep
        exact hcne.elim (fun h => h hc0) (fun h => h hc1)
      · -- `v1, v2` are linearly dependent -> `u1, u2` MUST be linearly independent!
        have huInd : LinIndep2 u1 u2 := by
          intro a1 a2 hau
          -- Express `v2 = μ * v1` (since `v1 ≠ 0` and `v1, v2` dependent)
          have hvDep : ∃ c1 c2 : K, (c1 ≠ CRing.zero ∨ c2 ≠ CRing.zero) ∧
              ∀ k, CRing.add (CRing.mul c1 (v1 k)) (CRing.mul c2 (v2 k)) = CRing.zero :=
            Classical.byContradiction fun h => hvInd fun c1 c2 hc =>
              ⟨Classical.byContradiction fun h1 => h ⟨c1, c2, Or.inl h1, hc⟩,
               Classical.byContradiction fun h2 => h ⟨c1, c2, Or.inr h2, hc⟩⟩
          obtain ⟨c1, c2, hcne, hvc⟩ := hvDep
          have hc2ne : c2 ≠ CRing.zero := by
            intro hc2z
            have hc1ne := hcne.resolve_right (fun h => h hc2z)
            obtain ⟨k, hvk⟩ := hv1
            have hk := hvc k; rw [hc2z, CRing.zero_mul, CRing.add_zero] at hk
            exact hc1ne ((f_mul_eq_zero_iff.mp hk).resolve_right hvk)
          have hv2eq : ∀ k, v2 k = CRing.mul (CRing.neg (CRing.mul c1 (CField.inv c2))) (v1 k) := by
            intro k
            have hvc' : CRing.add (CRing.mul c2 (v2 k)) (CRing.mul c1 (v1 k)) = CRing.zero := by
              rw [CRing.add_comm]; exact hvc k
            have hk := CRing.eq_neg_of_add_eq_zero hvc'
            have hm := congrArg (CRing.mul (CField.inv c2)) hk
            rw [← CRing.mul_assoc, CField.inv_mul_cancel c2 hc2ne, CRing.one_mul, CRing.mul_neg,
                ← CRing.mul_assoc, CRing.mul_comm (CField.inv c2) c1, ← CRing.neg_mul] at hm
            exact hm
          let mu := CRing.neg (CRing.mul c1 (CField.inv c2))
          have hmu_ne : mu ≠ CRing.zero := by
            intro hmuz; obtain ⟨k, hvk⟩ := hv2; rw [hv2eq k] at hvk; dsimp [mu] at hmuz; rw [hmuz, CRing.zero_mul] at hvk; exact hvk rfl
          have hXYdep : ∀ i k, CRing.add (CRing.mul (CRing.mul a1 mu) (X i k)) (CRing.mul a2 (Y i k)) = CRing.zero := by
            intro i k; rw [hX1 i k, hY1 i k, hv2eq k]
            change CRing.add (CRing.mul (CRing.mul a1 mu) (CRing.mul (u1 i) (v1 k)))
                             (CRing.mul a2 (CRing.mul (u2 i) (CRing.mul mu (v1 k)))) = CRing.zero
            have hre1 : CRing.mul (CRing.mul a1 mu) (CRing.mul (u1 i) (v1 k)) =
                        CRing.mul (CRing.mul a1 (u1 i)) (CRing.mul mu (v1 k)) := by
              rw [CRing.mul_assoc a1, ← CRing.mul_assoc mu (u1 i), CRing.mul_comm mu (u1 i),
                  CRing.mul_assoc (u1 i), ← CRing.mul_assoc a1]
            have hre2 : CRing.mul a2 (CRing.mul (u2 i) (CRing.mul mu (v1 k))) =
                        CRing.mul (CRing.mul a2 (u2 i)) (CRing.mul mu (v1 k)) :=
              (CRing.mul_assoc _ _ _).symm
            rw [hre1, hre2, ← CRing.right_distrib, hau i, CRing.zero_mul]
          obtain ⟨h1, h2'⟩ := hIndXY (CRing.mul a1 mu) a2 hXYdep
          exact ⟨(f_mul_eq_zero_iff.mp h1).resolve_right hmu_ne, h2'⟩
        -- Now apply transpose rank-1 uniqueness to `A 0, A 1 ∈ ker_L(X) ∩ ker_L(Y)`!
        obtain ⟨w, hw, hwSpan⟩ := perp_of_indep2_dim_le_1 huInd
        -- Use `tr6 a` so `(unpack6 sa a)^t = unpack6 sa (tr6 a)`!
        let tr6 : (Fin 6 → K) → (Fin 6 → K) := fun x idx =>
          match idx.val with
          | 0 => x 0 | 1 => CRing.mul sa (x 1) | 2 => CRing.mul sa (x 2)
          | 3 => x 3 | 4 => CRing.mul sa (x 4) | _ => x 5
        have htr6 : ∀ (x : Fin 6 → K) (i j : Fin 3), unpack6 sa (tr6 x) j i = unpack6 sa x i j := by
          intro x i j; rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
          have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
          have hjv : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
          rcases hiv with rfl | rfl | rfl <;> rcases hjv with rfl | rfl | rfl
          · rfl
          · change CRing.mul sa (CRing.mul sa (x 1)) = x 1; rw [← CRing.mul_assoc, hsa_sq, CRing.one_mul]
          · change CRing.mul sa (CRing.mul sa (x 2)) = x 2; rw [← CRing.mul_assoc, hsa_sq, CRing.one_mul]
          · rfl
          · rfl
          · change CRing.mul sa (CRing.mul sa (x 4)) = x 4; rw [← CRing.mul_assoc, hsa_sq, CRing.one_mul]
          · rfl
          · rfl
          · rfl
        have hRowA : ∀ t : Fin 2, ∃ r : Fin 3 → K, ∀ j i, unpack6 sa (tr6 (A t)) j i = CRing.mul (r j) (w i) := by
          intro t
          have h1 : ∀ j, dotFin (fun i => unpack6 sa (A t) i j) u1 = CRing.zero := by
            rw [hXeq] at hAX; exact (sliceMat_rank1_props hsa_sq hsb_sq hu1 hv1).2.2 (A t) (hAX t)
          have h2' : ∀ j, dotFin (fun i => unpack6 sa (A t) i j) u2 = CRing.zero := by
            rw [hYeq] at hAY; exact (sliceMat_rank1_props hsa_sq hsb_sq hu2 hv2).2.2 (A t) (hAY t)
          exact ⟨fun j => Classical.choose (hwSpan _ (h1 j) (h2' j)),
                 fun j i => by rw [htr6]; exact Classical.choose_spec (hwSpan _ (h1 j) (h2' j)) i⟩
        obtain ⟨r0, hr0⟩ := hRowA 0
        obtain ⟨r1, hr1⟩ := hRowA 1
        obtain ⟨c0, c1, hcne, hdep⟩ := rank1_struct_dep hw hr0 hr1 hsa_sq
        have hAdep : ∀ idx : Fin 6, CRing.add (CRing.mul c0 (A 0 idx)) (CRing.mul c1 (A 1 idx)) = CRing.zero := by
          have hcancelSa : ∀ u v : K,
              CRing.add (CRing.mul c0 (CRing.mul sa u)) (CRing.mul c1 (CRing.mul sa v)) = CRing.zero →
              CRing.add (CRing.mul c0 u) (CRing.mul c1 v) = CRing.zero := by
            intro u v huv
            have hm := congrArg (CRing.mul sa) huv
            rw [CRing.left_distrib, CRing.mul_zero,
                ← CRing.mul_assoc sa c0, CRing.mul_comm sa c0, CRing.mul_assoc c0 sa,
                ← CRing.mul_assoc sa sa, hsa_sq, CRing.one_mul,
                ← CRing.mul_assoc sa c1, CRing.mul_comm sa c1, CRing.mul_assoc c1 sa,
                ← CRing.mul_assoc sa sa, hsa_sq, CRing.one_mul] at hm
            exact hm
          refine fin6_cases (hdep 0) (hcancelSa _ _ (hdep 1)) (hcancelSa _ _ (hdep 2))
            (hdep 3) (hcancelSa _ _ (hdep 4)) (hdep 5)
        obtain ⟨hc0, hc1⟩ := hA2 c0 c1 hAdep
        exact hcne.elim (fun h => h hc0) (fun h => h hc1)
    · -- `X = u1 ⊗ v1` and `Y = lam2 * I_3`
      have hXeq : X = fun i k => CRing.mul (u1 i) (v1 k) := funext fun i => funext fun k => hX1 i k
      have hYeq : Y = fun i k => CRing.mul lam2 (kron i k) := funext fun i => funext fun k => hYsc i k
      rw [hXeq] at hBX; rw [hYeq] at hBY
      exact hScalarVsRank1 lam2 hlam2 u1 v1 hu1 hv1 hBY hBX
  · rcases sliceMat_rank_3_classify hsa hsb hYnz hYle3 with ⟨u2, v2, hu2, hv2, hY1⟩ | ⟨_, lam2, hlam2, hYsc⟩
    · -- `X = lam1 * I_3` and `Y = u2 ⊗ v2`
      have hXeq : X = fun i k => CRing.mul lam1 (kron i k) := funext fun i => funext fun k => hXsc i k
      have hYeq : Y = fun i k => CRing.mul (u2 i) (v2 k) := funext fun i => funext fun k => hY1 i k
      rw [hXeq] at hBX; rw [hYeq] at hBY
      exact hScalarVsRank1 lam1 hlam1 u2 v2 hu2 hv2 hBX hBY
    · -- Both scalar -> linearly dependent!
      have hdep : ∀ i k, CRing.add (CRing.mul lam2 (X i k)) (CRing.mul (CRing.neg lam1) (Y i k)) = CRing.zero := by
        intro i k; rw [hXsc i k, hYsc i k, CRing.neg_mul, ← CRing.mul_assoc, ← CRing.mul_assoc,
                       CRing.mul_comm lam2 lam1, CRing.add_right_neg]
      exact hlam2 (hIndXY lam2 (CRing.neg lam1) hdep).1

/-! ## 4. Systematic-Generator Pivoting + 9-into-7 Pigeonhole over `F3` -/

/-- Contraction of a `6 × 6 × 9` tensor `T` over `F3` along output parameter `x : Fin 9 → F3`. -/
def contractOut {K : Type} [CRing K] (T : Tensor3 K 6 6 9) (x : Fin 9 → K) : Fin 6 → Fin 6 → K :=
  fun α β => sumFin fun γ : Fin 9 => CRing.mul (x γ) (T α β γ)

/-- Pigeonhole principle on finite functions `Fin m → Fin n` when `n < m`. -/
private theorem fin_pigeonhole :
    ∀ {m n : Nat} (_h : n < m) (f : Fin m → Fin n), ∃ i j : Fin m, i ≠ j ∧ f i = f j
  | 0, _, h, _ => by omega
  | _ + 1, 0, _, f => Fin.elim0 (f 0)
  | m + 1, n + 1, h, f => by
    by_cases hex : ∃ i : Fin m, f i.succ = f 0
    · obtain ⟨i, hi⟩ := hex
      exact ⟨i.succ, 0, Fin.succ_ne_zero i, hi⟩
    · -- Map `f i.succ` (which avoids `f 0`) into `Fin n`!
      let g : Fin m → Fin n := fun i =>
        if hlt : (f i.succ).val < (f 0).val then ⟨(f i.succ).val, by omega⟩
        else ⟨(f i.succ).val - 1, by
          have hne : f i.succ ≠ f 0 := fun e => hex ⟨i, e⟩
          have hv : (f i.succ).val ≠ (f 0).val := fun e => hne (Fin.ext e)
          have hlt2 := (f i.succ).isLt
          omega⟩
      obtain ⟨i, j, hij, hge⟩ := fin_pigeonhole (by omega : n < m) g
      refine ⟨i.succ, j.succ, fun e => hij (Fin.succ_inj.mp e), ?_⟩
      have hne_i : (f i.succ).val ≠ (f 0).val := fun e => hex ⟨i, Fin.ext e⟩
      have hne_j : (f j.succ).val ≠ (f 0).val := fun e => hex ⟨j, Fin.ext e⟩
      have hv : (g i).val = (g j).val := congrArg Fin.val hge
      dsimp [g] at hv
      by_cases hi : (f i.succ).val < (f 0).val <;> by_cases hj : (f j.succ).val < (f 0).val
      · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext hv
      · simp only [hi, hj, ↓reduceDIte] at hv; omega
      · simp only [hi, hj, ↓reduceDIte] at hv; omega
      · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext (by omega)

/-- Inductive systematic-generator pivoting of 9 independent codewords `z(x_i) ∈ F3^{12}`. -/
private theorem pivot_systematic_gen {K : Type} [CField K]
    (z : (Fin 9 → K) → (Fin 12 → K))
    (hz_add : ∀ x y p, z (fun γ => CRing.add (x γ) (y γ)) p = CRing.add (z x p) (z y p))
    (hz_mul : ∀ c x p, z (fun γ => CRing.mul c (x γ)) p = CRing.mul c (z x p))
    (hz_inj : ∀ x, VecNonzero x → ∃ p : Fin 12, z x p ≠ CRing.zero) :
    ∀ k : Nat, k ≤ 9 →
      ∃ (piv : Fin k → Fin 12) (x : Fin 9 → (Fin 9 → K)),
        (∀ i j : Fin k, piv i = piv j → i = j) ∧
        LinIndep x ∧
        (∀ (i : Fin 9) (j : Fin k), z (x i) (piv j) = if i.val = j.val then CRing.one else CRing.zero)
  | 0, _ => by
    refine ⟨fun j => Fin.elim0 j, fun i γ => kron i γ, fun i => Fin.elim0 i, ?_, fun _ j => Fin.elim0 j⟩
    intro c hc i
    have hi := hc i
    have h1 : (fun p : Fin 9 => CRing.mul (c p) (kron (R := K) p i)) =
              (fun p : Fin 9 => CRing.mul (kron (R := K) i p) (c p)) := by
      funext p; rw [CRing.mul_comm]; congr 1
      by_cases h : p = i
      · subst h; simp [kron]
      · have h' : i ≠ p := fun e => h e.symm
        simp [kron, h, h']
    rw [h1, sumFin_kron_mul] at hi; exact hi
  | k + 1, hk => by
    obtain ⟨piv0, x0, hpiv0_inj, hx0_ind, hx0_piv⟩ := pivot_systematic_gen z hz_add hz_mul hz_inj k (by omega)
    let ik : Fin 9 := ⟨k, by omega⟩
    have hxknz : VecNonzero (x0 ik) := by
      apply Classical.byContradiction; intro h
      have hz : ∀ γ, x0 ik γ = CRing.zero := fun γ => Classical.byContradiction fun hne => h ⟨γ, hne⟩
      have h0 := hx0_ind (kron ik) (fun γ => by rw [sumFin_kron_mul, hz γ]) ik
      simp only [kron, ↓reduceIte] at h0
      exact CField.zero_ne_one h0.symm
    obtain ⟨p, hp⟩ := hz_inj (x0 ik) hxknz
    have hp_fresh : ∀ j : Fin k, p ≠ piv0 j := by
      intro j hpeq
      have h1 := hx0_piv ik j
      have hne : ¬ (ik.val = j.val) := by dsimp [ik]; omega
      simp only [hne, ↓reduceIte] at h1
      rw [hpeq] at hp; exact hp h1
    let invp := CField.inv (z (x0 ik) p)
    let xk' : Fin 9 → K := fun γ => CRing.mul invp (x0 ik γ)
    have hzxk'p : z xk' p = CRing.one := by
      dsimp [xk']; rw [hz_mul]; exact CField.inv_mul_cancel _ hp
    have hzxk'_old : ∀ j : Fin k, z xk' (piv0 j) = CRing.zero := by
      intro j; dsimp [xk']; rw [hz_mul, hx0_piv ik j]
      have hne : ¬ (ik.val = j.val) := by dsimp [ik]; omega
      simp [hne, CRing.mul_zero]
    let x1 : Fin 9 → (Fin 9 → K) := fun i γ =>
      if i = ik then xk' γ
      else CRing.add (x0 i γ) (CRing.mul (CRing.neg (z (x0 i) p)) (xk' γ))
    let piv1 : Fin (k + 1) → Fin 12 := fun j =>
      if hj : j.val < k then piv0 ⟨j.val, hj⟩ else p
    refine ⟨piv1, x1, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp [piv1] at hij
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · simp only [hi, hj, ↓reduceDIte] at hij
        have he := hpiv0_inj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
        exact Fin.ext (by simpa using congrArg Fin.val he)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij.symm (hp_fresh ⟨i.val, hi⟩)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij (hp_fresh ⟨j.val, hj⟩)
      · exact Fin.ext (by omega)
    · -- Elementary row operations preserve `LinIndep`!
      intro c hc i
      let ck_eff : K := CRing.mul invp (CRing.add (c ik)
        (sumFin fun r : Fin 9 => if r = ik then CRing.zero else CRing.mul (c r) (CRing.neg (z (x0 r) p))))
      let c0 : Fin 9 → K := fun r => if r = ik then ck_eff else c r
      have hc0 : ∀ γ, sumFin (fun r : Fin 9 => CRing.mul (c0 r) (x0 r γ)) = CRing.zero := by
        intro γ
        rw [← hc γ]
        -- Compare coefficient of `x0 r γ` on both sides by splitting out `ik`
        have h1 : sumFin (fun r : Fin 9 => CRing.mul (c r) (x1 r γ)) =
                  CRing.add (CRing.mul (c ik) (xk' γ))
                    (sumFin fun r : Fin 9 => if r = ik then CRing.zero else
                      CRing.add (CRing.mul (c r) (x0 r γ)) (CRing.mul (CRing.mul (c r) (CRing.neg (z (x0 r) p))) (xk' γ))) := by
          have hsp : (fun r : Fin 9 => CRing.mul (c r) (x1 r γ)) =
                     (fun r : Fin 9 => CRing.add
                       (CRing.mul (kron ik r) (CRing.mul (c r) (xk' γ)))
                       (if r = ik then CRing.zero else
                         CRing.add (CRing.mul (c r) (x0 r γ)) (CRing.mul (CRing.mul (c r) (CRing.neg (z (x0 r) p))) (xk' γ)))) := by
            funext r
            by_cases hri : r = ik
            · subst hri; simp [x1, kron, CRing.one_mul, CRing.add_zero]
            · have hir : ik ≠ r := fun e => hri e.symm
              simp only [x1, hri, hir, kron, ↓reduceIte, CRing.zero_mul, CRing.zero_add]
              rw [CRing.left_distrib, CRing.mul_assoc]
          rw [hsp, sumFin_add, sumFin_kron_mul]
        have h2 : sumFin (fun r : Fin 9 => if r = ik then CRing.zero else
                      CRing.add (CRing.mul (c r) (x0 r γ)) (CRing.mul (CRing.mul (c r) (CRing.neg (z (x0 r) p))) (xk' γ))) =
                  CRing.add
                    (sumFin fun r : Fin 9 => if r = ik then CRing.zero else CRing.mul (c r) (x0 r γ))
                    (CRing.mul (sumFin fun r : Fin 9 => if r = ik then CRing.zero else CRing.mul (c r) (CRing.neg (z (x0 r) p))) (xk' γ)) := by
          rw [sumFin_mul_right, ← sumFin_add]
          apply sumFin_congr; intro r
          by_cases hri : r = ik
          · simp [hri, CRing.zero_mul, CRing.add_zero]
          · simp [hri]
        rw [h1, h2]
        have h3 : sumFin (fun r : Fin 9 => CRing.mul (c0 r) (x0 r γ)) =
                  CRing.add (CRing.mul ck_eff (x0 ik γ))
                    (sumFin fun r : Fin 9 => if r = ik then CRing.zero else CRing.mul (c r) (x0 r γ)) := by
          have hsp : (fun r : Fin 9 => CRing.mul (c0 r) (x0 r γ)) =
                     (fun r : Fin 9 => CRing.add
                       (CRing.mul (kron ik r) (CRing.mul ck_eff (x0 r γ)))
                       (if r = ik then CRing.zero else CRing.mul (c r) (x0 r γ))) := by
            funext r
            by_cases hri : r = ik
            · subst hri; simp [c0, kron, CRing.one_mul, CRing.add_zero]
            · have hir : ik ≠ r := fun e => hri e.symm
              simp [c0, hri, hir, kron, CRing.zero_mul, CRing.zero_add]
          rw [hsp, sumFin_add, sumFin_kron_mul]
        rw [h3]
        -- Show `ck_eff * x0 ik γ = c ik * xk' γ + (∑_{r ≠ ik} c r * -z(x0 r, p)) * xk' γ`
        have hck : CRing.mul ck_eff (x0 ik γ) =
                   CRing.add (CRing.mul (c ik) (xk' γ))
                     (CRing.mul (sumFin fun r : Fin 9 => if r = ik then CRing.zero else CRing.mul (c r) (CRing.neg (z (x0 r) p))) (xk' γ)) := by
          dsimp [ck_eff, xk']
          rw [← CRing.right_distrib, CRing.mul_comm invp, CRing.mul_assoc]
        rw [hck, CRing.add_assoc, CRing.add_comm _ (sumFin fun r : Fin 9 => if r = ik then CRing.zero else CRing.mul (c r) (x0 r γ))]
      have hc0_all := hx0_ind c0 hc0
      by_cases hik : i = ik
      · rw [hik]
        have h1 := hc0_all ik; dsimp [c0] at h1; simp only [↓reduceIte] at h1
        have hrest : (sumFin fun r : Fin 9 => if r = ik then CRing.zero else CRing.mul (c r) (CRing.neg (z (x0 r) p))) = CRing.zero := by
          have hf : (fun r : Fin 9 => if r = ik then CRing.zero else CRing.mul (c r) (CRing.neg (z (x0 r) p))) = fun _ => CRing.zero := by
            funext r
            by_cases hri : r = ik
            · simp [hri]
            · have hcr := hc0_all r; dsimp [c0] at hcr; simp only [hri, ↓reduceIte] at hcr
              simp [hri, hcr, CRing.zero_mul]
          rw [hf, sumFin_zero]
        dsimp [ck_eff] at h1
        rw [hrest, CRing.add_zero] at h1
        exact (f_mul_eq_zero_iff.mp h1).resolve_left (CField.inv_ne_zero hp)
      · have h1 := hc0_all i; dsimp [c0] at h1; simp only [hik, ↓reduceIte] at h1; exact h1
    · intro i j
      dsimp [piv1]
      by_cases hj : j.val < k
      · simp only [hj, ↓reduceDIte]
        by_cases hik : i = ik
        · rw [hik]
          have h1 : x1 ik = xk' := funext fun γ => by simp [x1]
          rw [h1, hzxk'_old ⟨j.val, hj⟩]
          have hne : ¬ (ik.val = j.val) := by dsimp [ik]; omega
          simp [hne]
        · have h1 : x1 i = fun γ => CRing.add (x0 i γ) (CRing.mul (CRing.neg (z (x0 i) p)) (xk' γ)) :=
            funext fun γ => by simp [x1, hik]
          rw [h1, hz_add, hz_mul, hzxk'_old ⟨j.val, hj⟩, CRing.mul_zero, CRing.add_zero]
          exact hx0_piv i ⟨j.val, hj⟩
      · simp only [hj, ↓reduceDIte]
        have hjk : j.val = k := by omega
        by_cases hik : i = ik
        · rw [hik]
          have h1 : x1 ik = xk' := funext fun γ => by simp [x1]
          rw [h1, hzxk'p]
          have heq : ik.val = j.val := by dsimp [ik]; omega
          simp [heq]
        · have h1 : x1 i = fun γ => CRing.add (x0 i γ) (CRing.mul (CRing.neg (z (x0 i) p)) (xk' γ)) :=
            funext fun γ => by simp [x1, hik]
          rw [h1, hz_add, hz_mul, hzxk'p, CRing.mul_one, CRing.add_right_neg]
          have hne : ¬ (i.val = j.val) := fun h => hik (Fin.ext (by dsimp [ik]; omega))
          simp [hne]

/-- Helper: mapping an injective function preserves `List.Nodup`. -/
private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | x :: xs, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_of_inj hf hnd.2⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    have := hf y x hyx
    subst this
    exact hnd.1 hy

/-- Helper: complement of 9 distinct elements in `Fin 12` has 3 distinct elements disjoint from `piv`. -/
private theorem complement_fin12_of_inj9 (piv : Fin 9 → Fin 12)
    (hinj : ∀ i j : Fin 9, piv i = piv j → i = j) :
    ∃ tails : Fin 3 → Fin 12,
      (∀ r1 r2 : Fin 3, tails r1 = tails r2 → r1 = r2) ∧
      (∀ (i : Fin 9) (r : Fin 3), piv i ≠ tails r) ∧
      (∀ m : Fin 12, (∃ i : Fin 9, piv i = m) ∨ (∃ r : Fin 3, tails r = m)) := by
  let pivList : List (Fin 12) := (List.finRange 9).map piv
  let rem : List (Fin 12) := (List.finRange 12).filter (fun m => !(pivList.contains m))
  have hPivNodup : pivList.Nodup :=
    nodup_map_of_inj (fun i j h => hinj i j h) (List.nodup_finRange 9)
  have hRemNodup : rem.Nodup := (List.nodup_finRange 12).filter _
  have hLenFilter : ∀ (l s : List (Fin 12)), l.Nodup → s.Nodup → (∀ x ∈ s, x ∈ l) →
      (l.filter (fun m => !(s.contains m))).length + s.length = l.length := by
    intro l
    induction l with
    | nil =>
      intro s _ _ hsub
      cases s with
      | nil => simp
      | cons a _ => exact absurd (hsub a (by simp)) (by simp)
    | cons a l ih =>
      intro s hln hsn hsub
      simp only [List.nodup_cons] at hln
      by_cases ha : a ∈ s
      · have hcont : s.contains a = true := by simpa [List.contains_iff_mem] using ha
        simp only [List.filter_cons, hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let s' := s.erase a
        have hs'nd : s'.Nodup := hsn.erase a
        have hs'sub : ∀ x ∈ s', x ∈ l := by
          intro x hx
          have hxne : x ≠ a := fun e => by
            rw [e] at hx
            have hnot : a ∉ s.erase a := List.Nodup.not_mem_erase hsn
            exact hnot hx
          have hxs : x ∈ s := List.mem_of_mem_erase hx
          rcases List.mem_cons.mp (hsub x hxs) with rfl | hxl
          · exact absurd rfl hxne
          · exact hxl
        have hs'len : s'.length + 1 = s.length := by
          have her : (s.erase a).length = s.length - 1 := List.length_erase_of_mem ha
          have hpos : 0 < s.length := List.length_pos_of_mem ha
          change (s.erase a).length + 1 = s.length
          omega
        have hfeq : l.filter (fun m => !(s.contains m)) = l.filter (fun m => !(s'.contains m)) := by
          apply List.filter_congr
          intro m hml
          have hma : m ≠ a := fun e => hln.1 (e ▸ hml)
          have hiff : m ∈ s ↔ m ∈ s' := (List.mem_erase_of_ne hma).symm
          have hc : s.contains m = s'.contains m := by
            rw [Bool.eq_iff_iff]; simp [hiff]
          rw [hc]
        rw [hfeq]
        have hih := ih s' hln.2 hs'nd hs'sub
        simp only [List.length_cons]; omega
      · have hcont : s.contains a = false := by
          cases hc : s.contains a
          · rfl
          · exact absurd (by simpa [List.contains_iff_mem] using hc) ha
        simp only [List.filter_cons, hcont, Bool.not_false, ↓reduceIte, List.length_cons]
        have hsub' : ∀ x ∈ s, x ∈ l := by
          intro x hx
          rcases List.mem_cons.mp (hsub x hx) with rfl | hxl
          · exact absurd hx ha
          · exact hxl
        have hih := ih s hln.2 hsn hsub'
        omega
  have hRemLen : rem.length = 3 := by
    have h := hLenFilter (List.finRange 12) pivList (List.nodup_finRange 12) hPivNodup (fun x _ => List.mem_finRange x)
    have hl12 : (List.finRange 12).length = 12 := List.length_finRange
    have hlp9 : pivList.length = 9 := by simp [pivList]
    change ((List.finRange 12).filter (fun m => !(pivList.contains m))).length = 3
    omega
  refine ⟨fun r => rem[r.val]'(by omega), ?_, ?_, fun m => ?_⟩
  · have hndInj : ∀ (l : List (Fin 12)), l.Nodup →
        ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), l[a]'ha = l[b]'hb → a = b := by
      intro l; induction l with
      | nil => intro _ a _ ha; exact absurd ha (by simp)
      | cons x xs ih =>
        intro hnd a b ha hb heq
        simp only [List.nodup_cons] at hnd
        cases a with
        | zero =>
          cases b with
          | zero => rfl
          | succ b' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact absurd (heq ▸ List.getElem_mem (by simp at hb; omega)) hnd.1
        | succ a' =>
          cases b with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact absurd (heq.symm ▸ List.getElem_mem (by simp at ha; omega)) hnd.1
          | succ b' =>
            simp only [List.getElem_cons_succ] at heq
            exact congrArg Nat.succ (ih hnd.2 a' b' (by simp at ha; omega) (by simp at hb; omega) heq)
    intro r1 r2 heq
    exact Fin.ext (hndInj rem hRemNodup r1.val r2.val (by omega) (by omega) heq)
  · intro i r heq
    dsimp only at heq
    have hmemRem : rem[r.val]'(by omega) ∈ rem := List.getElem_mem (by omega)
    have hfilt := (List.mem_filter.mp hmemRem).2
    have hmemPiv : piv i ∈ pivList := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hcont : pivList.contains (piv i) = true := by simpa [List.contains_iff_mem] using hmemPiv
    rw [← heq, hcont] at hfilt
    exact Bool.noConfusion hfilt
  · by_cases hm : m ∈ pivList
    · left
      rw [List.mem_map] at hm
      obtain ⟨i, _, hi⟩ := hm
      exact ⟨i, hi⟩
    · right
      have hmrem : m ∈ rem := by
        dsimp [rem]; rw [List.mem_filter]
        refine ⟨List.mem_finRange m, ?_⟩
        cases hc : pivList.contains m
        · rfl
        · exact absurd (by simpa [List.contains_iff_mem] using hc) hm
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmrem
      exact ⟨⟨idx, by omega⟩, hget⟩

/-- **Generic Projective-Plane Length-12 Exclusion Theorem over `F3`**:
If every nonzero output slice of `T : Tensor3 F3 6 6 9` has rank `≥ 3`, and no two linearly
independent rank-3 slices lie in the span of the same 4 rank-1 matrices, then `RankGE F3 T 13`! -/
theorem f3_rank_ge_13_of_slice_contract (T : Tensor3 F3 6 6 9)
    (hGe3 : ∀ x : Fin 9 → F3, VecNonzero x → ¬ MatRankLE (contractOut T x) 2)
    (hNoPair4 : ∀ x y : Fin 9 → F3, LinIndep2 x y →
      ∀ (a b : Fin 4 → (Fin 6 → F3)) (cx cy : Fin 4 → F3),
        (∀ α β, contractOut T x α β = sumFin fun r : Fin 4 => CRing.mul (cx r) (CRing.mul (a r α) (b r β))) →
        (∀ α β, contractOut T y α β = sumFin fun r : Fin 4 => CRing.mul (cy r) (CRing.mul (a r α) (b r β))) →
        MatRankLE (contractOut T x) 3 → MatRankLE (contractOut T y) 3 → False) :
    RankGE F3 T 13 := by
  intro r hr
  apply Classical.byContradiction; intro hlt
  have hr12 : HasRank F3 T 12 := hasRank_mono hr (by omega : r ≤ 12)
  obtain ⟨ts, hlen, hev⟩ := hr12
  let U : Fin 12 → Fin 6 → F3 := fun m => (ts[m.val]'(by omega)).u
  let V : Fin 12 → Fin 6 → F3 := fun m => (ts[m.val]'(by omega)).v
  let W : Fin 12 → Fin 9 → F3 := fun m => (ts[m.val]'(by omega)).w
  let z : (Fin 9 → F3) → (Fin 12 → F3) := fun x m => dotFin x (W m)

  -- Fundamental contraction expansion: `contractOut T x α β = ∑_{m : Fin 12} z x m * (U m α * V m β)`
  have hContr : ∀ (x : Fin 9 → F3) (α β : Fin 6),
      contractOut T x α β = sumFin fun m : Fin 12 => CRing.mul (z x m) (CRing.mul (U m α) (V m β)) := by
    intro x α β
    dsimp [contractOut]
    have h1 : ∀ γ : Fin 9, T α β γ = sumFin fun m : Fin 12 => CRing.mul (CRing.mul (U m α) (V m β)) (W m γ) := by
      intro γ
      rw [← hev α β γ]
      have hEvSum : ∀ (ls : List (Rank1Term F3 6 6 9)),
          evalTerms ls α β γ = sumFin fun m : Fin ls.length => CRing.mul (CRing.mul (ls[m.val].u α) (ls[m.val].v β)) (ls[m.val].w γ) := by
        intro ls; induction ls with
        | nil => rfl
        | cons t rest ih =>
          simp only [evalTerms, List.length_cons, sumFin, Fin.val_zero, List.getElem_cons_zero,
                     Fin.val_succ, List.getElem_cons_succ]
          rw [ih]
      rw [hEvSum ts, sumFin_cast' hlen]
    have h2 : (fun γ : Fin 9 => CRing.mul (x γ) (T α β γ)) =
              (fun γ : Fin 9 => sumFin fun m : Fin 12 => CRing.mul (CRing.mul (x γ) (W m γ)) (CRing.mul (U m α) (V m β))) := by
      funext γ; rw [h1 γ, sumFin_mul_left]
      apply sumFin_congr; intro m
      rw [CRing.mul_comm (CRing.mul (U m α) (V m β)) (W m γ), ← CRing.mul_assoc]
    rw [h2, sumFin_swap]
    apply sumFin_congr; intro m
    dsimp [z, dotFin]; exact (sumFin_mul_right _ _).symm

  -- Helper: if `z x` vanishes outside `k` distinct slots `s : Fin k → Fin 12`, then `contractOut T x` is their sum!
  have hSupportSum : ∀ {k : Nat} (s : Fin k → Fin 12),
      (∀ i j : Fin k, s i = s j → i = j) →
      ∀ (x : Fin 9 → F3),
      (∀ m : Fin 12, (∀ i : Fin k, s i ≠ m) → z x m = CRing.zero) →
      ∀ α β : Fin 6, contractOut T x α β =
        sumFin fun i : Fin k => CRing.mul (z x (s i)) (CRing.mul (U (s i) α) (V (s i) β)) := by
    intro k s hs_inj x hsupp α β
    rw [hContr x α β]
    -- Show `∑_{m : Fin 12} f m = ∑_{i : Fin k} f (s i)` when `f` vanishes outside `range s`
    let f : Fin 12 → F3 := fun m => CRing.mul (z x m) (CRing.mul (U m α) (V m β))
    have hf0 : ∀ m : Fin 12, (∀ i : Fin k, s i ≠ m) → f m = CRing.zero := by
      intro m hm; dsimp [f]; rw [hsupp m hm, CRing.zero_mul]
    have hGen : ∀ (n : Nat) (g : Fin n → F3) (t : Fin k → Fin n),
        (∀ i j : Fin k, t i = t j → i = j) →
        (∀ m : Fin n, (∀ i : Fin k, t i ≠ m) → g m = CRing.zero) →
        sumFin g = sumFin fun i : Fin k => g (t i) := by
      intro n g t ht_inj hg0
      have hInd : ∀ (l : List (Fin n)), l.Nodup →
          (∀ m : Fin n, m ∉ l → g m = CRing.zero) →
          sumFin g = l.foldr (fun m acc => CRing.add (g m) acc) CRing.zero := by
        intro l
        -- Express `sumFin g` as foldr over `List.finRange n`
        have hFinRange : ∀ (N : Nat) (h : Fin N → F3),
            sumFin h = (List.finRange N).foldr (fun m acc => CRing.add (h m) acc) CRing.zero := by
          intro N; induction N with
          | zero => intro _; rfl
          | succ N ih =>
            intro h
            rw [List.finRange_succ, List.foldr_cons, sumFin, List.foldr_map]
            congr 1; exact ih (fun i => h i.succ)
        -- Helper: foldr on a sublist containing all nonzero elements equals foldr on the full list
        have hFoldEq : ∀ (a b : List (Fin n)), a.Nodup → b.Nodup →
            (∀ m, m ∈ a → m ∉ b → g m = CRing.zero) →
            (∀ m, m ∈ b → m ∉ a → g m = CRing.zero) →
            a.foldr (fun m acc => CRing.add (g m) acc) CRing.zero =
            b.foldr (fun m acc => CRing.add (g m) acc) CRing.zero := by
          intro a; induction a with
          | nil =>
            intro b _ _ _ hba
            have hnil : ∀ ls : List (Fin n), (∀ m ∈ ls, g m = CRing.zero) →
                CRing.zero = ls.foldr (fun m acc => CRing.add (g m) acc) CRing.zero := by
              intro ls; induction ls with
              | nil => intro _; rfl
              | cons y ys ihy =>
                intro hy
                simp only [List.foldr_cons]
                rw [hy y (by simp), CRing.zero_add]
                exact ihy (fun m hm => hy m (by simp [hm]))
            exact hnil b (fun m hm => hba m hm (by simp))
          | cons x xs iha =>
            intro b hndA hndB hab hba
            simp only [List.nodup_cons] at hndA
            simp only [List.foldr_cons]
            by_cases hxb : x ∈ b
            · have hfoldErase : ∀ (ls : List (Fin n)), ls.Nodup → x ∈ ls →
                  ls.foldr (fun m acc => CRing.add (g m) acc) CRing.zero =
                  CRing.add (g x) ((ls.erase x).foldr (fun m acc => CRing.add (g m) acc) CRing.zero) := by
                intro ls; induction ls with
                | nil => intro _ h; exact absurd h (by simp)
                | cons y ys ihls =>
                  intro hnd hmem
                  simp only [List.nodup_cons] at hnd
                  by_cases hxy : y = x
                  · subst hxy; simp [List.erase_cons_head]
                  · have hbeq : (y == x) = false := by
                      cases h : (y == x)
                      · rfl
                      · exact absurd (by simpa using h) hxy
                    have hxys : x ∈ ys := (List.mem_cons.mp hmem).resolve_left (fun e => hxy e.symm)
                    simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.foldr_cons]
                    rw [ihls hnd.2 hxys, ← CRing.add_assoc, CRing.add_comm (g y) (g x), CRing.add_assoc]
              rw [hfoldErase b hndB hxb]
              congr 1
              apply iha (b.erase x) hndA.2 (hndB.erase x)
              · intro m hmx hmnb
                have hmxne : m ≠ x := fun e => hndA.1 (e ▸ hmx)
                exact hab m (by simp [hmx]) (fun hmb => hmnb ((List.mem_erase_of_ne hmxne).mpr hmb))
              · intro m hmb hmna
                have hmxne : m ≠ x := fun e => List.Nodup.not_mem_erase hndB (e ▸ hmb)
                exact hba m (List.mem_of_mem_erase hmb) (fun hma => by
                  rcases List.mem_cons.mp hma with rfl | hmxs
                  · exact hmxne rfl
                  · exact hmna hmxs)
            · rw [hab x (by simp) hxb, CRing.zero_add]
              apply iha b hndA.2 hndB
              · intro m hmx hmnb; exact hab m (by simp [hmx]) hmnb
              · intro m hmb hmna
                have hmxne : m ≠ x := fun e => hxb (e ▸ hmb)
                exact hba m hmb (fun hma => by
                  rcases List.mem_cons.mp hma with rfl | hmxs
                  · exact hmxne rfl
                  · exact hmna hmxs)
        intro hnd hmiss
        rw [hFinRange n g]
        exact hFoldEq (List.finRange n) l (List.nodup_finRange n) hnd
          (fun m _ hm => hmiss m hm) (fun m _ hm => absurd (List.mem_finRange m) hm)
      have hFinRangeK : ∀ (K' : Nat) (h : Fin K' → F3),
          sumFin h = (List.finRange K').foldr (fun i acc => CRing.add (h i) acc) CRing.zero := by
        intro K'; induction K' with
        | zero => intro _; rfl
        | succ K' ih =>
          intro h
          rw [List.finRange_succ, List.foldr_cons, sumFin, List.foldr_map]
          congr 1; exact ih (fun i => h i.succ)
      rw [hInd ((List.finRange k).map t)
            (nodup_map_of_inj (fun i j h => ht_inj i j h) (List.nodup_finRange k))
            (fun m hm => hg0 m (fun i hi => hm (List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩)))]
      rw [hFinRangeK k (fun i => g (t i)), List.foldr_map]
    exact hGen 12 f s hs_inj hf0

  -- Helper: a `k`-term sum `∑_{i : Fin k} c_i * (a_i ⊗ b_i)` gives `MatRankLE ... k`!
  have hSumToRankLE : ∀ {k : Nat} (a b : Fin k → Fin 6 → F3) (c : Fin k → F3) (M : Fin 6 → Fin 6 → F3),
      (∀ α β, M α β = sumFin fun i : Fin k => CRing.mul (c i) (CRing.mul (a i α) (b i β))) →
      MatRankLE M k := by
    intro k a b c M hM
    let tsM : List (MatRank1 F3 6 6) := (List.finRange k).map fun i => ⟨fun α => CRing.mul (c i) (a i α), b i⟩
    refine ⟨tsM, by simp [tsM], fun α β => ?_⟩
    rw [hM α β]
    have hEv : ∀ (K' : Nat) (a' b' : Fin K' → Fin 6 → F3) (c' : Fin K' → F3),
        evalMatTerms ((List.finRange K').map fun i => ⟨fun α' => CRing.mul (c' i) (a' i α'), b' i⟩) α β =
        sumFin fun i : Fin K' => CRing.mul (c' i) (CRing.mul (a' i α) (b' i β)) := by
      intro K'; induction K' with
      | zero => intro _ _ _; rfl
      | succ K' ih =>
        intro a' b' c'
        rw [List.finRange_succ, List.map_cons, evalMatTerms, sumFin, List.map_map]
        rw [CRing.mul_assoc]
        congr 1
        exact ih (fun i => a' i.succ) (fun i => b' i.succ) (fun i => c' i.succ)
    exact hEv k a b c

  -- Helper: if `z x` vanishes outside 2 slots `s0, s1`, then `x` cannot be nonzero!
  have hNotSupp2 : ∀ (x : Fin 9 → F3) (s0 s1 : Fin 12), VecNonzero x →
      (∀ m : Fin 12, m ≠ s0 → m ≠ s1 → z x m = CRing.zero) → False := by
    intro x s0 s1 hxnz hsupp
    apply hGe3 x hxnz
    by_cases h01 : s0 = s1
    · subst h01
      let s : Fin 1 → Fin 12 := fun _ => s0
      have hEq := hSupportSum s (fun i j _ => Subsingleton.elim i j) x (fun m hm => hsupp m (fun e => hm 0 e.symm) (fun e => hm 0 e.symm))
      exact matRankLE_mono (hSumToRankLE (fun i => U (s i)) (fun i => V (s i)) (fun i => z x (s i)) _ hEq) (by decide)
    · let s : Fin 2 → Fin 12 := fun i => if i = 0 then s0 else s1
      have hinj : ∀ i j : Fin 2, s i = s j → i = j := by
        intro i j hij
        rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
        have hiv : iv = 0 ∨ iv = 1 := by omega
        have hjv : jv = 0 ∨ jv = 1 := by omega
        rcases hiv with rfl | rfl <;> rcases hjv with rfl | rfl
        · rfl
        · exact absurd hij h01
        · exact absurd hij.symm h01
        · rfl
      have hEq := hSupportSum s hinj x (fun m hm => hsupp m (fun e => hm 0 e.symm) (fun e => hm 1 e.symm))
      exact hSumToRankLE (fun i => U (s i)) (fun i => V (s i)) (fun i => z x (s i)) _ hEq

  -- Linearity & injectivity of `z`
  have hz_add : ∀ x y p, z (fun γ => CRing.add (x γ) (y γ)) p = CRing.add (z x p) (z y p) := by
    intro x y p; dsimp [z, dotFin]
    have hf : (fun γ => CRing.mul (CRing.add (x γ) (y γ)) (W p γ)) =
              (fun γ => CRing.add (CRing.mul (x γ) (W p γ)) (CRing.mul (y γ) (W p γ))) := by
      funext γ; exact CRing.right_distrib _ _ _
    rw [hf, sumFin_add]
  have hz_mul : ∀ c x p, z (fun γ => CRing.mul c (x γ)) p = CRing.mul c (z x p) := by
    intro c x p; dsimp [z, dotFin]
    have hf : (fun γ => CRing.mul (CRing.mul c (x γ)) (W p γ)) =
              (fun γ => CRing.mul c (CRing.mul (x γ) (W p γ))) := by
      funext γ; exact CRing.mul_assoc _ _ _
    rw [hf, ← sumFin_mul_left]
  have hz_inj : ∀ x, VecNonzero x → ∃ p : Fin 12, z x p ≠ CRing.zero := by
    intro x hxnz
    apply Classical.byContradiction; intro h
    exact hNotSupp2 x 0 0 hxnz (fun m _ _ => Classical.byContradiction fun hne => h ⟨m, hne⟩)

  -- Step 1: Pivot to a systematic generator (`piv : Fin 9 → Fin 12`, `tslots : Fin 3 → Fin 12`)
  obtain ⟨piv, x, hpiv_inj, hx_ind, hx_piv⟩ := pivot_systematic_gen z hz_add hz_mul hz_inj 9 (by omega)
  obtain ⟨tslots, hts_inj, hts_disj, hts_cov⟩ := complement_fin12_of_inj9 piv hpiv_inj

  -- Step 2: Classify the 9 tail vectors `tailVec i r = z (x i) (tslots r)` into 7 classes!
  let tailVec : Fin 9 → Fin 3 → F3 := fun i r => z (x i) (tslots r)
  let tailClass : Fin 9 → Fin 7 := fun i =>
    if tailVec i 0 = CRing.zero then ⟨0, by decide⟩
    else if tailVec i 1 = CRing.zero then ⟨1, by decide⟩
    else if tailVec i 2 = CRing.zero then ⟨2, by decide⟩
    else
      let s := CField.inv (tailVec i 0)
      let a := CRing.mul s (tailVec i 1)
      let b := CRing.mul s (tailVec i 2)
      if a = CRing.one then
        if b = CRing.one then ⟨3, by decide⟩ else ⟨4, by decide⟩
      else
        if b = CRing.one then ⟨5, by decide⟩ else ⟨6, by decide⟩

  obtain ⟨i, j, hij, hcls⟩ := fin_pigeonhole (by decide : 7 < 9) tailClass

  -- Helper: `x i` and `x j` are linearly independent!
  have hxij_ind : LinIndep2 (x i) (x j) := by
    intro a b hab
    let c : Fin 9 → F3 := fun k => if k = i then a else if k = j then b else CRing.zero
    have hc : ∀ γ, sumFin (fun k : Fin 9 => CRing.mul (c k) (x k γ)) = CRing.zero := by
      intro γ
      have hsp : (fun k : Fin 9 => CRing.mul (c k) (x k γ)) =
                 (fun k : Fin 9 => CRing.add
                   (CRing.mul (kron i k) (CRing.mul a (x k γ)))
                   (CRing.mul (kron j k) (CRing.mul b (x k γ)))) := by
        funext k
        by_cases hki : k = i
        · subst hki; have hji : j ≠ k := hij.symm
          simp [c, kron, hji, CRing.one_mul, CRing.zero_mul, CRing.add_zero]
        · have hik : i ≠ k := fun e => hki e.symm
          by_cases hkj : k = j
          · subst hkj; simp [c, kron, hki, hik, CRing.one_mul, CRing.zero_mul, CRing.zero_add]
          · have hjk : j ≠ k := fun e => hkj e.symm
            simp [c, kron, hki, hik, hkj, hjk, CRing.zero_mul, CRing.add_zero]
      rw [hsp, sumFin_add, sumFin_kron_mul, sumFin_kron_mul]
      exact hab γ
    have hi0 := hx_ind c hc i
    have hj0 := hx_ind c hc j
    dsimp [c] at hi0 hj0
    simp only [↓reduceIte, hij.symm] at hi0 hj0
    exact ⟨hi0, hj0⟩

  -- Helper: handle classes 0, 1, 2 (both `tailVec i` and `tailVec j` vanish at the same tail index `r0`)!
  have hSameZeroTail : ∀ (r0 r1 r2 : Fin 3), r1 ≠ r2 → r0 ≠ r1 → r0 ≠ r2 →
      tailVec i r0 = CRing.zero → tailVec j r0 = CRing.zero → False := by
    intro r0 r1 r2 hr12 hr01 hr02 hi0 hj0
    have hcover3 : ∀ r : Fin 3, r = r0 ∨ r = r1 ∨ r = r2 := by
      intro r
      rcases r with ⟨rv, hr⟩; rcases r0 with ⟨v0, h0⟩; rcases r1 with ⟨v1, h1⟩; rcases r2 with ⟨v2, h2⟩
      have hne12 : v1 ≠ v2 := fun e => hr12 (Fin.ext e)
      have hne01 : v0 ≠ v1 := fun e => hr01 (Fin.ext e)
      have hne02 : v0 ≠ v2 := fun e => hr02 (Fin.ext e)
      have : rv = v0 ∨ rv = v1 ∨ rv = v2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    -- 4 slots: `{piv i, piv j, tslots r1, tslots r2}`!
    let s4 : Fin 4 → Fin 12 := fun q =>
      match q.val with | 0 => piv i | 1 => piv j | 2 => tslots r1 | _ => tslots r2
    have hs4_inj : ∀ a b : Fin 4, s4 a = s4 b → a = b := by
      intro a b hab
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      have hav : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 := by omega
      have hbv : bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3 := by omega
      rcases hav with rfl | rfl | rfl | rfl <;> rcases hbv with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (hpiv_inj i j hab) hij
      · exact absurd hab (hts_disj i r1)
      · exact absurd hab (hts_disj i r2)
      · exact absurd (hpiv_inj j i hab) hij.symm
      · rfl
      · exact absurd hab (hts_disj j r1)
      · exact absurd hab (hts_disj j r2)
      · exact absurd hab.symm (hts_disj i r1)
      · exact absurd hab.symm (hts_disj j r1)
      · rfl
      · exact absurd (hts_inj r1 r2 hab) hr12
      · exact absurd hab.symm (hts_disj i r2)
      · exact absurd hab.symm (hts_disj j r2)
      · exact absurd (hts_inj r2 r1 hab) hr12.symm
      · rfl
    -- 3 slots for `x i`: `{piv i, tslots r1, tslots r2}`
    let s3i : Fin 3 → Fin 12 := fun q => match q.val with | 0 => piv i | 1 => tslots r1 | _ => tslots r2
    have hs3i_inj : ∀ a b : Fin 3, s3i a = s3i b → a = b := by
      intro a b hab
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      have hav : av = 0 ∨ av = 1 ∨ av = 2 := by omega
      have hbv : bv = 0 ∨ bv = 1 ∨ bv = 2 := by omega
      rcases hav with rfl | rfl | rfl <;> rcases hbv with rfl | rfl | rfl
      · rfl
      · exact absurd hab (hts_disj i r1)
      · exact absurd hab (hts_disj i r2)
      · exact absurd hab.symm (hts_disj i r1)
      · rfl
      · exact absurd (hts_inj r1 r2 hab) hr12
      · exact absurd hab.symm (hts_disj i r2)
      · exact absurd (hts_inj r2 r1 hab) hr12.symm
      · rfl
    -- 3 slots for `x j`: `{piv j, tslots r1, tslots r2}`
    let s3j : Fin 3 → Fin 12 := fun q => match q.val with | 0 => piv j | 1 => tslots r1 | _ => tslots r2
    have hs3j_inj : ∀ a b : Fin 3, s3j a = s3j b → a = b := by
      intro a b hab
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      have hav : av = 0 ∨ av = 1 ∨ av = 2 := by omega
      have hbv : bv = 0 ∨ bv = 1 ∨ bv = 2 := by omega
      rcases hav with rfl | rfl | rfl <;> rcases hbv with rfl | rfl | rfl
      · rfl
      · exact absurd hab (hts_disj j r1)
      · exact absurd hab (hts_disj j r2)
      · exact absurd hab.symm (hts_disj j r1)
      · rfl
      · exact absurd (hts_inj r1 r2 hab) hr12
      · exact absurd hab.symm (hts_disj j r2)
      · exact absurd (hts_inj r2 r1 hab) hr12.symm
      · rfl
    have hSuppI : ∀ m : Fin 12, (∀ q : Fin 3, s3i q ≠ m) → z (x i) m = CRing.zero := by
      intro m hm
      rcases hts_cov m with ⟨k, rfl⟩ | ⟨r, rfl⟩
      · rw [hx_piv i k]
        have hne : ¬ (i.val = k.val) := fun e => hm 0 (by dsimp [s3i]; rw [show i = k from Fin.ext e]; rfl)
        simp [hne]
      · rcases hcover3 r with rfl | rfl | rfl
        · exact hi0
        · exact absurd rfl (hm 1)
        · exact absurd rfl (hm 2)
    have hSuppJ : ∀ m : Fin 12, (∀ q : Fin 3, s3j q ≠ m) → z (x j) m = CRing.zero := by
      intro m hm
      rcases hts_cov m with ⟨k, rfl⟩ | ⟨r, rfl⟩
      · rw [hx_piv j k]
        have hne : ¬ (j.val = k.val) := fun e => hm 0 (by dsimp [s3j]; rw [show j = k from Fin.ext e]; rfl)
        simp [hne]
      · rcases hcover3 r with rfl | rfl | rfl
        · exact hj0
        · exact absurd rfl (hm 1)
        · exact absurd rfl (hm 2)
    have hSuppI4 : ∀ m : Fin 12, (∀ q : Fin 4, s4 q ≠ m) → z (x i) m = CRing.zero :=
      fun m hm => hSuppI m (fun q => by
        rcases q with ⟨qv, hq⟩; have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact hm 0
        · exact hm 2
        · exact hm 3)
    have hSuppJ4 : ∀ m : Fin 12, (∀ q : Fin 4, s4 q ≠ m) → z (x j) m = CRing.zero :=
      fun m hm => hSuppJ m (fun q => by
        rcases q with ⟨qv, hq⟩; have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact hm 1
        · exact hm 2
        · exact hm 3)
    exact hNoPair4 (x i) (x j) hxij_ind
      (fun q => U (s4 q)) (fun q => V (s4 q)) (fun q => z (x i) (s4 q)) (fun q => z (x j) (s4 q))
      (hSupportSum s4 hs4_inj (x i) hSuppI4)
      (hSupportSum s4 hs4_inj (x j) hSuppJ4)
      (hSumToRankLE (fun q => U (s3i q)) (fun q => V (s3i q)) (fun q => z (x i) (s3i q)) _ (hSupportSum s3i hs3i_inj (x i) hSuppI))
      (hSumToRankLE (fun q => U (s3j q)) (fun q => V (s3j q)) (fun q => z (x j) (s3j q)) _ (hSupportSum s3j hs3j_inj (x j) hSuppJ))

  -- Case split on `tailClass i = tailClass j`!
  dsimp [tailClass] at hcls
  by_cases hi0 : tailVec i 0 = CRing.zero
  · simp only [hi0, ↓reduceIte] at hcls
    by_cases hj0 : tailVec j 0 = CRing.zero
    · exact hSameZeroTail 0 1 2 (by decide) (by decide) (by decide) hi0 hj0
    · simp only [hj0, ↓reduceIte] at hcls
      split at hcls <;> try exact absurd (congrArg Fin.val hcls) (by decide)
      split at hcls <;> try exact absurd (congrArg Fin.val hcls) (by decide)
      split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
  · simp only [hi0, ↓reduceIte] at hcls
    by_cases hj0 : tailVec j 0 = CRing.zero
    · simp only [hj0, ↓reduceIte] at hcls
      split at hcls <;> try exact absurd (congrArg Fin.val hcls) (by decide)
      split at hcls <;> try exact absurd (congrArg Fin.val hcls) (by decide)
      split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
    · simp only [hj0, ↓reduceIte] at hcls
      by_cases hi1 : tailVec i 1 = CRing.zero
      · simp only [hi1, ↓reduceIte] at hcls
        by_cases hj1 : tailVec j 1 = CRing.zero
        · exact hSameZeroTail 1 0 2 (by decide) (by decide) (by decide) hi1 hj1
        · simp only [hj1, ↓reduceIte] at hcls
          split at hcls <;> try exact absurd (congrArg Fin.val hcls) (by decide)
          split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
      · simp only [hi1, ↓reduceIte] at hcls
        by_cases hj1 : tailVec j 1 = CRing.zero
        · simp only [hj1, ↓reduceIte] at hcls
          split at hcls <;> try exact absurd (congrArg Fin.val hcls) (by decide)
          split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
        · simp only [hj1, ↓reduceIte] at hcls
          by_cases hi2 : tailVec i 2 = CRing.zero
          · simp only [hi2, ↓reduceIte] at hcls
            by_cases hj2 : tailVec j 2 = CRing.zero
            · exact hSameZeroTail 2 0 1 (by decide) (by decide) (by decide) hi2 hj2
            · simp only [hj2, ↓reduceIte] at hcls
              split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
          · simp only [hi2, ↓reduceIte] at hcls
            by_cases hj2 : tailVec j 2 = CRing.zero
            · simp only [hj2, ↓reduceIte] at hcls
              split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
            · simp only [hj2, ↓reduceIte] at hcls
              -- Full support! Both normalized tail vectors coincide in `F3`!
              let si := CField.inv (tailVec i 0)
              let sj := CField.inv (tailVec j 0)
              have hsi_ne : si ≠ CRing.zero := CField.inv_ne_zero hi0
              have hsj_ne : sj ≠ CRing.zero := CField.inv_ne_zero hj0
              -- In `F3`, every nonzero element is either `1` or `2` (`≠ 0 ∧ ≠ 1 → = 2`)
              have hf3_eq_of_nz : ∀ u v : F3, u ≠ CRing.zero → v ≠ CRing.zero →
                  (u = CRing.one ↔ v = CRing.one) → u = v := by
                intro u v hu hv hiff
                rcases u with ⟨uv, hu'⟩; rcases v with ⟨vv, hv'⟩
                have huv : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
                have hvv : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
                rcases huv with rfl | rfl | rfl
                · exact absurd rfl hu
                · have : (⟨vv, hv'⟩ : F3) = CRing.one := hiff.mp rfl
                  exact this.symm
                · rcases hvv with rfl | rfl | rfl
                  · exact absurd rfl hv
                  · have h21 : (2 : Nat) = 1 := congrArg Fin.val (hiff.mpr rfl)
                    omega
                  · rfl
              have hEqTail : ∀ r : Fin 3, CRing.mul si (tailVec i r) = CRing.mul sj (tailVec j r) := by
                have h0 : CRing.mul si (tailVec i 0) = CRing.mul sj (tailVec j 0) := by
                  dsimp [si, sj]; rw [CField.inv_mul_cancel _ hi0, CField.inv_mul_cancel _ hj0]
                have h1 : CRing.mul si (tailVec i 1) = CRing.mul sj (tailVec j 1) := by
                  apply hf3_eq_of_nz _ _ (CField.mul_ne_zero hsi_ne hi1) (CField.mul_ne_zero hsj_ne hj1)
                  constructor
                  · intro h; by_cases h' : CRing.mul sj (tailVec j 1) = CRing.one
                    · exact h'
                    · dsimp only [si, sj] at h h'
                      simp only [h, h', ↓reduceIte] at hcls
                      split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
                  · intro h; by_cases h' : CRing.mul si (tailVec i 1) = CRing.one
                    · exact h'
                    · dsimp only [si, sj] at h h'
                      simp only [h, h', ↓reduceIte] at hcls
                      split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
                have h2' : CRing.mul si (tailVec i 2) = CRing.mul sj (tailVec j 2) := by
                  apply hf3_eq_of_nz _ _ (CField.mul_ne_zero hsi_ne hi2) (CField.mul_ne_zero hsj_ne hj2)
                  constructor
                  · intro h; by_cases h' : CRing.mul sj (tailVec j 2) = CRing.one
                    · exact h'
                    · dsimp only [si, sj] at h h'
                      simp only [h, h', ↓reduceIte] at hcls
                      split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
                  · intro h; by_cases h' : CRing.mul si (tailVec i 2) = CRing.one
                    · exact h'
                    · dsimp only [si, sj] at h h'
                      simp only [h, h', ↓reduceIte] at hcls
                      split at hcls <;> split at hcls <;> exact absurd (congrArg Fin.val hcls) (by decide)
                intro r; rcases r with ⟨rv, hr⟩
                have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
                rcases this with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2'
              -- Form `y = si • x i - sj • x j ≠ 0`, supported ONLY on `{piv i, piv j}`!
              let y : Fin 9 → F3 := fun γ => CRing.add (CRing.mul si (x i γ)) (CRing.mul (CRing.neg sj) (x j γ))
              have hynz : VecNonzero y := by
                apply Classical.byContradiction; intro h
                have hyz : ∀ γ, y γ = CRing.zero := fun γ => Classical.byContradiction fun hne => h ⟨γ, hne⟩
                exact hsi_ne (hxij_ind si (CRing.neg sj) hyz).1
              apply hNotSupp2 y (piv i) (piv j) hynz
              intro m hmi hmj
              dsimp [y]
              rw [hz_add, hz_mul, hz_mul]
              rcases hts_cov m with ⟨k, rfl⟩ | ⟨r, rfl⟩
              · rw [hx_piv i k, hx_piv j k]
                have hki : ¬ (i.val = k.val) := fun e => hmi (by rw [Fin.ext e])
                have hkj : ¬ (j.val = k.val) := fun e => hmj (by rw [Fin.ext e])
                simp [hki, hkj, CRing.mul_zero, CRing.add_zero]
              · change CRing.add (CRing.mul si (tailVec i r)) (CRing.mul (CRing.neg sj) (tailVec j r)) = CRing.zero
                rw [CRing.neg_mul, hEqTail r, CRing.add_right_neg]

/-! ## 5. Instantiation for `ss3`, `sw3`, and `ww3` over `F3` and `Int` -/

/-- Reshape a 9-vector `x : Fin 9 → K` into a `3 × 3` matrix `X i k = x (3 * i + k)`. -/
private def vecToMat3 {K : Type} (x : Fin 9 → K) : Fin 3 → Fin 3 → K :=
  fun i k => x ⟨3 * i.val + k.val, by omega⟩

/-- One-time entrywise equality bridging `TP_spec 3 κa κb` (`ss3`, `sw3`, `ww3`) to `sliceMat sa sb` over `F3`. -/
private def checkTensorMatchesSliceF3 (T : Tensor3 Int 6 6 9) (sa sb : F3) : Bool :=
  allFin 6 fun α => allFin 6 fun β => allFin 9 fun γ =>
    decide (intToF3.toFun (T α β γ) =
      sumFin fun j : Fin 3 =>
        CRing.mul (unpack6 sa (kron α) ⟨γ.val / 3, by omega⟩ j)
                  (unpack6 sb (kron β) j ⟨γ.val % 3, by omega⟩))

private theorem contractOut_eq_sliceMat_of_check {T : Tensor3 Int 6 6 9} {sa sb : F3}
    (hCheck : checkTensorMatchesSliceF3 T sa sb = true) (x : Fin 9 → F3) (α β : Fin 6) :
    contractOut (mapTensor intToF3 T) x α β = sliceMat sa sb (vecToMat3 x) α β := by
  have hEntry : ∀ γ : Fin 9, mapTensor intToF3 T α β γ =
      sumFin fun j : Fin 3 =>
        CRing.mul (unpack6 sa (kron α) ⟨γ.val / 3, by omega⟩ j)
                  (unpack6 sb (kron β) j ⟨γ.val % 3, by omega⟩) := by
    intro γ
    unfold checkTensorMatchesSliceF3 at hCheck
    rw [allFin_iff] at hCheck; have h1 := hCheck α; rw [allFin_iff] at h1
    have h2 := h1 β; rw [allFin_iff] at h2
    exact of_decide_eq_true (h2 γ)
  dsimp [contractOut, sliceMat]
  -- Split `sumFin` over `Fin 9` into `i : Fin 3` and `k : Fin 3`
  have hSplit9 : ∀ f : Fin 9 → F3,
      sumFin f = sumFin fun i : Fin 3 => sumFin fun k : Fin 3 => f ⟨3 * i.val + k.val, by omega⟩ := by
    intro f
    change CRing.add (f 0) (CRing.add (f 1) (CRing.add (f 2) (CRing.add (f 3) (CRing.add (f 4) (CRing.add (f 5) (CRing.add (f 6) (CRing.add (f 7) (CRing.add (f 8) CRing.zero)))))))) = _
    rw [sumFin3_eq, sumFin3_eq, sumFin3_eq, sumFin3_eq, CRing.add_zero]
    simp only [CRing.add_assoc]; rfl
  rw [hSplit9]
  apply sumFin_congr; intro i
  rw [sumFin_swap]
  apply sumFin_congr; intro k
  rw [hEntry ⟨3 * i.val + k.val, by omega⟩, sumFin_mul_left]
  apply sumFin_congr; intro j
  have hdiv : (⟨(3 * i.val + k.val) / 3, by omega⟩ : Fin 3) = i := Fin.ext (by dsimp only; have := i.isLt; have := k.isLt; omega)
  have hmod : (⟨(3 * i.val + k.val) % 3, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp only; have := i.isLt; have := k.isLt; omega)
  rw [hdiv, hmod]; rfl

private theorem f3_rank_ge_13_of_check {T : Tensor3 Int 6 6 9} {sa sb : F3}
    (hsa : sa = CRing.one ∨ sa = CRing.neg CRing.one)
    (hsb : sb = CRing.one ∨ sb = CRing.neg CRing.one)
    (hCheck : checkTensorMatchesSliceF3 T sa sb = true) :
    RankGE F3 (mapTensor intToF3 T) 13 := by
  apply f3_rank_ge_13_of_slice_contract (mapTensor intToF3 T)
  · intro x hxnz
    have hEq : contractOut (mapTensor intToF3 T) x = sliceMat sa sb (vecToMat3 x) :=
      funext fun α => funext fun β => contractOut_eq_sliceMat_of_check hCheck x α β
    rw [hEq]
    apply sliceMat_rank_ge_3 hsa hsb
    intro hz
    obtain ⟨γ, hγ⟩ := hxnz
    have h0 := hz ⟨γ.val / 3, by omega⟩ ⟨γ.val % 3, by omega⟩
    dsimp [vecToMat3] at h0
    have hidx : (⟨3 * (γ.val / 3) + γ.val % 3, by omega⟩ : Fin 9) = γ := Fin.ext (by dsimp only; have := γ.isLt; omega)
    rw [hidx] at h0
    exact hγ h0
  · intro x y hxy a b cx cy hx hy hx3 hy3
    have hEqX : contractOut (mapTensor intToF3 T) x = sliceMat sa sb (vecToMat3 x) :=
      funext fun α => funext fun β => contractOut_eq_sliceMat_of_check hCheck x α β
    have hEqY : contractOut (mapTensor intToF3 T) y = sliceMat sa sb (vecToMat3 y) :=
      funext fun α => funext fun β => contractOut_eq_sliceMat_of_check hCheck y α β
    rw [hEqX] at hx hx3; rw [hEqY] at hy hy3
    apply sliceMat_pair_not_span4 hsa hsb (X := vecToMat3 x) (Y := vecToMat3 y) _ a b cx cy hx hy hx3 hy3
    intro c1 c2 hc
    apply hxy c1 c2
    intro γ
    have h0 := hc ⟨γ.val / 3, by omega⟩ ⟨γ.val % 3, by omega⟩
    dsimp [vecToMat3] at h0
    have hidx : (⟨3 * (γ.val / 3) + γ.val % 3, by omega⟩ : Fin 9) = γ := Fin.ext (by dsimp only; have := γ.isLt; omega)
    rw [hidx] at h0
    exact h0

/-- **Ternary Rank Lower Bound for `ss3`**: `R_{F3}(ss3) ≥ 13` (100% kernel-verified, SAT-free). -/
theorem ss3_f3_rank_ge_13 : RankGE F3 (mapTensor intToF3 ss3) 13 :=
  f3_rank_ge_13_of_check (sa := CRing.one) (sb := CRing.one) (Or.inl rfl) (Or.inl rfl) (by decide)

/-- **Ternary Rank Lower Bound for `sw3`**: `R_{F3}(sw3) ≥ 13` (100% kernel-verified, SAT-free). -/
theorem sw3_f3_rank_ge_13 : RankGE F3 (mapTensor intToF3 sw3) 13 :=
  f3_rank_ge_13_of_check (sa := CRing.one) (sb := CRing.neg CRing.one) (Or.inl rfl) (Or.inr rfl) (by decide)

/-- **Ternary Rank Lower Bound for `ww3`**: `R_{F3}(ww3) ≥ 13` (100% kernel-verified, SAT-free). -/
theorem ww3_f3_rank_ge_13 : RankGE F3 (mapTensor intToF3 ww3) 13 :=
  f3_rank_ge_13_of_check (sa := CRing.neg CRing.one) (sb := CRing.neg CRing.one) (Or.inr rfl) (Or.inr rfl) (by decide)

/-- Integer rank lower bound via `intToF3`: `R_ℤ(ss3) ≥ 13`. -/
theorem ss3_int_rank_ge_13 : RankGE Int ss3 13 :=
  rank_ge_of_hom intToF3 ss3_f3_rank_ge_13

/-- Integer rank lower bound via `intToF3`: `R_ℤ(sw3) ≥ 13`. -/
theorem sw3_int_rank_ge_13 : RankGE Int sw3 13 :=
  rank_ge_of_hom intToF3 sw3_f3_rank_ge_13

/-- Integer rank lower bound via `intToF3`: `R_ℤ(ww3) ≥ 13`. -/
theorem ww3_int_rank_ge_13 : RankGE Int ww3 13 :=
  rank_ge_of_hom intToF3 ww3_f3_rank_ge_13

end StructuredMM.LowerBounds

