import StructuredMM.LowerBounds.Algebra

/-!
# Core Lower-Bound Machinery over Any Field `K` (Zero Mathlib)

Proves the foundational bilinear-rank lower-bound theorems over an arbitrary field `[CField K]`:
- `restrict_rank_le` (Theorem 2): bilinear restrictions and mode permutations preserve `HasRank`.
- `aut_orbit_reduction` & `aut_orbit_reduction_2level` (Theorem 3): exact symmetry-orbit reduction.
- `assume_minimal_sound` (Theorem 4): minimality implies nonzero factors and distinct factor pairs.
- `corner_peeling_lower_bound` (Theorem 5): Winograd zero-garbage corner peeling (lossless & lossy, general `r₀`).
- `flattening_rank_lb` & `koszul_k1_rank_lb` (Theorem 6): mode flattenings & Koszul `K₁` (d = 3) lower bounds
  via explicit right-inverse matrix certificates.
-/

namespace StructuredMM.LowerBounds

open CRing CField

/-! ## Helper: Elementary Linear Algebra for Sums of Rank-1 Matrices over Any Field -/

/-- A rank-1 matrix `a ⊗ b` of size `m × n` over `K`. -/
structure MatRank1 (K : Type) (m n : Nat) where
  a : Fin m → K
  b : Fin n → K

def evalMatTerms {K : Type} [CRing K] {m n : Nat} :
    List (MatRank1 K m n) → Fin m → Fin n → K
  | [], _, _ => CRing.zero
  | t :: ts, i, j => CRing.add (CRing.mul (t.a i) (t.b j)) (evalMatTerms ts i j)

/-- Extract an element from a list matching a decidable/existential predicate where sum ≠ 0. -/
private theorem exists_nonzero_in_mat_sum {K : Type} [CRing K] {m n : Nat}
    {ts : List (MatRank1 K m n)} {i : Fin m} {j : Fin n}
    (h : evalMatTerms ts i j ≠ CRing.zero) :
    ∃ (t : MatRank1 K m n) (ts' : List (MatRank1 K m n)),
      t.a i ≠ CRing.zero ∧
      ts.length = ts'.length + 1 ∧
      ∀ p q, evalMatTerms ts p q = CRing.add (CRing.mul (t.a p) (t.b q)) (evalMatTerms ts' p q) := by
  induction ts with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    by_cases hxa : x.a i = CRing.zero
    · have hxs : evalMatTerms xs i j ≠ CRing.zero := by
        intro h0
        apply h
        simp [evalMatTerms, hxa, CRing.zero_mul, h0, CRing.zero_add]
      obtain ⟨t, xs', ht, hlen, hev⟩ := ih hxs
      refine ⟨t, x :: xs', ht, by simp [hlen], fun p q => ?_⟩
      simp only [evalMatTerms]
      rw [hev p q]
      rw [← CRing.add_assoc, CRing.add_comm (CRing.mul (x.a p) (x.b q)), CRing.add_assoc]
    · exact ⟨x, xs, hxa, rfl, fun _ _ => rfl⟩

/-- Key Gaussian-elimination lemma: if the `k × k` identity matrix `kron` is a sum of `r`
rank-1 matrices over ANY field `K`, then `k ≤ r`. -/
theorem identity_rank_ge {K : Type} [CField K] :
    ∀ {k : Nat} (ts : List (MatRank1 K k k)),
      (∀ i j, evalMatTerms ts i j = kron i j) → k ≤ ts.length
  | 0, _, _ => Nat.zero_le _
  | k + 1, ts, hId => by
    have h00 : evalMatTerms ts 0 0 ≠ CRing.zero := by
      rw [hId 0 0]
      simp only [kron, ↓reduceIte]
      exact CField.zero_ne_one.symm
    obtain ⟨t0, ts', hta, hlen, hev⟩ := exists_nonzero_in_mat_sum h00
    -- For each `j' : Fin k`, row 0 gives: t0.a 0 * t0.b j'.succ + ∑_{ts'} t.a 0 * t.b j'.succ = 0
    have hb0 : ∀ j' : Fin k,
        t0.b j'.succ = CRing.neg (CRing.mul (CField.inv (t0.a 0)) (evalMatTerms ts' 0 j'.succ)) := by
      intro j'
      have h0j : CRing.add (CRing.mul (t0.a 0) (t0.b j'.succ)) (evalMatTerms ts' 0 j'.succ) = CRing.zero := by
        rw [← hev 0 j'.succ, hId 0 j'.succ]
        simp [kron, (Fin.succ_ne_zero j').symm]
      have hneg := CRing.eq_neg_of_add_eq_zero h0j
      have hmul : CRing.mul (CField.inv (t0.a 0)) (CRing.mul (t0.a 0) (t0.b j'.succ)) =
                  CRing.mul (CField.inv (t0.a 0)) (CRing.neg (evalMatTerms ts' 0 j'.succ)) :=
        congrArg (CRing.mul (CField.inv (t0.a 0))) hneg
      rw [← CRing.mul_assoc, CField.inv_mul_cancel (t0.a 0) hta, CRing.one_mul, CRing.mul_neg] at hmul
      exact hmul
    -- Schur-complement rank-1 terms for `I_k`
    let tsRed : List (MatRank1 K k k) := ts'.map fun t =>
      ⟨fun i' => CRing.sub (t.a i'.succ)
                   (CRing.mul (CRing.mul (t0.a i'.succ) (CField.inv (t0.a 0))) (t.a 0)),
       fun j' => t.b j'.succ⟩
    have hEvalRed : ∀ (ls : List (MatRank1 K (k + 1) (k + 1))) (i' j' : Fin k),
        evalMatTerms (ls.map fun t =>
          ⟨fun p => CRing.sub (t.a p.succ) (CRing.mul (CRing.mul (t0.a p.succ) (CField.inv (t0.a 0))) (t.a 0)),
           fun q => t.b q.succ⟩) i' j' =
        CRing.add (evalMatTerms ls i'.succ j'.succ)
          (CRing.neg (CRing.mul (CRing.mul (t0.a i'.succ) (CField.inv (t0.a 0))) (evalMatTerms ls 0 j'.succ))) := by
      intro ls i' j'
      induction ls with
      | nil => simp [evalMatTerms, CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
      | cons x xs ih =>
        simp only [List.map_cons, evalMatTerms]
        rw [ih]
        unfold CRing.sub
        rw [CRing.right_distrib, CRing.neg_mul, CRing.left_distrib, CRing.neg_add]
        -- Rearrange `(A + (-B)) + (C + (-D)) = (A + C) + ((-B) + (-D))`
        have hmul_assoc : CRing.mul (CRing.mul (CRing.mul (t0.a i'.succ) (CField.inv (t0.a 0))) (x.a 0)) (x.b j'.succ) =
                          CRing.mul (CRing.mul (t0.a i'.succ) (CField.inv (t0.a 0))) (CRing.mul (x.a 0) (x.b j'.succ)) :=
          CRing.mul_assoc _ _ _
        rw [hmul_assoc]
        -- `((a + b) + (c + d)) = (a + c) + (b + d)`
        rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg _),
            CRing.add_comm (CRing.neg _) (evalMatTerms xs i'.succ j'.succ),
            CRing.add_assoc, ← CRing.add_assoc]
    have hIdRed : ∀ i' j' : Fin k, evalMatTerms tsRed i' j' = kron i' j' := by
      intro i' j'
      rw [hEvalRed ts' i' j']
      have hMain := hev i'.succ j'.succ
      rw [hId i'.succ j'.succ, hb0 j'] at hMain
      have hk : kron i'.succ j'.succ = (kron i' j' : K) := by
        by_cases h : i' = j'
        · subst h; simp [kron]
        · have h2 : i'.succ ≠ j'.succ := fun e => h (Fin.succ_inj.mp e)
          simp [kron, h, h2]
      rw [hk] at hMain
      rw [CRing.mul_neg, ← CRing.mul_assoc, CRing.add_comm] at hMain
      exact hMain.symm
    have hIH : k ≤ tsRed.length := identity_rank_ge tsRed hIdRed
    have hlenRed : tsRed.length = ts'.length := List.length_map _
    omega

/-- Corollary: If `M : Fin k → Fin k → K` is a sum of `r` rank-1 matrices and admits a
right inverse `N` (`∑_p M i p * N p j = kron i j`), then `k ≤ r`. -/
theorem mat_rank_ge_of_right_inv {K : Type} [CField K] {k : Nat}
    (ts : List (MatRank1 K k k)) (N : Fin k → Fin k → K)
    (hInv : ∀ i j, sumFin (fun p => CRing.mul (evalMatTerms ts i p) (N p j)) = kron i j) :
    k ≤ ts.length := by
  let ts' : List (MatRank1 K k k) := ts.map fun t =>
    ⟨t.a, fun j => sumFin (fun p => CRing.mul (t.b p) (N p j))⟩
  have hEv : ∀ (ls : List (MatRank1 K k k)) (i j : Fin k),
      evalMatTerms (ls.map fun t => ⟨t.a, fun q => sumFin (fun p => CRing.mul (t.b p) (N p q))⟩) i j =
      sumFin (fun p => CRing.mul (evalMatTerms ls i p) (N p j)) := by
    intro ls i j
    induction ls with
    | nil =>
      simp only [List.map_nil, evalMatTerms]
      have h0 : (fun p : Fin k => CRing.mul (CRing.zero : K) (N p j)) = fun _ => CRing.zero := by
        funext p; exact CRing.zero_mul (N p j)
      rw [h0, sumFin_zero]
    | cons x xs ih =>
      simp only [List.map_cons, evalMatTerms]
      rw [ih, CRing.sumFin_mul_left]
      have hsplit : (fun p : Fin k => CRing.mul (CRing.add (CRing.mul (x.a i) (x.b p)) (evalMatTerms xs i p)) (N p j)) =
                    (fun p : Fin k => CRing.add (CRing.mul (x.a i) (CRing.mul (x.b p) (N p j))) (CRing.mul (evalMatTerms xs i p) (N p j))) := by
        funext p
        rw [CRing.right_distrib, CRing.mul_assoc]
      rw [hsplit, sumFin_add]
  have hId : ∀ i j, evalMatTerms ts' i j = kron i j := by
    intro i j
    rw [hEv ts i j]
    exact hInv i j
  have h := identity_rank_ge ts' hId
  simpa [ts'] using h

/-! ## Theorem 2: Bilinear Restrictions & Mode Permutations -/

/-- Bilinear restriction `(P, Q, R)` of `T` of shape `d0 × d1 × d2` to `e0 × e1 × e2`. -/
def restrictTensor {R : Type} [CRing R] {d0 d1 d2 e0 e1 e2 : Nat}
    (P : Fin e0 → Fin d0 → R) (Q : Fin e1 → Fin d1 → R) (S : Fin e2 → Fin d2 → R)
    (T : Tensor3 R d0 d1 d2) : Tensor3 R e0 e1 e2 :=
  fun i j k =>
    sumFin fun a => sumFin fun b => sumFin fun c =>
      CRing.mul (CRing.mul (CRing.mul (P i a) (Q j b)) (S k c)) (T a b c)

def restrictTerm {R : Type} [CRing R] {d0 d1 d2 e0 e1 e2 : Nat}
    (P : Fin e0 → Fin d0 → R) (Q : Fin e1 → Fin d1 → R) (S : Fin e2 → Fin d2 → R)
    (t : Rank1Term R d0 d1 d2) : Rank1Term R e0 e1 e2 :=
  ⟨fun i => sumFin fun a => CRing.mul (P i a) (t.u a),
   fun j => sumFin fun b => CRing.mul (Q j b) (t.v b),
   fun k => sumFin fun c => CRing.mul (S k c) (t.w c)⟩

theorem evalTerms_restrict {R : Type} [CRing R] {d0 d1 d2 e0 e1 e2 : Nat}
    (P : Fin e0 → Fin d0 → R) (Q : Fin e1 → Fin d1 → R) (S : Fin e2 → Fin d2 → R)
    (ts : List (Rank1Term R d0 d1 d2)) (i : Fin e0) (j : Fin e1) (k : Fin e2) :
    evalTerms (ts.map (restrictTerm P Q S)) i j k =
    restrictTensor P Q S (evalTerms ts) i j k := by
  induction ts with
  | nil =>
    simp only [List.map_nil, evalTerms, restrictTensor]
    have h0 : ∀ a b, (fun c : Fin d2 => CRing.mul (CRing.mul (CRing.mul (P i a) (Q j b)) (S k c)) (CRing.zero : R)) = fun _ => CRing.zero := by
      intro a b; funext c; exact CRing.mul_zero _
    simp only [h0, sumFin_zero]
  | cons t ts ih =>
    simp only [List.map_cons, evalTerms, restrictTerm]
    rw [ih]
    unfold restrictTensor
    -- Expand `sumFin_add` on the RHS
    have hadd :
        (fun a : Fin d0 => sumFin fun b : Fin d1 => sumFin fun c : Fin d2 =>
          CRing.mul (CRing.mul (CRing.mul (P i a) (Q j b)) (S k c))
            (CRing.add (CRing.mul (CRing.mul (t.u a) (t.v b)) (t.w c)) (evalTerms ts a b c))) =
        (fun a : Fin d0 => CRing.add
          (sumFin fun b : Fin d1 => sumFin fun c : Fin d2 =>
            CRing.mul (CRing.mul (CRing.mul (P i a) (Q j b)) (S k c)) (CRing.mul (CRing.mul (t.u a) (t.v b)) (t.w c)))
          (sumFin fun b : Fin d1 => sumFin fun c : Fin d2 =>
            CRing.mul (CRing.mul (CRing.mul (P i a) (Q j b)) (S k c)) (evalTerms ts a b c))) := by
      funext a
      rw [← sumFin_add]
      congr 1; funext b
      rw [← sumFin_add]
      congr 1; funext c
      exact CRing.left_distrib _ _ _
    rw [hadd, sumFin_add]
    congr 1
    -- Factor `(∑ P i a * u a) * (∑ Q j b * v b) * (∑ S k c * w c)`
    rw [sumFin_mul_right, sumFin_mul_right]
    congr 1; funext a
    rw [sumFin_mul_left (CRing.mul (P i a) (t.u a)), sumFin_mul_right]
    congr 1; funext b
    rw [sumFin_mul_left]
    congr 1; funext c
    -- Pure commutative-associative rearrangement of 6 factors
    have hr : ∀ x1 x2 x3 y1 y2 y3 : R,
        CRing.mul (CRing.mul (CRing.mul x1 y1) (CRing.mul x2 y2)) (CRing.mul x3 y3) =
        CRing.mul (CRing.mul (CRing.mul x1 x2) x3) (CRing.mul (CRing.mul y1 y2) y3) := by
      intro x1 x2 x3 y1 y2 y3
      have h4 : CRing.mul (CRing.mul x1 y1) (CRing.mul x2 y2) = CRing.mul (CRing.mul x1 x2) (CRing.mul y1 y2) := by
        rw [CRing.mul_assoc, ← CRing.mul_assoc y1 x2 y2, CRing.mul_comm y1 x2, CRing.mul_assoc x2 y1 y2, ← CRing.mul_assoc]
      rw [h4]
      rw [CRing.mul_assoc, ← CRing.mul_assoc (CRing.mul y1 y2) x3 y3, CRing.mul_comm (CRing.mul y1 y2) x3,
          CRing.mul_assoc x3 (CRing.mul y1 y2) y3, ← CRing.mul_assoc]
    exact hr (P i a) (Q j b) (S k c) (t.u a) (t.v b) (t.w c)

/-- Theorem 2 (`restrict_rank_le`): Bilinear restriction never increases tensor rank. -/
theorem restrict_rank_le {R : Type} [CRing R] {d0 d1 d2 e0 e1 e2 : Nat}
    (P : Fin e0 → Fin d0 → R) (Q : Fin e1 → Fin d1 → R) (S : Fin e2 → Fin d2 → R)
    {T : Tensor3 R d0 d1 d2} {r : Nat}
    (h : HasRank R T r) : HasRank R (restrictTensor P Q S T) r := by
  obtain ⟨ts, hlen, hev⟩ := h
  refine ⟨ts.map (restrictTerm P Q S), by simp [hlen], fun i j k => ?_⟩
  rw [evalTerms_restrict]
  unfold restrictTensor
  congr 1; funext a; congr 1; funext b; congr 1; funext c
  rw [hev]

/-- Mode swaps preserve `HasRank` and `RankGE`. -/
def swap01 {R : Type} {d0 d1 d2 : Nat} (T : Tensor3 R d0 d1 d2) : Tensor3 R d1 d0 d2 :=
  fun b a c => T a b c

def swap12 {R : Type} {d0 d1 d2 : Nat} (T : Tensor3 R d0 d1 d2) : Tensor3 R d0 d2 d1 :=
  fun a c b => T a b c

def swap02 {R : Type} {d0 d1 d2 : Nat} (T : Tensor3 R d0 d1 d2) : Tensor3 R d2 d1 d0 :=
  fun c b a => T a b c

theorem hasRank_swap01 {R : Type} [CRing R] {d0 d1 d2 : Nat} {T : Tensor3 R d0 d1 d2} {r : Nat}
    (h : HasRank R T r) : HasRank R (swap01 T) r := by
  obtain ⟨ts, hlen, hev⟩ := h
  refine ⟨ts.map fun t => ⟨t.v, t.u, t.w⟩, by simp [hlen], fun b a c => ?_⟩
  have hm : ∀ ls : List (Rank1Term R d0 d1 d2),
      evalTerms (ls.map fun t => ⟨t.v, t.u, t.w⟩) b a c = evalTerms ls a b c := by
    intro ls; induction ls with
    | nil => rfl
    | cons t ls ih => simp [evalTerms, ih, CRing.mul_comm (t.v b) (t.u a)]
  rw [hm ts, hev, swap01]

theorem hasRank_swap12 {R : Type} [CRing R] {d0 d1 d2 : Nat} {T : Tensor3 R d0 d1 d2} {r : Nat}
    (h : HasRank R T r) : HasRank R (swap12 T) r := by
  obtain ⟨ts, hlen, hev⟩ := h
  refine ⟨ts.map fun t => ⟨t.u, t.w, t.v⟩, by simp [hlen], fun a c b => ?_⟩
  have hm : ∀ ls : List (Rank1Term R d0 d1 d2),
      evalTerms (ls.map fun t => ⟨t.u, t.w, t.v⟩) a c b = evalTerms ls a b c := by
    intro ls; induction ls with
    | nil => rfl
    | cons t ls ih =>
      simp only [List.map_cons, evalTerms]
      rw [ih, CRing.mul_assoc, CRing.mul_comm (t.w c) (t.v b), ← CRing.mul_assoc]
  rw [hm ts, hev, swap12]

theorem hasRank_swap02 {R : Type} [CRing R] {d0 d1 d2 : Nat} {T : Tensor3 R d0 d1 d2} {r : Nat}
    (h : HasRank R T r) : HasRank R (swap02 T) r := by
  obtain ⟨ts, hlen, hev⟩ := h
  refine ⟨ts.map fun t => ⟨t.w, t.v, t.u⟩, by simp [hlen], fun c b a => ?_⟩
  have hm : ∀ ls : List (Rank1Term R d0 d1 d2),
      evalTerms (ls.map fun t => ⟨t.w, t.v, t.u⟩) c b a = evalTerms ls a b c := by
    intro ls; induction ls with
    | nil => rfl
    | cons t ls ih =>
      simp only [List.map_cons, evalTerms]
      rw [ih, CRing.mul_assoc, CRing.mul_comm (t.v b) (t.u a), CRing.mul_comm (t.w c)]
  rw [hm ts, hev, swap02]

/-- Coordinate reindexing / monomial isomorphism preserves `HasRank`. -/
def reindexTensor {R : Type} [CRing R] {d0 d1 d2 e0 e1 e2 : Nat}
    (f0 : Fin e0 → Fin d0) (f1 : Fin e1 → Fin d1) (f2 : Fin e2 → Fin d2)
    (s0 : Fin e0 → R) (s1 : Fin e1 → R) (s2 : Fin e2 → R)
    (T : Tensor3 R d0 d1 d2) : Tensor3 R e0 e1 e2 :=
  fun i j k => CRing.mul (CRing.mul (CRing.mul (s0 i) (s1 j)) (s2 k)) (T (f0 i) (f1 j) (f2 k))

theorem hasRank_reindex {R : Type} [CRing R] {d0 d1 d2 e0 e1 e2 : Nat}
    (f0 : Fin e0 → Fin d0) (f1 : Fin e1 → Fin d1) (f2 : Fin e2 → Fin d2)
    (s0 : Fin e0 → R) (s1 : Fin e1 → R) (s2 : Fin e2 → R)
    {T : Tensor3 R d0 d1 d2} {r : Nat}
    (h : HasRank R T r) : HasRank R (reindexTensor f0 f1 f2 s0 s1 s2 T) r := by
  obtain ⟨ts, hlen, hev⟩ := h
  refine ⟨ts.map fun t => ⟨fun i => CRing.mul (s0 i) (t.u (f0 i)),
                           fun j => CRing.mul (s1 j) (t.v (f1 j)),
                           fun k => CRing.mul (s2 k) (t.w (f2 k))⟩, by simp [hlen], fun i j k => ?_⟩
  have hm : ∀ ls : List (Rank1Term R d0 d1 d2),
      evalTerms (ls.map fun t => ⟨fun i => CRing.mul (s0 i) (t.u (f0 i)),
                                  fun j => CRing.mul (s1 j) (t.v (f1 j)),
                                  fun k => CRing.mul (s2 k) (t.w (f2 k))⟩) i j k =
      CRing.mul (CRing.mul (CRing.mul (s0 i) (s1 j)) (s2 k)) (evalTerms ls (f0 i) (f1 j) (f2 k)) := by
    intro ls; induction ls with
    | nil => simp [evalTerms, CRing.mul_zero]
    | cons t ls ih =>
      simp only [List.map_cons, evalTerms]
      rw [ih, CRing.left_distrib]
      congr 1
      have h4 : CRing.mul (CRing.mul (s0 i) (t.u (f0 i))) (CRing.mul (s1 j) (t.v (f1 j))) =
                CRing.mul (CRing.mul (s0 i) (s1 j)) (CRing.mul (t.u (f0 i)) (t.v (f1 j))) := by
        rw [CRing.mul_assoc, ← CRing.mul_assoc (t.u (f0 i)), CRing.mul_comm (t.u (f0 i)) (s1 j),
            CRing.mul_assoc (s1 j), ← CRing.mul_assoc]
      rw [h4, CRing.mul_assoc, ← CRing.mul_assoc (CRing.mul (t.u (f0 i)) (t.v (f1 j))),
          CRing.mul_comm (CRing.mul (t.u (f0 i)) (t.v (f1 j))) (s2 k),
          CRing.mul_assoc (s2 k), ← CRing.mul_assoc]
  rw [hm ts, hev, reindexTensor]

/-! ## Theorem 3: Automorphism Orbit Reduction (1-Level & 2-Level Stabilizer) -/

/-- A linear automorphism `(P, Q, S)` of `T` satisfies `restrictTensor P Q S T = T`. -/
structure TensorAut (K : Type) [CRing K] {d0 d1 d2 : Nat} (T : Tensor3 K d0 d1 d2) where
  P : Fin d0 → Fin d0 → K
  Q : Fin d1 → Fin d1 → K
  S : Fin d2 → Fin d2 → K
  preserves : ∀ a b c, restrictTensor P Q S T a b c = T a b c

/-- Matrix-vector product `(M * x)_i = ∑_a M i a * x a`. -/
def matVec {K : Type} [CRing K] {d : Nat} (M : Fin d → Fin d → K) (x : Fin d → K) : Fin d → K :=
  fun i => sumFin fun a => CRing.mul (M i a) (x a)

/-- Nonzero vector predicate. -/
def VecNonzero {K : Type} [CRing K] {d : Nat} (x : Fin d → K) : Prop :=
  ∃ i, x i ≠ CRing.zero

/-- Theorem 3a (`aut_orbit_reduction`): If `G` is a family of automorphisms of `T` and `Reps`
meets every `G`-orbit of nonzero mode-0 vectors (up to nonzero scalar), then any rank-`r`
decomposition whose first term has nonzero mode-0 vector transforms into one whose first term's
mode-0 vector lies in `Reps`. -/
theorem aut_orbit_reduction {K : Type} [CField K] {d0 d1 d2 : Nat}
    {T : Tensor3 K d0 d1 d2} (G : List (TensorAut K T))
    (Reps : List (Fin d0 → K))
    (hCover : ∀ x : Fin d0 → K, VecNonzero x →
      ∃ g ∈ G, ∃ rep ∈ Reps, ∃ lam : K, lam ≠ CRing.zero ∧
        ∀ i, CRing.mul lam (matVec g.P x i) = rep i)
    {t0 : Rank1Term K d0 d1 d2} {ts : List (Rank1Term K d0 d1 d2)}
    (hev : ∀ a b c, evalTerms (t0 :: ts) a b c = T a b c)
    (hnz : VecNonzero t0.u) :
    ∃ (t0' : Rank1Term K d0 d1 d2) (ts' : List (Rank1Term K d0 d1 d2)),
      ts'.length = ts.length ∧
      t0'.u ∈ Reps ∧
      ∀ a b c, evalTerms (t0' :: ts') a b c = T a b c := by
  obtain ⟨g, _, rep, hrep, lam, hlam, hmap⟩ := hCover t0.u hnz
  let t0_g := restrictTerm g.P g.Q g.S t0
  let t0' : Rank1Term K d0 d1 d2 :=
    ⟨rep, t0_g.v, fun c => CRing.mul (CField.inv lam) (t0_g.w c)⟩
  let ts' := ts.map (restrictTerm g.P g.Q g.S)
  refine ⟨t0', ts', by simp [ts'], hrep, fun a b c => ?_⟩
  have h1 : evalTerms (t0_g :: ts') a b c = T a b c := by
    change evalTerms ((t0 :: ts).map (restrictTerm g.P g.Q g.S)) a b c = T a b c
    rw [evalTerms_restrict]
    have hT : restrictTensor g.P g.Q g.S (evalTerms (t0 :: ts)) a b c =
              restrictTensor g.P g.Q g.S T a b c := by
      unfold restrictTensor
      congr 1; funext x; congr 1; funext y; congr 1; funext z; rw [hev]
    rw [hT, g.preserves]
  rw [← h1]
  simp only [evalTerms, t0', t0_g]
  congr 1
  -- Show `(rep a * v b) * (lam⁻¹ * w c) = (t0_g.u a * v b) * w c`
  have hrep_a : rep a = CRing.mul lam (t0_g.u a) := (hmap a).symm
  rw [hrep_a]
  -- Pure commutative-associative cancellation `lam * lam⁻¹ = 1`
  calc CRing.mul (CRing.mul (CRing.mul lam (t0_g.u a)) (t0_g.v b)) (CRing.mul (CField.inv lam) (t0_g.w c))
      = CRing.mul (CRing.mul lam (CField.inv lam))
          (CRing.mul (CRing.mul (t0_g.u a) (t0_g.v b)) (t0_g.w c)) := by
          rw [CRing.mul_assoc lam (t0_g.u a), CRing.mul_assoc lam,
              ← CRing.mul_assoc (CRing.mul (t0_g.u a) (t0_g.v b)) (CField.inv lam),
              CRing.mul_comm (CRing.mul (t0_g.u a) (t0_g.v b)) (CField.inv lam),
              CRing.mul_assoc (CField.inv lam), ← CRing.mul_assoc lam (CField.inv lam)]
    _ = CRing.mul (CRing.mul (t0_g.u a) (t0_g.v b)) (t0_g.w c) := by
          rw [CField.mul_inv_cancel lam hlam, CRing.one_mul]

/-- Theorem 3b (`aut_orbit_reduction_2level`): 2-level `(A[:,0], B[:,0])` stabilizer orbit reduction. -/
theorem aut_orbit_reduction_2level {K : Type} [CField K] {d0 d1 d2 : Nat}
    {T : Tensor3 K d0 d1 d2} (G : List (TensorAut K T))
    (PairReps : List ((Fin d0 → K) × (Fin d1 → K)))
    (hCover : ∀ (x : Fin d0 → K) (y : Fin d1 → K), VecNonzero x → VecNonzero y →
      ∃ g ∈ G, ∃ p ∈ PairReps, ∃ l1 l2 : K, l1 ≠ CRing.zero ∧ l2 ≠ CRing.zero ∧
        (∀ i, CRing.mul l1 (matVec g.P x i) = p.1 i) ∧
        (∀ j, CRing.mul l2 (matVec g.Q y j) = p.2 j))
    {t0 : Rank1Term K d0 d1 d2} {ts : List (Rank1Term K d0 d1 d2)}
    (hev : ∀ a b c, evalTerms (t0 :: ts) a b c = T a b c)
    (hnzA : VecNonzero t0.u) (hnzB : VecNonzero t0.v) :
    ∃ (t0' : Rank1Term K d0 d1 d2) (ts' : List (Rank1Term K d0 d1 d2)),
      ts'.length = ts.length ∧
      (t0'.u, t0'.v) ∈ PairReps ∧
      ∀ a b c, evalTerms (t0' :: ts') a b c = T a b c := by
  obtain ⟨g, _, p, hp, l1, l2, hl1, hl2, hmap1, hmap2⟩ := hCover t0.u t0.v hnzA hnzB
  let t0_g := restrictTerm g.P g.Q g.S t0
  let inv12 := CRing.mul (CField.inv l1) (CField.inv l2)
  let t0' : Rank1Term K d0 d1 d2 := ⟨p.1, p.2, fun c => CRing.mul inv12 (t0_g.w c)⟩
  let ts' := ts.map (restrictTerm g.P g.Q g.S)
  refine ⟨t0', ts', by simp [ts'], hp, fun a b c => ?_⟩
  have h1 : evalTerms (t0_g :: ts') a b c = T a b c := by
    change evalTerms ((t0 :: ts).map (restrictTerm g.P g.Q g.S)) a b c = T a b c
    rw [evalTerms_restrict]
    have hT : restrictTensor g.P g.Q g.S (evalTerms (t0 :: ts)) a b c =
              restrictTensor g.P g.Q g.S T a b c := by
      unfold restrictTensor
      congr 1; funext x; congr 1; funext y; congr 1; funext z; rw [hev]
    rw [hT, g.preserves]
  rw [← h1]
  simp only [evalTerms, t0', t0_g]
  congr 1
  have h1a : p.1 a = CRing.mul l1 (t0_g.u a) := (hmap1 a).symm
  have h2b : p.2 b = CRing.mul l2 (t0_g.v b) := (hmap2 b).symm
  rw [h1a, h2b]
  have hpair : CRing.mul (CRing.mul l1 (t0_g.u a)) (CRing.mul l2 (t0_g.v b)) =
               CRing.mul (CRing.mul l1 l2) (CRing.mul (t0_g.u a) (t0_g.v b)) := by
    rw [CRing.mul_assoc, ← CRing.mul_assoc (t0_g.u a), CRing.mul_comm (t0_g.u a) l2,
        CRing.mul_assoc l2, ← CRing.mul_assoc]
  rw [hpair]
  have hcan : CRing.mul (CRing.mul l1 l2) inv12 = CRing.one := by
    dsimp [inv12]
    rw [CRing.mul_assoc, ← CRing.mul_assoc l2, CRing.mul_comm l2 (CField.inv l1),
        CRing.mul_assoc (CField.inv l1), CField.mul_inv_cancel l2 hl2, CRing.mul_one,
        CField.mul_inv_cancel l1 hl1]
  calc CRing.mul (CRing.mul (CRing.mul l1 l2) (CRing.mul (t0_g.u a) (t0_g.v b))) (CRing.mul inv12 (t0_g.w c))
      = CRing.mul (CRing.mul (CRing.mul l1 l2) inv12) (CRing.mul (CRing.mul (t0_g.u a) (t0_g.v b)) (t0_g.w c)) := by
          rw [CRing.mul_assoc (CRing.mul l1 l2), ← CRing.mul_assoc (CRing.mul (t0_g.u a) (t0_g.v b)) inv12,
              CRing.mul_comm (CRing.mul (t0_g.u a) (t0_g.v b)) inv12, CRing.mul_assoc inv12,
              ← CRing.mul_assoc (CRing.mul l1 l2) inv12]
    _ = CRing.mul (CRing.mul (t0_g.u a) (t0_g.v b)) (t0_g.w c) := by rw [hcan, CRing.one_mul]

/-! ## Theorem 4: Minimality Soundness (`assume_minimal_sound`) -/

private theorem evalTerms_append {R : Type} [CRing R] {d0 d1 d2 : Nat}
    (l1 l2 : List (Rank1Term R d0 d1 d2)) (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms (l1 ++ l2) a b c = CRing.add (evalTerms l1 a b c) (evalTerms l2 a b c) := by
  induction l1 with
  | nil => simp [evalTerms, CRing.zero_add]
  | cons x xs ih => simp [evalTerms, ih, CRing.add_assoc]

/-- Theorem 4 (`assume_minimal_sound`): If `T` has no rank-`(r - 1)` decomposition (with `1 ≤ r`),
then in ANY rank-`r` decomposition `ts`:
  (1) Every term `t ∈ ts` has nonzero `u`, `v`, and `w`.
  (2) No two terms at distinct positions `i < j` share identical `(u, v)`, `(u, w)`, or `(v, w)` pairs. -/
theorem assume_minimal_sound {K : Type} [CRing K] {d0 d1 d2 : Nat}
    {T : Tensor3 K d0 d1 d2} {r : Nat} (hr : 1 ≤ r)
    (hNoLess : ¬ HasRank K T (r - 1))
    {ts : List (Rank1Term K d0 d1 d2)} (hlen : ts.length = r)
    (hev : ∀ a b c, evalTerms ts a b c = T a b c) :
    (∀ t ∈ ts, VecNonzero t.u ∧ VecNonzero t.v ∧ VecNonzero t.w) ∧
    (∀ (l1 l2 l3 : List (Rank1Term K d0 d1 d2)) (t1 t2 : Rank1Term K d0 d1 d2),
      ts = l1 ++ t1 :: l2 ++ t2 :: l3 →
      ¬ (t1.u = t2.u ∧ t1.v = t2.v) ∧
      ¬ (t1.u = t2.u ∧ t1.w = t2.w) ∧
      ¬ (t1.v = t2.v ∧ t1.w = t2.w)) := by
  constructor
  · intro t ht
    obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem ht
    have hdrop : (∀ a b c, CRing.mul (CRing.mul (t.u a) (t.v b)) (t.w c) = CRing.zero) → False := by
      intro hz
      apply hNoLess
      refine ⟨l1 ++ l2, ?_, fun a b c => ?_⟩
      · have : (l1 ++ t :: l2).length = r := by rw [← hsplit, hlen]
        simp at this ⊢; omega
      · rw [← hev a b c, hsplit, evalTerms_append, evalTerms_append]
        simp only [evalTerms, hz, CRing.zero_add]
    refine ⟨?_, ?_, ?_⟩
    · exact Classical.byContradiction fun h => hdrop fun a b c => by
        have ha : t.u a = CRing.zero := Classical.byContradiction fun hne => h ⟨a, hne⟩
        rw [ha, CRing.zero_mul, CRing.zero_mul]
    · exact Classical.byContradiction fun h => hdrop fun a b c => by
        have hb : t.v b = CRing.zero := Classical.byContradiction fun hne => h ⟨b, hne⟩
        rw [hb, CRing.mul_zero, CRing.zero_mul]
    · exact Classical.byContradiction fun h => hdrop fun a b c => by
        have hc : t.w c = CRing.zero := Classical.byContradiction fun hne => h ⟨c, hne⟩
        rw [hc, CRing.mul_zero]
  · intro l1 l2 l3 t1 t2 hsplit
    have hmerge (tM : Rank1Term K d0 d1 d2)
        (hEq : ∀ a b c,
          CRing.mul (CRing.mul (tM.u a) (tM.v b)) (tM.w c) =
          CRing.add (CRing.mul (CRing.mul (t1.u a) (t1.v b)) (t1.w c))
                    (CRing.mul (CRing.mul (t2.u a) (t2.v b)) (t2.w c))) : False := by
      apply hNoLess
      refine ⟨l1 ++ tM :: l2 ++ l3, ?_, fun a b c => ?_⟩
      · have hL : (l1 ++ t1 :: l2 ++ t2 :: l3).length = r := by rw [← hsplit, hlen]
        simp at hL ⊢; omega
      · rw [← hev a b c, hsplit]
        simp only [evalTerms_append, evalTerms]
        rw [hEq a b c]
        -- Pure abelian-group rearrangement
        rw [CRing.add_assoc (evalTerms l1 a b c), CRing.add_assoc (evalTerms l1 a b c)]
        congr 1
        rw [CRing.add_assoc (CRing.add (CRing.mul (CRing.mul (t1.u a) (t1.v b)) (t1.w c)) (CRing.mul (CRing.mul (t2.u a) (t2.v b)) (t2.w c)))]
        have add4 : ∀ x y z w : K,
            CRing.add (CRing.add x y) (CRing.add z w) = CRing.add (CRing.add x z) (CRing.add y w) := by
          intro x y z w
          rw [CRing.add_assoc, ← CRing.add_assoc y z w, CRing.add_comm y z, CRing.add_assoc z y w, ← CRing.add_assoc]
        exact add4 _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hu, hv⟩
      exact hmerge ⟨t1.u, t1.v, fun c => CRing.add (t1.w c) (t2.w c)⟩ fun a b c => by
        rw [← hu, ← hv, CRing.left_distrib]
    · rintro ⟨hu, hw⟩
      exact hmerge ⟨t1.u, fun b => CRing.add (t1.v b) (t2.v b), t1.w⟩ fun a b c => by
        rw [← hu, ← hw, CRing.left_distrib, CRing.right_distrib]
    · rintro ⟨hv, hw⟩
      exact hmerge ⟨fun a => CRing.add (t1.u a) (t2.u a), t1.v, t1.w⟩ fun a b c => by
        rw [← hv, ← hw, CRing.right_distrib, CRing.right_distrib]

/-! ## Theorem 5: Winograd Zero-Garbage Corner Peeling (Lossless & Lossy, General `r₀`) -/

/-- Zero out slice `x` of mode 0: `T|_{a=x -> 0}`. -/
def restrictXZero {R : Type} [CRing R] {d0 d1 d2 : Nat} (T : Tensor3 R d0 d1 d2) (x : Fin d0) :
    Tensor3 R d0 d1 d2 :=
  fun a b c => if a = x then CRing.zero else T a b c

/-- Zero out slice `y` of mode 1: `T|_{b=y -> 0}` (via `swap01`). -/
def restrictYZero {R : Type} [CRing R] {d0 d1 d2 : Nat} (T : Tensor3 R d0 d1 d2) (y : Fin d1) :
    Tensor3 R d0 d1 d2 :=
  fun a b c => if b = y then CRing.zero else T a b c

/-- Zero out slice `z` of mode 2: `T|_{c=z -> 0}` (via `swap02`). -/
def restrictZZero {R : Type} [CRing R] {d0 d1 d2 : Nat} (T : Tensor3 R d0 d1 d2) (z : Fin d2) :
    Tensor3 R d0 d1 d2 :=
  fun a b c => if c = z then CRing.zero else T a b c

/-- Inductive peeling core: if `ts` evaluates to `T` on all `a ≠ x`, AND `y : Fin r0 → Fin d1`
satisfies the corner condition (`∀ a ≠ x, ∀ s c, T a (y s) c = 0`), AND `ts` admits a right-inverse
matching `v(y s)` against dual vectors `B : Rank1Term → Fin r0 → K` (`∑_{t ∈ ts} t.v (y s) * B t p = kron s p`),
then `r0 ≤ ts.length` and `restrictXZero T x` has rank `ts.length - r0`. -/
private theorem corner_peel_ind {K : Type} [CField K] {d0 d1 d2 : Nat}
    {T : Tensor3 K d0 d1 d2} (x : Fin d0) :
    ∀ {r0 : Nat} (y : Fin r0 → Fin d1)
      (hCorner : ∀ a, a ≠ x → ∀ s c, T a (y s) c = CRing.zero)
      (ts : List (Rank1Term K d0 d1 d2))
      (B : List (Fin r0 → K))
      (hBlen : B.length = ts.length)
      (hevRest : ∀ a, a ≠ x → ∀ b c, evalTerms ts a b c = T a b c)
      (hDual : ∀ s p : Fin r0,
        evalMatTerms (ts.zipWith (fun t bt => ⟨fun s' => t.v (y s'), bt⟩) B) s p = kron s p),
      r0 ≤ ts.length ∧ HasRank K (restrictXZero T x) (ts.length - r0)
  | 0, _, _, ts, _, _, hevRest, _ => by
    refine ⟨Nat.zero_le _, ?_⟩
    -- Zero out the `x`-coordinate of every term's `u`-vector so `evalTerms` equals `restrictXZero T x`!
    let ts0 : List (Rank1Term K d0 d1 d2) :=
      ts.map fun t => ⟨fun a => if a = x then CRing.zero else t.u a, t.v, t.w⟩
    refine ⟨ts0, by simp [ts0], fun a b c => ?_⟩
    have hm : ∀ ls : List (Rank1Term K d0 d1 d2),
        evalTerms (ls.map fun t => ⟨fun a' => if a' = x then CRing.zero else t.u a', t.v, t.w⟩) a b c =
        if a = x then CRing.zero else evalTerms ls a b c := by
      intro ls; induction ls with
      | nil => simp [evalTerms]
      | cons t ls ih =>
        simp only [List.map_cons, evalTerms]
        rw [ih]
        by_cases hax : a = x
        · simp [hax, CRing.zero_mul, CRing.zero_add]
        · simp [hax]
    rw [hm ts]
    by_cases hax : a = x
    · simp [restrictXZero, hax]
    · simp [restrictXZero, hax, hevRest a hax b c]
  | r0 + 1, y, hCorner, ts, B, hBlen, hevRest, hDual => by
    -- Extract a pivot term `(t0, b0)` from `(ts, B)` with `t0.v (y 0) ≠ 0`
    have hEx : ∀ (ls : List (Rank1Term K d0 d1 d2)) (bs : List (Fin (r0 + 1) → K)),
        bs.length = ls.length →
        evalMatTerms (ls.zipWith (fun t bt => ⟨fun s => t.v (y s), bt⟩) bs) 0 0 ≠ CRing.zero →
        ∃ (t0 : Rank1Term K d0 d1 d2) (b0 : Fin (r0 + 1) → K)
          (ls' : List (Rank1Term K d0 d1 d2)) (bs' : List (Fin (r0 + 1) → K)),
          t0.v (y 0) ≠ CRing.zero ∧
          ls.length = ls'.length + 1 ∧
          bs'.length = ls'.length ∧
          (∀ a b c, evalTerms ls a b c = CRing.add (CRing.mul (CRing.mul (t0.u a) (t0.v b)) (t0.w c)) (evalTerms ls' a b c)) ∧
          (∀ s p, evalMatTerms (ls.zipWith (fun t bt => ⟨fun s' => t.v (y s'), bt⟩) bs) s p =
                  CRing.add (CRing.mul (t0.v (y s)) (b0 p))
                            (evalMatTerms (ls'.zipWith (fun t bt => ⟨fun s' => t.v (y s'), bt⟩) bs') s p)) := by
      intro ls; induction ls with
      | nil =>
        intro bs hbl hnz
        cases bs with
        | nil => exact absurd rfl hnz
        | cons _ _ => simp at hbl
      | cons t ls ih =>
        intro bs hbl hnz
        cases bs with
        | nil => simp at hbl
        | cons b bs =>
          by_cases htv : t.v (y 0) = CRing.zero
          · have hnz' : evalMatTerms (ls.zipWith (fun t bt => ⟨fun s => t.v (y s), bt⟩) bs) 0 0 ≠ CRing.zero := by
              intro h0; apply hnz
              simp [List.zipWith, evalMatTerms, htv, CRing.zero_mul, h0, CRing.zero_add]
            obtain ⟨t0, b0, ls', bs', ht0, hlen, hbl', hev', hmat'⟩ := ih bs (by simpa using hbl) hnz'
            refine ⟨t0, b0, t :: ls', b :: bs', ht0, by simp [hlen], by simp [hbl'], ?_, ?_⟩
            · intro a b' c
              simp only [evalTerms]
              rw [hev' a b' c, ← CRing.add_assoc, CRing.add_comm (CRing.mul (CRing.mul (t.u a) (t.v b')) (t.w c)), CRing.add_assoc]
            · intro s p
              simp only [List.zipWith, evalMatTerms]
              rw [hmat' s p, ← CRing.add_assoc, CRing.add_comm (CRing.mul (t.v (y s)) (b p)), CRing.add_assoc]
          · exact ⟨t, b, ls, bs, htv, rfl, by simpa using hbl, fun _ _ _ => rfl, fun _ _ => rfl⟩

    have h00 : evalMatTerms (ts.zipWith (fun t bt => ⟨fun s => t.v (y s), bt⟩) B) 0 0 ≠ CRing.zero := by
      rw [hDual 0 0]; simp only [kron, ↓reduceIte]; exact CField.zero_ne_one.symm
    obtain ⟨t0, b0, ts', B', htv0, hlen, hBlen', hevSplit, hmatSplit⟩ := hEx ts B hBlen h00

    let invV := CField.inv (t0.v (y 0))
    -- Corner condition at `y 0`: for every `a ≠ x` and `c`, solve for `t0.u a * t0.w c`!
    have huw0 : ∀ a, a ≠ x → ∀ c,
        CRing.mul (t0.u a) (t0.w c) =
        CRing.neg (CRing.mul invV (evalTerms ts' a (y 0) c)) := by
      intro a hax c
      have h0 := hevSplit a (y 0) c
      rw [hevRest a hax (y 0) c, hCorner a hax 0 c] at h0
      have hneg := CRing.eq_neg_of_add_eq_zero h0.symm
      have hrearr : CRing.mul (CRing.mul (t0.u a) (t0.v (y 0))) (t0.w c) =
                    CRing.mul (t0.v (y 0)) (CRing.mul (t0.u a) (t0.w c)) := by
        rw [CRing.mul_comm (t0.u a) (t0.v (y 0)), CRing.mul_assoc]
      rw [hrearr] at hneg
      have hm := congrArg (CRing.mul invV) hneg
      rw [← CRing.mul_assoc, CField.inv_mul_cancel (t0.v (y 0)) htv0, CRing.one_mul, CRing.mul_neg] at hm
      exact hm

    -- Eliminate `t0` by Winograd substitution: `v'(b) = v(b) - (t0.v b * invV) * v(y 0)`
    let subst : Rank1Term K d0 d1 d2 → Rank1Term K d0 d1 d2 := fun t =>
      ⟨t.u, fun b => CRing.sub (t.v b) (CRing.mul (CRing.mul (t0.v b) invV) (t.v (y 0))), t.w⟩
    let tsRed := ts'.map subst
    let BRed : List (Fin r0 → K) := B'.map fun bt => fun p' => bt p'.succ

    -- Evaluation of `tsRed` matches `T` on all `a ≠ x`!
    have hEvSubst : ∀ (ls : List (Rank1Term K d0 d1 d2)) (a : Fin d0) (b : Fin d1) (c : Fin d2),
        evalTerms (ls.map subst) a b c =
        CRing.add (evalTerms ls a b c)
          (CRing.neg (CRing.mul (CRing.mul (t0.v b) invV) (evalTerms ls a (y 0) c))) := by
      intro ls a b c
      induction ls with
      | nil => simp [evalTerms, CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
      | cons t ls ih =>
        simp only [List.map_cons, evalTerms, subst]
        rw [ih]
        unfold CRing.sub
        rw [CRing.left_distrib, CRing.right_distrib, CRing.mul_neg, CRing.neg_mul,
            CRing.left_distrib, CRing.neg_add]
        have hm : CRing.mul (CRing.mul (t.u a) (CRing.mul (CRing.mul (t0.v b) invV) (t.v (y 0)))) (t.w c) =
                  CRing.mul (CRing.mul (t0.v b) invV) (CRing.mul (CRing.mul (t.u a) (t.v (y 0))) (t.w c)) := by
          rw [← CRing.mul_assoc (t.u a), CRing.mul_comm (t.u a) (CRing.mul (t0.v b) invV),
              CRing.mul_assoc (CRing.mul (t0.v b) invV), CRing.mul_assoc (CRing.mul (t0.v b) invV)]
        rw [hm]
        rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg _),
            CRing.add_comm (CRing.neg _) (evalTerms ls a b c),
            CRing.add_assoc, ← CRing.add_assoc]

    have hevRed : ∀ a, a ≠ x → ∀ b c, evalTerms tsRed a b c = T a b c := by
      intro a hax b c
      rw [hEvSubst ts' a b c]
      have hMain := hevSplit a b c
      rw [hevRest a hax b c] at hMain
      have ht0_term : CRing.mul (CRing.mul (t0.u a) (t0.v b)) (t0.w c) =
                      CRing.neg (CRing.mul (CRing.mul (t0.v b) invV) (evalTerms ts' a (y 0) c)) := by
        rw [CRing.mul_comm (t0.u a) (t0.v b), CRing.mul_assoc, huw0 a hax c, CRing.mul_neg, ← CRing.mul_assoc]
      rw [ht0_term, CRing.add_comm] at hMain
      exact hMain.symm

    -- Dual Schur-complement identity on `y ∘ Fin.succ`!
    have hb0 : ∀ p' : Fin r0,
        b0 p'.succ = CRing.neg (CRing.mul invV
          (evalMatTerms (ts'.zipWith (fun t bt => ⟨fun s => t.v (y s), bt⟩) B') 0 p'.succ)) := by
      intro p'
      have h0p := hmatSplit 0 p'.succ
      rw [hDual 0 p'.succ] at h0p
      simp only [kron, (Fin.succ_ne_zero p').symm, ↓reduceIte] at h0p
      have hneg := CRing.eq_neg_of_add_eq_zero h0p.symm
      have hm := congrArg (CRing.mul invV) hneg
      rw [← CRing.mul_assoc, CField.inv_mul_cancel (t0.v (y 0)) htv0, CRing.one_mul, CRing.mul_neg] at hm
      exact hm

    have hMatSubst : ∀ (ls : List (Rank1Term K d0 d1 d2)) (bs : List (Fin (r0 + 1) → K))
        (s' p' : Fin r0),
        evalMatTerms ((ls.map subst).zipWith (fun t bt => ⟨fun s => t.v (y s.succ), bt⟩) (bs.map fun bt q => bt q.succ)) s' p' =
        CRing.add (evalMatTerms (ls.zipWith (fun t bt => ⟨fun s => t.v (y s), bt⟩) bs) s'.succ p'.succ)
          (CRing.neg (CRing.mul (CRing.mul (t0.v (y s'.succ)) invV)
            (evalMatTerms (ls.zipWith (fun t bt => ⟨fun s => t.v (y s), bt⟩) bs) 0 p'.succ))) := by
      intro ls; induction ls with
      | nil =>
        intro bs s' p'; cases bs <;> simp [List.zipWith, evalMatTerms, CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
      | cons t ls ih =>
        intro bs s' p'; cases bs with
        | nil => simp [List.zipWith, evalMatTerms, CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
        | cons b bs =>
          simp only [List.map_cons, List.zipWith, evalMatTerms, subst]
          rw [ih bs s' p']
          unfold CRing.sub
          rw [CRing.right_distrib, CRing.neg_mul, CRing.left_distrib, CRing.neg_add, CRing.mul_assoc]
          rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg _),
              CRing.add_comm (CRing.neg _) (evalMatTerms (ls.zipWith _ bs) s'.succ p'.succ),
              CRing.add_assoc, ← CRing.add_assoc]

    have hDualRed : ∀ s' p' : Fin r0,
        evalMatTerms (tsRed.zipWith (fun t bt => ⟨fun s => t.v (y s.succ), bt⟩) BRed) s' p' = kron s' p' := by
      intro s' p'
      rw [hMatSubst ts' B' s' p']
      have hMain := hmatSplit s'.succ p'.succ
      rw [hDual s'.succ p'.succ, hb0 p'] at hMain
      have hk : kron s'.succ p'.succ = (kron s' p' : K) := by
        by_cases h : s' = p'
        · subst h; simp [kron]
        · have h2 : s'.succ ≠ p'.succ := fun e => h (Fin.succ_inj.mp e)
          simp [kron, h, h2]
      rw [hk, CRing.mul_neg, ← CRing.mul_assoc, CRing.add_comm] at hMain
      exact hMain.symm

    have hIH := corner_peel_ind x (fun s' => y s'.succ) (fun a hax s' c => hCorner a hax s'.succ c)
                  tsRed BRed (by simp [tsRed, BRed, hBlen']) hevRed hDualRed
    have hlenRed : tsRed.length = ts'.length := List.length_map _
    rw [hlenRed] at hIH
    refine ⟨by omega, ?_⟩
    have hsub : ts.length - (r0 + 1) = ts'.length - r0 := by omega
    rw [hsub]
    exact hIH.2

/-- Theorem 5 (`corner_peeling_lower_bound` — Winograd Zero-Garbage Corner Peeling, Mode 0 / Mode 1):
Over ANY field `K`, if coordinates `y : Fin r0 → Fin d1` appear in `T` ONLY multiplied by `x : Fin d0`,
and the submatrix `V[s, z_p] = T x (y s) (z p)` admits a right-inverse `N : Fin r0 → Fin r0 → K`,
then unconditionally (lossless OR lossy!):
  `HasRank K T r → r0 ≤ r ∧ HasRank K (restrictXZero T x) (r - r0)`. -/
theorem corner_peeling_lower_bound {K : Type} [CField K] {d0 d1 d2 r0 : Nat}
    {T : Tensor3 K d0 d1 d2} (x : Fin d0)
    (y : Fin r0 → Fin d1) (z : Fin r0 → Fin d2) (N : Fin r0 → Fin r0 → K)
    (hCorner : ∀ a, a ≠ x → ∀ s c, T a (y s) c = CRing.zero)
    (hInv : ∀ s p : Fin r0, sumFin (fun q => CRing.mul (T x (y s) (z q)) (N q p)) = kron s p)
    {r : Nat} (hr : HasRank K T r) :
    r0 ≤ r ∧ HasRank K (restrictXZero T x) (r - r0) := by
  obtain ⟨ts, hlen, hev⟩ := hr
  let B : List (Fin r0 → K) := ts.map fun t =>
    fun p => sumFin fun q => CRing.mul (CRing.mul (t.u x) (t.w (z q))) (N q p)
  have hDual : ∀ s p : Fin r0,
      evalMatTerms (ts.zipWith (fun t bt => ⟨fun s' => t.v (y s'), bt⟩) B) s p = kron s p := by
    intro s p
    have hEv : ∀ ls : List (Rank1Term K d0 d1 d2),
        evalMatTerms (ls.zipWith (fun t bt => ⟨fun s' => t.v (y s'), bt⟩)
          (ls.map fun t => fun p' => sumFin fun q => CRing.mul (CRing.mul (t.u x) (t.w (z q))) (N q p'))) s p =
        sumFin (fun q => CRing.mul (evalTerms ls x (y s) (z q)) (N q p)) := by
      intro ls; induction ls with
      | nil =>
        simp only [List.zipWith, evalMatTerms, evalTerms]
        have h0 : (fun q : Fin r0 => CRing.mul (CRing.zero : K) (N q p)) = fun _ => CRing.zero := by
          funext q; exact CRing.zero_mul _
        rw [h0, sumFin_zero]
      | cons t ls ih =>
        simp only [List.map_cons, List.zipWith, evalMatTerms, evalTerms]
        rw [ih, sumFin_mul_left]
        have hsp : (fun q : Fin r0 => CRing.mul (CRing.add (CRing.mul (CRing.mul (t.u x) (t.v (y s))) (t.w (z q))) (evalTerms ls x (y s) (z q))) (N q p)) =
                   (fun q : Fin r0 => CRing.add (CRing.mul (t.v (y s)) (CRing.mul (CRing.mul (t.u x) (t.w (z q))) (N q p)))
                                                (CRing.mul (evalTerms ls x (y s) (z q)) (N q p))) := by
          funext q
          rw [CRing.right_distrib]
          congr 1
          rw [CRing.mul_comm (t.u x) (t.v (y s)), CRing.mul_assoc, CRing.mul_assoc, ← CRing.mul_assoc (t.u x)]
        rw [hsp, sumFin_add]
    rw [hEv ts]
    have hEq : (fun q : Fin r0 => CRing.mul (evalTerms ts x (y s) (z q)) (N q p)) =
               (fun q : Fin r0 => CRing.mul (T x (y s) (z q)) (N q p)) := by
      funext q; rw [hev]
    rw [hEq, hInv s p]
  have hRes := corner_peel_ind x y hCorner ts B (by simp [B]) (fun a _ b c => hev a b c) hDual
  rw [hlen] at hRes
  exact hRes

/-- Rank-lower-bound form of Theorem 5: `RankGE K (restrictXZero T x) k → RankGE K T (r0 + k)`. -/
theorem rankGE_of_corner_peel_m01 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 K d0 d1 d2} (x : Fin d0)
    (y : Fin r0 → Fin d1) (z : Fin r0 → Fin d2) (N : Fin r0 → Fin r0 → K)
    (hCorner : ∀ a, a ≠ x → ∀ s c, T a (y s) c = CRing.zero)
    (hInv : ∀ s p : Fin r0, sumFin (fun q => CRing.mul (T x (y s) (z q)) (N q p)) = kron s p)
    (hRest : RankGE K (restrictXZero T x) k) :
    RankGE K T (r0 + k) := by
  intro r hr
  obtain ⟨hle, hsub⟩ := corner_peeling_lower_bound x y z N hCorner hInv hr
  have hk := hRest (r - r0) hsub
  omega

/-- Mode-(0, 2) corner peeling (peeling `z` in mode 2 exclusive to `x` in mode 0). -/
theorem rankGE_of_corner_peel_m02 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 K d0 d1 d2} (x : Fin d0)
    (z : Fin r0 → Fin d2) (y : Fin r0 → Fin d1) (N : Fin r0 → Fin r0 → K)
    (hCorner : ∀ a, a ≠ x → ∀ s b, T a b (z s) = CRing.zero)
    (hInv : ∀ s p : Fin r0, sumFin (fun q => CRing.mul (T x (y q) (z s)) (N q p)) = kron s p)
    (hRest : RankGE K (restrictXZero T x) k) :
    RankGE K T (r0 + k) := by
  intro r hr
  have hSw : HasRank K (swap12 T) r := hasRank_swap12 hr
  have hRestSw : RankGE K (restrictXZero (swap12 T) x) k := by
    intro r' hr'
    have hBack := hasRank_swap12 hr'
    have hEq : swap12 (restrictXZero (swap12 T) x) = restrictXZero T x := by
      funext a b c; simp [swap12, restrictXZero]
    rw [hEq] at hBack
    exact hRest r' hBack
  exact rankGE_of_corner_peel_m01 x z y N hCorner hInv hRestSw r hSw

/-- Mode-(1, 0) corner peeling (peeling `x` in mode 0 exclusive to `y` in mode 1). -/
theorem rankGE_of_corner_peel_m10 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 K d0 d1 d2} (y : Fin d1)
    (x : Fin r0 → Fin d0) (z : Fin r0 → Fin d2) (N : Fin r0 → Fin r0 → K)
    (hCorner : ∀ b, b ≠ y → ∀ s c, T (x s) b c = CRing.zero)
    (hInv : ∀ s p : Fin r0, sumFin (fun q => CRing.mul (T (x s) y (z q)) (N q p)) = kron s p)
    (hRest : RankGE K (restrictYZero T y) k) :
    RankGE K T (r0 + k) := by
  intro r hr
  have hSw : HasRank K (swap01 T) r := hasRank_swap01 hr
  have hRestSw : RankGE K (restrictXZero (swap01 T) y) k := by
    intro r' hr'
    have hBack := hasRank_swap01 hr'
    have hEq : swap01 (restrictXZero (swap01 T) y) = restrictYZero T y := by
      funext a b c; simp [swap01, restrictXZero, restrictYZero]
    rw [hEq] at hBack
    exact hRest r' hBack
  exact rankGE_of_corner_peel_m01 y x z N hCorner hInv hRestSw r hSw

/-- Mode-(1, 2) corner peeling (peeling `z` in mode 2 exclusive to `y` in mode 1). -/
theorem rankGE_of_corner_peel_m12 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 K d0 d1 d2} (y : Fin d1)
    (z : Fin r0 → Fin d2) (x : Fin r0 → Fin d0) (N : Fin r0 → Fin r0 → K)
    (hCorner : ∀ b, b ≠ y → ∀ s a, T a b (z s) = CRing.zero)
    (hInv : ∀ s p : Fin r0, sumFin (fun q => CRing.mul (T (x q) y (z s)) (N q p)) = kron s p)
    (hRest : RankGE K (restrictYZero T y) k) :
    RankGE K T (r0 + k) := by
  intro r hr
  have hSw : HasRank K (swap01 T) r := hasRank_swap01 hr
  have hRestSw : RankGE K (restrictXZero (swap01 T) y) k := by
    intro r' hr'
    have hBack := hasRank_swap01 hr'
    have hEq : swap01 (restrictXZero (swap01 T) y) = restrictYZero T y := by
      funext a b c; simp [swap01, restrictXZero, restrictYZero]
    rw [hEq] at hBack
    exact hRest r' hBack
  exact rankGE_of_corner_peel_m02 y z x N hCorner hInv hRestSw r hSw

/-- Mode-(2, 0) corner peeling (peeling `x` in mode 0 exclusive to `z` in mode 2). -/
theorem rankGE_of_corner_peel_m20 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 K d0 d1 d2} (z : Fin d2)
    (x : Fin r0 → Fin d0) (y : Fin r0 → Fin d1) (N : Fin r0 → Fin r0 → K)
    (hCorner : ∀ c, c ≠ z → ∀ s b, T (x s) b c = CRing.zero)
    (hInv : ∀ s p : Fin r0, sumFin (fun q => CRing.mul (T (x s) (y q) z) (N q p)) = kron s p)
    (hRest : RankGE K (restrictZZero T z) k) :
    RankGE K T (r0 + k) := by
  intro r hr
  have hSw : HasRank K (swap02 T) r := hasRank_swap02 hr
  have hRestSw : RankGE K (restrictXZero (swap02 T) z) k := by
    intro r' hr'
    have hBack := hasRank_swap02 hr'
    have hEq : swap02 (restrictXZero (swap02 T) z) = restrictZZero T z := by
      funext a b c; simp [swap02, restrictXZero, restrictZZero]
    rw [hEq] at hBack
    exact hRest r' hBack
  exact rankGE_of_corner_peel_m02 z x y N (fun c hc s b => hCorner c hc s b) hInv hRestSw r hSw

/-- Mode-(2, 1) corner peeling (peeling `y` in mode 1 exclusive to `z` in mode 2). -/
theorem rankGE_of_corner_peel_m21 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 K d0 d1 d2} (z : Fin d2)
    (y : Fin r0 → Fin d1) (x : Fin r0 → Fin d0) (N : Fin r0 → Fin r0 → K)
    (hCorner : ∀ c, c ≠ z → ∀ s a, T a (y s) c = CRing.zero)
    (hInv : ∀ s p : Fin r0, sumFin (fun q => CRing.mul (T (x q) (y s) z) (N q p)) = kron s p)
    (hRest : RankGE K (restrictZZero T z) k) :
    RankGE K T (r0 + k) := by
  intro r hr
  have hSw : HasRank K (swap02 T) r := hasRank_swap02 hr
  have hRestSw : RankGE K (restrictXZero (swap02 T) z) k := by
    intro r' hr'
    have hBack := hasRank_swap02 hr'
    have hEq : swap02 (restrictXZero (swap02 T) z) = restrictZZero T z := by
      funext a b c; simp [swap02, restrictXZero, restrictZZero]
    rw [hEq] at hBack
    exact hRest r' hBack
  exact rankGE_of_corner_peel_m01 z y x N (fun c hc s a => hCorner c hc s a) hInv hRestSw r hSw

/-! ## Theorem 6: Mode Flattenings & Koszul `K₁` (d = 3) Lower Bounds -/

/-- Theorem 6a (`flattening_rank_lb_m2`): If the mode-2 flattening `(c ↦ (a, b))` has a `k × k`
submatrix `M[i, j] = T (rowA j) (rowB j) (colC i)` with explicit right inverse `N`, then `RankGE K T k`. -/
theorem flattening_rank_lb_m2 {K : Type} [CField K] {d0 d1 d2 k : Nat}
    {T : Tensor3 K d0 d1 d2}
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (N : Fin k → Fin k → K)
    (hInv : ∀ i j : Fin k, sumFin (fun p => CRing.mul (T (colA p) (colB p) (rowC i)) (N p j)) = kron i j) :
    RankGE K T k := by
  intro r hr
  obtain ⟨ts, hlen, hev⟩ := hr
  let mts : List (MatRank1 K k k) := ts.map fun t =>
    ⟨fun i => t.w (rowC i), fun p => CRing.mul (t.u (colA p)) (t.v (colB p))⟩
  have hEv : ∀ (ls : List (Rank1Term K d0 d1 d2)) (i p : Fin k),
      evalMatTerms (ls.map fun t => ⟨fun i' => t.w (rowC i'), fun p' => CRing.mul (t.u (colA p')) (t.v (colB p'))⟩) i p =
      evalTerms ls (colA p) (colB p) (rowC i) := by
    intro ls i p; induction ls with
    | nil => rfl
    | cons t ls ih =>
      simp only [List.map_cons, evalMatTerms, evalTerms]
      rw [ih, CRing.mul_comm (t.w (rowC i))]
  have hMatInv : ∀ i j, sumFin (fun p => CRing.mul (evalMatTerms mts i p) (N p j)) = kron i j := by
    intro i j
    have hEq : (fun p => CRing.mul (evalMatTerms mts i p) (N p j)) =
               (fun p => CRing.mul (T (colA p) (colB p) (rowC i)) (N p j)) := by
      funext p; rw [hEv ts i p, hev]
    rw [hEq, hInv i j]
  have h := mat_rank_ge_of_right_inv mts N hMatInv
  simpa [mts, hlen] using h

/-- Skew-symmetric `3 × 3` cross-product matrix `skew3 u`:
  `[[0, -u2, u1], [u2, 0, -u0], [-u1, u0, 0]]`. -/
def skew3 {K : Type} [CRing K] (u : Fin 3 → K) (i j : Fin 3) : K :=
  match i.val, j.val with
  | 0, 1 => CRing.neg (u ⟨2, by decide⟩)
  | 0, 2 => u ⟨1, by decide⟩
  | 1, 0 => u ⟨2, by decide⟩
  | 1, 2 => CRing.neg (u ⟨0, by decide⟩)
  | 2, 0 => CRing.neg (u ⟨1, by decide⟩)
  | 2, 1 => u ⟨0, by decide⟩
  | _, _ => CRing.zero

private theorem fin3_all {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- Every `3 × 3` skew-symmetric matrix `skew3 u` over ANY field `K` is a sum of **2** rank-1 matrices! -/
theorem skew3_rank_le_2 {K : Type} [CField K] (u : Fin 3 → K) :
    ∃ (p1 p2 q1 q2 : Fin 3 → K), ∀ i j : Fin 3,
      CRing.add (CRing.mul (p1 i) (q1 j)) (CRing.mul (p2 i) (q2 j)) = skew3 u i j := by
  let u0 := u ⟨0, by decide⟩
  let u1 := u ⟨1, by decide⟩
  let u2 := u ⟨2, by decide⟩
  have hu0 : u 0 = u0 := rfl
  by_cases h0 : u0 = CRing.zero
  · -- When u0 = 0: `skew3 u = e_0 ⊗ (0, -u2, u1) + (0, u2, -u1) ⊗ e_0`
    have hu0z : u 0 = CRing.zero := hu0.trans h0
    let p1 : Fin 3 → K := fun i => if i.val = 0 then CRing.one else CRing.zero
    let q1 : Fin 3 → K := fun j => match j.val with
      | 1 => CRing.neg u2 | 2 => u1 | _ => CRing.zero
    let p2 : Fin 3 → K := fun i => match i.val with
      | 1 => u2 | 2 => CRing.neg u1 | _ => CRing.zero
    let q2 : Fin 3 → K := fun j => if j.val = 0 then CRing.one else CRing.zero
    refine ⟨p1, p2, q1, q2, fin3_all ?_ ?_ ?_⟩
    · refine fin3_all ?_ ?_ ?_ <;>
        simp [p1, p2, q1, q2, skew3, u0, u1, u2, hu0z, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one, CRing.add_zero, CRing.zero_add, CRing.neg_zero]
    · refine fin3_all ?_ ?_ ?_ <;>
        simp [p1, p2, q1, q2, skew3, u0, u1, u2, hu0z, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one, CRing.add_zero, CRing.zero_add, CRing.neg_zero]
    · refine fin3_all ?_ ?_ ?_ <;>
        simp [p1, p2, q1, q2, skew3, u0, u1, u2, hu0z, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one, CRing.add_zero, CRing.zero_add, CRing.neg_zero]
  · -- When u0 ≠ 0: `row0 = -(u1/u0)*row1 - (u2/u0)*row2`, so `skew3 u = [-u1/u0, 1, 0] ⊗ row1 + [-u2/u0, 0, 1] ⊗ row2`!
    let inv0 := CField.inv u0
    let c1 := CRing.neg (CRing.mul u1 inv0)
    let c2 := CRing.neg (CRing.mul u2 inv0)
    let p1 : Fin 3 → K := fun i => match i.val with | 0 => c1 | 1 => CRing.one | _ => CRing.zero
    let q1 : Fin 3 → K := fun j => match j.val with | 0 => u2 | 2 => CRing.neg u0 | _ => CRing.zero
    let p2 : Fin 3 → K := fun i => match i.val with | 0 => c2 | 2 => CRing.one | _ => CRing.zero
    let q2 : Fin 3 → K := fun j => match j.val with | 0 => CRing.neg u1 | 1 => u0 | _ => CRing.zero
    have hcan1 : CRing.mul c1 (CRing.neg u0) = u1 := by
      dsimp [c1, inv0]
      rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.mul_assoc, CField.inv_mul_cancel u0 h0, CRing.mul_one]
    have hcan2 : CRing.mul c2 u0 = CRing.neg u2 := by
      dsimp [c2, inv0]
      rw [CRing.neg_mul, CRing.mul_assoc, CField.inv_mul_cancel u0 h0, CRing.mul_one]
    have h00 : CRing.add (CRing.mul c1 u2) (CRing.mul c2 (CRing.neg u1)) = CRing.zero := by
      dsimp [c1, c2, inv0]
      rw [CRing.neg_mul, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]
      have heq : CRing.mul (CRing.mul u2 inv0) u1 = CRing.mul (CRing.mul u1 inv0) u2 := by
        rw [CRing.mul_comm (CRing.mul u2 inv0) u1, CRing.mul_comm u2 inv0, ← CRing.mul_assoc]
      rw [heq, CRing.add_left_neg]
    refine ⟨p1, p2, q1, q2, fin3_all ?_ ?_ ?_⟩
    · refine fin3_all ?_ ?_ ?_ <;>
        (dsimp only [p1, p2, q1, q2, skew3];
         simp only [hcan1, hcan2, h00, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one, CRing.add_zero, CRing.zero_add];
         try rfl)
    · refine fin3_all ?_ ?_ ?_ <;>
        (dsimp only [p1, p2, q1, q2, skew3];
         simp only [hcan1, hcan2, h00, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one, CRing.add_zero, CRing.zero_add];
         try rfl)
    · refine fin3_all ?_ ?_ ?_ <;>
        (dsimp only [p1, p2, q1, q2, skew3];
         simp only [hcan1, hcan2, h00, CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one, CRing.add_zero, CRing.zero_add];
         try rfl)

/-- Koszul `K₁` flattening entry along mode 0 (dim 3) of `T : Tensor3 K 3 d1 d2`:
  `K1(T)[(i, b), (j, c)] = skew3 (fun a => T a b c) i j`. -/
def koszulK1_m0 {K : Type} [CRing K] {d1 d2 : Nat} (T : Tensor3 K 3 d1 d2)
    (i : Fin 3) (b : Fin d1) (j : Fin 3) (c : Fin d2) : K :=
  skew3 (fun a => T a b c) i j

private theorem skew3_add {K : Type} [CRing K] (u1 u2 : Fin 3 → K) :
    ∀ i j : Fin 3,
      skew3 (fun a => CRing.add (u1 a) (u2 a)) i j = CRing.add (skew3 u1 i j) (skew3 u2 i j) :=
  fin3_all
    (fin3_all (by simp [skew3, CRing.neg_add, CRing.add_zero])
              (by simp [skew3, CRing.neg_add, CRing.add_zero])
              (by simp [skew3, CRing.neg_add, CRing.add_zero]))
    (fin3_all (by simp [skew3, CRing.neg_add, CRing.add_zero])
              (by simp [skew3, CRing.neg_add, CRing.add_zero])
              (by simp [skew3, CRing.neg_add, CRing.add_zero]))
    (fin3_all (by simp [skew3, CRing.neg_add, CRing.add_zero])
              (by simp [skew3, CRing.neg_add, CRing.add_zero])
              (by simp [skew3, CRing.neg_add, CRing.add_zero]))

private theorem skew3_zero {K : Type} [CRing K] :
    ∀ i j : Fin 3, skew3 (fun _ : Fin 3 => (CRing.zero : K)) i j = CRing.zero :=
  fin3_all
    (fin3_all (by simp [skew3, CRing.neg_zero]) (by simp [skew3, CRing.neg_zero]) (by simp [skew3, CRing.neg_zero]))
    (fin3_all (by simp [skew3, CRing.neg_zero]) (by simp [skew3, CRing.neg_zero]) (by simp [skew3, CRing.neg_zero]))
    (fin3_all (by simp [skew3, CRing.neg_zero]) (by simp [skew3, CRing.neg_zero]) (by simp [skew3, CRing.neg_zero]))

private theorem skew3_mul_right {K : Type} [CRing K] (u : Fin 3 → K) (s : K) :
    ∀ i j : Fin 3, skew3 (fun a => CRing.mul (u a) s) i j = CRing.mul (skew3 u i j) s :=
  fin3_all
    (fin3_all (by simp [skew3, CRing.neg_mul, CRing.zero_mul])
              (by simp [skew3, CRing.neg_mul, CRing.zero_mul])
              (by simp [skew3, CRing.neg_mul, CRing.zero_mul]))
    (fin3_all (by simp [skew3, CRing.neg_mul, CRing.zero_mul])
              (by simp [skew3, CRing.neg_mul, CRing.zero_mul])
              (by simp [skew3, CRing.neg_mul, CRing.zero_mul]))
    (fin3_all (by simp [skew3, CRing.neg_mul, CRing.zero_mul])
              (by simp [skew3, CRing.neg_mul, CRing.zero_mul])
              (by simp [skew3, CRing.neg_mul, CRing.zero_mul]))

/-- Theorem 6b (`koszul_k1_rank_lb_m0`): For ANY `3 × d1 × d2` tensor `T` over ANY field `K`,
if an `M × M` submatrix of `koszulK1_m0 T` admits an explicit right inverse `N`, then
`M ≤ 2 * r` for every rank-`r` decomposition of `T` (hence `RankGE K T ((M + 1) / 2)`). -/
theorem koszul_k1_rank_lb_m0 {K : Type} [CField K] {d1 d2 M : Nat}
    {T : Tensor3 K 3 d1 d2}
    (rI : Fin M → Fin 3) (rB : Fin M → Fin d1)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (N : Fin M → Fin M → K)
    (hInv : ∀ p q : Fin M,
      sumFin (fun k => CRing.mul (koszulK1_m0 T (rI p) (rB p) (cJ k) (cC k)) (N k q)) = kron p q) :
    RankGE K T ((M + 1) / 2) := by
  intro r hr
  obtain ⟨ts, hlen, hev⟩ := hr
  -- Expand each rank-1 term of `T` into 2 rank-1 matrices of `K_1(T)`!
  have hExpand : ∀ ls : List (Rank1Term K 3 d1 d2),
      ∃ mts : List (MatRank1 K M M), mts.length = 2 * ls.length ∧
        ∀ p k : Fin M, evalMatTerms mts p k = koszulK1_m0 (evalTerms ls) (rI p) (rB p) (cJ k) (cC k) := by
    intro ls; induction ls with
    | nil =>
      refine ⟨[], rfl, fun p k => ?_⟩
      simp [evalMatTerms, koszulK1_m0, evalTerms, skew3_zero]
    | cons t ls ih =>
      obtain ⟨mts, hml, hmev⟩ := ih
      obtain ⟨p1, p2, q1, q2, hsk⟩ := skew3_rank_le_2 t.u
      let m1 : MatRank1 K M M := ⟨fun p => CRing.mul (p1 (rI p)) (t.v (rB p)),
                                   fun k => CRing.mul (q1 (cJ k)) (t.w (cC k))⟩
      let m2 : MatRank1 K M M := ⟨fun p => CRing.mul (p2 (rI p)) (t.v (rB p)),
                                   fun k => CRing.mul (q2 (cJ k)) (t.w (cC k))⟩
      refine ⟨m1 :: m2 :: mts, by simp [hml]; omega, fun p k => ?_⟩
      simp only [evalMatTerms, m1, m2]
      rw [hmev p k, ← CRing.add_assoc]
      have hterm : CRing.add (CRing.mul (CRing.mul (p1 (rI p)) (t.v (rB p))) (CRing.mul (q1 (cJ k)) (t.w (cC k))))
                             (CRing.mul (CRing.mul (p2 (rI p)) (t.v (rB p))) (CRing.mul (q2 (cJ k)) (t.w (cC k)))) =
                   CRing.mul (skew3 t.u (rI p) (cJ k)) (CRing.mul (t.v (rB p)) (t.w (cC k))) := by
        have r4 : ∀ x y z w : K, CRing.mul (CRing.mul x y) (CRing.mul z w) = CRing.mul (CRing.mul x z) (CRing.mul y w) := by
          intro x y z w
          rw [CRing.mul_assoc, ← CRing.mul_assoc y z w, CRing.mul_comm y z, CRing.mul_assoc z y w, ← CRing.mul_assoc]
        rw [r4 (p1 (rI p)) (t.v (rB p)) (q1 (cJ k)) (t.w (cC k)),
            r4 (p2 (rI p)) (t.v (rB p)) (q2 (cJ k)) (t.w (cC k)),
            ← CRing.right_distrib, hsk (rI p) (cJ k)]
      rw [hterm]
      unfold koszulK1_m0
      have hEvalCons : (fun a : Fin 3 => evalTerms (t :: ls) a (rB p) (cC k)) =
                       (fun a : Fin 3 => CRing.add (CRing.mul (t.u a) (CRing.mul (t.v (rB p)) (t.w (cC k))))
                                                   (evalTerms ls a (rB p) (cC k))) := by
        funext a; simp [evalTerms, CRing.mul_assoc]
      rw [hEvalCons, skew3_add, skew3_mul_right]
  obtain ⟨mts, hml, hmev⟩ := hExpand ts
  have hMatInv : ∀ p q, sumFin (fun k => CRing.mul (evalMatTerms mts p k) (N k q)) = kron p q := by
    intro p q
    have hEq : (fun k => CRing.mul (evalMatTerms mts p k) (N k q)) =
               (fun k => CRing.mul (koszulK1_m0 T (rI p) (rB p) (cJ k) (cC k)) (N k q)) := by
      funext k
      rw [hmev p k]
      unfold koszulK1_m0
      have hT : (fun a => evalTerms ts a (rB p) (cC k)) = (fun a => T a (rB p) (cC k)) := by
        funext a; exact hev a (rB p) (cC k)
      rw [hT]
    rw [hEq, hInv p q]
  have hMle := mat_rank_ge_of_right_inv mts N hMatInv
  rw [hml, hlen] at hMle
  omega

/-- Koszul `K₁` along mode 1 (dim 3) via `swap01` (used directly for `uk3'` of shape `5 × 3 × 6`!). -/
theorem koszul_k1_rank_lb_m1 {K : Type} [CField K] {d0 d2 M : Nat}
    {T : Tensor3 K d0 3 d2}
    (rI : Fin M → Fin 3) (rA : Fin M → Fin d0)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (N : Fin M → Fin M → K)
    (hInv : ∀ p q : Fin M,
      sumFin (fun k => CRing.mul (koszulK1_m0 (swap01 T) (rI p) (rA p) (cJ k) (cC k)) (N k q)) = kron p q) :
    RankGE K T ((M + 1) / 2) := by
  intro r hr
  exact koszul_k1_rank_lb_m0 rI rA cJ cC N hInv r (hasRank_swap01 hr)

end StructuredMM.LowerBounds
