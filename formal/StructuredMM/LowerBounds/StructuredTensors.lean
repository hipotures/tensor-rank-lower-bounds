import StructuredMM.LowerBounds.Reductions

/-!
# Structured Matrix Multiplication Tensors & Fast Kernel-Verified Certificate Bridges

Matches `StructuredMM.Basic` and `StructuredMM.Product` (Machina Mundi / flip-cpd catalog,
arXiv:2511.10786) bit-for-bit on `Kind`, `pk`, `ent`, `coef`, `sumBelow`, `T`, and `TP`.

Provides fast decidable reflection lemmas (pure Lean 4 core `decide`, zero `native_decide`)
bridging explicit integer/F3/F2 certificates to universal theorems in `Algebra` and `Reductions`:
- Any-field corner peeling (`rankGE_peel_int_m01/m02/m10/m12/m20/m21`) over `[CField K]`.
- Any-field monomial reindexing (`rankGE_reindex_int`) over `[CField K]`.
- Mode-2 flattening (`rankGE_flat_m2_F3`) and Koszul `K₁` (`rankGE_koszul_m0_F3`, `rankGE_koszul_m1_F3`)
  over `F3` (and lifted to `Int` via `rank_ge_of_hom intToF3`).
- Sparse rank-1 witness verification over `F2`, `F3`, and `Q` (via `hasRank_Q_of_scaled_int`).
-/

namespace StructuredMM.LowerBounds

open CRing

/-! ## 1. Exact Machina Mundi Structured Matrix Multiplication Definitions -/

/-- Exact mirror of `StructuredMM.Kind` (`../machina-mundi/lean/StructuredMM/Basic.lean`). -/
inductive Kind where
  | general
  | upper
  | symm
  | skewDiag
  | skew
  deriving DecidableEq, Repr

/-- Exact mirror of `StructuredMM.pk`. -/
def pk (n i j : Nat) : Nat := i * (2 * n - i - 1) / 2 + j

/-- Exact mirror of `StructuredMM.ent`. -/
def ent (n : Nat) : Kind → Nat → Nat → Option (Nat × Int)
  | .general, r, c => some (r * n + c, 1)
  | .upper, r, c => if r ≤ c then some (pk n r c, 1) else none
  | .symm, r, c => some (pk n (min r c) (max r c), 1)
  | .skewDiag, r, c => some (pk n (min r c) (max r c), if r ≤ c then 1 else -1)
  | .skew, r, c =>
      if r = c then none
      else
        some (min r c * (2 * n - min r c - 1) / 2 + (max r c - min r c - 1),
          if r < c then 1 else -1)

/-- Exact mirror of `StructuredMM.coef`. -/
def coef (n : Nat) (κ : Kind) (r c q : Nat) : Int :=
  match ent n κ r c with
  | some (q', s) => if q' = q then s else 0
  | none => 0

/-- Lower-triangular transpose coefficient (`L = Uᵀ`) used for `ul = U · L`. -/
def coefLower (n r c q : Nat) : Int := coef n .upper c r q

/-- Exact mirror of `StructuredMM.sumBelow`. -/
def sumBelow : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumBelow m f + f m

/-- Exact mirror of `StructuredMM.T` (`X(a) · X(b)ᵀ` when `tr = true`, `X(a) · X(b)` when `tr = false`,
upper-triangle outputs `pk n i k = γ`). -/
def T_spec (n : Nat) (κ : Kind) (tr : Bool) (α β γ : Nat) : Int :=
  sumBelow n fun i => sumBelow n fun k =>
    if i ≤ k ∧ pk n i k = γ then
      sumBelow n fun j =>
        coef n κ i j α * (if tr then coef n κ k j β else coef n κ j k β)
    else 0

/-- Exact mirror of `StructuredMM.TP` (`X(a) · Y(b)`, full `n²` row-major outputs). -/
def TP_spec (n : Nat) (κa κb : Kind) (α β γ : Nat) : Int :=
  if γ < n * n then
    sumBelow n fun j => coef n κa (γ / n) j α * coef n κb j (γ % n) β
  else 0

/-- `U · L` full `n²` row-major outputs. -/
def TUL_spec (n : Nat) (α β γ : Nat) : Int :=
  if γ < n * n then
    sumBelow n fun j => coef n .upper (γ / n) j α * coefLower n j (γ % n) β
  else 0

/-- Lift `Nat → Nat → Nat → Int` to `Tensor3 Int d0 d1 d2`. -/
def ofSpec (f : Nat → Nat → Nat → Int) (d0 d1 d2 : Nat) : Tensor3 Int d0 d1 d2 :=
  fun a b c => f a.val b.val c.val

/-! ## 2. Headline Structured Tensors & Rectangular Matrix Multiplication Cores -/

def uu3 : Tensor3 Int 6 6 6 := ofSpec (T_spec 3 .upper false) 6 6 6
def ut3 : Tensor3 Int 6 6 6 := ofSpec (T_spec 3 .upper true) 6 6 6
def ul3 : Tensor3 Int 6 6 9 := ofSpec (TUL_spec 3) 6 6 9
def ug3 : Tensor3 Int 6 9 9 := ofSpec (TP_spec 3 .upper .general) 6 9 9
def gt3 : Tensor3 Int 9 9 6 := ofSpec (T_spec 3 .general true) 9 9 6
def uu4 : Tensor3 Int 10 10 10 := ofSpec (T_spec 4 .upper false) 10 10 10
def ut4 : Tensor3 Int 10 10 10 := ofSpec (T_spec 4 .upper true) 10 10 10

def kt3 : Tensor3 Int 3 3 6 := ofSpec (T_spec 3 .skew true) 3 3 6
def kk3 : Tensor3 Int 3 3 9 := ofSpec (TP_spec 3 .skew .skew) 3 3 9
def kg3 : Tensor3 Int 3 9 9 := ofSpec (TP_spec 3 .skew .general) 3 9 9
def uk3 : Tensor3 Int 6 3 9 := ofSpec (TP_spec 3 .upper .skew) 6 3 9
def us3 : Tensor3 Int 6 6 9 := ofSpec (TP_spec 3 .upper .symm) 6 6 9
def uw3 : Tensor3 Int 6 6 9 := ofSpec (TP_spec 3 .upper .skewDiag) 6 6 9
def st3 : Tensor3 Int 6 6 6 := ofSpec (T_spec 3 .symm true) 6 6 6
def wt3 : Tensor3 Int 6 6 6 := ofSpec (T_spec 3 .skewDiag true) 6 6 6
def ss3 : Tensor3 Int 6 6 9 := ofSpec (TP_spec 3 .symm .symm) 6 6 9
def sw3 : Tensor3 Int 6 6 9 := ofSpec (TP_spec 3 .symm .skewDiag) 6 6 9
def ww3 : Tensor3 Int 6 6 9 := ofSpec (TP_spec 3 .skewDiag .skewDiag) 6 6 9
def ss2 : Tensor3 Int 3 3 4 := ofSpec (TP_spec 2 .symm .symm) 3 3 4
def uu2 : Tensor3 Int 3 3 3 := ofSpec (T_spec 2 .upper false) 3 3 3
def ut2 : Tensor3 Int 3 3 3 := ofSpec (T_spec 2 .upper true) 3 3 3
def st2 : Tensor3 Int 3 3 3 := ofSpec (T_spec 2 .symm true) 3 3 3
def kt2 : Tensor3 Int 1 1 3 := ofSpec (T_spec 2 .skew true) 1 1 3
def wt2 : Tensor3 Int 3 3 3 := ofSpec (T_spec 2 .skewDiag true) 3 3 3
def ul2 : Tensor3 Int 3 3 4 := ofSpec (TUL_spec 2) 3 3 4
def us2 : Tensor3 Int 3 3 4 := ofSpec (TP_spec 2 .upper .symm) 3 3 4
def uw2 : Tensor3 Int 3 3 4 := ofSpec (TP_spec 2 .upper .skewDiag) 3 3 4
def uk2 : Tensor3 Int 3 1 4 := ofSpec (TP_spec 2 .upper .skew) 3 1 4
def ug2 : Tensor3 Int 3 4 4 := ofSpec (TP_spec 2 .upper .general) 3 4 4
def gt2 : Tensor3 Int 4 4 3 := ofSpec (T_spec 2 .general true) 4 4 3
def sg2 : Tensor3 Int 3 4 4 := ofSpec (TP_spec 2 .symm .general) 3 4 4
def wg2 : Tensor3 Int 3 4 4 := ofSpec (TP_spec 2 .skewDiag .general) 3 4 4
def kg2 : Tensor3 Int 1 4 4 := ofSpec (TP_spec 2 .skew .general) 1 4 4
def sw2 : Tensor3 Int 3 3 4 := ofSpec (TP_spec 2 .symm .skewDiag) 3 3 4
def ww2 : Tensor3 Int 3 3 4 := ofSpec (TP_spec 2 .skewDiag .skewDiag) 3 3 4
def sk2 : Tensor3 Int 3 1 4 := ofSpec (TP_spec 2 .symm .skew) 3 1 4
def kk2 : Tensor3 Int 1 1 4 := ofSpec (TP_spec 2 .skew .skew) 1 1 4
def kt4 : Tensor3 Int 6 6 10 := ofSpec (T_spec 4 .skew true) 6 6 10

/-- Rectangular matrix multiplication `⟨m, p, q⟩` of shape `(m*p) × (p*q) × (m*q)`. -/
def rectMM (m p q : Nat) : Tensor3 Int (m * p) (p * q) (m * q) :=
  fun a b c =>
    let i := a.val / p
    let j := a.val % p
    let j' := b.val / q
    let k := b.val % q
    let i' := c.val / q
    let k' := c.val % q
    if i = i' ∧ j = j' ∧ k = k' then 1 else 0

def mm222 : Tensor3 Int 4 4 4 := rectMM 2 2 2
def mm223 : Tensor3 Int 4 6 6 := rectMM 2 2 3

/-! ## 3. Helper: `Fin` Universal Quantification & Integer-to-Any-Field Lifting -/

/-- Check `∀ i : Fin n, P i` via `List.all (List.finRange n)`. -/
def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

theorem allFin_iff {n : Nat} {p : Fin n → Bool} :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  unfold allFin
  rw [List.all_eq_true]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

/-- Map an `Int` tensor into ANY commutative ring `K` via `intToRing K`. -/
abbrev liftInt (K : Type) [CRing K] {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) : Tensor3 K d0 d1 d2 :=
  mapTensor (intToRing K) T

theorem liftInt_restrictXZero {K : Type} [CRing K] {d0 d1 d2 : Nat}
    (T : Tensor3 Int d0 d1 d2) (x : Fin d0) :
    restrictXZero (liftInt K T) x = liftInt K (restrictXZero T x) := by
  funext a b c
  unfold restrictXZero liftInt mapTensor
  by_cases h : a = x
  · simp [h, (intToRing K).map_zero]
  · simp [h]

theorem liftInt_restrictYZero {K : Type} [CRing K] {d0 d1 d2 : Nat}
    (T : Tensor3 Int d0 d1 d2) (y : Fin d1) :
    restrictYZero (liftInt K T) y = liftInt K (restrictYZero T y) := by
  funext a b c
  unfold restrictYZero liftInt mapTensor
  by_cases h : b = y
  · simp [h, (intToRing K).map_zero]
  · simp [h]

theorem liftInt_restrictZZero {K : Type} [CRing K] {d0 d1 d2 : Nat}
    (T : Tensor3 Int d0 d1 d2) (z : Fin d2) :
    restrictZZero (liftInt K T) z = liftInt K (restrictZZero T z) := by
  funext a b c
  unfold restrictZZero liftInt mapTensor
  by_cases h : c = z
  · simp [h, (intToRing K).map_zero]
  · simp [h]

/-- Exact integer right-inverse check lifts to ANY `[CField K]`! -/
private theorem lift_kron {K : Type} [CRing K] {n : Nat} (i j : Fin n) :
    (intToRing K).toFun (kron (R := Int) i j) = kron (R := K) i j := by
  unfold kron
  by_cases h : i = j
  · simp [h, (intToRing K).map_one]
  · simp [h, (intToRing K).map_zero]

private theorem lift_sumFin_mul {K : Type} [CRing K] {n : Nat}
    (f g : Fin n → Int) (i j : Fin n)
    (h : CRing.sumFin (fun q => CRing.mul (f q) (g q)) = kron (R := Int) i j) :
    CRing.sumFin (fun q => CRing.mul ((intToRing K).toFun (f q)) ((intToRing K).toFun (g q))) =
    kron (R := K) i j := by
  have h1 := congrArg (intToRing K).toFun h
  rw [ringHom_sumFin, lift_kron] at h1
  have h2 : (fun q => (intToRing K).toFun (CRing.mul (f q) (g q))) =
            (fun q => CRing.mul ((intToRing K).toFun (f q)) ((intToRing K).toFun (g q))) := by
    funext q; exact (intToRing K).map_mul (f q) (g q)
  rw [h2] at h1
  exact h1

/-! ## 4. Fast Decidable Any-Field Corner-Peeling Bridges (All 6 Mode Pairs) -/

/-- Decidable check for Mode-(0, 1) integer corner peel. -/
def checkPeelM01 {d0 d1 d2 r0 : Nat} (T : Tensor3 Int d0 d1 d2)
    (x : Fin d0) (y : Fin r0 → Fin d1) (z : Fin r0 → Fin d2) (N : Fin r0 → Fin r0 → Int) : Bool :=
  allFin d0 (fun a => if a = x then true else
    allFin r0 fun s => allFin d2 fun c => decide (T a (y s) c = 0)) &&
  allFin r0 (fun s => allFin r0 fun p =>
    decide (CRing.sumFin (fun q => CRing.mul (T x (y s) (z q)) (N q p)) = kron (R := Int) s p))

theorem rankGE_peel_int_m01 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 Int d0 d1 d2} (x : Fin d0)
    (y : Fin r0 → Fin d1) (z : Fin r0 → Fin d2) (N : Fin r0 → Fin r0 → Int)
    (hCheck : checkPeelM01 T x y z N = true)
    (hRest : RankGE K (liftInt K (restrictXZero T x)) k) :
    RankGE K (liftInt K T) (r0 + k) := by
  unfold checkPeelM01 at hCheck
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at hCheck
  obtain ⟨hC, hI⟩ := hCheck
  apply rankGE_of_corner_peel_m01 x y z (fun q p => (intToRing K).toFun (N q p))
  · intro a hax s c
    have h1 := hC a
    rw [if_neg hax, allFin_iff] at h1
    have h2 := h1 s
    rw [allFin_iff] at h2
    have h3 : T a (y s) c = 0 := of_decide_eq_true (h2 c)
    unfold liftInt mapTensor; rw [h3]; exact (intToRing K).map_zero
  · intro s p
    have h1 := hI s
    rw [allFin_iff] at h1
    have h2 : CRing.sumFin (fun q => CRing.mul (T x (y s) (z q)) (N q p)) = kron (R := Int) s p :=
      of_decide_eq_true (h1 p)
    exact lift_sumFin_mul (fun q => T x (y s) (z q)) (fun q => N q p) s p h2
  · rw [liftInt_restrictXZero]; exact hRest

def checkPeelM02 {d0 d1 d2 r0 : Nat} (T : Tensor3 Int d0 d1 d2)
    (x : Fin d0) (z : Fin r0 → Fin d2) (y : Fin r0 → Fin d1) (N : Fin r0 → Fin r0 → Int) : Bool :=
  allFin d0 (fun a => if a = x then true else
    allFin r0 fun s => allFin d1 fun b => decide (T a b (z s) = 0)) &&
  allFin r0 (fun s => allFin r0 fun p =>
    decide (CRing.sumFin (fun q => CRing.mul (T x (y q) (z s)) (N q p)) = kron (R := Int) s p))

theorem rankGE_peel_int_m02 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 Int d0 d1 d2} (x : Fin d0)
    (z : Fin r0 → Fin d2) (y : Fin r0 → Fin d1) (N : Fin r0 → Fin r0 → Int)
    (hCheck : checkPeelM02 T x z y N = true)
    (hRest : RankGE K (liftInt K (restrictXZero T x)) k) :
    RankGE K (liftInt K T) (r0 + k) := by
  unfold checkPeelM02 at hCheck
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at hCheck
  obtain ⟨hC, hI⟩ := hCheck
  apply rankGE_of_corner_peel_m02 x z y (fun q p => (intToRing K).toFun (N q p))
  · intro a hax s b
    have h1 := hC a; rw [if_neg hax, allFin_iff] at h1
    have h2 := h1 s; rw [allFin_iff] at h2
    have h3 : T a b (z s) = 0 := of_decide_eq_true (h2 b)
    unfold liftInt mapTensor; rw [h3]; exact (intToRing K).map_zero
  · intro s p
    have h1 := hI s; rw [allFin_iff] at h1
    exact lift_sumFin_mul (fun q => T x (y q) (z s)) (fun q => N q p) s p (of_decide_eq_true (h1 p))
  · rw [liftInt_restrictXZero]; exact hRest

def checkPeelM10 {d0 d1 d2 r0 : Nat} (T : Tensor3 Int d0 d1 d2)
    (y : Fin d1) (x : Fin r0 → Fin d0) (z : Fin r0 → Fin d2) (N : Fin r0 → Fin r0 → Int) : Bool :=
  allFin d1 (fun b => if b = y then true else
    allFin r0 fun s => allFin d2 fun c => decide (T (x s) b c = 0)) &&
  allFin r0 (fun s => allFin r0 fun p =>
    decide (CRing.sumFin (fun q => CRing.mul (T (x s) y (z q)) (N q p)) = kron (R := Int) s p))

theorem rankGE_peel_int_m10 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 Int d0 d1 d2} (y : Fin d1)
    (x : Fin r0 → Fin d0) (z : Fin r0 → Fin d2) (N : Fin r0 → Fin r0 → Int)
    (hCheck : checkPeelM10 T y x z N = true)
    (hRest : RankGE K (liftInt K (restrictYZero T y)) k) :
    RankGE K (liftInt K T) (r0 + k) := by
  unfold checkPeelM10 at hCheck
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at hCheck
  obtain ⟨hC, hI⟩ := hCheck
  apply rankGE_of_corner_peel_m10 y x z (fun q p => (intToRing K).toFun (N q p))
  · intro b hby s c
    have h1 := hC b; rw [if_neg hby, allFin_iff] at h1
    have h2 := h1 s; rw [allFin_iff] at h2
    have h3 : T (x s) b c = 0 := of_decide_eq_true (h2 c)
    unfold liftInt mapTensor; rw [h3]; exact (intToRing K).map_zero
  · intro s p
    have h1 := hI s; rw [allFin_iff] at h1
    exact lift_sumFin_mul (fun q => T (x s) y (z q)) (fun q => N q p) s p (of_decide_eq_true (h1 p))
  · rw [liftInt_restrictYZero]; exact hRest

def checkPeelM12 {d0 d1 d2 r0 : Nat} (T : Tensor3 Int d0 d1 d2)
    (y : Fin d1) (z : Fin r0 → Fin d2) (x : Fin r0 → Fin d0) (N : Fin r0 → Fin r0 → Int) : Bool :=
  allFin d1 (fun b => if b = y then true else
    allFin r0 fun s => allFin d0 fun a => decide (T a b (z s) = 0)) &&
  allFin r0 (fun s => allFin r0 fun p =>
    decide (CRing.sumFin (fun q => CRing.mul (T (x q) y (z s)) (N q p)) = kron (R := Int) s p))

theorem rankGE_peel_int_m12 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 Int d0 d1 d2} (y : Fin d1)
    (z : Fin r0 → Fin d2) (x : Fin r0 → Fin d0) (N : Fin r0 → Fin r0 → Int)
    (hCheck : checkPeelM12 T y z x N = true)
    (hRest : RankGE K (liftInt K (restrictYZero T y)) k) :
    RankGE K (liftInt K T) (r0 + k) := by
  unfold checkPeelM12 at hCheck
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at hCheck
  obtain ⟨hC, hI⟩ := hCheck
  apply rankGE_of_corner_peel_m12 y z x (fun q p => (intToRing K).toFun (N q p))
  · intro b hby s a
    have h1 := hC b; rw [if_neg hby, allFin_iff] at h1
    have h2 := h1 s; rw [allFin_iff] at h2
    have h3 : T a b (z s) = 0 := of_decide_eq_true (h2 a)
    unfold liftInt mapTensor; rw [h3]; exact (intToRing K).map_zero
  · intro s p
    have h1 := hI s; rw [allFin_iff] at h1
    exact lift_sumFin_mul (fun q => T (x q) y (z s)) (fun q => N q p) s p (of_decide_eq_true (h1 p))
  · rw [liftInt_restrictYZero]; exact hRest

def checkPeelM20 {d0 d1 d2 r0 : Nat} (T : Tensor3 Int d0 d1 d2)
    (z : Fin d2) (x : Fin r0 → Fin d0) (y : Fin r0 → Fin d1) (N : Fin r0 → Fin r0 → Int) : Bool :=
  allFin d2 (fun c => if c = z then true else
    allFin r0 fun s => allFin d1 fun b => decide (T (x s) b c = 0)) &&
  allFin r0 (fun s => allFin r0 fun p =>
    decide (CRing.sumFin (fun q => CRing.mul (T (x s) (y q) z) (N q p)) = kron (R := Int) s p))

theorem rankGE_peel_int_m20 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 Int d0 d1 d2} (z : Fin d2)
    (x : Fin r0 → Fin d0) (y : Fin r0 → Fin d1) (N : Fin r0 → Fin r0 → Int)
    (hCheck : checkPeelM20 T z x y N = true)
    (hRest : RankGE K (liftInt K (restrictZZero T z)) k) :
    RankGE K (liftInt K T) (r0 + k) := by
  unfold checkPeelM20 at hCheck
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at hCheck
  obtain ⟨hC, hI⟩ := hCheck
  apply rankGE_of_corner_peel_m20 z x y (fun q p => (intToRing K).toFun (N q p))
  · intro c hcz s b
    have h1 := hC c; rw [if_neg hcz, allFin_iff] at h1
    have h2 := h1 s; rw [allFin_iff] at h2
    have h3 : T (x s) b c = 0 := of_decide_eq_true (h2 b)
    unfold liftInt mapTensor; rw [h3]; exact (intToRing K).map_zero
  · intro s p
    have h1 := hI s; rw [allFin_iff] at h1
    exact lift_sumFin_mul (fun q => T (x s) (y q) z) (fun q => N q p) s p (of_decide_eq_true (h1 p))
  · rw [liftInt_restrictZZero]; exact hRest

def checkPeelM21 {d0 d1 d2 r0 : Nat} (T : Tensor3 Int d0 d1 d2)
    (z : Fin d2) (y : Fin r0 → Fin d1) (x : Fin r0 → Fin d0) (N : Fin r0 → Fin r0 → Int) : Bool :=
  allFin d2 (fun c => if c = z then true else
    allFin r0 fun s => allFin d0 fun a => decide (T a (y s) c = 0)) &&
  allFin r0 (fun s => allFin r0 fun p =>
    decide (CRing.sumFin (fun q => CRing.mul (T (x q) (y s) z) (N q p)) = kron (R := Int) s p))

theorem rankGE_peel_int_m21 {K : Type} [CField K] {d0 d1 d2 r0 k : Nat}
    {T : Tensor3 Int d0 d1 d2} (z : Fin d2)
    (y : Fin r0 → Fin d1) (x : Fin r0 → Fin d0) (N : Fin r0 → Fin r0 → Int)
    (hCheck : checkPeelM21 T z y x N = true)
    (hRest : RankGE K (liftInt K (restrictZZero T z)) k) :
    RankGE K (liftInt K T) (r0 + k) := by
  unfold checkPeelM21 at hCheck
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at hCheck
  obtain ⟨hC, hI⟩ := hCheck
  apply rankGE_of_corner_peel_m21 z y x (fun q p => (intToRing K).toFun (N q p))
  · intro c hcz s a
    have h1 := hC c; rw [if_neg hcz, allFin_iff] at h1
    have h2 := h1 s; rw [allFin_iff] at h2
    have h3 : T a (y s) c = 0 := of_decide_eq_true (h2 a)
    unfold liftInt mapTensor; rw [h3]; exact (intToRing K).map_zero
  · intro s p
    have h1 := hI s; rw [allFin_iff] at h1
    exact lift_sumFin_mul (fun q => T (x q) (y s) z) (fun q => N q p) s p (of_decide_eq_true (h1 p))
  · rw [liftInt_restrictZZero]; exact hRest

/-- Base case: every tensor has `RankGE K T 0`. -/
theorem rankGE_zero {K : Type} [CRing K] {d0 d1 d2 : Nat} (T : Tensor3 K d0 d1 d2) :
    RankGE K T 0 := fun _ _ => Nat.zero_le _

/-- Monomial reindexing restriction bridge over ANY field `K`:
if `T2 i j k = s0 i * s1 j * s2 k * T1 (f0 i) (f1 j) (f2 k)` over `Int`, then
`RankGE K (liftInt K T2) r → RankGE K (liftInt K T1) r`. -/
def checkReindexInt {d0 d1 d2 e0 e1 e2 : Nat}
    (T1 : Tensor3 Int d0 d1 d2) (T2 : Tensor3 Int e0 e1 e2)
    (f0 : Fin e0 → Fin d0) (f1 : Fin e1 → Fin d1) (f2 : Fin e2 → Fin d2)
    (s0 : Fin e0 → Int) (s1 : Fin e1 → Int) (s2 : Fin e2 → Int) : Bool :=
  allFin e0 fun i => allFin e1 fun j => allFin e2 fun k =>
    decide (s0 i * s1 j * s2 k * T1 (f0 i) (f1 j) (f2 k) = T2 i j k)

theorem rankGE_reindex_int {K : Type} [CRing K] {d0 d1 d2 e0 e1 e2 r : Nat}
    (T1 : Tensor3 Int d0 d1 d2) (T2 : Tensor3 Int e0 e1 e2)
    (f0 : Fin e0 → Fin d0) (f1 : Fin e1 → Fin d1) (f2 : Fin e2 → Fin d2)
    (s0 : Fin e0 → Int) (s1 : Fin e1 → Int) (s2 : Fin e2 → Int)
    (hCheck : checkReindexInt T1 T2 f0 f1 f2 s0 s1 s2 = true)
    (hLB : RankGE K (liftInt K T2) r) :
    RankGE K (liftInt K T1) r := by
  intro m hm
  apply hLB m
  have hRe := hasRank_reindex f0 f1 f2
    (fun i => (intToRing K).toFun (s0 i))
    (fun j => (intToRing K).toFun (s1 j))
    (fun k => (intToRing K).toFun (s2 k)) hm
  have hEq : reindexTensor f0 f1 f2
      (fun i => (intToRing K).toFun (s0 i))
      (fun j => (intToRing K).toFun (s1 j))
      (fun k => (intToRing K).toFun (s2 k)) (liftInt K T1) = liftInt K T2 := by
    funext i j k
    unfold checkReindexInt at hCheck
    rw [allFin_iff] at hCheck
    have h1 := hCheck i; rw [allFin_iff] at h1
    have h2 := h1 j; rw [allFin_iff] at h2
    have hInt : CRing.mul (CRing.mul (CRing.mul (s0 i) (s1 j)) (s2 k)) (T1 (f0 i) (f1 j) (f2 k)) = T2 i j k :=
      of_decide_eq_true (h2 k)
    have hK := congrArg (intToRing K).toFun hInt
    unfold reindexTensor liftInt mapTensor
    rw [(intToRing K).map_mul, (intToRing K).map_mul, (intToRing K).map_mul] at hK
    exact hK
  rw [hEq] at hRe
  exact hRe

/-- Lift a `RankGE` across `swap01`, `swap12`, `swap02` on `Int` tensors. -/
theorem rankGE_swap01_int {K : Type} [CRing K] {d0 d1 d2 r : Nat} (T : Tensor3 Int d0 d1 d2)
    (h : RankGE K (liftInt K (swap01 T)) r) : RankGE K (liftInt K T) r :=
  fun m hm => h m (hasRank_swap01 hm)

theorem rankGE_swap12_int {K : Type} [CRing K] {d0 d1 d2 r : Nat} (T : Tensor3 Int d0 d1 d2)
    (h : RankGE K (liftInt K (swap12 T)) r) : RankGE K (liftInt K T) r :=
  fun m hm => h m (hasRank_swap12 hm)

theorem rankGE_swap02_int {K : Type} [CRing K] {d0 d1 d2 r : Nat} (T : Tensor3 Int d0 d1 d2)
    (h : RankGE K (liftInt K (swap02 T)) r) : RankGE K (liftInt K T) r :=
  fun m hm => h m (hasRank_swap02 hm)

/-! ## 5. Fast Decidable `F3` Flattening & Koszul `K₁` Bridges (with 2-Stage Matrix Check) -/

/-- Helper: `intToRing F3` agrees pointwise with `intToF3`. -/
theorem intToRing_F3_eq (z : Int) : (intToRing F3).toFun z = intToF3.toFun z := by
  have hNat : ∀ n : Nat, natToRing (R := F3) n = intToF3.toFun (Int.ofNat n) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [natToRing, ih]
      have h1 : Int.ofNat (n + 1) = CRing.add (Int.ofNat n) CRing.one := by
        change ((n + 1 : Nat) : Int) = (n : Int) + 1; omega
      rw [h1, intToF3.map_add, intToF3.map_one]
  cases z with
  | ofNat n => exact hNat n
  | negSucc n =>
    change CRing.neg (natToRing (R := F3) (n + 1)) = intToF3.toFun (Int.negSucc n)
    rw [hNat (n + 1)]
    have h0 : CRing.add (intToF3.toFun (Int.negSucc n)) (intToF3.toFun (Int.ofNat (n + 1))) = CRing.zero := by
      rw [← intToF3.map_add]
      have hz : CRing.add (Int.negSucc n) (Int.ofNat (n + 1)) = CRing.zero := by
        change Int.negSucc n + Int.ofNat (n + 1) = 0
        rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
      rw [hz, intToF3.map_zero]
    exact (CRing.eq_neg_of_add_eq_zero h0).symm

theorem liftInt_F3_eq {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) :
    liftInt F3 T = mapTensor intToF3 T := by
  funext a b c; exact intToRing_F3_eq (T a b c)

/-- Helper: `intToRing F2` agrees pointwise with `intToF2`. -/
theorem intToRing_F2_eq (z : Int) : (intToRing F2).toFun z = intToF2.toFun z := by
  have hNat : ∀ n : Nat, natToRing (R := F2) n = intToF2.toFun (Int.ofNat n) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [natToRing, ih]
      have h1 : Int.ofNat (n + 1) = CRing.add (Int.ofNat n) CRing.one := by
        change ((n + 1 : Nat) : Int) = (n : Int) + 1; omega
      rw [h1, intToF2.map_add, intToF2.map_one]
  cases z with
  | ofNat n => exact hNat n
  | negSucc n =>
    change CRing.neg (natToRing (R := F2) (n + 1)) = intToF2.toFun (Int.negSucc n)
    rw [hNat (n + 1)]
    have h0 : CRing.add (intToF2.toFun (Int.negSucc n)) (intToF2.toFun (Int.ofNat (n + 1))) = CRing.zero := by
      rw [← intToF2.map_add]
      have hz : CRing.add (Int.negSucc n) (Int.ofNat (n + 1)) = CRing.zero := by
        change Int.negSucc n + Int.ofNat (n + 1) = 0
        rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
      rw [hz, intToF2.map_zero]
    exact (CRing.eq_neg_of_add_eq_zero h0).symm

theorem liftInt_F2_eq {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) :
    liftInt F2 T = mapTensor intToF2 T := by
  funext a b c; exact intToRing_F2_eq (T a b c)

/-- Helper: `intToRing Q` agrees pointwise with `intToQ`. -/
theorem intToRing_Q_eq (z : Int) : (intToRing Q).toFun z = intToQ.toFun z := by
  have hNat : ∀ n : Nat, natToRing (R := Q) n = intToQ.toFun (Int.ofNat n) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [natToRing, ih]
      have h1 : Int.ofNat (n + 1) = CRing.add (Int.ofNat n) CRing.one := by
        change ((n + 1 : Nat) : Int) = (n : Int) + 1; omega
      rw [h1, intToQ.map_add, intToQ.map_one]
  cases z with
  | ofNat n => exact hNat n
  | negSucc n =>
    change CRing.neg (natToRing (R := Q) (n + 1)) = intToQ.toFun (Int.negSucc n)
    rw [hNat (n + 1)]
    have h0 : CRing.add (intToQ.toFun (Int.negSucc n)) (intToQ.toFun (Int.ofNat (n + 1))) = CRing.zero := by
      rw [← intToQ.map_add]
      have hz : CRing.add (Int.negSucc n) (Int.ofNat (n + 1)) = CRing.zero := by
        change Int.negSucc n + Int.ofNat (n + 1) = 0
        rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
      rw [hz, intToQ.map_zero]
    exact (CRing.eq_neg_of_add_eq_zero h0).symm

theorem liftInt_Q_eq {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) :
    liftInt Q T = mapTensor intToQ T := by
  funext a b c; exact intToRing_Q_eq (T a b c)

/-- Fast sparse row lookup and dot product over `F3` (turns `O(M³)` kernel checks into `O(M · nnz)`!). -/
def lookupF3 {k : Nat} : List (Fin k × F3) → Fin k → F3
  | [], _ => CRing.zero
  | (p, v) :: rest, q => if q = p then v else lookupF3 rest q

def sumSparseF3 {k : Nat} : List (Fin k × F3) → (Fin k → F3) → F3
  | [], _ => CRing.zero
  | (p, v) :: rest, g => CRing.add (CRing.mul v (g p)) (sumSparseF3 rest g)

def keysNodupF3 {k : Nat} : List (Fin k × F3) → Bool
  | [] => true
  | (p, _) :: rest => rest.all (fun e => decide (e.1 ≠ p)) && keysNodupF3 rest

private theorem lookupF3_not_mem {k : Nat} (l : List (Fin k × F3)) (p0 : Fin k)
    (h : l.all (fun e => decide (e.1 ≠ p0)) = true) :
    lookupF3 l p0 = CRing.zero := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [lookupF3, h.1.symm, ↓reduceIte]
    exact ih h.2

private theorem sumFin_ite_eq {R : Type} [CRing R] :
    ∀ {k : Nat} (p0 : Fin k) (x : R),
      CRing.sumFin (fun p : Fin k => if p = p0 then x else CRing.zero) = x
  | 0, p0, _ => Fin.elim0 p0
  | k + 1, p0, x => by
    simp only [CRing.sumFin]
    cases p0 using Fin.cases with
    | zero =>
      simp only [↓reduceIte]
      have h0 : (fun i : Fin k => if i.succ = (0 : Fin (k + 1)) then x else CRing.zero) = fun _ => CRing.zero := by
        funext i; simp [Fin.succ_ne_zero]
      rw [h0, CRing.sumFin_zero, CRing.add_zero]
    | succ j =>
      have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [hne, ↓reduceIte, CRing.zero_add]
      have hEq : (fun i : Fin k => if i.succ = j.succ then x else CRing.zero) =
                 (fun i : Fin k => if i = j then x else CRing.zero) := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · have h2 : i.succ ≠ j.succ := fun e => h (Fin.succ_inj.mp e)
          simp [h, h2]
      rw [hEq]
      exact sumFin_ite_eq j x

theorem sumSparseF3_eq_sumFin {k : Nat} (l : List (Fin k × F3)) (g : Fin k → F3)
    (hnd : keysNodupF3 l = true) :
    sumSparseF3 l g = CRing.sumFin (fun p => CRing.mul (lookupF3 l p) (g p)) := by
  induction l with
  | nil =>
    simp only [sumSparseF3, lookupF3]
    have h0 : (fun p : Fin k => CRing.mul (CRing.zero : F3) (g p)) = fun _ => CRing.zero := by
      funext p; exact CRing.zero_mul _
    rw [h0, CRing.sumFin_zero]
  | cons e rest ih =>
    rcases e with ⟨p0, v⟩
    simp only [keysNodupF3, Bool.and_eq_true] at hnd
    simp only [sumSparseF3]
    rw [ih hnd.2]
    have hSplit : (fun p : Fin k => CRing.mul (lookupF3 ((p0, v) :: rest) p) (g p)) =
                  (fun p : Fin k => CRing.add (if p = p0 then CRing.mul v (g p0) else CRing.zero)
                                              (CRing.mul (lookupF3 rest p) (g p))) := by
      funext p
      by_cases h : p = p0
      · subst h
        simp only [lookupF3, ↓reduceIte, lookupF3_not_mem rest p hnd.1, CRing.zero_mul, CRing.add_zero]
      · simp only [lookupF3, h, ↓reduceIte, CRing.zero_add]
    rw [hSplit, CRing.sumFin_add, sumFin_ite_eq p0]

/-- Fast sparse matrix inverse check over `F3`: `M` is given by sparse rows `rowM i`,
`N` is given by sparse columns `colN j` (so `N p j = lookupF3 (colN j) p`). -/
def checkSparseMatInvF3 {k : Nat}
    (rowM : Fin k → List (Fin k × F3)) (colN : Fin k → List (Fin k × F3)) : Bool :=
  (allFin k fun i => keysNodupF3 (rowM i)) &&
  (allFin k fun i => allFin k fun j =>
    decide (sumSparseF3 (rowM i) (fun p => lookupF3 (colN j) p) = kron (R := F3) i j))

theorem checkSparseMatInvF3_sound {k : Nat}
    {rowM colN : Fin k → List (Fin k × F3)}
    (h : checkSparseMatInvF3 rowM colN = true) :
    ∀ i j : Fin k,
      CRing.sumFin (fun p => CRing.mul (lookupF3 (rowM i) p) (lookupF3 (colN j) p)) = kron (R := F3) i j := by
  unfold checkSparseMatInvF3 at h
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at h
  intro i j
  have hi := h.2 i; rw [allFin_iff] at hi
  rw [← sumSparseF3_eq_sumFin (rowM i) (fun p => lookupF3 (colN j) p) (h.1 i)]
  exact of_decide_eq_true (hi j)

/-- Fast sparse 2-stage mode-2 flattening lower bound over `F3`. -/
def checkSparseFlatM2F3 {d0 d1 d2 k : Nat} (T : Tensor3 Int d0 d1 d2)
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (rowM colN : Fin k → List (Fin k × F3)) : Bool :=
  (allFin k fun i => allFin k fun p =>
    decide (lookupF3 (rowM i) p = intToF3.toFun (T (colA p) (colB p) (rowC i)))) &&
  checkSparseMatInvF3 rowM colN

theorem rankGE_sparse_flat_m2_F3 {d0 d1 d2 k : Nat} (T : Tensor3 Int d0 d1 d2)
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (rowM colN : Fin k → List (Fin k × F3))
    (hCheck : checkSparseFlatM2F3 T rowC colA colB rowM colN = true) :
    RankGE F3 (mapTensor intToF3 T) k := by
  unfold checkSparseFlatM2F3 at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply flattening_rank_lb_m2 rowC colA colB (fun p j => lookupF3 (colN j) p)
  intro i j
  have hFun : (fun p => CRing.mul (mapTensor intToF3 T (colA p) (colB p) (rowC i)) (lookupF3 (colN j) p)) =
              (fun p => CRing.mul (lookupF3 (rowM i) p) (lookupF3 (colN j) p)) := by
    funext p
    have hi := hM i; rw [allFin_iff] at hi
    unfold mapTensor
    rw [← of_decide_eq_true (hi p)]
  rw [hFun]
  exact checkSparseMatInvF3_sound hInv i j

/-- Fast sparse 2-stage Koszul `K₁` (mode 0, dim 3) lower bound over `F3`. -/
def checkSparseKoszulM0F3 {d1 d2 M : Nat} (T : Tensor3 Int 3 d1 d2)
    (rI : Fin M → Fin 3) (rB : Fin M → Fin d1)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × F3)) : Bool :=
  (allFin M fun p => allFin M fun k =>
    decide (lookupF3 (rowM p) k = koszulK1_m0 (mapTensor intToF3 T) (rI p) (rB p) (cJ k) (cC k))) &&
  checkSparseMatInvF3 rowM colN

theorem rankGE_sparse_koszul_m0_F3 {d1 d2 M : Nat} (T : Tensor3 Int 3 d1 d2)
    (rI : Fin M → Fin 3) (rB : Fin M → Fin d1)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × F3))
    (hCheck : checkSparseKoszulM0F3 T rI rB cJ cC rowM colN = true) :
    RankGE F3 (mapTensor intToF3 T) ((M + 1) / 2) := by
  unfold checkSparseKoszulM0F3 at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply koszul_k1_rank_lb_m0 rI rB cJ cC (fun k q => lookupF3 (colN q) k)
  intro p q
  have hFun : (fun k => CRing.mul (koszulK1_m0 (mapTensor intToF3 T) (rI p) (rB p) (cJ k) (cC k)) (lookupF3 (colN q) k)) =
              (fun k => CRing.mul (lookupF3 (rowM p) k) (lookupF3 (colN q) k)) := by
    funext k
    have hp := hM p; rw [allFin_iff] at hp
    rw [← of_decide_eq_true (hp k)]
  rw [hFun]
  exact checkSparseMatInvF3_sound hInv p q

/-- Fast sparse 2-stage Koszul `K₁` (mode 1, dim 3) lower bound over `F3`. -/
def checkSparseKoszulM1F3 {d0 d2 M : Nat} (T : Tensor3 Int d0 3 d2)
    (rI : Fin M → Fin 3) (rA : Fin M → Fin d0)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × F3)) : Bool :=
  (allFin M fun p => allFin M fun k =>
    decide (lookupF3 (rowM p) k = koszulK1_m0 (swap01 (mapTensor intToF3 T)) (rI p) (rA p) (cJ k) (cC k))) &&
  checkSparseMatInvF3 rowM colN

theorem rankGE_sparse_koszul_m1_F3 {d0 d2 M : Nat} (T : Tensor3 Int d0 3 d2)
    (rI : Fin M → Fin 3) (rA : Fin M → Fin d0)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × F3))
    (hCheck : checkSparseKoszulM1F3 T rI rA cJ cC rowM colN = true) :
    RankGE F3 (mapTensor intToF3 T) ((M + 1) / 2) := by
  unfold checkSparseKoszulM1F3 at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply koszul_k1_rank_lb_m1 rI rA cJ cC (fun k q => lookupF3 (colN q) k)
  intro p q
  have hFun : (fun k => CRing.mul (koszulK1_m0 (swap01 (mapTensor intToF3 T)) (rI p) (rA p) (cJ k) (cC k)) (lookupF3 (colN q) k)) =
              (fun k => CRing.mul (lookupF3 (rowM p) k) (lookupF3 (colN q) k)) := by
    funext k
    have hp := hM p; rw [allFin_iff] at hp
    rw [← of_decide_eq_true (hp k)]
  rw [hFun]
  exact checkSparseMatInvF3_sound hInv p q

/-! ### Fast Sparse Scaled-Integer (`M * N = D • I`) Flattening & Koszul `K₁` Bridges over `Q` -/

/-- Sparse lookup and dot product over `Int` for fast kernel-checked rational right inverses. -/
def lookupInt {k : Nat} : List (Fin k × Int) → Fin k → Int
  | [], _ => 0
  | (p, v) :: rest, q => if q = p then v else lookupInt rest q

def sumSparseInt {k : Nat} : List (Fin k × Int) → (Fin k → Int) → Int
  | [], _ => 0
  | (p, v) :: rest, g => v * g p + sumSparseInt rest g

def keysNodupInt {k : Nat} : List (Fin k × Int) → Bool
  | [] => true
  | (p, _) :: rest => rest.all (fun e => decide (e.1 ≠ p)) && keysNodupInt rest

private theorem lookupInt_not_mem {k : Nat} (l : List (Fin k × Int)) (p0 : Fin k)
    (h : l.all (fun e => decide (e.1 ≠ p0)) = true) :
    lookupInt l p0 = 0 := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [lookupInt, h.1.symm, ↓reduceIte]
    exact ih h.2

theorem sumSparseInt_eq_sumFin {k : Nat} (l : List (Fin k × Int)) (g : Fin k → Int)
    (hnd : keysNodupInt l = true) :
    sumSparseInt l g = CRing.sumFin (fun p => CRing.mul (lookupInt l p) (g p)) := by
  induction l with
  | nil =>
    simp only [sumSparseInt, lookupInt]
    have h0 : (fun p : Fin k => CRing.mul (0 : Int) (g p)) = fun _ => (CRing.zero : Int) := by
      funext p; exact CRing.zero_mul _
    rw [h0, CRing.sumFin_zero]
    rfl
  | cons e rest ih =>
    rcases e with ⟨p0, v⟩
    simp only [keysNodupInt, Bool.and_eq_true] at hnd
    change CRing.add (CRing.mul v (g p0)) (sumSparseInt rest g) = _
    rw [ih hnd.2]
    have hSplit : (fun p : Fin k => CRing.mul (lookupInt ((p0, v) :: rest) p) (g p)) =
                  (fun p : Fin k => CRing.add (if p = p0 then CRing.mul v (g p0) else CRing.zero)
                                              (CRing.mul (lookupInt rest p) (g p))) := by
      funext p
      by_cases h : p = p0
      · subst h
        simp only [lookupInt, ↓reduceIte, lookupInt_not_mem rest p hnd.1]
        change CRing.mul v (g p) = CRing.add (CRing.mul v (g p)) (CRing.mul (CRing.zero : Int) (g p))
        rw [CRing.zero_mul, CRing.add_zero]
      · simp only [lookupInt, h, ↓reduceIte, CRing.zero_add]
    rw [hSplit, CRing.sumFin_add, sumFin_ite_eq p0]

/-- Fast sparse scaled-integer inverse check: `M * N = D • I` over `Int`. -/
def checkSparseMatInvScaledInt {k : Nat} (D : Int)
    (rowM : Fin k → List (Fin k × Int)) (colN : Fin k → List (Fin k × Int)) : Bool :=
  (allFin k fun i => keysNodupInt (rowM i)) &&
  (allFin k fun i => allFin k fun j =>
    decide (sumSparseInt (rowM i) (fun p => lookupInt (colN j) p) = if i = j then D else 0))

/-- If `M * N = D • I` over `Int` with `D > 0`, then `M` has right inverse `(1/D) • N` over `Q`. -/
theorem checkSparseMatInvScaledInt_sound_Q {k : Nat} {D : Int} (hD : 0 < D)
    {rowM colN : Fin k → List (Fin k × Int)}
    (h : checkSparseMatInvScaledInt D rowM colN = true) :
    ∀ i j : Fin k,
      CRing.sumFin (fun p =>
        CRing.mul (intToQ.toFun (lookupInt (rowM i) p))
                  (CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN j) p)))) =
      kron (R := Q) i j := by
  unfold checkSparseMatInvScaledInt at h
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at h
  intro i j
  have hi := h.2 i; rw [allFin_iff] at hi
  have hInt : CRing.sumFin (fun p => CRing.mul (lookupInt (rowM i) p) (lookupInt (colN j) p)) =
      if i = j then D else 0 := by
    rw [← sumSparseInt_eq_sumFin (rowM i) (fun p => lookupInt (colN j) p) (h.1 i)]
    exact of_decide_eq_true (hi j)
  have hFun : (fun p : Fin k =>
      CRing.mul (intToQ.toFun (lookupInt (rowM i) p))
                (CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN j) p)))) =
      (fun p : Fin k =>
        CRing.mul (Q.mk 1 D hD)
                  (intToQ.toFun (CRing.mul (lookupInt (rowM i) p) (lookupInt (colN j) p)))) := by
    funext p
    rw [intToQ.map_mul, ← CRing.mul_assoc, CRing.mul_comm (intToQ.toFun (lookupInt (rowM i) p)) (Q.mk 1 D hD),
        CRing.mul_assoc]
  rw [hFun, ← CRing.sumFin_mul_left, ← ringHom_sumFin intToQ, hInt]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, kron]
    exact q_inv_ofInt_pos D hD
  · simp only [hij, ↓reduceIte, kron]
    change CRing.mul (Q.mk 1 D hD) (intToQ.toFun (CRing.zero : Int)) = CRing.zero
    rw [intToQ.map_zero, CRing.mul_zero]

private theorem ringHom_map_neg {R S : Type} [CRing R] [CRing S] (φ : RingHom R S) (x : R) :
    φ.toFun (CRing.neg x) = CRing.neg (φ.toFun x) := by
  have h : CRing.add (φ.toFun (CRing.neg x)) (φ.toFun x) = CRing.zero := by
    rw [← φ.map_add, CRing.add_left_neg, φ.map_zero]
  exact CRing.eq_neg_of_add_eq_zero h

private theorem koszulK1_m0_mapTensor {R S : Type} [CRing R] [CRing S] {d1 d2 : Nat}
    (φ : RingHom R S) (T : Tensor3 R 3 d1 d2) (i : Fin 3) (b : Fin d1) (j : Fin 3) (c : Fin d2) :
    φ.toFun (koszulK1_m0 T i b j c) = koszulK1_m0 (mapTensor φ T) i b j c := by
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 => exact φ.map_zero
  | 0, 1 => exact ringHom_map_neg φ _
  | 0, 2 => rfl
  | 1, 0 => rfl
  | 1, 1 => exact φ.map_zero
  | 1, 2 => exact ringHom_map_neg φ _
  | 2, 0 => exact ringHom_map_neg φ _
  | 2, 1 => rfl
  | 2, 2 => exact φ.map_zero
  | _ + 3, _ => omega
  | _, _ + 3 => omega

/-- Fast sparse scaled-integer mode-2 flattening lower bound directly over `Q`. -/
def checkSparseFlatM2Int {d0 d1 d2 k : Nat} (T : Tensor3 Int d0 d1 d2) (D : Int)
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (rowM colN : Fin k → List (Fin k × Int)) : Bool :=
  (allFin k fun i => allFin k fun p =>
    decide (lookupInt (rowM i) p = T (colA p) (colB p) (rowC i))) &&
  checkSparseMatInvScaledInt D rowM colN

theorem rankGE_sparse_flat_m2_Q {d0 d1 d2 k : Nat} (T : Tensor3 Int d0 d1 d2) (D : Int)
    (hD : 0 < D) (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (rowM colN : Fin k → List (Fin k × Int))
    (hCheck : checkSparseFlatM2Int T D rowC colA colB rowM colN = true) :
    RankGE Q (mapTensor intToQ T) k := by
  unfold checkSparseFlatM2Int at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply flattening_rank_lb_m2 rowC colA colB
    (fun p j => CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN j) p)))
  intro i j
  have hFun : (fun p =>
      CRing.mul (mapTensor intToQ T (colA p) (colB p) (rowC i))
                (CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN j) p)))) =
      (fun p =>
        CRing.mul (intToQ.toFun (lookupInt (rowM i) p))
                  (CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN j) p)))) := by
    funext p
    have hi := hM i; rw [allFin_iff] at hi
    unfold mapTensor
    rw [← of_decide_eq_true (hi p)]
  rw [hFun]
  exact checkSparseMatInvScaledInt_sound_Q hD hInv i j

/-- Fast sparse scaled-integer Koszul `K₁` (mode 0, dim 3) lower bound directly over `Q`. -/
def checkSparseKoszulM0Int {d1 d2 M : Nat} (T : Tensor3 Int 3 d1 d2) (D : Int)
    (rI : Fin M → Fin 3) (rB : Fin M → Fin d1)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × Int)) : Bool :=
  (allFin M fun p => allFin M fun k =>
    decide (lookupInt (rowM p) k = koszulK1_m0 T (rI p) (rB p) (cJ k) (cC k))) &&
  checkSparseMatInvScaledInt D rowM colN

theorem rankGE_sparse_koszul_m0_Q {d1 d2 M : Nat} (T : Tensor3 Int 3 d1 d2) (D : Int)
    (hD : 0 < D) (rI : Fin M → Fin 3) (rB : Fin M → Fin d1)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × Int))
    (hCheck : checkSparseKoszulM0Int T D rI rB cJ cC rowM colN = true) :
    RankGE Q (mapTensor intToQ T) ((M + 1) / 2) := by
  unfold checkSparseKoszulM0Int at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply koszul_k1_rank_lb_m0 rI rB cJ cC
    (fun k q => CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN q) k)))
  intro p q
  have hFun : (fun k =>
      CRing.mul (koszulK1_m0 (mapTensor intToQ T) (rI p) (rB p) (cJ k) (cC k))
                (CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN q) k)))) =
      (fun k =>
        CRing.mul (intToQ.toFun (lookupInt (rowM p) k))
                  (CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN q) k)))) := by
    funext k
    have hp := hM p; rw [allFin_iff] at hp
    rw [← koszulK1_m0_mapTensor intToQ T, ← of_decide_eq_true (hp k)]
  rw [hFun]
  exact checkSparseMatInvScaledInt_sound_Q hD hInv p q

/-- Fast sparse scaled-integer Koszul `K₁` (mode 1, dim 3) lower bound directly over `Q`. -/
def checkSparseKoszulM1Int {d0 d2 M : Nat} (T : Tensor3 Int d0 3 d2) (D : Int)
    (rI : Fin M → Fin 3) (rA : Fin M → Fin d0)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × Int)) : Bool :=
  (allFin M fun p => allFin M fun k =>
    decide (lookupInt (rowM p) k = koszulK1_m0 (swap01 T) (rI p) (rA p) (cJ k) (cC k))) &&
  checkSparseMatInvScaledInt D rowM colN

theorem rankGE_sparse_koszul_m1_Q {d0 d2 M : Nat} (T : Tensor3 Int d0 3 d2) (D : Int)
    (hD : 0 < D) (rI : Fin M → Fin 3) (rA : Fin M → Fin d0)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × Int))
    (hCheck : checkSparseKoszulM1Int T D rI rA cJ cC rowM colN = true) :
    RankGE Q (mapTensor intToQ T) ((M + 1) / 2) := by
  unfold checkSparseKoszulM1Int at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply koszul_k1_rank_lb_m1 rI rA cJ cC
    (fun k q => CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN q) k)))
  intro p q
  have hFun : (fun k =>
      CRing.mul (koszulK1_m0 (swap01 (mapTensor intToQ T)) (rI p) (rA p) (cJ k) (cC k))
                (CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN q) k)))) =
      (fun k =>
        CRing.mul (intToQ.toFun (lookupInt (rowM p) k))
                  (CRing.mul (Q.mk 1 D hD) (intToQ.toFun (lookupInt (colN q) k)))) := by
    funext k
    have hp := hM p; rw [allFin_iff] at hp
    have hSwap : swap01 (mapTensor intToQ T) = mapTensor intToQ (swap01 T) := rfl
    rw [hSwap, ← koszulK1_m0_mapTensor intToQ (swap01 T), ← of_decide_eq_true (hp k)]
  rw [hFun]
  exact checkSparseMatInvScaledInt_sound_Q hD hInv p q

/-! ### Arbitrary-Field (`char K ≠ p` / Any Field for `D = 1`) Scaled-Integer Bridges & `F2` Flattening Bridge -/

theorem intToRing_one_ne_zero (K : Type) [CField K] : (intToRing K).toFun 1 ≠ CRing.zero := by
  change (intToRing K).toFun (CRing.one : Int) ≠ CRing.zero
  rw [(intToRing K).map_one]
  exact CField.zero_ne_one.symm

theorem intToRing_Q_ne_zero (D : Int) (hD : 0 < D) : (intToRing Q).toFun D ≠ CRing.zero := by
  rw [intToRing_Q_eq]
  intro hZero
  have h1 := q_inv_ofInt_pos D hD
  rw [hZero, CRing.mul_zero] at h1
  exact CField.zero_ne_one h1

/-- If `M * N = D • I` over `Int`, then over ANY `[CField K]` with `(D : K) ≠ 0`,
`M` has right inverse `(D : K)⁻¹ • N`. -/
theorem checkSparseMatInvScaledInt_sound_charNe {K : Type} [CField K] {k : Nat} {D : Int}
    (hD : (intToRing K).toFun D ≠ CRing.zero)
    {rowM colN : Fin k → List (Fin k × Int)}
    (h : checkSparseMatInvScaledInt D rowM colN = true) :
    ∀ i j : Fin k,
      CRing.sumFin (fun p =>
        CRing.mul ((intToRing K).toFun (lookupInt (rowM i) p))
                  (CRing.mul (CField.inv ((intToRing K).toFun D))
                             ((intToRing K).toFun (lookupInt (colN j) p)))) =
      kron (R := K) i j := by
  unfold checkSparseMatInvScaledInt at h
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at h
  intro i j
  have hi := h.2 i; rw [allFin_iff] at hi
  have hInt : CRing.sumFin (fun p => CRing.mul (lookupInt (rowM i) p) (lookupInt (colN j) p)) =
      if i = j then D else 0 := by
    rw [← sumSparseInt_eq_sumFin (rowM i) (fun p => lookupInt (colN j) p) (h.1 i)]
    exact of_decide_eq_true (hi j)
  have hFun : (fun p : Fin k =>
      CRing.mul ((intToRing K).toFun (lookupInt (rowM i) p))
                (CRing.mul (CField.inv ((intToRing K).toFun D))
                           ((intToRing K).toFun (lookupInt (colN j) p)))) =
      (fun p : Fin k =>
        CRing.mul (CField.inv ((intToRing K).toFun D))
                  ((intToRing K).toFun (CRing.mul (lookupInt (rowM i) p) (lookupInt (colN j) p)))) := by
    funext p
    rw [(intToRing K).map_mul, ← CRing.mul_assoc,
        CRing.mul_comm ((intToRing K).toFun (lookupInt (rowM i) p)) (CField.inv ((intToRing K).toFun D)),
        CRing.mul_assoc]
  rw [hFun, ← CRing.sumFin_mul_left, ← ringHom_sumFin (intToRing K), hInt]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, kron]
    rw [CRing.mul_comm]
    exact CField.mul_inv_cancel _ hD
  · simp only [hij, ↓reduceIte, kron]
    change CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (CRing.zero : Int)) = CRing.zero
    rw [(intToRing K).map_zero, CRing.mul_zero]

/-- Mode-2 flattening lower bound over ANY `[CField K]` where `(D : K) ≠ 0`. -/
theorem rankGE_sparse_flat_m2_charNe {K : Type} [CField K] {d0 d1 d2 k : Nat}
    (T : Tensor3 Int d0 d1 d2) (D : Int) (hD : (intToRing K).toFun D ≠ CRing.zero)
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (rowM colN : Fin k → List (Fin k × Int))
    (hCheck : checkSparseFlatM2Int T D rowC colA colB rowM colN = true) :
    RankGE K (liftInt K T) k := by
  unfold checkSparseFlatM2Int at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply flattening_rank_lb_m2 rowC colA colB
    (fun p j => CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (lookupInt (colN j) p)))
  intro i j
  have hFun : (fun p =>
      CRing.mul (liftInt K T (colA p) (colB p) (rowC i))
                (CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (lookupInt (colN j) p)))) =
      (fun p =>
        CRing.mul ((intToRing K).toFun (lookupInt (rowM i) p))
                  (CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (lookupInt (colN j) p)))) := by
    funext p
    have hi := hM i; rw [allFin_iff] at hi
    unfold liftInt mapTensor
    rw [← of_decide_eq_true (hi p)]
  rw [hFun]
  exact checkSparseMatInvScaledInt_sound_charNe hD hInv i j

/-- Mode-1 flattening lower bound over ANY `[CField K]` where `(D : K) ≠ 0` (via `swap12`). -/
theorem rankGE_sparse_flat_m1_charNe {K : Type} [CField K] {d0 d1 d2 k : Nat}
    (T : Tensor3 Int d0 d1 d2) (D : Int) (hD : (intToRing K).toFun D ≠ CRing.zero)
    (rowB : Fin k → Fin d1) (colA : Fin k → Fin d0) (colC : Fin k → Fin d2)
    (rowM colN : Fin k → List (Fin k × Int))
    (hCheck : checkSparseFlatM2Int (swap12 T) D rowB colA colC rowM colN = true) :
    RankGE K (liftInt K T) k :=
  rankGE_swap12_int T (rankGE_sparse_flat_m2_charNe (swap12 T) D hD rowB colA colC rowM colN hCheck)

/-- Koszul `K₁` (mode 0, dim 3) lower bound over ANY `[CField K]` where `(D : K) ≠ 0`. -/
theorem rankGE_sparse_koszul_m0_charNe {K : Type} [CField K] {d1 d2 M : Nat}
    (T : Tensor3 Int 3 d1 d2) (D : Int) (hD : (intToRing K).toFun D ≠ CRing.zero)
    (rI : Fin M → Fin 3) (rB : Fin M → Fin d1)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × Int))
    (hCheck : checkSparseKoszulM0Int T D rI rB cJ cC rowM colN = true) :
    RankGE K (liftInt K T) ((M + 1) / 2) := by
  unfold checkSparseKoszulM0Int at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply koszul_k1_rank_lb_m0 rI rB cJ cC
    (fun k q => CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (lookupInt (colN q) k)))
  intro p q
  have hFun : (fun k =>
      CRing.mul (koszulK1_m0 (liftInt K T) (rI p) (rB p) (cJ k) (cC k))
                (CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (lookupInt (colN q) k)))) =
      (fun k =>
        CRing.mul ((intToRing K).toFun (lookupInt (rowM p) k))
                  (CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (lookupInt (colN q) k)))) := by
    funext k
    have hp := hM p; rw [allFin_iff] at hp
    unfold liftInt
    rw [← koszulK1_m0_mapTensor (intToRing K) T, ← of_decide_eq_true (hp k)]
  rw [hFun]
  exact checkSparseMatInvScaledInt_sound_charNe hD hInv p q

/-- Koszul `K₁` (mode 1, dim 3) lower bound over ANY `[CField K]` where `(D : K) ≠ 0`. -/
theorem rankGE_sparse_koszul_m1_charNe {K : Type} [CField K] {d0 d2 M : Nat}
    (T : Tensor3 Int d0 3 d2) (D : Int) (hD : (intToRing K).toFun D ≠ CRing.zero)
    (rI : Fin M → Fin 3) (rA : Fin M → Fin d0)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (rowM colN : Fin M → List (Fin M × Int))
    (hCheck : checkSparseKoszulM1Int T D rI rA cJ cC rowM colN = true) :
    RankGE K (liftInt K T) ((M + 1) / 2) := by
  unfold checkSparseKoszulM1Int at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply koszul_k1_rank_lb_m1 rI rA cJ cC
    (fun k q => CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (lookupInt (colN q) k)))
  intro p q
  have hFun : (fun k =>
      CRing.mul (koszulK1_m0 (swap01 (liftInt K T)) (rI p) (rA p) (cJ k) (cC k))
                (CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (lookupInt (colN q) k)))) =
      (fun k =>
        CRing.mul ((intToRing K).toFun (lookupInt (rowM p) k))
                  (CRing.mul (CField.inv ((intToRing K).toFun D)) ((intToRing K).toFun (lookupInt (colN q) k)))) := by
    funext k
    have hp := hM p; rw [allFin_iff] at hp
    have hSwap : swap01 (liftInt K T) = mapTensor (intToRing K) (swap01 T) := rfl
    rw [hSwap, ← koszulK1_m0_mapTensor (intToRing K) (swap01 T), ← of_decide_eq_true (hp k)]
  rw [hFun]
  exact checkSparseMatInvScaledInt_sound_charNe hD hInv p q

/-- Fast sparse mod-2 matrix inverse check using `Int` sparse rows/cols (`M * N ≡ I (mod 2)`). -/
def checkSparseMatInvF2Int {k : Nat}
    (rowM colN : Fin k → List (Fin k × Int)) : Bool :=
  (allFin k fun i => keysNodupInt (rowM i)) &&
  (allFin k fun i => allFin k fun j =>
    decide (intToF2.toFun (sumSparseInt (rowM i) (fun p => lookupInt (colN j) p)) = kron (R := F2) i j))

theorem checkSparseMatInvF2Int_sound {k : Nat}
    {rowM colN : Fin k → List (Fin k × Int)}
    (h : checkSparseMatInvF2Int rowM colN = true) :
    ∀ i j : Fin k,
      CRing.sumFin (fun p =>
        CRing.mul (intToF2.toFun (lookupInt (rowM i) p)) (intToF2.toFun (lookupInt (colN j) p))) =
      kron (R := F2) i j := by
  unfold checkSparseMatInvF2Int at h
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at h
  intro i j
  have hi := h.2 i; rw [allFin_iff] at hi
  have hFun : (fun p : Fin k =>
      CRing.mul (intToF2.toFun (lookupInt (rowM i) p)) (intToF2.toFun (lookupInt (colN j) p))) =
      (fun p : Fin k => intToF2.toFun (CRing.mul (lookupInt (rowM i) p) (lookupInt (colN j) p))) := by
    funext p; exact (intToF2.map_mul _ _).symm
  rw [hFun, ← ringHom_sumFin intToF2, ← sumSparseInt_eq_sumFin (rowM i) (fun p => lookupInt (colN j) p) (h.1 i)]
  exact of_decide_eq_true (hi j)

/-- Fast sparse mode-2 flattening lower bound over `F2` (used for `kk3_f2_rank_ge_8`). -/
def checkSparseFlatM2F2 {d0 d1 d2 k : Nat} (T : Tensor3 Int d0 d1 d2)
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (rowM colN : Fin k → List (Fin k × Int)) : Bool :=
  (allFin k fun i => allFin k fun p =>
    decide (intToF2.toFun (lookupInt (rowM i) p) = intToF2.toFun (T (colA p) (colB p) (rowC i)))) &&
  checkSparseMatInvF2Int rowM colN

theorem checkSparseMatInvMod2_sound_char2 {K : Type} [CRing K]
    (h2 : (intToRing K).toFun 2 = CRing.zero) {k : Nat}
    {rowM colN : Fin k → List (Fin k × Int)}
    (h : checkSparseMatInvF2Int rowM colN = true) :
    ∀ i j : Fin k,
      CRing.sumFin (fun p =>
        CRing.mul ((intToRing K).toFun (lookupInt (rowM i) p)) ((intToRing K).toFun (lookupInt (colN j) p))) =
      kron (R := K) i j := by
  unfold checkSparseMatInvF2Int at h
  rw [Bool.and_eq_true, allFin_iff, allFin_iff] at h
  intro i j
  have hi := h.2 i; rw [allFin_iff] at hi
  have hFun : (fun p : Fin k =>
      CRing.mul ((intToRing K).toFun (lookupInt (rowM i) p)) ((intToRing K).toFun (lookupInt (colN j) p))) =
      (fun p : Fin k => (intToRing K).toFun (CRing.mul (lookupInt (rowM i) p) (lookupInt (colN j) p))) := by
    funext p; exact ((intToRing K).map_mul _ _).symm
  rw [hFun, ← ringHom_sumFin (intToRing K), ← sumSparseInt_eq_sumFin (rowM i) (fun p => lookupInt (colN j) p) (h.1 i)]
  have hF2 : intToF2.toFun (sumSparseInt (rowM i) (fun p => lookupInt (colN j) p)) = kron (R := F2) i j :=
    of_decide_eq_true (hi j)
  by_cases hij : i = j
  · subst hij
    have h1 : intToF2.toFun (sumSparseInt (rowM i) (fun p => lookupInt (colN i) p)) = intToF2.toFun (CRing.one : Int) := by
      rw [intToF2.map_one]; simpa [kron] using hF2
    rw [intToRing_eq_of_intToF2_eq h2 h1, (intToRing K).map_one]
    simp [kron]
  · have h0 : intToF2.toFun (sumSparseInt (rowM i) (fun p => lookupInt (colN j) p)) = intToF2.toFun (CRing.zero : Int) := by
      rw [intToF2.map_zero]; simpa [kron, hij] using hF2
    rw [intToRing_eq_of_intToF2_eq h2 h0, (intToRing K).map_zero]
    simp [kron, hij]

/-- Fast sparse mode-2 flattening lower bound over ANY field `K` of characteristic `2`. -/
theorem rankGE_sparse_flat_m2_char2 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 = CRing.zero)
    {d0 d1 d2 k : Nat} (T : Tensor3 Int d0 d1 d2)
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (rowM colN : Fin k → List (Fin k × Int))
    (hCheck : checkSparseFlatM2F2 T rowC colA colB rowM colN = true) :
    RankGE K (liftInt K T) k := by
  unfold checkSparseFlatM2F2 at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply flattening_rank_lb_m2 rowC colA colB (fun p j => (intToRing K).toFun (lookupInt (colN j) p))
  intro i j
  have hFun : (fun p => CRing.mul (liftInt K T (colA p) (colB p) (rowC i)) ((intToRing K).toFun (lookupInt (colN j) p))) =
              (fun p => CRing.mul ((intToRing K).toFun (lookupInt (rowM i) p)) ((intToRing K).toFun (lookupInt (colN j) p))) := by
    funext p
    have hi := hM i; rw [allFin_iff] at hi
    unfold liftInt mapTensor
    rw [← intToRing_eq_of_intToF2_eq h2 (of_decide_eq_true (hi p))]
  rw [hFun]
  exact checkSparseMatInvMod2_sound_char2 h2 hInv i j

theorem rankGE_sparse_flat_m2_F2 {d0 d1 d2 k : Nat} (T : Tensor3 Int d0 d1 d2)
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (rowM colN : Fin k → List (Fin k × Int))
    (hCheck : checkSparseFlatM2F2 T rowC colA colB rowM colN = true) :
    RankGE F2 (mapTensor intToF2 T) k := by
  rw [← liftInt_F2_eq]
  exact rankGE_sparse_flat_m2_char2 intToRing_F2_two_eq_zero T rowC colA colB rowM colN hCheck

/-- Fast sparse dot-product lookup over `F3` (`M` and `N` as `Array (Array F3)` or `Fin k → Fin k → F3`). -/
def checkMatInvF3 {k : Nat} (M N : Fin k → Fin k → F3) : Bool :=
  allFin k fun i => allFin k fun j =>
    decide (CRing.sumFin (fun p => CRing.mul (M i p) (N p j)) = kron (R := F3) i j)

theorem checkMatInvF3_sound {k : Nat} {M N : Fin k → Fin k → F3}
    (h : checkMatInvF3 M N = true) :
    ∀ i j : Fin k, CRing.sumFin (fun p => CRing.mul (M i p) (N p j)) = kron (R := F3) i j := by
  intro i j
  unfold checkMatInvF3 at h
  rw [allFin_iff] at h
  have hi := h i; rw [allFin_iff] at hi
  exact of_decide_eq_true (hi j)

/-- Fast 2-stage mode-2 flattening lower bound over `F3` (and `Int`):
pre-tabulated `M` is checked against `T` once (`k²` evals) and against `N` once (`k³` `F3` ops). -/
def checkFlatM2F3 {d0 d1 d2 k : Nat} (T : Tensor3 Int d0 d1 d2)
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (M N : Fin k → Fin k → F3) : Bool :=
  (allFin k fun i => allFin k fun p => decide (M i p = intToF3.toFun (T (colA p) (colB p) (rowC i)))) &&
  checkMatInvF3 M N

theorem rankGE_flat_m2_F3 {d0 d1 d2 k : Nat} (T : Tensor3 Int d0 d1 d2)
    (rowC : Fin k → Fin d2) (colA : Fin k → Fin d0) (colB : Fin k → Fin d1)
    (M N : Fin k → Fin k → F3)
    (hCheck : checkFlatM2F3 T rowC colA colB M N = true) :
    RankGE F3 (mapTensor intToF3 T) k := by
  unfold checkFlatM2F3 at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply flattening_rank_lb_m2 rowC colA colB N
  intro i j
  have hMeq : ∀ p : Fin k, mapTensor intToF3 T (colA p) (colB p) (rowC i) = M i p := by
    intro p
    have hi := hM i; rw [allFin_iff] at hi
    exact (of_decide_eq_true (hi p)).symm
  have hFun : (fun p => CRing.mul (mapTensor intToF3 T (colA p) (colB p) (rowC i)) (N p j)) =
              (fun p => CRing.mul (M i p) (N p j)) := by
    funext p; rw [hMeq p]
  rw [hFun]
  exact checkMatInvF3_sound hInv i j

/-- Fast 2-stage Koszul `K₁` (mode 0, dim 3) lower bound over `F3`:
checks `M[p, k] = koszulK1_m0 (mapTensor intToF3 T) ...` (`M²` evals) and `M * N = I` (`M³` fast `F3` ops). -/
def checkKoszulM0F3 {d1 d2 M : Nat} (T : Tensor3 Int 3 d1 d2)
    (rI : Fin M → Fin 3) (rB : Fin M → Fin d1)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (Mat N : Fin M → Fin M → F3) : Bool :=
  (allFin M fun p => allFin M fun k =>
    decide (Mat p k = koszulK1_m0 (mapTensor intToF3 T) (rI p) (rB p) (cJ k) (cC k))) &&
  checkMatInvF3 Mat N

theorem rankGE_koszul_m0_F3 {d1 d2 M : Nat} (T : Tensor3 Int 3 d1 d2)
    (rI : Fin M → Fin 3) (rB : Fin M → Fin d1)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (Mat N : Fin M → Fin M → F3)
    (hCheck : checkKoszulM0F3 T rI rB cJ cC Mat N = true) :
    RankGE F3 (mapTensor intToF3 T) ((M + 1) / 2) := by
  unfold checkKoszulM0F3 at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply koszul_k1_rank_lb_m0 rI rB cJ cC N
  intro p q
  have hFun : (fun k => CRing.mul (koszulK1_m0 (mapTensor intToF3 T) (rI p) (rB p) (cJ k) (cC k)) (N k q)) =
              (fun k => CRing.mul (Mat p k) (N k q)) := by
    funext k
    have hp := hM p; rw [allFin_iff] at hp
    rw [← of_decide_eq_true (hp k)]
  rw [hFun]
  exact checkMatInvF3_sound hInv p q

/-- Fast 2-stage Koszul `K₁` (mode 1, dim 3) lower bound over `F3` (used for `uk3'` `5 × 3 × 6`). -/
def checkKoszulM1F3 {d0 d2 M : Nat} (T : Tensor3 Int d0 3 d2)
    (rI : Fin M → Fin 3) (rA : Fin M → Fin d0)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (Mat N : Fin M → Fin M → F3) : Bool :=
  (allFin M fun p => allFin M fun k =>
    decide (Mat p k = koszulK1_m0 (swap01 (mapTensor intToF3 T)) (rI p) (rA p) (cJ k) (cC k))) &&
  checkMatInvF3 Mat N

theorem rankGE_koszul_m1_F3 {d0 d2 M : Nat} (T : Tensor3 Int d0 3 d2)
    (rI : Fin M → Fin 3) (rA : Fin M → Fin d0)
    (cJ : Fin M → Fin 3) (cC : Fin M → Fin d2)
    (Mat N : Fin M → Fin M → F3)
    (hCheck : checkKoszulM1F3 T rI rA cJ cC Mat N = true) :
    RankGE F3 (mapTensor intToF3 T) ((M + 1) / 2) := by
  unfold checkKoszulM1F3 at hCheck
  rw [Bool.and_eq_true, allFin_iff] at hCheck
  obtain ⟨hM, hInv⟩ := hCheck
  apply koszul_k1_rank_lb_m1 rI rA cJ cC N
  intro p q
  have hFun : (fun k => CRing.mul (koszulK1_m0 (swap01 (mapTensor intToF3 T)) (rI p) (rA p) (cJ k) (cC k)) (N k q)) =
              (fun k => CRing.mul (Mat p k) (N k q)) := by
    funext k
    have hp := hM p; rw [allFin_iff] at hp
    rw [← of_decide_eq_true (hp k)]
  rw [hFun]
  exact checkMatInvF3_sound hInv p q

/-! ## 6. Fast Sparse Rank-1 Witness Verification (`F2`, `F3`, and Dyadic `Q`) -/

/-- Exact mirror of `StructuredMM.Term` (`c • u ⊗ v ⊗ w` with sparse `(index, coeff)` lists). -/
structure SparseTerm where
  c : Int
  u : List (Nat × Int)
  v : List (Nat × Int)
  w : List (Nat × Int)

def slook : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (i, x) :: t, j => if i = j then x else slook t j

def evalSparse : List SparseTerm → Nat → Nat → Nat → Int
  | [], _, _, _ => 0
  | t :: s, a, b, c => t.c * slook t.u a * slook t.v b * slook t.w c + evalSparse s a b c

def sparseToRank1Int {d0 d1 d2 : Nat} (t : SparseTerm) : Rank1Term Int d0 d1 d2 :=
  ⟨fun a => t.c * slook t.u a.val, fun b => slook t.v b.val, fun c => slook t.w c.val⟩

theorem evalTerms_sparseInt {d0 d1 d2 : Nat} (s : List SparseTerm)
    (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms (s.map (sparseToRank1Int (d0 := d0) (d1 := d1) (d2 := d2))) a b c =
    evalSparse s a.val b.val c.val := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    simp only [List.map_cons, evalTerms, evalSparse, sparseToRank1Int, ih]
    rfl

/-- Check `evalSparse s a b c == D * T a b c` over `Int` -> proves `HasRank Q (mapTensor intToQ T) s.length`! -/
def checkSparseScaledInt {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) (D : Int)
    (s : List SparseTerm) : Bool :=
  allFin d0 fun a => allFin d1 fun b => allFin d2 fun c =>
    decide (evalSparse s a.val b.val c.val = D * T a b c)

theorem hasRank_charNe_of_sparse {K : Type} [CField K] {d0 d1 d2 : Nat}
    (T : Tensor3 Int d0 d1 d2) (D : Int)
    (hD : (intToRing K).toFun D ≠ CRing.zero) (s : List SparseTerm)
    (hCheck : checkSparseScaledInt T D s = true) :
    HasRank K (liftInt K T) s.length := by
  apply hasRank_charNe_of_scaled_int hD
  refine ⟨s.map sparseToRank1Int, by simp, fun a b c => ?_⟩
  rw [evalTerms_sparseInt]
  unfold checkSparseScaledInt at hCheck
  rw [allFin_iff] at hCheck
  have ha := hCheck a; rw [allFin_iff] at ha
  have hb := ha b; rw [allFin_iff] at hb
  exact of_decide_eq_true (hb c)

/-- Exact integer (`D = 1`) witness holds over ANY commutative ring `R`. -/
theorem hasRank_anyRing_of_sparse {R : Type} [CRing R] {d0 d1 d2 : Nat}
    (T : Tensor3 Int d0 d1 d2) (s : List SparseTerm)
    (hCheck : checkSparseScaledInt T 1 s = true) :
    HasRank R (liftInt R T) s.length := by
  apply hasRank_of_scaled_int (intToRing R) CRing.one (by rw [(intToRing R).map_one, CRing.one_mul])
  refine ⟨s.map sparseToRank1Int, by simp, fun a b c => ?_⟩
  rw [evalTerms_sparseInt]
  unfold checkSparseScaledInt at hCheck
  rw [allFin_iff] at hCheck
  have ha := hCheck a; rw [allFin_iff] at ha
  have hb := ha b; rw [allFin_iff] at hb
  exact of_decide_eq_true (hb c)

theorem hasRank_Q_of_sparse {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) (D : Int)
    (hD : 0 < D) (s : List SparseTerm)
    (hCheck : checkSparseScaledInt T D s = true) :
    HasRank Q (mapTensor intToQ T) s.length := by
  apply hasRank_Q_of_scaled_int hD
  refine ⟨s.map sparseToRank1Int, by simp, fun a b c => ?_⟩
  rw [evalTerms_sparseInt]
  unfold checkSparseScaledInt at hCheck
  rw [allFin_iff] at hCheck
  have ha := hCheck a; rw [allFin_iff] at ha
  have hb := ha b; rw [allFin_iff] at hb
  exact of_decide_eq_true (hb c)

/-- Check `evalSparse s a b c ≡ T a b c (mod 2)` -> proves `HasRank K (liftInt K T) s.length` over ANY ring of char `2`! -/
def checkSparseF2 {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) (s : List SparseTerm) : Bool :=
  allFin d0 fun a => allFin d1 fun b => allFin d2 fun c =>
    decide (intToF2.toFun (evalSparse s a.val b.val c.val) = intToF2.toFun (T a b c))

theorem hasRank_char2_of_sparse {K : Type} [CRing K]
    (h2 : (intToRing K).toFun 2 = CRing.zero)
    {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) (s : List SparseTerm)
    (hCheck : checkSparseF2 T s = true) :
    HasRank K (liftInt K T) s.length := by
  refine ⟨(s.map sparseToRank1Int).map (mapTerm (intToRing K)), by simp, fun a b c => ?_⟩
  rw [evalTerms_map, evalTerms_sparseInt]
  unfold checkSparseF2 at hCheck
  rw [allFin_iff] at hCheck
  have ha := hCheck a; rw [allFin_iff] at ha
  have hb := ha b; rw [allFin_iff] at hb
  exact intToRing_eq_of_intToF2_eq h2 (of_decide_eq_true (hb c))

theorem hasRank_F2_of_sparse {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) (s : List SparseTerm)
    (hCheck : checkSparseF2 T s = true) :
    HasRank F2 (mapTensor intToF2 T) s.length := by
  rw [← liftInt_F2_eq]
  exact hasRank_char2_of_sparse intToRing_F2_two_eq_zero T s hCheck

/-- Check `evalSparse s a b c ≡ T a b c (mod 3)` -> proves `HasRank F3 (mapTensor intToF3 T) s.length`! -/
def checkSparseF3 {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) (s : List SparseTerm) : Bool :=
  allFin d0 fun a => allFin d1 fun b => allFin d2 fun c =>
    decide (intToF3.toFun (evalSparse s a.val b.val c.val) = intToF3.toFun (T a b c))

theorem hasRank_F3_of_sparse {d0 d1 d2 : Nat} (T : Tensor3 Int d0 d1 d2) (s : List SparseTerm)
    (hCheck : checkSparseF3 T s = true) :
    HasRank F3 (mapTensor intToF3 T) s.length := by
  refine ⟨(s.map sparseToRank1Int).map (mapTerm intToF3), by simp, fun a b c => ?_⟩
  rw [evalTerms_map, evalTerms_sparseInt]
  unfold checkSparseF3 at hCheck
  rw [allFin_iff] at hCheck
  have ha := hCheck a; rw [allFin_iff] at ha
  have hb := ha b; rw [allFin_iff] at hb
  exact of_decide_eq_true (hb c)

end StructuredMM.LowerBounds
