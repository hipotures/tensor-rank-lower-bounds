/-!
# Lightweight Commutative Ring / Field Layer & Bilinear Tensor Rank

Zero-Mathlib, pure Lean 4.36.0 core formalization of commutative rings, fields,
3-tensors, bilinear rank, ring-homomorphism transfer (`rank_ge_of_hom`), and
concrete instances for `Int`, `F2`, `F3`, and `Q` (exact rationals).
-/

namespace StructuredMM.LowerBounds

/-- Minimal commutative ring with 1 (no Mathlib). -/
class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

/-- Minimal field (commutative ring with 0 ≠ 1 and multiplicative inverses for nonzero elements). -/
class CField (K : Type) extends CRing K where
  inv : K → K
  zero_ne_one : (CRing.zero : K) ≠ CRing.one
  mul_inv_cancel : ∀ a : K, a ≠ CRing.zero → CRing.mul a (inv a) = CRing.one

namespace CRing

variable {R : Type} [CRing R]

def sub (a b : R) : R := add a (neg b)

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem zero_mul (a : R) : mul zero a = zero := by
  have h : add (mul zero a) (mul zero a) = add (mul zero a) zero := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : R) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  apply add_left_cancel (a := mul a b)
  rw [← right_distrib, add_right_neg, zero_mul, add_right_neg]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : neg (zero : R) = zero := by
  apply add_left_cancel (a := (zero : R))
  rw [add_right_neg, add_zero]

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_right_neg]
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a), add_assoc, add_right_neg, add_zero, add_right_neg]

theorem neg_neg (a : R) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_right_neg, add_left_neg]

theorem eq_neg_of_add_eq_zero {a b : R} (h : add a b = zero) : a = neg b := by
  apply add_left_cancel (a := b)
  rw [add_comm, h, add_right_neg]

theorem sub_self (a : R) : sub a a = zero := add_right_neg a

theorem add_sub_cancel (a b : R) : add (sub a b) b = a := by
  unfold sub
  rw [add_assoc, add_left_neg, add_zero]

/-- Sum over `Fin n`: `sumFin f = f 0 + f 1 + ... + f (n - 1)`. -/
def sumFin : {n : Nat} → (Fin n → R) → R
  | 0, _ => zero
  | _ + 1, f => add (f 0) (sumFin fun i => f i.succ)

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (zero : R)) = zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, zero_add, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → R) :
    sumFin (fun i => add (f i) (g i)) = add (sumFin f) (sumFin g) := by
  induction n with
  | zero => simp [sumFin, zero_add]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [add_assoc, ← add_assoc (g 0), add_comm (g 0) (sumFin fun i => f i.succ), add_assoc, ← add_assoc]

theorem sumFin_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    mul c (sumFin f) = sumFin (fun i => mul c (f i)) := by
  induction n with
  | zero => simp [sumFin, mul_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [left_distrib, ih (fun i => f i.succ)]

theorem sumFin_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    mul (sumFin f) c = sumFin (fun i => mul (f i) c) := by
  rw [mul_comm, sumFin_mul_left]
  congr 1; funext i; exact mul_comm c (f i)

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have hf : f = g := funext h
  rw [hf]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → R) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.succ j)]
    rw [← sumFin_add]

theorem sumFin_neg {n : Nat} (f : Fin n → R) :
    neg (sumFin f) = sumFin (fun i => neg (f i)) := by
  induction n with
  | zero => exact neg_zero
  | succ k ih =>
    simp only [sumFin]
    rw [neg_add, ih (fun i => f i.succ)]

/-- Kronecker delta over `R`. -/
def kron {n : Nat} (i j : Fin n) : R :=
  if i = j then one else zero

theorem sumFin_kron_mul {n : Nat} (i : Fin n) (f : Fin n → R) :
    sumFin (fun j => mul (kron i j) (f j)) = f i := by
  induction n with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [sumFin, kron, ↓reduceIte, one_mul]
      have h0 : (fun j : Fin k => mul (if (0 : Fin (k + 1)) = j.succ then one else zero) (f j.succ)) =
                (fun _ : Fin k => zero) := by
        funext j
        have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp [hne, zero_mul]
      rw [h0, sumFin_zero, add_zero]
    | succ i' =>
      simp only [sumFin, kron]
      have hne : i'.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero i'
      simp only [hne, ↓reduceIte, zero_mul, zero_add]
      have hrec : (fun j : Fin k => mul (if i'.succ = j.succ then one else zero) (f j.succ)) =
                  (fun j : Fin k => mul (kron i' j) (f j.succ)) := by
        funext j
        by_cases hij : i' = j
        · subst hij; simp [kron]
        · have h2 : i'.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
          simp [kron, hij, h2]
      rw [hrec]
      exact ih i' (fun j => f j.succ)

/-- Integer embedding `n • 1` into any `CRing`. -/
def ofNat (n : Nat) : R :=
  match n with
  | 0 => zero
  | k + 1 => add (ofNat k) one

def ofInt (z : Int) : R :=
  match z with
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

theorem ofNat_add (a b : Nat) : (ofNat (a + b) : R) = add (ofNat a) (ofNat b) := by
  induction b with
  | zero => simp [ofNat, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, ofNat, ih, ofNat, add_assoc]

theorem ofNat_mul (a b : Nat) : (ofNat (a * b) : R) = mul (ofNat a) (ofNat b) := by
  induction b with
  | zero => simp [ofNat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat, left_distrib, mul_one]

/-- Natural power `a^e` in any `CRing`. -/
def pow (a : R) : Nat → R
  | 0 => one
  | e + 1 => mul a (pow a e)

end CRing

namespace CField

variable {K : Type} [CField K]

theorem inv_mul_cancel (a : K) (h : a ≠ CRing.zero) : CRing.mul (CField.inv a) a = CRing.one := by
  rw [CRing.mul_comm]
  exact CField.mul_inv_cancel a h

theorem mul_ne_zero {a b : K} (ha : a ≠ CRing.zero) (hb : b ≠ CRing.zero) :
    CRing.mul a b ≠ CRing.zero := by
  intro hab
  have h1 : CRing.mul (CField.inv a) (CRing.mul a b) = CRing.zero := by
    rw [hab, CRing.mul_zero]
  rw [← CRing.mul_assoc, inv_mul_cancel a ha, CRing.one_mul] at h1
  exact hb h1

theorem inv_ne_zero {a : K} (ha : a ≠ CRing.zero) : CField.inv a ≠ CRing.zero := by
  intro hi
  have h := CField.mul_inv_cancel a ha
  rw [hi, CRing.mul_zero] at h
  exact CField.zero_ne_one h

end CField

/-! ## Concrete Ring & Field Instances: `Int`, `F2`, `F3`, `Q` -/

instance : CRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- The field `F_2` represented as `Bool` (`false = 0`, `true = 1`). -/
abbrev F2 := Bool

instance : CField F2 where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-- The field `F_3` represented as `Fin 3`. -/
abbrev F3 := Fin 3

private def f3Add (a b : F3) : F3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Neg (a : F3) : F3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Mul (a b : F3) : F3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

instance : CField F3 where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-! ### Exact Rational Field `Q` (Quotient of `Int × {d : Int // 0 < d}`) -/

structure QPre where
  num : Int
  den : Int
  den_pos : 0 < den

def QPre.equiv (x y : QPre) : Prop := x.num * y.den = y.num * x.den

private theorem QPre.equiv_refl (x : QPre) : QPre.equiv x x := rfl

private theorem QPre.equiv_symm {x y : QPre} (h : QPre.equiv x y) : QPre.equiv y x := h.symm

private theorem QPre.equiv_trans {x y z : QPre} (h1 : QPre.equiv x y) (h2 : QPre.equiv y z) :
    QPre.equiv x z := by
  have hy : y.den ≠ 0 := Int.ne_of_gt y.den_pos
  have h : (x.num * z.den) * y.den = (z.num * x.den) * y.den := by
    calc (x.num * z.den) * y.den
        = (x.num * y.den) * z.den := by rw [Int.mul_assoc, Int.mul_comm z.den y.den, ← Int.mul_assoc]
      _ = (y.num * x.den) * z.den := by rw [h1]
      _ = (y.num * z.den) * x.den := by rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
      _ = (z.num * y.den) * x.den := by rw [h2]
      _ = (z.num * x.den) * y.den := by rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hy h

instance qSetoid : Setoid QPre where
  r := QPre.equiv
  iseqv := ⟨QPre.equiv_refl, QPre.equiv_symm, QPre.equiv_trans⟩

/-- The field of exact rational numbers `ℚ` (constructed cleanly without Mathlib). -/
def Q : Type := Quotient qSetoid

namespace Q

def mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk qSetoid ⟨n, d, hd⟩

def ofInt (z : Int) : Q := mk z 1 (by decide)

private def preAdd (x y : QPre) : QPre :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

private def preNeg (x : QPre) : QPre := ⟨-x.num, x.den, x.den_pos⟩

private def preMul (x y : QPre) : QPre :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

private def preInv (x : QPre) : QPre :=
  if h : 0 < x.num then ⟨x.den, x.num, h⟩
  else if h2 : x.num < 0 then ⟨-x.den, -x.num, Int.neg_pos_of_neg h2⟩
  else ⟨0, 1, by decide⟩

def qAdd : Q → Q → Q :=
  Quotient.lift₂ (fun x y => Quotient.mk qSetoid (preAdd x y)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    show (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
         (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
    have h1 : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have h2 : b₁.num * b₂.den = b₂.num * b₁.den := hb
    rw [Int.add_mul, Int.add_mul]
    have t1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc b₁.den, Int.mul_comm b₁.den a₂.den, Int.mul_assoc, ← Int.mul_assoc]
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [h1]
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
              rw [Int.mul_assoc, Int.mul_comm b₁.den b₂.den, ← Int.mul_assoc a₁.den, Int.mul_comm a₁.den b₂.den, Int.mul_assoc, ← Int.mul_assoc]
    have t2 : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
              rw [Int.mul_assoc, Int.mul_comm a₂.den b₂.den, ← Int.mul_assoc a₁.den, Int.mul_comm a₁.den b₂.den, Int.mul_assoc, ← Int.mul_assoc]
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [h2]
        _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
              rw [Int.mul_assoc, Int.mul_comm a₁.den a₂.den, ← Int.mul_assoc b₁.den, Int.mul_comm b₁.den a₂.den, Int.mul_assoc, Int.mul_comm b₁.den a₁.den, ← Int.mul_assoc]
    rw [t1, t2]

def qNeg : Q → Q :=
  Quotient.lift (fun x => Quotient.mk qSetoid (preNeg x)) fun a b h => by
    apply Quotient.sound
    show (-a.num) * b.den = (-b.num) * a.den
    rw [Int.neg_mul, Int.neg_mul, h]

def qMul : Q → Q → Q :=
  Quotient.lift₂ (fun x y => Quotient.mk qSetoid (preMul x y)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    show (a₁.num * b₁.num) * (a₂.den * b₂.den) = (a₂.num * b₂.num) * (a₁.den * b₁.den)
    calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b₁.num, Int.mul_comm b₁.num a₂.den, Int.mul_assoc, ← Int.mul_assoc]
      _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
      _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc a₁.den, Int.mul_comm a₁.den b₂.num, Int.mul_assoc, ← Int.mul_assoc]

def qInv : Q → Q :=
  Quotient.lift (fun x => Quotient.mk qSetoid (preInv x)) fun a b h => by
    apply Quotient.sound
    have hEq : a.num * b.den = b.num * a.den := h
    have ha_pos := a.den_pos
    have hb_pos := b.den_pos
    unfold preInv
    by_cases ha1 : 0 < a.num
    · have hb1 : 0 < b.num := by
        have hmul : 0 < b.num * a.den := by rw [← hEq]; exact Int.mul_pos ha1 hb_pos
        exact Classical.byContradiction fun hnb =>
          Int.not_lt.mpr (Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hnb) (Int.le_of_lt ha_pos)) hmul
      simp only [ha1, hb1, ↓reduceDIte]
      show a.den * b.num = b.den * a.num
      rw [Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, hEq]
    · by_cases ha2 : a.num < 0
      · have hb1 : ¬ 0 < b.num := by
          intro hp
          have h1 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_pos
          have h2 : 0 < b.num * a.den := Int.mul_pos hp ha_pos
          rw [hEq] at h1
          exact Int.lt_irrefl 0 (Int.lt_trans h2 h1)
        have hb2 : b.num < 0 := by
          have h1 : b.num * a.den < 0 := by rw [← hEq]; exact Int.mul_neg_of_neg_of_pos ha2 hb_pos
          exact Classical.byContradiction fun hnb =>
            Int.not_lt.mpr (Int.mul_nonneg (Int.not_lt.mp hnb) (Int.le_of_lt ha_pos)) h1
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        show (-a.den) * (-b.num) = (-b.den) * (-a.num)
        rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, hEq]
      · have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          rw [ha0, Int.zero_mul] at hEq
          rcases Int.mul_eq_zero.mp hEq.symm with hbn | had
          · exact hbn
          · exact absurd had (Int.ne_of_gt ha_pos)
        have hb1 : ¬ 0 < b.num := by omega
        have hb2 : ¬ b.num < 0 := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        rfl

instance : CField Q where
  zero := ofInt 0
  one := ofInt 1
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
    have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
              a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
      congr 1
      have m1 : b.num * (a.den * c.den) = b.num * c.den * a.den := by
        rw [Int.mul_comm a.den c.den, ← Int.mul_assoc]
      have m2 : c.num * (a.den * b.den) = c.num * b.den * a.den := by
        rw [Int.mul_comm a.den b.den, ← Int.mul_assoc]
      rw [m1, m2]
    rw [h1, Int.mul_assoc a.den b.den c.den]
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    show (a.num * b.den + b.num * a.den) * (b.den * a.den) = (b.num * a.den + a.num * b.den) * (a.den * b.den)
    rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]
  zero_add := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    show ((-a.num) * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    show ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
    rw [Int.mul_assoc a.num, Int.mul_assoc a.den]
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
    rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]
  one_mul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    show (1 * a.num) * a.den = a.num * (1 * a.den)
    rw [Int.one_mul, Int.one_mul]
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    show (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · grind
    · grind
  zero_ne_one := by
    intro h
    have heq : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel := fun x => Quotient.inductionOn x fun a hne => by
    apply Quotient.sound
    have ha0 : a.num ≠ 0 := by
      intro h0
      apply hne
      apply Quotient.sound
      show a.num * 1 = 0 * a.den
      rw [h0, Int.zero_mul, Int.zero_mul]
    unfold preInv
    by_cases hp : 0 < a.num
    · simp only [hp, ↓reduceDIte]
      show (a.num * a.den) * 1 = 1 * (a.den * a.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hn : a.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      show (a.num * (-a.den)) * 1 = 1 * (a.den * (-a.num))
      rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

end Q

/-! ## Ring Homomorphisms & Bilinear Tensor Rank -/

structure RingHom (R S : Type) [CRing R] [CRing S] where
  toFun : R → S
  map_zero : toFun CRing.zero = CRing.zero
  map_one : toFun CRing.one = CRing.one
  map_add : ∀ a b, toFun (CRing.add a b) = CRing.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (CRing.mul a b) = CRing.mul (toFun a) (toFun b)

/-- A 3-tensor over `R` of dimensions `d0 × d1 × d2`. -/
abbrev Tensor3 (R : Type) (d0 d1 d2 : Nat) := Fin d0 → Fin d1 → Fin d2 → R

/-- A rank-1 bilinear term `u ⊗ v ⊗ w`. -/
structure Rank1Term (R : Type) (d0 d1 d2 : Nat) where
  u : Fin d0 → R
  v : Fin d1 → R
  w : Fin d2 → R

/-- Evaluate a list of rank-1 terms at `(a, b, c)`. -/
def evalTerms {R : Type} [CRing R] {d0 d1 d2 : Nat} :
    List (Rank1Term R d0 d1 d2) → Tensor3 R d0 d1 d2
  | [], _, _, _ => CRing.zero
  | t :: ts, a, b, c =>
    CRing.add (CRing.mul (CRing.mul (t.u a) (t.v b)) (t.w c)) (evalTerms ts a b c)

/-- `T` admits a bilinear decomposition of exact length `r` over `R`. -/
def HasRank (R : Type) [CRing R] {d0 d1 d2 : Nat} (T : Tensor3 R d0 d1 d2) (r : Nat) : Prop :=
  ∃ ts : List (Rank1Term R d0 d1 d2), ts.length = r ∧ ∀ a b c, evalTerms ts a b c = T a b c

/-- Lower bound predicate: every rank decomposition of `T` over `R` has length `≥ k`. -/
def RankGE (R : Type) [CRing R] {d0 d1 d2 : Nat} (T : Tensor3 R d0 d1 d2) (k : Nat) : Prop :=
  ∀ r, HasRank R T r → k ≤ r

/-- Zero rank-1 term for padding decompositions from `≤ r` to `= r`. -/
def zeroTerm (R : Type) [CRing R] (d0 d1 d2 : Nat) : Rank1Term R d0 d1 d2 :=
  ⟨fun _ => CRing.zero, fun _ => CRing.zero, fun _ => CRing.zero⟩

theorem evalTerms_cons_zero {R : Type} [CRing R] {d0 d1 d2 : Nat}
    (ts : List (Rank1Term R d0 d1 d2)) (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms (zeroTerm R d0 d1 d2 :: ts) a b c = evalTerms ts a b c := by
  simp [evalTerms, zeroTerm, CRing.zero_mul, CRing.zero_add]

theorem hasRank_mono {R : Type} [CRing R] {d0 d1 d2 : Nat} {T : Tensor3 R d0 d1 d2}
    {r₁ r₂ : Nat} (h : HasRank R T r₁) (hle : r₁ ≤ r₂) : HasRank R T r₂ := by
  obtain ⟨ts, hlen, hev⟩ := h
  induction hle with
  | refl => exact ⟨ts, hlen, hev⟩
  | step _ ih =>
    obtain ⟨ts', hlen', hev'⟩ := ih
    refine ⟨zeroTerm R d0 d1 d2 :: ts', by simp [hlen'], fun a b c => ?_⟩
    rw [evalTerms_cons_zero, hev']

/-- Map a tensor entrywise along a ring homomorphism `φ : R → S`. -/
def mapTensor {R S : Type} [CRing R] [CRing S] {d0 d1 d2 : Nat}
    (φ : RingHom R S) (T : Tensor3 R d0 d1 d2) : Tensor3 S d0 d1 d2 :=
  fun a b c => φ.toFun (T a b c)

def mapTerm {R S : Type} [CRing R] [CRing S] {d0 d1 d2 : Nat}
    (φ : RingHom R S) (t : Rank1Term R d0 d1 d2) : Rank1Term S d0 d1 d2 :=
  ⟨fun a => φ.toFun (t.u a), fun b => φ.toFun (t.v b), fun c => φ.toFun (t.w c)⟩

theorem evalTerms_map {R S : Type} [CRing R] [CRing S] {d0 d1 d2 : Nat}
    (φ : RingHom R S) (ts : List (Rank1Term R d0 d1 d2)) (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms (ts.map (mapTerm φ)) a b c = φ.toFun (evalTerms ts a b c) := by
  induction ts with
  | nil => simp [evalTerms, φ.map_zero]
  | cons t ts ih =>
    simp only [List.map_cons, evalTerms, mapTerm]
    rw [ih, φ.map_add, φ.map_mul, φ.map_mul]

/-- Theorem 1a: Ring homomorphisms never increase tensor rank. -/
theorem hasRank_map {R S : Type} [CRing R] [CRing S] {d0 d1 d2 : Nat}
    (φ : RingHom R S) {T : Tensor3 R d0 d1 d2} {r : Nat}
    (h : HasRank R T r) : HasRank S (mapTensor φ T) r := by
  obtain ⟨ts, hlen, hev⟩ := h
  refine ⟨ts.map (mapTerm φ), by simp [hlen], fun a b c => ?_⟩
  rw [evalTerms_map, hev, mapTensor]

/-- Theorem 1 (`rank_ge_of_hom`): Any rank lower bound over `S` pulls back along `φ : R → S`. -/
theorem rank_ge_of_hom {R S : Type} [CRing R] [CRing S] {d0 d1 d2 : Nat}
    (φ : RingHom R S) {T : Tensor3 R d0 d1 d2} {k : Nat}
    (h : RankGE S (mapTensor φ T) k) : RankGE R T k :=
  fun r hr => h r (hasRank_map φ hr)

/-! ### Explicit Verified Homomorphisms: `Int → F2`, `Int → F3`, `Int → Q`, and Dyadic Schemes -/

def intToF2 : RingHom Int F2 where
  toFun z := decide (z % 2 ≠ 0)
  map_zero := by decide
  map_one := by decide
  map_add a b := by
    change decide ((a + b) % 2 ≠ 0) = xor (decide (a % 2 ≠ 0)) (decide (b % 2 ≠ 0))
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hadd : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
    rw [hadd]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  map_mul a b := by
    change decide ((a * b) % 2 ≠ 0) = and (decide (a % 2 ≠ 0)) (decide (b % 2 ≠ 0))
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hm : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
    rw [hm]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

def intToF3 : RingHom Int F3 where
  toFun z := ⟨(z % 3).toNat, by omega⟩
  map_zero := by decide
  map_one := by decide
  map_add a b := by
    apply Fin.ext
    change ((a + b) % 3).toNat = ((a % 3).toNat + (b % 3).toNat) % 3
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hadd : (a + b) % 3 = (a % 3 + b % 3) % 3 := Int.add_emod a b 3
    rw [hadd]
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [ha, hb]
  map_mul a b := by
    apply Fin.ext
    change ((a * b) % 3).toNat = ((a % 3).toNat * (b % 3).toNat) % 3
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hmul : (a * b) % 3 = ((a % 3) * (b % 3)) % 3 := Int.mul_emod a b 3
    rw [hmul]
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [ha, hb]

def intToQ : RingHom Int Q where
  toFun := Q.ofInt
  map_zero := rfl
  map_one := rfl
  map_add a b := by
    apply Quotient.sound
    show (a + b) * (1 * 1) = (a * 1 + b * 1) * 1
    omega
  map_mul a b := by
    apply Quotient.sound
    show (a * b) * (1 * 1) = (a * b) * 1
    omega

/-- Scaling the `w`-vectors of a decomposition by `s` scales the evaluated tensor by `s`. -/
def scaleTermW {R : Type} [CRing R] {d0 d1 d2 : Nat} (s : R) (t : Rank1Term R d0 d1 d2) :
    Rank1Term R d0 d1 d2 :=
  ⟨t.u, t.v, fun c => CRing.mul s (t.w c)⟩

theorem evalTerms_scaleW {R : Type} [CRing R] {d0 d1 d2 : Nat}
    (s : R) (ts : List (Rank1Term R d0 d1 d2)) (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms (ts.map (scaleTermW s)) a b c = CRing.mul s (evalTerms ts a b c) := by
  induction ts with
  | nil => simp [evalTerms, CRing.mul_zero]
  | cons t ts ih =>
    simp only [List.map_cons, evalTerms, scaleTermW]
    rw [ih, CRing.left_distrib]
    congr 1
    rw [CRing.mul_comm s (t.w c), ← CRing.mul_assoc, CRing.mul_comm (CRing.mul (CRing.mul (t.u a) (t.v b)) (t.w c)) s]

/-- Any exact scaled integer identity `D • T = ∑_r u ⊗ v ⊗ w` yields `HasRank K (mapTensor φ T) r`
over EVERY commutative ring `K` in which `φ(D)` is a unit (e.g. `D = 2^e` over `Q` or `F3`). -/
theorem hasRank_of_scaled_int {K : Type} [CRing K] {d0 d1 d2 : Nat}
    (φ : RingHom Int K) {T : Tensor3 Int d0 d1 d2} {D : Int} {r : Nat}
    (dInv : K) (hUnit : CRing.mul dInv (φ.toFun D) = CRing.one)
    (hScaled : HasRank Int (fun a b c => D * T a b c) r) :
    HasRank K (mapTensor φ T) r := by
  obtain ⟨ts, hlen, hev⟩ := hScaled
  refine ⟨(ts.map (mapTerm φ)).map (scaleTermW dInv), by simp [hlen], fun a b c => ?_⟩
  rw [evalTerms_scaleW, evalTerms_map, hev]
  have hm : φ.toFun (D * T a b c) = CRing.mul (φ.toFun D) (φ.toFun (T a b c)) := φ.map_mul D (T a b c)
  rw [hm, ← CRing.mul_assoc, hUnit, CRing.one_mul]
  rfl

/-- Explicit inverse of `D > 0` in `Q`: `1 / D`. -/
theorem q_inv_ofInt_pos (D : Int) (hD : 0 < D) :
    CRing.mul (Q.mk 1 D hD) (intToQ.toFun D) = CRing.one := by
  apply Quotient.sound
  show (1 * D) * 1 = 1 * (D * 1)
  omega

/-- Canonical homomorphism `ℤ → R` into any commutative ring `R`. -/
def natToRing {R : Type} [CRing R] : Nat → R
  | 0 => CRing.zero
  | n + 1 => CRing.add (natToRing n) CRing.one

theorem natToRing_add {R : Type} [CRing R] (m n : Nat) :
    natToRing (R := R) (m + n) = CRing.add (natToRing m) (natToRing n) := by
  induction n with
  | zero => simp [natToRing, CRing.add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [natToRing, ih, CRing.add_assoc]

theorem natToRing_mul {R : Type} [CRing R] (m n : Nat) :
    natToRing (R := R) (m * n) = CRing.mul (natToRing m) (natToRing n) := by
  induction n with
  | zero => simp [natToRing, CRing.mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, natToRing_add, ih]
    simp only [natToRing, CRing.left_distrib, CRing.mul_one]

def ofIntRing {R : Type} [CRing R] : Int → R
  | Int.ofNat n => natToRing n
  | Int.negSucc n => CRing.neg (natToRing (n + 1))

private theorem ofIntRing_neg {R : Type} [CRing R] (a : Int) :
    ofIntRing (R := R) (-a) = CRing.neg (ofIntRing a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [ofIntRing, natToRing, CRing.neg_zero]
    | succ k => rfl
  | negSucc n =>
    change ofIntRing (Int.ofNat (n + 1)) = CRing.neg (CRing.neg (natToRing (n + 1)))
    rw [CRing.neg_neg]; rfl

private theorem ofIntRing_sub_nat {R : Type} [CRing R] (m n : Nat) :
    ofIntRing (R := R) ((m : Int) - (n : Int)) = CRing.add (natToRing m) (CRing.neg (natToRing n)) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have hsub : ((m : Int) - (n : Int)) = Int.ofNat (m - n) := by
      rw [Int.ofNat_eq_natCast]; omega
    rw [hsub]
    change natToRing (m - n) = CRing.add (natToRing m) (CRing.neg (natToRing n))
    have h1 : natToRing (R := R) m = CRing.add (natToRing (m - n)) (natToRing n) := by
      have h' := congrArg (natToRing (R := R)) hm
      rw [natToRing_add] at h'; exact h'
    rw [h1, CRing.add_assoc, CRing.add_right_neg, CRing.add_zero]
  · have hn : n = (n - m) + m := by omega
    have hpos : n - m = (n - m - 1) + 1 := by omega
    have hsub : ((m : Int) - (n : Int)) = Int.negSucc (n - m - 1) := by
      rw [Int.negSucc_eq]; omega
    rw [hsub]
    change CRing.neg (natToRing ((n - m - 1) + 1)) = CRing.add (natToRing m) (CRing.neg (natToRing n))
    rw [← hpos]
    have h1 : natToRing (R := R) n = CRing.add (natToRing (n - m)) (natToRing m) := by
      have h' := congrArg (natToRing (R := R)) hn
      rw [natToRing_add] at h'; exact h'
    rw [h1, CRing.neg_add, CRing.add_comm (CRing.neg (natToRing (n - m))),
        ← CRing.add_assoc, CRing.add_right_neg, CRing.zero_add]

/-- Canonical ring homomorphism `ℤ → R` for any `[CRing R]`. -/
def intToRing (R : Type) [CRing R] : RingHom Int R where
  toFun := ofIntRing
  map_zero := rfl
  map_one := by change natToRing 1 = CRing.one; simp [natToRing, CRing.zero_add]
  map_add a b := by
    change ofIntRing (a + b) = CRing.add (ofIntRing a) (ofIntRing b)
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        have h : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl
        rw [h]; exact natToRing_add m n
      | negSucc n =>
        have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
          rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [h]; exact ofIntRing_sub_nat m (n + 1)
    | negSucc m =>
      cases b with
      | ofNat n =>
        have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
          rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [h, ofIntRing_sub_nat n (m + 1), CRing.add_comm]; rfl
      | negSucc n =>
        have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
          rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
        rw [h]
        change CRing.neg (natToRing (m + n + 2)) = CRing.add (CRing.neg (natToRing (m + 1))) (CRing.neg (natToRing (n + 1)))
        have h2 : m + n + 2 = (m + 1) + (n + 1) := by omega
        rw [h2, natToRing_add, CRing.neg_add]
  map_mul a b := by
    change ofIntRing (a * b) = CRing.mul (ofIntRing a) (ofIntRing b)
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        have h : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl
        rw [h]; exact natToRing_mul m n
      | negSucc n =>
        have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]
          change (m : Int) * (-((n + 1 : Nat) : Int)) = -(((m * (n + 1) : Nat) : Int))
          rw [Int.mul_neg, Int.natCast_mul]
        rw [h, ofIntRing_neg]
        change CRing.neg (natToRing (m * (n + 1))) = CRing.mul (natToRing m) (CRing.neg (natToRing (n + 1)))
        rw [natToRing_mul, CRing.mul_neg]
    | negSucc m =>
      cases b with
      | ofNat n =>
        have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]
          change (-((m + 1 : Nat) : Int)) * (n : Int) = -((((m + 1) * n : Nat) : Int))
          rw [Int.neg_mul, Int.natCast_mul]
        rw [h, ofIntRing_neg]
        change CRing.neg (natToRing ((m + 1) * n)) = CRing.mul (CRing.neg (natToRing (m + 1))) (natToRing n)
        rw [natToRing_mul, CRing.neg_mul]
      | negSucc n =>
        have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
          rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]
          change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = (((m + 1) * (n + 1) : Nat) : Int)
          rw [Int.neg_mul_neg, Int.natCast_mul]
        rw [h]
        change natToRing ((m + 1) * (n + 1)) = CRing.mul (CRing.neg (natToRing (m + 1))) (CRing.neg (natToRing (n + 1)))
        rw [natToRing_mul, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]

theorem ringHom_sumFin {R S : Type} [CRing R] [CRing S] (φ : RingHom R S) :
    ∀ {n : Nat} (f : Fin n → R),
      φ.toFun (CRing.sumFin f) = CRing.sumFin (fun i => φ.toFun (f i))
  | 0, _ => φ.map_zero
  | n + 1, f => by
    simp only [CRing.sumFin]
    rw [φ.map_add, ringHom_sumFin φ (fun i : Fin n => f i.succ)]

/-- Concrete corollary: any scaled integer identity `D • T = ∑_r ...` with `D > 0` proves `HasRank Q (mapTensor intToQ T) r`. -/
theorem hasRank_Q_of_scaled_int {d0 d1 d2 : Nat} {T : Tensor3 Int d0 d1 d2} {D : Int} {r : Nat}
    (hD : 0 < D) (hScaled : HasRank Int (fun a b c => D * T a b c) r) :
    HasRank Q (mapTensor intToQ T) r :=
  hasRank_of_scaled_int intToQ (Q.mk 1 D hD) (q_inv_ofInt_pos D hD) hScaled

/-- General arbitrary-field corollary: any scaled integer identity `D • T = ∑_r ...` proves
`HasRank K (mapTensor (intToRing K) T) r` over ANY `[CField K]` where `(intToRing K).toFun D ≠ 0`. -/
theorem hasRank_charNe_of_scaled_int {K : Type} [CField K] {d0 d1 d2 : Nat}
    {T : Tensor3 Int d0 d1 d2} {D : Int} {r : Nat}
    (hD : (intToRing K).toFun D ≠ CRing.zero)
    (hScaled : HasRank Int (fun a b c => D * T a b c) r) :
    HasRank K (mapTensor (intToRing K) T) r :=
  hasRank_of_scaled_int (intToRing K) (CField.inv ((intToRing K).toFun D))
    (by rw [CRing.mul_comm]; exact CField.mul_inv_cancel _ hD) hScaled

/-- In characteristic `2` (`(intToRing K).toFun 2 = 0`), `intToRing K` depends only on parity. -/
theorem intToRing_mod2_eq {K : Type} [CRing K]
    (h2 : (intToRing K).toFun 2 = CRing.zero) (z : Int) :
    (intToRing K).toFun z = (intToRing K).toFun (z % 2) := by
  have hdiv : z = CRing.add (CRing.mul (2 : Int) (z / 2)) (z % 2) := by
    change z = 2 * (z / 2) + z % 2; omega
  conv => lhs; rw [hdiv]
  rw [(intToRing K).map_add, (intToRing K).map_mul, h2, CRing.zero_mul, CRing.zero_add]

theorem intToRing_eq_of_intToF2_eq {K : Type} [CRing K]
    (h2 : (intToRing K).toFun 2 = CRing.zero) {x y : Int}
    (h : intToF2.toFun x = intToF2.toFun y) :
    (intToRing K).toFun x = (intToRing K).toFun y := by
  rw [intToRing_mod2_eq h2 x, intToRing_mod2_eq h2 y]
  have hmod : x % 2 = y % 2 := by
    change decide (x % 2 ≠ 0) = decide (y % 2 ≠ 0) at h
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy] at h ⊢
  rw [hmod]

theorem intToRing_F2_two_eq_zero : (intToRing F2).toFun 2 = CRing.zero := by decide

/-! ### Trivial Rank Upper Bound `R_K(T) ≤ d0 * d1` Over Any Commutative Ring -/

private def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (0 : Fin (n + 1)) :: (finList n).map Fin.succ

private theorem finList_length : ∀ n : Nat, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finList, finList_length n]

private theorem evalTerms_append {R : Type} [CRing R] {d0 d1 d2 : Nat}
    (ts1 ts2 : List (Rank1Term R d0 d1 d2)) (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms (ts1 ++ ts2) a b c = CRing.add (evalTerms ts1 a b c) (evalTerms ts2 a b c) := by
  induction ts1 with
  | nil => simp [evalTerms, CRing.zero_add]
  | cons t ts ih =>
    simp only [List.cons_append, evalTerms, ih, CRing.add_assoc]

private theorem evalTerms_zero_list {R : Type} [CRing R] {d0 d1 d2 : Nat}
    (ts : List (Rank1Term R d0 d1 d2)) (a : Fin d0) (b : Fin d1) (c : Fin d2)
    (h : ∀ t ∈ ts, CRing.mul (CRing.mul (t.u a) (t.v b)) (t.w c) = CRing.zero) :
    evalTerms ts a b c = CRing.zero := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalTerms]
    rw [h t (by simp), ih (fun t' ht' => h t' (by simp [ht'])), CRing.zero_add]

private theorem evalTerms_finList_delta {R : Type} [CRing R] {d0 d1 d2 : Nat} :
    ∀ (n : Nat) (f : Fin n → Rank1Term R d0 d1 d2) (k : Fin n) (a : Fin d0) (b : Fin d1) (c : Fin d2),
      (∀ i : Fin n, i ≠ k → CRing.mul (CRing.mul ((f i).u a) ((f i).v b)) ((f i).w c) = CRing.zero) →
      evalTerms ((finList n).map f) a b c = CRing.mul (CRing.mul ((f k).u a) ((f k).v b)) ((f k).w c)
  | 0, _, k, _, _, _, _ => Fin.elim0 k
  | n + 1, f, k, a, b, c, h => by
    simp only [finList, List.map_cons, List.map_map, evalTerms]
    cases k using Fin.cases with
    | zero =>
      have htail : evalTerms ((finList n).map (f ∘ Fin.succ)) a b c = CRing.zero := by
        apply evalTerms_zero_list
        intro t ht
        rw [List.mem_map] at ht
        obtain ⟨i, _, rfl⟩ := ht
        exact h i.succ (Fin.succ_ne_zero i)
      rw [htail, CRing.add_zero]
    | succ k' =>
      have hhead : CRing.mul (CRing.mul ((f 0).u a) ((f 0).v b)) ((f 0).w c) = CRing.zero :=
        h 0 (Fin.succ_ne_zero k').symm
      rw [hhead, CRing.zero_add]
      exact evalTerms_finList_delta n (f ∘ Fin.succ) k' a b c (fun i hi =>
        h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

private def basisTerm {R : Type} [CRing R] {d0 d1 d2 : Nat}
    (T : Tensor3 R d0 d1 d2) (a : Fin d0) (b : Fin d1) : Rank1Term R d0 d1 d2 :=
  ⟨fun a' => if a' = a then CRing.one else CRing.zero,
   fun b' => if b' = b then CRing.one else CRing.zero,
   fun c => T a b c⟩

private theorem evalTerms_flatMap_finList {R : Type} [CRing R] {d0 d1 d2 : Nat} :
    ∀ (n : Nat) (g : Fin n → List (Rank1Term R d0 d1 d2)) (k : Fin n) (a : Fin d0) (b : Fin d1) (c : Fin d2),
      (∀ i : Fin n, i ≠ k → evalTerms (g i) a b c = CRing.zero) →
      evalTerms ((finList n).flatMap g) a b c = evalTerms (g k) a b c
  | 0, _, k, _, _, _, _ => Fin.elim0 k
  | n + 1, g, k, a, b, c, h => by
    simp only [finList, List.flatMap_cons, evalTerms_append]
    cases k using Fin.cases with
    | zero =>
      have htail : evalTerms (((finList n).map Fin.succ).flatMap g) a b c = CRing.zero := by
        have hcomp : ∀ (ls : List (Fin n)),
            (∀ i ∈ ls, evalTerms (g i.succ) a b c = CRing.zero) →
            evalTerms ((ls.map Fin.succ).flatMap g) a b c = CRing.zero := by
          intro ls hls
          induction ls with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.map_cons, List.flatMap_cons, evalTerms_append]
            rw [hls x (by simp), ih (fun y hy => hls y (by simp [hy])), CRing.zero_add]
        exact hcomp (finList n) (fun i _ => h i.succ (Fin.succ_ne_zero i))
      rw [htail, CRing.add_zero]
    | succ k' =>
      rw [h 0 (Fin.succ_ne_zero k').symm, CRing.zero_add]
      have hflat : ((finList n).map Fin.succ).flatMap g = (finList n).flatMap (fun i => g i.succ) := by
        induction (finList n) with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, ih]
      rw [hflat]
      exact evalTerms_flatMap_finList n (fun i => g i.succ) k' a b c (fun i hi =>
        h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

private theorem flatMap_const_length {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ l, (f x).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.succ_mul, Nat.add_comm]

/-- Trivial rank upper bound: every `d0 × d1 × d2` tensor over ANY `[CRing R]` has rank `≤ d0 * d1`. -/
theorem hasRank_trivial_d0_d1 {R : Type} [CRing R] {d0 d1 d2 : Nat} (T : Tensor3 R d0 d1 d2) :
    HasRank R T (d0 * d1) := by
  let g : Fin d0 → List (Rank1Term R d0 d1 d2) := fun a => (finList d1).map (basisTerm T a)
  refine ⟨(finList d0).flatMap g, ?_, fun a b c => ?_⟩
  · rw [flatMap_const_length _ _ d1 (fun a _ => by simp [g, finList_length]), finList_length]
  · rw [evalTerms_flatMap_finList d0 g a a b c]
    · rw [evalTerms_finList_delta d1 (basisTerm T a) b a b c]
      · simp [basisTerm, CRing.one_mul]
      · intro i hi
        have hne : b ≠ i := hi.symm
        simp [basisTerm, hne, CRing.mul_zero, CRing.zero_mul]
    · intro i hi
      apply evalTerms_zero_list
      intro t ht
      rw [List.mem_map] at ht
      obtain ⟨j, _, rfl⟩ := ht
      have hne : a ≠ i := hi.symm
      simp [basisTerm, hne, CRing.zero_mul]

end StructuredMM.LowerBounds
