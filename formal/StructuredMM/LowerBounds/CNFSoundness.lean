import StructuredMM.LowerBounds.Reductions

/-!
# Soundness of SAT / CNF Encoding and Cube-and-Conquer over `F2` (Zero Mathlib)

Formalizes propositional CNF semantics and proves soundness of every encoding,
symmetry-breaking, and splitting primitive used by `code/sat_tensor_rank.py`:
- `cube_split_sound`: Cube-and-Conquer tautology refutation + per-cube refutations imply UNSAT.
- `andClauses_sound`: Tseitin AND gate (`y ↔ x1 ∧ x2`).
- `xorTreeClauses_sound`: Balanced 3/4-ary XOR tree (`XOR(lits) = target`).
- `lexClauses_sound`: Sinz/Knuth equality-chain lex comparator (`xs ≤ ys` / `xs < ys`).
- `f2_encoding_sound`: Full `encodeF2Rank` CNF soundness (`assume_minimal = false` and `true`).
- `f2_orbit_partition_sound`: Sequential `G`-orbit decomposition with `fixed_A0` and
  `G`-invariant `forbidden_A_vecs` blocking clauses.
-/

namespace StructuredMM.LowerBounds

/-! ## 1. Propositional CNF Semantics & Cube-and-Conquer Soundness -/

abbrev Lit := Int
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assign := Nat → Bool

/-- Evaluate a DIMACS literal: positive `v` means `σ v = true`, negative `-v` means `σ v = false`. -/
def evalLit (σ : Assign) (l : Lit) : Bool :=
  if l > 0 then σ l.natAbs
  else if l < 0 then !(σ l.natAbs)
  else false

def evalClause (σ : Assign) : Clause → Bool
  | [] => false
  | l :: ls => evalLit σ l || evalClause σ ls

def evalCNF (σ : Assign) : CNF → Bool
  | [] => true
  | c :: cs => evalClause σ c && evalCNF σ cs

def SatCNF (F : CNF) : Prop := ∃ σ : Assign, evalCNF σ F = true
def UnsatCNF (F : CNF) : Prop := ¬ SatCNF F

theorem evalCNF_append (σ : Assign) (F1 F2 : CNF) :
    evalCNF σ (F1 ++ F2) = (evalCNF σ F1 && evalCNF σ F2) := by
  induction F1 with
  | nil => simp [evalCNF]
  | cons c cs ih => simp [evalCNF, ih, Bool.and_assoc]

theorem evalCNF_forall (σ : Assign) (F : CNF) :
    evalCNF σ F = true ↔ ∀ c ∈ F, evalClause σ c = true := by
  induction F with
  | nil => simp [evalCNF]
  | cons c cs ih =>
    simp [evalCNF, Bool.and_eq_true, ih]

theorem evalClause_exists (σ : Assign) (c : Clause) :
    evalClause σ c = true ↔ ∃ l ∈ c, evalLit σ l = true := by
  induction c with
  | nil => simp [evalClause]
  | cons l ls ih =>
    simp [evalClause, Bool.or_eq_true, ih]

theorem evalLit_neg (σ : Assign) (l : Int) (hl : l ≠ 0) :
    evalLit σ (-l) = !(evalLit σ l) := by
  unfold evalLit
  have hnat : (-l).natAbs = l.natAbs := Int.natAbs_neg l
  rw [hnat]
  by_cases hpos : l > 0
  · have hneg1 : ¬ (-l > 0) := by omega
    have hneg2 : -l < 0 := by omega
    rw [if_pos hpos, if_neg hneg1, if_pos hneg2]
  · have hlt : l < 0 := by omega
    have hneg1 : -l > 0 := by omega
    rw [if_neg hpos, if_pos hlt, if_pos hneg1, Bool.not_not]

/-- Negation clause of a cube `c`: `⋁_{l ∈ c} (¬l)`. -/
def negCube (c : List Lit) : Clause := c.map (fun l => -l)

/-- Unit clauses asserting all literals of a cube `c`. -/
def cubeUnits (c : List Lit) : CNF := c.map (fun l => [l])

/-- **Cube-and-Conquer Soundness (`cube_split_sound`)**:
If every literal in every cube is nonzero, the tautology CNF `F ++ cubes.map negCube` is UNSAT,
and every leaf CNF `F ++ cubeUnits c` (`c ∈ cubes`) is UNSAT, then `F` itself is UNSAT. -/
theorem cube_split_sound (F : CNF) (cubes : List (List Lit))
    (hNonzero : ∀ c ∈ cubes, ∀ l ∈ c, l ≠ 0)
    (hTaut : UnsatCNF (F ++ cubes.map negCube))
    (hLeaves : ∀ c ∈ cubes, UnsatCNF (F ++ cubeUnits c)) :
    UnsatCNF F := by
  intro ⟨σ, hF⟩
  apply hTaut
  refine ⟨σ, ?_⟩
  rw [evalCNF_append, hF, Bool.true_and, evalCNF_forall]
  intro cl hcl
  obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp hcl
  cases hEv : evalClause σ (negCube c) with
  | true => rfl
  | false =>
    exfalso
    apply hLeaves c hcMem
    refine ⟨σ, ?_⟩
    rw [evalCNF_append, hF, Bool.true_and, evalCNF_forall]
    intro u hu
    obtain ⟨l, hlMem, rfl⟩ := List.mem_map.mp hu
    simp only [evalClause, Bool.or_false]
    have hne : evalLit σ (-l) = false := by
      cases hnl : evalLit σ (-l) with
      | false => rfl
      | true =>
        have hTrue : evalClause σ (negCube c) = true :=
          (evalClause_exists σ (negCube c)).mpr ⟨-l, List.mem_map.mpr ⟨l, hlMem, rfl⟩, hnl⟩
        rw [hEv] at hTrue
        cases hTrue
    have hnz : l ≠ 0 := hNonzero c hcMem l hlMem
    rw [evalLit_neg σ l hnz] at hne
    cases hl : evalLit σ l with
    | true => rfl
    | false => rw [hl] at hne; cases hne

/-! ## 2. Variable Freshness & Agreement Lemmas -/

def posLit (v : Nat) : Lit := (v : Int)
def negLit (v : Nat) : Lit := -((v : Int))

theorem evalLit_posLit (σ : Assign) (v : Nat) (hv : 1 ≤ v) :
    evalLit σ (posLit v) = σ v := by
  unfold evalLit posLit
  have hgt : (v : Int) > 0 := by omega
  rw [if_pos hgt]
  rfl

theorem evalLit_negLit (σ : Assign) (v : Nat) (hv : 1 ≤ v) :
    evalLit σ (negLit v) = !(σ v) := by
  unfold evalLit negLit
  have h1 : ¬ (-(v : Int) > 0) := by omega
  have h2 : -(v : Int) < 0 := by omega
  rw [if_neg h1, if_pos h2]
  simp

theorem natAbs_posLit (v : Nat) : (posLit v).natAbs = v := by
  simp [posLit]
theorem natAbs_negLit (v : Nat) : (negLit v).natAbs = v := by
  simp [negLit]

def AgreeBelow (bound : Nat) (σ1 σ2 : Assign) : Prop :=
  ∀ v, v < bound → σ1 v = σ2 v

theorem agreeBelow_refl (bound : Nat) (σ : Assign) : AgreeBelow bound σ σ :=
  fun _ _ => rfl

theorem agreeBelow_trans {b1 b2 : Nat} {σ1 σ2 σ3 : Assign} (hle : b1 ≤ b2)
    (h12 : AgreeBelow b1 σ1 σ2) (h23 : AgreeBelow b2 σ2 σ3) : AgreeBelow b1 σ1 σ3 :=
  fun v hv => (h12 v hv).trans (h23 v (Nat.lt_of_lt_of_le hv hle))

theorem agreeBelow_mono {b1 b2 : Nat} {σ1 σ2 : Assign} (hle : b1 ≤ b2)
    (h : AgreeBelow b2 σ1 σ2) : AgreeBelow b1 σ1 σ2 :=
  fun v hv => h v (Nat.lt_of_lt_of_le hv hle)

def CNFVarsBelow (bound : Nat) (F : CNF) : Prop :=
  ∀ c ∈ F, ∀ l ∈ c, l.natAbs < bound

theorem cnfVarsBelow_append {bound : Nat} {F1 F2 : CNF}
    (h1 : CNFVarsBelow bound F1) (h2 : CNFVarsBelow bound F2) :
    CNFVarsBelow bound (F1 ++ F2) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with hc1 | hc2
  · exact h1 c hc1 l hl
  · exact h2 c hc2 l hl

theorem cnfVarsBelow_mono {b1 b2 : Nat} {F : CNF} (hle : b1 ≤ b2)
    (h : CNFVarsBelow b1 F) : CNFVarsBelow b2 F :=
  fun c hc l hl => Nat.lt_of_lt_of_le (h c hc l hl) hle

theorem evalClause_congr {bound : Nat} {σ1 σ2 : Assign} {c : Clause}
    (hAg : AgreeBelow bound σ1 σ2) (hVars : ∀ l ∈ c, l.natAbs < bound) :
    evalClause σ1 c = evalClause σ2 c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalClause]
    have hl : evalLit σ1 l = evalLit σ2 l := by
      unfold evalLit
      rw [hAg l.natAbs (hVars l (by simp))]
    rw [hl, ih (fun l' hl' => hVars l' (by simp [hl']))]

theorem evalCNF_congr {bound : Nat} {σ1 σ2 : Assign} {F : CNF}
    (hAg : AgreeBelow bound σ1 σ2) (hVars : CNFVarsBelow bound F) :
    evalCNF σ1 F = evalCNF σ2 F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalCNF]
    rw [evalClause_congr hAg (hVars c (by simp)),
        ih (fun c' hc' => hVars c' (by simp [hc']))]

def updateAssign (σ : Assign) (v : Nat) (b : Bool) : Assign :=
  fun w => if w = v then b else σ w

theorem agreeBelow_update (σ : Assign) (v : Nat) (b : Bool) :
    AgreeBelow v σ (updateAssign σ v b) := by
  intro w hw
  simp [updateAssign, Nat.ne_of_lt hw]

/-! ## 3. Exact Gate Clauses: Tseitin AND, Balanced XOR Tree, Sinz/Knuth Lex -/

/-- Exact Tseitin AND clauses matching `CNFBuilder.add_and(y, x1, x2)`. -/
def andClauses (y x1 x2 : Nat) : CNF :=
  [[negLit y, posLit x1],
   [negLit y, posLit x2],
   [posLit y, negLit x1, negLit x2]]

theorem andClauses_varsBelow {bound y x1 x2 : Nat}
    (hy : y < bound) (hx1 : x1 < bound) (hx2 : x2 < bound) :
    CNFVarsBelow bound (andClauses y x1 x2) := by
  intro c hc l hl
  simp only [andClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;>
    simp [natAbs_posLit, natAbs_negLit, hy, hx1, hx2]

theorem andClauses_sound (σ : Assign) {y x1 x2 : Nat}
    (hy : 1 ≤ y) (hx1 : 1 ≤ x1) (hx2 : 1 ≤ x2)
    (heq : σ y = (σ x1 && σ x2)) :
    evalCNF σ (andClauses y x1 x2) = true := by
  simp only [andClauses, evalCNF, evalClause, evalLit_posLit σ _ hy, evalLit_negLit σ _ hy,
             evalLit_posLit σ _ hx1, evalLit_negLit σ _ hx1,
             evalLit_posLit σ _ hx2, evalLit_negLit σ _ hx2, heq]
  cases σ x1 <;> cases σ x2 <;> rfl

/-- Exact boolean XOR of a list of booleans. -/
def xorBools : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorBools bs)

def allBitVecs : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBitVecs k).map (false :: ·) ++ (allBitVecs k).map (true :: ·)

def blockVecClause : List Nat → List Bool → Clause
  | [], _ => []
  | _, [] => []
  | v :: vs, b :: bs => (if b then negLit v else posLit v) :: blockVecClause vs bs

theorem blockVecClause_varsBelow {bound : Nat} (vs : List Nat) (bs : List Bool)
    (hbelow : ∀ v ∈ vs, v < bound) :
    ∀ l ∈ blockVecClause vs bs, l.natAbs < bound := by
  induction vs generalizing bs with
  | nil => intro _ h; cases h
  | cons v vs ih =>
    cases bs with
    | nil => intro _ h; cases h
    | cons b bs =>
      intro l hl
      simp only [blockVecClause, List.mem_cons] at hl
      rcases hl with rfl | hl'
      · cases b <;> simp [natAbs_posLit, natAbs_negLit, hbelow v (by simp)]
      · exact ih bs (fun w hw => hbelow w (by simp [hw])) l hl'

theorem blockVecClause_sound (σ : Assign) (vs : List Nat) (bs : List Bool)
    (hpos : ∀ v ∈ vs, 1 ≤ v) (hlen : vs.length = bs.length)
    (hne : vs.map σ ≠ bs) :
    evalClause σ (blockVecClause vs bs) = true := by
  induction vs generalizing bs with
  | nil =>
    cases bs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons v vs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [blockVecClause, evalClause, Bool.or_eq_true]
      have hv : 1 ≤ v := hpos v (by simp)
      by_cases hvb : σ v = b
      · right
        apply ih bs (fun w hw => hpos w (by simp [hw])) (by simpa using hlen)
        intro heq; apply hne; simp [hvb, heq]
      · left
        cases b with
        | true =>
          rw [if_pos rfl, evalLit_negLit σ v hv]
          cases hσ : σ v <;> simp_all
        | false =>
          rw [if_neg (by decide), evalLit_posLit σ v hv]
          cases hσ : σ v <;> simp_all

/-- Exact small XOR clauses matching `CNFBuilder._add_small_xor(vs, target)`. -/
def smallXorClauses (vs : List Nat) (target : Bool) : CNF :=
  ((allBitVecs vs.length).filter (fun bs => xorBools bs != target)).map (blockVecClause vs)

theorem smallXorClauses_varsBelow {bound : Nat} (vs : List Nat) (target : Bool)
    (hbelow : ∀ v ∈ vs, v < bound) :
    CNFVarsBelow bound (smallXorClauses vs target) := by
  intro cl hcl
  simp only [smallXorClauses, List.mem_map] at hcl
  obtain ⟨bs, _, rfl⟩ := hcl
  exact blockVecClause_varsBelow vs bs hbelow

theorem allBitVecs_length {k : Nat} {bs : List Bool} (h : bs ∈ allBitVecs k) :
    bs.length = k := by
  induction k generalizing bs with
  | zero =>
    simp only [allBitVecs, List.mem_singleton] at h
    subst h; rfl
  | succ k ih =>
    simp only [allBitVecs, List.mem_append, List.mem_map] at h
    rcases h with ⟨bs', hbs', rfl⟩ | ⟨bs', hbs', rfl⟩ <;> simp [ih hbs']

theorem smallXorClauses_sound (σ : Assign) (vs : List Nat) (target : Bool)
    (hpos : ∀ v ∈ vs, 1 ≤ v) (hx : xorBools (vs.map σ) = target) :
    evalCNF σ (smallXorClauses vs target) = true := by
  rw [evalCNF_forall]
  intro cl hcl
  simp only [smallXorClauses, List.mem_map, List.mem_filter] at hcl
  obtain ⟨bs, ⟨hbs, hne⟩, rfl⟩ := hcl
  apply blockVecClause_sound σ vs bs hpos (allBitVecs_length hbs).symm
  intro heq; rw [heq] at hx; rw [hx] at hne; cases target <;> simp at hne

/-- One reduction level of the balanced 3/4-ary XOR tree matching `CNFBuilder.add_xor_const`. -/
def xorTreeStep : List Nat → Nat → Nat × List Nat × CNF
  | a :: b :: c :: rest, nxt =>
    let y := nxt
    let cl := smallXorClauses [a, b, c, y] false
    let res := xorTreeStep rest (nxt + 1)
    (res.1, y :: res.2.1, cl ++ res.2.2)
  | rem, nxt => (nxt, rem, [])

theorem xorTreeStep_length_le : ∀ (vs : List Nat) (nxt : Nat),
    (xorTreeStep vs nxt).2.1.length ≤ vs.length
  | [], _ => Nat.le_refl _
  | [_], _ => Nat.le_refl _
  | [_, _], _ => Nat.le_refl _
  | _ :: _ :: _ :: rest, nxt => by
    simp only [xorTreeStep, List.length_cons]
    have h := xorTreeStep_length_le rest (nxt + 1)
    omega

theorem xorTreeStep_length_lt (vs : List Nat) (nxt : Nat) (hge : vs.length ≥ 3) :
    (xorTreeStep vs nxt).2.1.length < vs.length := by
  match vs, hge with
  | _ :: _ :: _ :: rest, _ =>
    simp only [xorTreeStep, List.length_cons]
    have h := xorTreeStep_length_le rest (nxt + 1)
    omega

theorem xorTreeStep_spec (vs : List Nat) (nxt : Nat)
    (hnxt : 1 ≤ nxt) (hpos : ∀ v ∈ vs, 1 ≤ v) (hbelow : ∀ v ∈ vs, v < nxt) :
    nxt ≤ (xorTreeStep vs nxt).1 ∧
    (∀ y ∈ (xorTreeStep vs nxt).2.1, 1 ≤ y ∧ y < (xorTreeStep vs nxt).1) ∧
    CNFVarsBelow (xorTreeStep vs nxt).1 (xorTreeStep vs nxt).2.2 ∧
    (∀ σ : Assign, ∃ σ' : Assign,
      AgreeBelow nxt σ σ' ∧
      xorBools ((xorTreeStep vs nxt).2.1.map σ') = xorBools (vs.map σ) ∧
      evalCNF σ' (xorTreeStep vs nxt).2.2 = true) := by
  match vs with
  | [] =>
    refine ⟨Nat.le_refl _, (fun _ h => by cases h), (fun _ h _ _ => by cases h),
            fun σ => ⟨σ, agreeBelow_refl _ _, rfl, rfl⟩⟩
  | [a] =>
    refine ⟨Nat.le_refl _, fun y hy => by simp [xorTreeStep] at hy; subst hy; exact ⟨hpos _ (by simp), hbelow _ (by simp)⟩,
            (fun _ h _ _ => by cases h), fun σ => ⟨σ, agreeBelow_refl _ _, rfl, rfl⟩⟩
  | [a, b] =>
    refine ⟨Nat.le_refl _, fun y hy => by
      simp [xorTreeStep] at hy; rcases hy with rfl | rfl <;> exact ⟨hpos _ (by simp), hbelow _ (by simp)⟩,
      (fun _ h _ _ => by cases h), fun σ => ⟨σ, agreeBelow_refl _ _, rfl, rfl⟩⟩
  | a :: b :: c :: rest =>
    simp only [xorTreeStep]
    have hih := xorTreeStep_spec rest (nxt + 1) (by omega)
      (fun v hv => hpos v (by simp [hv]))
      (fun v hv => Nat.lt_trans (hbelow v (by simp [hv])) (Nat.lt_succ_self nxt))
    obtain ⟨hle, hyb, hvars, hsat⟩ := hih
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact ⟨hnxt, by omega⟩
      · exact hyb y hy'
    · apply cnfVarsBelow_append _ hvars
      apply smallXorClauses_varsBelow
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h | h | h <;> subst h
      · exact Nat.lt_of_lt_of_le (hbelow _ (by simp)) (by omega)
      · exact Nat.lt_of_lt_of_le (hbelow _ (by simp)) (by omega)
      · exact Nat.lt_of_lt_of_le (hbelow _ (by simp)) (by omega)
      · omega
    · intro σ
      let yval : Bool := xor (σ a) (xor (σ b) (σ c))
      let σ1 : Assign := updateAssign σ nxt yval
      have hag1 : AgreeBelow nxt σ σ1 := agreeBelow_update σ nxt yval
      obtain ⟨σ', hag2, hxor', hcls'⟩ := hsat σ1
      refine ⟨σ', agreeBelow_trans (by omega) hag1 hag2, ?_, ?_⟩
      · have hσ'nxt : σ' nxt = yval := by
          rw [← hag2 nxt (Nat.lt_succ_self nxt)]; simp [σ1, updateAssign]
        have hrest : rest.map σ1 = rest.map σ := by
          apply List.map_congr_left
          intro v hv; exact (hag1 v (hbelow v (by simp [hv]))).symm
        simp only [List.map_cons, xorBools]
        rw [hσ'nxt, hxor', hrest]
        dsimp [yval]
        cases σ a <;> cases σ b <;> cases σ c <;> cases xorBools (rest.map σ) <;> rfl
      · rw [evalCNF_append, hcls', Bool.and_true]
        apply smallXorClauses_sound σ' [a, b, c, nxt] false
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact hpos _ (by simp)
          · exact hpos _ (by simp)
          · exact hpos _ (by simp)
          · exact hnxt
        · have ha : σ' a = σ a := (agreeBelow_trans (by omega) hag1 hag2 a (hbelow a (by simp))).symm
          have hb : σ' b = σ b := (agreeBelow_trans (by omega) hag1 hag2 b (hbelow b (by simp))).symm
          have hc : σ' c = σ c := (agreeBelow_trans (by omega) hag1 hag2 c (hbelow c (by simp))).symm
          have hy : σ' nxt = yval := by
            rw [← hag2 nxt (Nat.lt_succ_self nxt)]; simp [σ1, updateAssign]
          simp only [List.map_cons, List.map_nil, xorBools, ha, hb, hc, hy]
          dsimp [yval]
          cases σ a <;> cases σ b <;> cases σ c <;> rfl
termination_by vs.length

/-- Full balanced 3/4-ary XOR tree matching `CNFBuilder.add_xor_const`. -/
def xorTreeClauses (vs : List Nat) (target : Bool) (nxt : Nat) : Nat × CNF :=
  if _ : vs.length ≤ 4 then
    (nxt, smallXorClauses vs target)
  else
    let res := xorTreeStep vs nxt
    let recRes := xorTreeClauses res.2.1 target res.1
    (recRes.1, res.2.2 ++ recRes.2)
termination_by vs.length
decreasing_by
  exact xorTreeStep_length_lt vs nxt (by omega)

/-- Soundness of the balanced 3/4-ary XOR tree: any assignment `σ` on `< nxt` satisfying
`xorBools (vs.map σ) = target` extends (preserving all vars `< nxt`) to satisfy `xorTreeClauses`. -/
theorem xorTreeClauses_sound (vs : List Nat) (target : Bool) (nxt : Nat)
    (hnxt : 1 ≤ nxt) (hpos : ∀ v ∈ vs, 1 ≤ v) (hbelow : ∀ v ∈ vs, v < nxt) :
    nxt ≤ (xorTreeClauses vs target nxt).1 ∧
    CNFVarsBelow (xorTreeClauses vs target nxt).1 (xorTreeClauses vs target nxt).2 ∧
    (∀ σ : Assign, xorBools (vs.map σ) = target →
      ∃ σ' : Assign, AgreeBelow nxt σ σ' ∧ evalCNF σ' (xorTreeClauses vs target nxt).2 = true) := by
  rw [xorTreeClauses]
  split
  · refine ⟨Nat.le_refl _, smallXorClauses_varsBelow vs target hbelow, fun σ hx =>
      ⟨σ, agreeBelow_refl _ _, smallXorClauses_sound σ vs target hpos hx⟩⟩
  · rename_i hgt
    have hstep := xorTreeStep_spec vs nxt hnxt hpos hbelow
    obtain ⟨hle1, hyb, hvars1, hsat1⟩ := hstep
    have hlenlt : (xorTreeStep vs nxt).2.1.length < vs.length :=
      xorTreeStep_length_lt vs nxt (by omega)
    have hrec := xorTreeClauses_sound (xorTreeStep vs nxt).2.1 target (xorTreeStep vs nxt).1
      (by omega) (fun y hy => (hyb y hy).1) (fun y hy => (hyb y hy).2)
    obtain ⟨hle2, hvars2, hsat2⟩ := hrec
    refine ⟨Nat.le_trans hle1 hle2,
            cnfVarsBelow_append (cnfVarsBelow_mono hle2 hvars1) hvars2, ?_⟩
    intro σ hx
    obtain ⟨σ1, hag1, hxor1, hcl1⟩ := hsat1 σ
    obtain ⟨σ2, hag2, hcl2⟩ := hsat2 σ1 (hxor1.trans hx)
    refine ⟨σ2, agreeBelow_trans hle1 hag1 hag2, ?_⟩
    rw [evalCNF_append, hcl2, Bool.and_true]
    rw [← evalCNF_congr hag2 hvars1, hcl1]
termination_by vs.length

/-! ## 4. Sinz/Knuth Lexicographical Ordering Clauses (`add_lex`) -/

/-- Exact boolean lexicographical ordering on bit-lists (MSB = head). -/
def lexLe : List Bool → List Bool → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    if x == y then lexLe xs ys
    else (!x) && y
  | _, _ => false

def lexLt : List Bool → List Bool → Bool
  | [], [] => false
  | x :: xs, y :: ys =>
    if x == y then lexLt xs ys
    else (!x) && y
  | _, _ => false

theorem lexLe_refl (xs : List Bool) : lexLe xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lexLe, ih]

theorem lexLe_total (xs ys : List Bool) (hlen : xs.length = ys.length) :
    lexLe xs ys = true ∨ lexLe ys xs = true := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => left; rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [lexLe]
      cases x <;> cases y
      · exact ih ys (by simpa using hlen)
      · left; rfl
      · right; rfl
      · exact ih ys (by simpa using hlen)

theorem lexLe_trans (xs ys zs : List Bool)
    (h1 : lexLe xs ys = true) (h2 : lexLe ys zs = true) :
    lexLe xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys <;> cases zs <;> simp [lexLe] at h1 h2 ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [lexLe] at h1
    | cons y ys =>
      cases zs with
      | nil => simp [lexLe] at h2
      | cons z zs =>
        simp only [lexLe] at h1 h2 ⊢
        cases x <;> cases y <;> cases z <;> simp_all
        · exact ih ys zs h1 h2
        · exact ih ys zs h1 h2

theorem lexLt_of_lexLe_ne (xs ys : List Bool)
    (h : lexLe xs ys = true) (hne : xs ≠ ys) : lexLt xs ys = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [lexLe] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [lexLe] at h
    | cons y ys =>
      simp only [lexLe] at h
      simp only [lexLt]
      cases x <;> cases y <;> simp_all

/-- Tail helper for `CNFBuilder.add_lex` with active `prevEq` variable (`prevEq = 1` means prefix equal). -/
def lexTailClauses (prevEq : Nat) : List Nat → List Nat → Bool → Nat → Nat × CNF
  | [x], [y], true, nxt =>
    (nxt, [[negLit prevEq, negLit x], [negLit prevEq, posLit y]])
  | [x], [y], false, nxt =>
    (nxt, [[negLit prevEq, negLit x, posLit y]])
  | x :: xs, y :: ys, strict, nxt =>
    let nxtEq := nxt
    let c1 : Clause := [negLit prevEq, negLit x, posLit y]
    let c2 : Clause := [negLit prevEq, negLit x, negLit y, posLit nxtEq]
    let c3 : Clause := [negLit prevEq, posLit x, posLit y, posLit nxtEq]
    let (nxt', rest) := lexTailClauses nxtEq xs ys strict (nxt + 1)
    (nxt', c1 :: c2 :: c3 :: rest)
  | _, _, _, nxt => (nxt, [])

/-- Full Sinz/Knuth `add_lex` clauses matching `code/sat_tensor_rank.py` lines 240–274! -/
def lexClauses : List Nat → List Nat → Bool → Nat → Nat × CNF
  | [x], [y], true, nxt => (nxt, [[negLit x], [posLit y]])
  | [x], [y], false, nxt => (nxt, [[negLit x, posLit y]])
  | x :: xs, y :: ys, strict, nxt =>
    let eq0 := nxt
    let c1 : Clause := [negLit x, posLit y]
    let c2 : Clause := [negLit x, negLit y, posLit eq0]
    let c3 : Clause := [posLit x, posLit y, posLit eq0]
    let (nxt', rest) := lexTailClauses eq0 xs ys strict (nxt + 1)
    (nxt', c1 :: c2 :: c3 :: rest)
  | _, _, _, nxt => (nxt, [])

theorem lexTailClauses_sound (prevEq : Nat) (xs ys : List Nat) (strict : Bool) (nxt : Nat)
    (hpe1 : 1 ≤ prevEq) (hpeLt : prevEq < nxt) (hnxt : 1 ≤ nxt)
    (hlen : xs.length = ys.length) (hne : xs ≠ [])
    (hposX : ∀ x ∈ xs, 1 ≤ x) (hposY : ∀ y ∈ ys, 1 ≤ y)
    (hbelX : ∀ x ∈ xs, x < nxt) (hbelY : ∀ y ∈ ys, y < nxt) :
    let (nxt', cls) := lexTailClauses prevEq xs ys strict nxt
    nxt ≤ nxt' ∧
    CNFVarsBelow nxt' cls ∧
    (∀ σ : Assign,
      (σ prevEq = true → (if strict then lexLt (xs.map σ) (ys.map σ) else lexLe (xs.map σ) (ys.map σ)) = true) →
      ∃ σ' : Assign, AgreeBelow nxt σ σ' ∧ evalCNF σ' cls = true) := by
  match xs, ys with
  | [], _ => exact absurd rfl hne
  | [_], [] => simp at hlen
  | [x], [y] =>
    cases strict with
    | true =>
      refine ⟨Nat.le_refl _, ?_, ?_⟩
      · intro c hc l hl
        simp only [lexTailClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          rcases hl with rfl | rfl <;>
          simp [natAbs_posLit, natAbs_negLit, hpeLt, hbelX x (by simp), hbelY y (by simp)]
      · intro σ hcond
        refine ⟨σ, agreeBelow_refl _ _, ?_⟩
        simp only [lexTailClauses, evalCNF, evalClause,
                   evalLit_negLit σ prevEq hpe1,
                   evalLit_negLit σ x (hposX x (by simp)),
                   evalLit_posLit σ y (hposY y (by simp))]
        cases hp : σ prevEq with
        | false => rfl
        | true =>
          have hlt := hcond hp
          simp only [List.map_cons, List.map_nil, lexLt] at hlt
          cases hx : σ x <;> cases hy : σ y <;> simp_all
    | false =>
      refine ⟨Nat.le_refl _, ?_, ?_⟩
      · intro c hc l hl
        simp only [lexTailClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;>
          simp [natAbs_posLit, natAbs_negLit, hpeLt, hbelX x (by simp), hbelY y (by simp)]
      · intro σ hcond
        refine ⟨σ, agreeBelow_refl _ _, ?_⟩
        simp only [lexTailClauses, evalCNF, evalClause,
                   evalLit_negLit σ prevEq hpe1,
                   evalLit_negLit σ x (hposX x (by simp)),
                   evalLit_posLit σ y (hposY y (by simp))]
        cases hp : σ prevEq with
        | false => rfl
        | true =>
          have hle := hcond hp
          simp only [List.map_cons, List.map_nil, lexLe] at hle
          cases hx : σ x <;> cases hy : σ y <;> simp_all
  | x :: x' :: xs', y :: y' :: ys' =>
    dsimp only [lexTailClauses]
    have hrec := lexTailClauses_sound nxt (x' :: xs') (y' :: ys') strict (nxt + 1)
      hnxt (Nat.lt_succ_self nxt) (by omega) (by simpa using hlen) (by simp)
      (fun v hv => hposX v (by simp [hv])) (fun v hv => hposY v (by simp [hv]))
      (fun v hv => Nat.lt_trans (hbelX v (by simp [hv])) (Nat.lt_succ_self nxt))
      (fun v hv => Nat.lt_trans (hbelY v (by simp [hv])) (Nat.lt_succ_self nxt))
    obtain ⟨hle, hvars, hsat⟩ := hrec
    refine ⟨by omega, ?_, ?_⟩
    · intro c hc l hl
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;>
          simp [natAbs_posLit, natAbs_negLit] <;>
          first | exact Nat.lt_of_lt_of_le hpeLt (by omega)
                | exact Nat.lt_of_lt_of_le (hbelX x (by simp)) (by omega)
                | exact Nat.lt_of_lt_of_le (hbelY y (by simp)) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;>
          simp [natAbs_posLit, natAbs_negLit] <;>
          first | exact Nat.lt_of_lt_of_le hpeLt (by omega)
                | exact Nat.lt_of_lt_of_le (hbelX x (by simp)) (by omega)
                | exact Nat.lt_of_lt_of_le (hbelY y (by simp)) (by omega)
                | omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;>
          simp [natAbs_posLit, natAbs_negLit] <;>
          first | exact Nat.lt_of_lt_of_le hpeLt (by omega)
                | exact Nat.lt_of_lt_of_le (hbelX x (by simp)) (by omega)
                | exact Nat.lt_of_lt_of_le (hbelY y (by simp)) (by omega)
                | omega
      · exact hvars c hc' l hl
    · intro σ hcond
      let eqVal : Bool := σ prevEq && (σ x == σ y)
      let σ1 : Assign := updateAssign σ nxt eqVal
      have hag1 : AgreeBelow nxt σ σ1 := agreeBelow_update σ nxt eqVal
      have hcond1 : σ1 nxt = true →
          (if strict then lexLt ((x' :: xs').map σ1) ((y' :: ys').map σ1)
           else lexLe ((x' :: xs').map σ1) ((y' :: ys').map σ1)) = true := by
        intro hnxtTrue
        have heq1 : eqVal = true := by simpa [σ1, updateAssign] using hnxtTrue
        have hpm : σ prevEq = true ∧ (σ x == σ y) = true := by
          simpa [eqVal, Bool.and_eq_true] using heq1
        have hfull := hcond hpm.1
        have hmx : (x' :: xs').map σ1 = (x' :: xs').map σ :=
          List.map_congr_left fun v hv => (hag1 v (hbelX v (by simp [hv]))).symm
        have hmy : (y' :: ys').map σ1 = (y' :: ys').map σ :=
          List.map_congr_left fun v hv => (hag1 v (hbelY v (by simp [hv]))).symm
        rw [hmx, hmy]
        cases strict <;> simp only [List.map_cons, lexLt, lexLe, hpm.2, ↓reduceIte] at hfull ⊢ <;> exact hfull
      obtain ⟨σ2, hag2, hcl2⟩ := hsat σ1 hcond1
      refine ⟨σ2, agreeBelow_trans (by omega) hag1 hag2, ?_⟩
      have hagAll : AgreeBelow nxt σ σ2 := agreeBelow_trans (by omega) hag1 hag2
      have hp2 : σ2 prevEq = σ prevEq := (hagAll prevEq hpeLt).symm
      have hx2 : σ2 x = σ x := (hagAll x (hbelX x (by simp))).symm
      have hy2 : σ2 y = σ y := (hagAll y (hbelY y (by simp))).symm
      have hnxt2 : σ2 nxt = eqVal := by
        rw [← hag2 nxt (Nat.lt_succ_self nxt)]; simp [σ1, updateAssign]
      simp only [evalCNF, evalClause, hcl2, Bool.and_true,
                 evalLit_negLit σ2 prevEq hpe1,
                 evalLit_posLit σ2 x (hposX x (by simp)), evalLit_negLit σ2 x (hposX x (by simp)),
                 evalLit_posLit σ2 y (hposY y (by simp)), evalLit_negLit σ2 y (hposY y (by simp)),
                 evalLit_posLit σ2 nxt hnxt, hp2, hx2, hy2, hnxt2]
      dsimp [eqVal]
      cases hp : σ prevEq with
      | false => rfl
      | true =>
        have hfull := hcond hp
        cases strict <;> cases hx : σ x <;> cases hy : σ y <;>
          simp_all [lexLt, lexLe]
  | _ :: _ :: _, [_] => simp at hlen
  | _ :: _ :: _, [] => simp at hlen

/-- Soundness of Sinz/Knuth `lexClauses` (strict and non-strict). -/
theorem lexClauses_sound (xs ys : List Nat) (strict : Bool) (nxt : Nat)
    (hnxt : 1 ≤ nxt) (hlen : xs.length = ys.length) (hne : xs ≠ [])
    (hposX : ∀ x ∈ xs, 1 ≤ x) (hposY : ∀ y ∈ ys, 1 ≤ y)
    (hbelX : ∀ x ∈ xs, x < nxt) (hbelY : ∀ y ∈ ys, y < nxt) :
    let (nxt', cls) := lexClauses xs ys strict nxt
    nxt ≤ nxt' ∧
    CNFVarsBelow nxt' cls ∧
    (∀ σ : Assign,
      (if strict then lexLt (xs.map σ) (ys.map σ) else lexLe (xs.map σ) (ys.map σ)) = true →
      ∃ σ' : Assign, AgreeBelow nxt σ σ' ∧ evalCNF σ' cls = true) := by
  match xs, ys with
  | [], _ => exact absurd rfl hne
  | [_], [] => simp at hlen
  | [x], [y] =>
    cases strict with
    | true =>
      refine ⟨Nat.le_refl _, ?_, ?_⟩
      · intro c hc l hl
        simp only [lexClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          subst hl <;> simp [natAbs_posLit, natAbs_negLit, hbelX x (by simp), hbelY y (by simp)]
      · intro σ hcond
        refine ⟨σ, agreeBelow_refl _ _, ?_⟩
        simp only [lexClauses, evalCNF, evalClause,
                   evalLit_negLit σ x (hposX x (by simp)),
                   evalLit_posLit σ y (hposY y (by simp))]
        simp only [List.map_cons, List.map_nil, lexLt] at hcond
        cases hx : σ x <;> cases hy : σ y <;> simp_all
    | false =>
      refine ⟨Nat.le_refl _, ?_, ?_⟩
      · intro c hc l hl
        simp only [lexClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;>
          simp [natAbs_posLit, natAbs_negLit, hbelX x (by simp), hbelY y (by simp)]
      · intro σ hcond
        refine ⟨σ, agreeBelow_refl _ _, ?_⟩
        simp only [lexClauses, evalCNF, evalClause,
                   evalLit_negLit σ x (hposX x (by simp)),
                   evalLit_posLit σ y (hposY y (by simp))]
        simp only [List.map_cons, List.map_nil, lexLe] at hcond
        cases hx : σ x <;> cases hy : σ y <;> simp_all
  | x :: x' :: xs', y :: y' :: ys' =>
    dsimp only [lexClauses]
    have hrec := lexTailClauses_sound nxt (x' :: xs') (y' :: ys') strict (nxt + 1)
      hnxt (Nat.lt_succ_self nxt) (by omega) (by simpa using hlen) (by simp)
      (fun v hv => hposX v (by simp [hv])) (fun v hv => hposY v (by simp [hv]))
      (fun v hv => Nat.lt_trans (hbelX v (by simp [hv])) (Nat.lt_succ_self nxt))
      (fun v hv => Nat.lt_trans (hbelY v (by simp [hv])) (Nat.lt_succ_self nxt))
    obtain ⟨hle, hvars, hsat⟩ := hrec
    refine ⟨by omega, ?_, ?_⟩
    · intro c hc l hl
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;>
          simp [natAbs_posLit, natAbs_negLit] <;>
          first | exact Nat.lt_of_lt_of_le (hbelX x (by simp)) (by omega)
                | exact Nat.lt_of_lt_of_le (hbelY y (by simp)) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;>
          simp [natAbs_posLit, natAbs_negLit] <;>
          first | exact Nat.lt_of_lt_of_le (hbelX x (by simp)) (by omega)
                | exact Nat.lt_of_lt_of_le (hbelY y (by simp)) (by omega)
                | omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;>
          simp [natAbs_posLit, natAbs_negLit] <;>
          first | exact Nat.lt_of_lt_of_le (hbelX x (by simp)) (by omega)
                | exact Nat.lt_of_lt_of_le (hbelY y (by simp)) (by omega)
                | omega
      · exact hvars c hc' l hl
    · intro σ hcond
      let eqVal : Bool := σ x == σ y
      let σ1 : Assign := updateAssign σ nxt eqVal
      have hag1 : AgreeBelow nxt σ σ1 := agreeBelow_update σ nxt eqVal
      have hcond1 : σ1 nxt = true →
          (if strict then lexLt ((x' :: xs').map σ1) ((y' :: ys').map σ1)
           else lexLe ((x' :: xs').map σ1) ((y' :: ys').map σ1)) = true := by
        intro hnxtTrue
        have heq1 : (σ x == σ y) = true := by simpa [σ1, updateAssign, eqVal] using hnxtTrue
        have hmx : (x' :: xs').map σ1 = (x' :: xs').map σ :=
          List.map_congr_left fun v hv => (hag1 v (hbelX v (by simp [hv]))).symm
        have hmy : (y' :: ys').map σ1 = (y' :: ys').map σ :=
          List.map_congr_left fun v hv => (hag1 v (hbelY v (by simp [hv]))).symm
        rw [hmx, hmy]
        cases strict <;> simp only [List.map_cons, lexLt, lexLe, heq1, ↓reduceIte] at hcond ⊢ <;> exact hcond
      obtain ⟨σ2, hag2, hcl2⟩ := hsat σ1 hcond1
      refine ⟨σ2, agreeBelow_trans (by omega) hag1 hag2, ?_⟩
      have hagAll : AgreeBelow nxt σ σ2 := agreeBelow_trans (by omega) hag1 hag2
      have hx2 : σ2 x = σ x := (hagAll x (hbelX x (by simp))).symm
      have hy2 : σ2 y = σ y := (hagAll y (hbelY y (by simp))).symm
      have hnxt2 : σ2 nxt = eqVal := by
        rw [← hag2 nxt (Nat.lt_succ_self nxt)]; simp [σ1, updateAssign]
      simp only [evalCNF, evalClause, hcl2, Bool.and_true,
                 evalLit_posLit σ2 x (hposX x (by simp)), evalLit_negLit σ2 x (hposX x (by simp)),
                 evalLit_posLit σ2 y (hposY y (by simp)), evalLit_negLit σ2 y (hposY y (by simp)),
                 evalLit_posLit σ2 nxt hnxt, hx2, hy2, hnxt2]
      dsimp [eqVal]
      cases strict <;> cases hx : σ x <;> cases hy : σ y <;> simp_all [lexLt, lexLe]
  | _ :: _ :: _, [_] => simp at hlen
  | _ :: _ :: _, [] => simp at hlen

/-! ## 5. Sorting Rank-1 Terms & Lexicographic Key Helpers -/

/-- Extract the bit-list of a vector `Fin d → F2` in order `0, 1, ..., d - 1`. -/
def vecToBits {d : Nat} (v : Fin d → F2) : List Bool :=
  (List.finRange d).map v

theorem vecToBits_length {d : Nat} (v : Fin d → F2) : (vecToBits v).length = d := by
  simp [vecToBits]

theorem vecToBits_inj {d : Nat} {v1 v2 : Fin d → F2}
    (h : vecToBits v1 = vecToBits v2) : v1 = v2 := by
  funext i
  have hi1 : i.val < (vecToBits v1).length := by simp [vecToBits]
  have hi2 : i.val < (vecToBits v2).length := by simp [vecToBits]
  have hget : (vecToBits v1)[i.val]? = (vecToBits v2)[i.val]? := congrArg (fun l => l[i.val]?) h
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget
  simpa [vecToBits] using hget

/-- The lex key `(A[:, m], B[:, m])` of a rank-1 term matching `encode_f2_rank`! -/
def termKey {d0 d1 d2 : Nat} (t : Rank1Term F2 d0 d1 d2) : List Bool :=
  vecToBits t.u ++ vecToBits t.v

theorem termKey_length {d0 d1 d2 : Nat} (t : Rank1Term F2 d0 d1 d2) :
    (termKey t).length = d0 + d1 := by
  simp [termKey, vecToBits_length]

theorem termKey_inj {d0 d1 d2 : Nat} {t1 t2 : Rank1Term F2 d0 d1 d2}
    (h : termKey t1 = termKey t2) : t1.u = t2.u ∧ t1.v = t2.v := by
  unfold termKey at h
  have hlen : (vecToBits t1.u).length = (vecToBits t2.u).length := by
    simp [vecToBits_length]
  have ⟨hu, hv⟩ := List.append_inj h hlen
  exact ⟨vecToBits_inj hu, vecToBits_inj hv⟩

/-- Insertion sort on `Rank1Term F2` by `termKey` (preserves `evalTerms`, length, membership, and produces sorted keys!). -/
def insertTerm {d0 d1 d2 : Nat} (t : Rank1Term F2 d0 d1 d2) :
    List (Rank1Term F2 d0 d1 d2) → List (Rank1Term F2 d0 d1 d2)
  | [] => [t]
  | x :: xs => if lexLe (termKey t) (termKey x) then t :: x :: xs else x :: insertTerm t xs

def sortTerms {d0 d1 d2 : Nat} :
    List (Rank1Term F2 d0 d1 d2) → List (Rank1Term F2 d0 d1 d2)
  | [] => []
  | t :: ts => insertTerm t (sortTerms ts)

def IsLexSorted {d0 d1 d2 : Nat} : List (Rank1Term F2 d0 d1 d2) → Prop
  | [] => True
  | [_] => True
  | t1 :: t2 :: ts => lexLe (termKey t1) (termKey t2) = true ∧ IsLexSorted (t2 :: ts)

theorem insertTerm_length {d0 d1 d2 : Nat} (t : Rank1Term F2 d0 d1 d2)
    (ts : List (Rank1Term F2 d0 d1 d2)) : (insertTerm t ts).length = ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    unfold insertTerm; split <;> simp [ih]

theorem sortTerms_length {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2)) :
    (sortTerms ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sortTerms, insertTerm_length, ih]

theorem insertTerm_eval {d0 d1 d2 : Nat} (t : Rank1Term F2 d0 d1 d2)
    (ts : List (Rank1Term F2 d0 d1 d2)) (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms (insertTerm t ts) a b c =
    CRing.add (CRing.mul (CRing.mul (t.u a) (t.v b)) (t.w c)) (evalTerms ts a b c) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    unfold insertTerm
    split
    · rfl
    · simp only [evalTerms, ih]
      rw [← CRing.add_assoc, CRing.add_comm (CRing.mul (CRing.mul (x.u a) (x.v b)) (x.w c)),
          CRing.add_assoc]

theorem sortTerms_eval {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2))
    (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms (sortTerms ts) a b c = evalTerms ts a b c := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [sortTerms, insertTerm_eval, evalTerms, ih]

theorem insertTerm_mem {d0 d1 d2 : Nat} (t : Rank1Term F2 d0 d1 d2)
    (ts : List (Rank1Term F2 d0 d1 d2)) (z : Rank1Term F2 d0 d1 d2) :
    z ∈ insertTerm t ts ↔ z = t ∨ z ∈ ts := by
  induction ts with
  | nil => simp [insertTerm]
  | cons x xs ih =>
    unfold insertTerm
    split
    · simp [List.mem_cons]
    · simp [List.mem_cons, ih, or_left_comm]

theorem sortTerms_mem {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2))
    (z : Rank1Term F2 d0 d1 d2) : z ∈ sortTerms ts ↔ z ∈ ts := by
  induction ts with
  | nil => simp [sortTerms]
  | cons t ts ih => simp [sortTerms, insertTerm_mem, ih]

theorem insertTerm_sorted {d0 d1 d2 : Nat} (t : Rank1Term F2 d0 d1 d2)
    (ts : List (Rank1Term F2 d0 d1 d2)) (hs : IsLexSorted ts) :
    IsLexSorted (insertTerm t ts) := by
  induction ts with
  | nil => trivial
  | cons x xs ih =>
    unfold insertTerm
    by_cases hle : lexLe (termKey t) (termKey x) = true
    · rw [if_pos hle]; exact ⟨hle, hs⟩
    · rw [if_neg hle]
      have hxle : lexLe (termKey x) (termKey t) = true := by
        have htot := lexLe_total (termKey t) (termKey x) (by simp [termKey_length])
        rcases htot with h1 | h2
        · exact absurd h1 hle
        · exact h2
      cases xs with
      | nil => exact ⟨hxle, trivial⟩
      | cons y ys =>
        obtain ⟨hxy, hys⟩ := hs
        have ih' := ih hys
        unfold insertTerm at ih' ⊢
        by_cases hle2 : lexLe (termKey t) (termKey y) = true
        · rw [if_pos hle2] at ih' ⊢; exact ⟨hxle, ih'⟩
        · rw [if_neg hle2] at ih' ⊢; exact ⟨hxy, ih'⟩

theorem sortTerms_sorted {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2)) :
    IsLexSorted (sortTerms ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact insertTerm_sorted t (sortTerms ts) ih

/-! ## 6. Exact `F2` Tensor-Rank CNF Encoder (`encodeF2RankCNF`) & Theorem 7 -/

/-- Exact 1-based variable layout for `encodeF2RankCNF` (mirrors `code/sat_tensor_rank.py`!):
- `varA d0 r a m` = `1 + a * r + m`
- `varB d0 d1 r b m` = `1 + d0 * r + b * r + m`
- `varC d0 d1 d2 r c m` = `1 + (d0 + d1) * r + c * r + m`
- `varP d0 d1 d2 r a b m` = `1 + (d0 + d1 + d2) * r + (a * d1 + b) * r + m`
- `varZ d0 d1 d2 r a b c m` = `1 + (d0 + d1 + d2 + d0 * d1) * r + ((a * d1 + b) * d2 + c) * r + m`
- `baseEnd d0 d1 d2 r` = `1 + (d0 + d1 + d2 + d0 * d1 + d0 * d1 * d2) * r`. -/
def varA (r a m : Nat) : Nat := 1 + a * r + m
def varB (d0 r b m : Nat) : Nat := 1 + d0 * r + b * r + m
def varC (d0 d1 r c m : Nat) : Nat := 1 + (d0 + d1) * r + c * r + m
def varP (d0 d1 d2 r a b m : Nat) : Nat :=
  1 + (d0 + d1 + d2) * r + (a * d1 + b) * r + m
def varZ (d0 d1 d2 r a b c m : Nat) : Nat :=
  1 + (d0 + d1 + d2 + d0 * d1) * r + ((a * d1 + b) * d2 + c) * r + m
def baseEnd (d0 d1 d2 r : Nat) : Nat :=
  1 + (d0 + d1 + d2 + d0 * d1 + d0 * d1 * d2) * r

/-- Helper: list of variable IDs for column `m` of `A`, `B`, `C`. -/
def colAVars (d0 r m : Nat) : List Nat := (List.finRange d0).map fun a => varA r a.val m
def colBVars (d0 d1 r m : Nat) : List Nat := (List.finRange d1).map fun b => varB d0 r b.val m
def colCVars (d0 d1 d2 r m : Nat) : List Nat := (List.finRange d2).map fun c => varC d0 d1 r c.val m

/-- Clauses for all `P[a][b][m] = A[a][m] ∧ B[b][m]` and `Z[a][b][c][m] = P[a][b][m] ∧ C[c][m]`. -/
def tseitinProductClauses (d0 d1 d2 r : Nat) : CNF :=
  let pCls := (List.finRange d0).flatMap fun a =>
    (List.finRange d1).flatMap fun b =>
      (List.finRange r).flatMap fun m =>
        andClauses (varP d0 d1 d2 r a.val b.val m.val) (varA r a.val m.val) (varB d0 r b.val m.val)
  let zCls := (List.finRange d0).flatMap fun a =>
    (List.finRange d1).flatMap fun b =>
      (List.finRange d2).flatMap fun c =>
        (List.finRange r).flatMap fun m =>
          andClauses (varZ d0 d1 d2 r a.val b.val c.val m.val)
                     (varP d0 d1 d2 r a.val b.val m.val) (varC d0 d1 r c.val m.val)
  pCls ++ zCls

/-- Sequentially fold a list of CNF generators that each thread `(nxt : Nat)` and emit `CNF`. -/
def foldCNFGen {α : Type} (f : α → Nat → Nat × CNF) : List α → Nat → Nat × CNF
  | [], nxt => (nxt, [])
  | x :: xs, nxt =>
    let r1 := f x nxt
    let r2 := foldCNFGen f xs r1.1
    (r2.1, r1.2 ++ r2.2)

/-- Generic soundness theorem for `foldCNFGen`: if each step preserves `< nxt` variables and
extends any satisfying assignment on `< nxt`, then the whole folded CNF is satisfiable! -/
theorem foldCNFGen_sound {α : Type} (f : α → Nat → Nat × CNF) (xs : List α) (nxt : Nat)
    (σ0 : Assign)
    (hStep : ∀ x ∈ xs, ∀ n, nxt ≤ n →
      n ≤ (f x n).1 ∧ CNFVarsBelow (f x n).1 (f x n).2 ∧
      ∀ σ, AgreeBelow nxt σ0 σ → ∃ σ', AgreeBelow n σ σ' ∧ evalCNF σ' (f x n).2 = true) :
    nxt ≤ (foldCNFGen f xs nxt).1 ∧ CNFVarsBelow (foldCNFGen f xs nxt).1 (foldCNFGen f xs nxt).2 ∧
    ∃ σ', AgreeBelow nxt σ0 σ' ∧ evalCNF σ' (foldCNFGen f xs nxt).2 = true := by
  induction xs generalizing nxt σ0 with
  | nil =>
    exact ⟨Nat.le_refl _, (fun _ h _ _ => by cases h), ⟨σ0, agreeBelow_refl _ _, rfl⟩⟩
  | cons x xs ih =>
    simp only [foldCNFGen]
    have hx := hStep x (by simp) nxt (Nat.le_refl _)
    obtain ⟨hle1, hvars1, hsat1⟩ := hx
    obtain ⟨σ1, hag1, hcl1⟩ := hsat1 σ0 (agreeBelow_refl _ _)
    have hrec := ih (f x nxt).1 σ1 (fun y hy n hn => by
      have hy' := hStep y (by simp [hy]) n (Nat.le_trans hle1 hn)
      refine ⟨hy'.1, hy'.2.1, fun σ hag => hy'.2.2 σ (agreeBelow_trans (Nat.le_refl _) hag1 (agreeBelow_mono hle1 hag))⟩)
    obtain ⟨hle2, hvars2, σ2, hag2, hcl2⟩ := hrec
    refine ⟨Nat.le_trans hle1 hle2,
            cnfVarsBelow_append (cnfVarsBelow_mono hle2 hvars1) hvars2,
            σ2, agreeBelow_trans hle1 hag1 hag2, ?_⟩
    rw [evalCNF_append, hcl2, Bool.and_true, ← evalCNF_congr hag2 hvars1, hcl1]

/-- All parity (XOR-tree) constraints `⊕_m Z[a,b,c,m] = T a b c`. -/
def allXorClauses {d0 d1 d2 : Nat} (T : Tensor3 F2 d0 d1 d2) (r nxt : Nat) : Nat × CNF :=
  let triples : List (Fin d0 × Fin d1 × Fin d2) :=
    (List.finRange d0).flatMap fun a =>
      (List.finRange d1).flatMap fun b =>
        (List.finRange d2).map fun c => (a, b, c)
  foldCNFGen (fun ⟨a, b, c⟩ n =>
    let zs := (List.finRange r).map fun m => varZ d0 d1 d2 r a.val b.val c.val m.val
    xorTreeClauses zs (T a b c) n) triples nxt

/-- Non-zero column clauses (active when `assumeMinimal = true`). -/
def nonzeroColClauses (d0 d1 d2 r : Nat) : CNF :=
  (List.finRange r).flatMap fun m =>
    [(colAVars d0 r m.val).map posLit,
     (colBVars d0 d1 r m.val).map posLit,
     (colCVars d0 d1 d2 r m.val).map posLit]

/-- Unit clauses fixing `A[:, 0] = v`. -/
def fixA0Clauses {d0 : Nat} (r : Nat) (v : Fin d0 → F2) : CNF :=
  (List.finRange d0).map fun a => [if v a then posLit (varA r a.val 0) else negLit (varA r a.val 0)]

/-- Unit clauses fixing `B[:, 0] = v`. -/
def fixB0Clauses {d1 : Nat} (d0 r : Nat) (v : Fin d1 → F2) : CNF :=
  (List.finRange d1).map fun b => [if v b then posLit (varB d0 r b.val 0) else negLit (varB d0 r b.val 0)]

/-- Blocking clauses forbidding `A[:, m] = v` for all `m ∈ {1, ..., r - 1}` and all `v ∈ forbA`. -/
def forbidAClauses {d0 : Nat} (r : Nat) (forbA : List (Fin d0 → F2)) : CNF :=
  forbA.flatMap fun v =>
    ((List.finRange r).filter fun m => m.val ≥ 1).map fun m =>
      blockVecClause (colAVars d0 r m.val) (vecToBits v)

/-- Lex-leader clauses on columns `lexStart .. r - 1` (matching `encode_f2_rank`). -/
def allLexClauses (d0 d1 r : Nat) (strict : Bool) (lexStart nxt : Nat) : Nat × CNF :=
  let cols : List Nat := ((List.finRange r).map Fin.val).filter fun m => lexStart ≤ m ∧ m + 1 < r
  foldCNFGen (fun m n =>
    let xs := colAVars d0 r m ++ colBVars d0 d1 r m
    let ys := colAVars d0 r (m + 1) ++ colBVars d0 d1 r (m + 1)
    lexClauses xs ys strict n) cols nxt

def optFixAClauses {d0 : Nat} (r : Nat) : Option (Fin d0 → F2) → CNF
  | some v => fixA0Clauses r v
  | none => []

def optFixBClauses {d1 : Nat} (d0 r : Nat) : Option (Fin d1 → F2) → CNF
  | some v => fixB0Clauses d0 r v
  | none => []

/-- **Full `encodeF2RankCNF`**: exact Lean 4 mirror of `code/sat_tensor_rank.py:encode_f2_rank`! -/
def encodeF2RankCNF {d0 d1 d2 : Nat} (T : Tensor3 F2 d0 d1 d2) (r : Nat)
    (assumeMinimal : Bool)
    (fixedA0 : Option (Fin d0 → F2))
    (fixedB0 : Option (Fin d1 → F2))
    (forbA : List (Fin d0 → F2))
    (lexStart : Nat) : CNF :=
  let n0 := baseEnd d0 d1 d2 r
  let clProd := tseitinProductClauses d0 d1 d2 r
  let (n1, clXor) := allXorClauses T r n0
  let clNz := if assumeMinimal then nonzeroColClauses d0 d1 d2 r else []
  let clFixA := optFixAClauses r fixedA0
  let clFixB := optFixBClauses d0 r fixedB0
  let clForbA := forbidAClauses r forbA
  let (_, clLex) := allLexClauses d0 d1 r assumeMinimal lexStart n1
  clProd ++ clXor ++ clNz ++ clFixA ++ clFixB ++ clForbA ++ clLex

/-! ### Helper arithmetic bounds for the disjoint variable layout -/

private theorem varA_lt {d0 d1 d2 r a m : Nat} (ha : a < d0) (hm : m < r) :
    varA r a m < baseEnd d0 d1 d2 r := by
  unfold varA baseEnd
  have h1 : a * r + m < d0 * r := by
    have : (a + 1) * r ≤ d0 * r := Nat.mul_le_mul_right r ha
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : d0 * r ≤ (d0 + d1 + d2 + d0 * d1 + d0 * d1 * d2) * r :=
    Nat.mul_le_mul_right r (by omega)
  omega

private theorem varB_lt {d0 d1 d2 r b m : Nat} (hb : b < d1) (hm : m < r) :
    varB d0 r b m < baseEnd d0 d1 d2 r := by
  unfold varB baseEnd
  have h1 : b * r + m < d1 * r := by
    have : (b + 1) * r ≤ d1 * r := Nat.mul_le_mul_right r hb
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : (d0 + d1) * r ≤ (d0 + d1 + d2 + d0 * d1 + d0 * d1 * d2) * r :=
    Nat.mul_le_mul_right r (by omega)
  rw [Nat.add_mul] at h2
  omega

private theorem varC_lt {d0 d1 d2 r c m : Nat} (hc : c < d2) (hm : m < r) :
    varC d0 d1 r c m < baseEnd d0 d1 d2 r := by
  unfold varC baseEnd
  have h1 : c * r + m < d2 * r := by
    have : (c + 1) * r ≤ d2 * r := Nat.mul_le_mul_right r hc
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : (d0 + d1 + d2) * r ≤ (d0 + d1 + d2 + d0 * d1 + d0 * d1 * d2) * r :=
    Nat.mul_le_mul_right r (by omega)
  rw [Nat.add_mul] at h2
  omega

private theorem varP_lt {d0 d1 d2 r a b m : Nat} (ha : a < d0) (hb : b < d1) (hm : m < r) :
    varP d0 d1 d2 r a b m < baseEnd d0 d1 d2 r := by
  unfold varP baseEnd
  have hab : a * d1 + b < d0 * d1 := by
    have : (a + 1) * d1 ≤ d0 * d1 := Nat.mul_le_mul_right d1 ha
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h1 : (a * d1 + b) * r + m < (d0 * d1) * r := by
    have : (a * d1 + b + 1) * r ≤ (d0 * d1) * r := Nat.mul_le_mul_right r hab
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : (d0 + d1 + d2 + d0 * d1) * r ≤ (d0 + d1 + d2 + d0 * d1 + d0 * d1 * d2) * r :=
    Nat.mul_le_mul_right r (by omega)
  rw [Nat.add_mul] at h2
  omega

private theorem varZ_lt {d0 d1 d2 r a b c m : Nat}
    (ha : a < d0) (hb : b < d1) (hc : c < d2) (hm : m < r) :
    varZ d0 d1 d2 r a b c m < baseEnd d0 d1 d2 r := by
  unfold varZ baseEnd
  have hab : a * d1 + b < d0 * d1 := by
    have : (a + 1) * d1 ≤ d0 * d1 := Nat.mul_le_mul_right d1 ha
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have habc : (a * d1 + b) * d2 + c < d0 * d1 * d2 := by
    have : (a * d1 + b + 1) * d2 ≤ (d0 * d1) * d2 := Nat.mul_le_mul_right d2 hab
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h1 : ((a * d1 + b) * d2 + c) * r + m < (d0 * d1 * d2) * r := by
    have : ((a * d1 + b) * d2 + c + 1) * r ≤ (d0 * d1 * d2) * r := Nat.mul_le_mul_right r habc
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : (d0 + d1 + d2 + d0 * d1 + d0 * d1 * d2) * r =
            (d0 + d1 + d2 + d0 * d1) * r + (d0 * d1 * d2) * r := Nat.add_mul _ _ _
  omega

/-- Build the canonical base assignment `σ0 : Assign` for a rank-`r` list `ts : List (Rank1Term F2 d0 d1 d2)`. -/
def baseAssign {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2)) (v : Nat) : Bool :=
  let r := ts.length
  if r = 0 ∨ v = 0 then false
  else
    let k := v - 1
    let blk := k / r
    let m := k % r
    match ts[m]? with
    | none => false
    | some t =>
      if hA : blk < d0 then t.u ⟨blk, hA⟩
      else if hB : blk < d0 + d1 then t.v ⟨blk - d0, by omega⟩
      else if hC : blk < d0 + d1 + d2 then t.w ⟨blk - d0 - d1, by omega⟩
      else if hP : blk < d0 + d1 + d2 + d0 * d1 then
        let idx := blk - (d0 + d1 + d2)
        if hd1 : d1 = 0 then false
        else
          let a := idx / d1
          let b := idx % d1
          if ha : a < d0 then
            if hb : b < d1 then t.u ⟨a, ha⟩ && t.v ⟨b, hb⟩ else false
          else false
      else if hZ : blk < d0 + d1 + d2 + d0 * d1 + d0 * d1 * d2 then
        let idx := blk - (d0 + d1 + d2 + d0 * d1)
        if hd2 : d2 = 0 then false
        else if hd1 : d1 = 0 then false
        else
          let ab := idx / d2
          let c := idx % d2
          let a := ab / d1
          let b := ab % d1
          if ha : a < d0 then
            if hb : b < d1 then
              if hc : c < d2 then (t.u ⟨a, ha⟩ && t.v ⟨b, hb⟩) && t.w ⟨c, hc⟩ else false
            else false
          else false
      else false

private theorem baseAssign_varA {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2))
    (a : Fin d0) (m : Fin ts.length) :
    baseAssign ts (varA ts.length a.val m.val) = (ts[m.val]).u a := by
  have hr : ts.length ≠ 0 := by have := m.isLt; omega
  have hdiv : (a.val * ts.length + m.val) / ts.length = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.isLt, Nat.add_zero]
  have hmod : (a.val * ts.length + m.val) % ts.length = m.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  unfold baseAssign varA
  have hne0 : 1 + a.val * ts.length + m.val ≠ 0 := by omega
  have hsub : 1 + a.val * ts.length + m.val - 1 = a.val * ts.length + m.val := by omega
  simp only [hr, hne0, or_self, ↓reduceIte, hsub, hdiv, hmod, List.getElem?_eq_getElem m.isLt, a.isLt, ↓reduceDIte]

private theorem baseAssign_varB {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2))
    (b : Fin d1) (m : Fin ts.length) :
    baseAssign ts (varB d0 ts.length b.val m.val) = (ts[m.val]).v b := by
  have hr : ts.length ≠ 0 := by have := m.isLt; omega
  have hk : 1 + d0 * ts.length + b.val * ts.length + m.val - 1 = (d0 + b.val) * ts.length + m.val := by
    rw [Nat.add_mul]; omega
  have hdiv : ((d0 + b.val) * ts.length + m.val) / ts.length = d0 + b.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.isLt, Nat.add_zero]
  have hmod : ((d0 + b.val) * ts.length + m.val) % ts.length = m.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  unfold baseAssign varB
  have hne0 : 1 + d0 * ts.length + b.val * ts.length + m.val ≠ 0 := by omega
  have hna : ¬ (d0 + b.val < d0) := by omega
  have hlt : d0 + b.val < d0 + d1 := by have := b.isLt; omega
  simp only [hr, hne0, or_self, ↓reduceIte, hk, hdiv, hmod, List.getElem?_eq_getElem m.isLt, hna, hlt, ↓reduceDIte]
  congr 1; apply Fin.ext; simp

private theorem baseAssign_varC {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2))
    (c : Fin d2) (m : Fin ts.length) :
    baseAssign ts (varC d0 d1 ts.length c.val m.val) = (ts[m.val]).w c := by
  have hr : ts.length ≠ 0 := by have := m.isLt; omega
  have hk : 1 + (d0 + d1) * ts.length + c.val * ts.length + m.val - 1 = (d0 + d1 + c.val) * ts.length + m.val := by
    rw [Nat.add_mul (d0 + d1) c.val]; omega
  have hdiv : ((d0 + d1 + c.val) * ts.length + m.val) / ts.length = d0 + d1 + c.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.isLt, Nat.add_zero]
  have hmod : ((d0 + d1 + c.val) * ts.length + m.val) % ts.length = m.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  unfold baseAssign varC
  have hne0 : 1 + (d0 + d1) * ts.length + c.val * ts.length + m.val ≠ 0 := by omega
  have hna : ¬ (d0 + d1 + c.val < d0) := by omega
  have hnb : ¬ (d0 + d1 + c.val < d0 + d1) := by omega
  have hlt : d0 + d1 + c.val < d0 + d1 + d2 := by have := c.isLt; omega
  simp only [hr, hne0, or_self, ↓reduceIte, hk, hdiv, hmod, List.getElem?_eq_getElem m.isLt, hna, hnb, hlt, ↓reduceDIte]
  congr 1; apply Fin.ext; simp; omega

private theorem baseAssign_varP {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2))
    (a : Fin d0) (b : Fin d1) (m : Fin ts.length) :
    baseAssign ts (varP d0 d1 d2 ts.length a.val b.val m.val) = ((ts[m.val]).u a && (ts[m.val]).v b) := by
  have hr : ts.length ≠ 0 := by have := m.isLt; omega
  have hd1 : d1 ≠ 0 := by have := b.isLt; omega
  have hab : a.val * d1 + b.val < d0 * d1 := by
    have : (a.val + 1) * d1 ≤ d0 * d1 := Nat.mul_le_mul_right d1 a.isLt
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hk : 1 + (d0 + d1 + d2) * ts.length + (a.val * d1 + b.val) * ts.length + m.val - 1 =
            (d0 + d1 + d2 + (a.val * d1 + b.val)) * ts.length + m.val := by
    rw [Nat.add_mul (d0 + d1 + d2) (a.val * d1 + b.val)]; omega
  have hdiv : ((d0 + d1 + d2 + (a.val * d1 + b.val)) * ts.length + m.val) / ts.length =
              d0 + d1 + d2 + (a.val * d1 + b.val) := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.isLt, Nat.add_zero]
  have hmod : ((d0 + d1 + d2 + (a.val * d1 + b.val)) * ts.length + m.val) % ts.length = m.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  have hsub : d0 + d1 + d2 + (a.val * d1 + b.val) - (d0 + d1 + d2) = a.val * d1 + b.val := by omega
  have hdivA : (a.val * d1 + b.val) / d1 = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmodB : (a.val * d1 + b.val) % d1 = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  unfold baseAssign varP
  have hne0 : 1 + (d0 + d1 + d2) * ts.length + (a.val * d1 + b.val) * ts.length + m.val ≠ 0 := by omega
  have hna : ¬ (d0 + d1 + d2 + (a.val * d1 + b.val) < d0) := by omega
  have hnb : ¬ (d0 + d1 + d2 + (a.val * d1 + b.val) < d0 + d1) := by omega
  have hnc : ¬ (d0 + d1 + d2 + (a.val * d1 + b.val) < d0 + d1 + d2) := by omega
  have hlt : d0 + d1 + d2 + (a.val * d1 + b.val) < d0 + d1 + d2 + d0 * d1 := by omega
  simp only [hr, hne0, or_self, ↓reduceIte, hk, hdiv, hmod, List.getElem?_eq_getElem m.isLt,
             hna, hnb, hnc, hlt, hsub, hd1, hdivA, hmodB, a.isLt, b.isLt, ↓reduceDIte]

private theorem baseAssign_varZ {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2))
    (a : Fin d0) (b : Fin d1) (c : Fin d2) (m : Fin ts.length) :
    baseAssign ts (varZ d0 d1 d2 ts.length a.val b.val c.val m.val) =
      (((ts[m.val]).u a && (ts[m.val]).v b) && (ts[m.val]).w c) := by
  have hr : ts.length ≠ 0 := by have := m.isLt; omega
  have hd1 : d1 ≠ 0 := by have := b.isLt; omega
  have hd2 : d2 ≠ 0 := by have := c.isLt; omega
  have hab : a.val * d1 + b.val < d0 * d1 := by
    have : (a.val + 1) * d1 ≤ d0 * d1 := Nat.mul_le_mul_right d1 a.isLt
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have habc : (a.val * d1 + b.val) * d2 + c.val < d0 * d1 * d2 := by
    have : (a.val * d1 + b.val + 1) * d2 ≤ (d0 * d1) * d2 := Nat.mul_le_mul_right d2 hab
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  let blk := d0 + d1 + d2 + d0 * d1 + ((a.val * d1 + b.val) * d2 + c.val)
  have hk : 1 + (d0 + d1 + d2 + d0 * d1) * ts.length + ((a.val * d1 + b.val) * d2 + c.val) * ts.length + m.val - 1 =
            blk * ts.length + m.val := by
    dsimp [blk]; rw [Nat.add_mul (d0 + d1 + d2 + d0 * d1) ((a.val * d1 + b.val) * d2 + c.val)]; omega
  have hdiv : (blk * ts.length + m.val) / ts.length = blk := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt m.isLt, Nat.add_zero]
  have hmod : (blk * ts.length + m.val) % ts.length = m.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  have hsub : blk - (d0 + d1 + d2 + d0 * d1) = (a.val * d1 + b.val) * d2 + c.val := by dsimp [blk]; omega
  have hdivAB : ((a.val * d1 + b.val) * d2 + c.val) / d2 = a.val * d1 + b.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmodC : ((a.val * d1 + b.val) * d2 + c.val) % d2 = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  have hdivA : (a.val * d1 + b.val) / d1 = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmodB : (a.val * d1 + b.val) % d1 = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  unfold baseAssign varZ
  have hne0 : 1 + (d0 + d1 + d2 + d0 * d1) * ts.length + ((a.val * d1 + b.val) * d2 + c.val) * ts.length + m.val ≠ 0 := by omega
  have hna : ¬ (blk < d0) := by dsimp [blk]; omega
  have hnb : ¬ (blk < d0 + d1) := by dsimp [blk]; omega
  have hnc : ¬ (blk < d0 + d1 + d2) := by dsimp [blk]; omega
  have hnp : ¬ (blk < d0 + d1 + d2 + d0 * d1) := by dsimp [blk]; omega
  have hlt : blk < d0 + d1 + d2 + d0 * d1 + d0 * d1 * d2 := by dsimp [blk]; omega
  simp only [hr, hne0, or_self, ↓reduceIte, hk, hdiv, hmod, List.getElem?_eq_getElem m.isLt,
             hna, hnb, hnc, hnp, hlt, hsub, hd2, hd1, hdivAB, hmodC, hdivA, hmodB, a.isLt, b.isLt, c.isLt, ↓reduceDIte]

/-- Connection between `xorBools` over `Fin ts.length` and `evalTerms` over `F2`! -/
private theorem xorBools_eq_evalTerms {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2))
    (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    xorBools ((List.finRange ts.length).map fun m =>
      (((ts[m.val]).u a && (ts[m.val]).v b) && (ts[m.val]).w c)) =
    evalTerms ts a b c := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map, xorBools, evalTerms]
    rw [← ih]
    rfl

/-- Helper: `IsLexSorted` implies adjacent indices satisfy `lexLe`. -/
private theorem isLexSorted_adj {d0 d1 d2 : Nat} (ts : List (Rank1Term F2 d0 d1 d2))
    (hs : IsLexSorted ts) :
    ∀ (m : Nat) (h1 : m < ts.length) (h2 : m + 1 < ts.length),
      lexLe (termKey ts[m]) (termKey ts[m + 1]) = true := by
  induction ts with
  | nil => intro _ h1; simp at h1
  | cons t ts ih =>
    cases ts with
    | nil => intro m _ h2; simp at h2
    | cons t2 ts' =>
      obtain ⟨hle, hs'⟩ := hs
      intro m h1 h2
      cases m with
      | zero => exact hle
      | succ m' => exact ih hs' m' (by simpa using h1) (by simpa using h2)

/-- Core lifting lemma: ANY rank-`r` list `ts` of `T` satisfying the optional column constraints
(`assumeMinimal`, `fixedA0`, `fixedB0`, `forbA`, and lex-sorted on `lexStart .. r - 1`) yields
a satisfying assignment of `encodeF2RankCNF`! -/
theorem sat_encodeF2RankCNF_of_terms {d0 d1 d2 r : Nat}
    {T : Tensor3 F2 d0 d1 d2} (hd01 : 0 < d0 + d1)
    (assumeMinimal : Bool)
    (fixedA0 : Option (Fin d0 → F2))
    (fixedB0 : Option (Fin d1 → F2))
    (forbA : List (Fin d0 → F2))
    (lexStart : Nat)
    (ts : List (Rank1Term F2 d0 d1 d2))
    (hlen : ts.length = r)
    (hev : ∀ a b c, evalTerms ts a b c = T a b c)
    (hMin : assumeMinimal = true →
      (∀ t ∈ ts, VecNonzero t.u ∧ VecNonzero t.v ∧ VecNonzero t.w) ∧
      (∀ m (h1 : m < ts.length) (h2 : m + 1 < ts.length), lexStart ≤ m → termKey ts[m] ≠ termKey ts[m + 1]))
    (hFixA : ∀ v, fixedA0 = some v → ∃ h0 : 0 < ts.length, ts[0].u = v)
    (hFixB : ∀ v, fixedB0 = some v → ∃ h0 : 0 < ts.length, ts[0].v = v)
    (hForb : ∀ v ∈ forbA, ∀ (m : Fin ts.length), m.val ≥ 1 → ts[m.val].u ≠ v)
    (hSorted : ∀ m (h1 : m < ts.length) (h2 : m + 1 < ts.length),
      lexStart ≤ m → lexLe (termKey ts[m]) (termKey ts[m + 1]) = true) :
    SatCNF (encodeF2RankCNF T r assumeMinimal fixedA0 fixedB0 forbA lexStart) := by
  subst hlen
  let σ0 := baseAssign ts
  let n0 := baseEnd d0 d1 d2 ts.length
  have hn0pos : 1 ≤ n0 := by unfold n0 baseEnd; omega

  -- 1. Tseitin product clauses: all vars `< n0` and satisfied by `σ0`
  have hProdVars : CNFVarsBelow n0 (tseitinProductClauses d0 d1 d2 ts.length) := by
    intro cl hcl
    unfold tseitinProductClauses at hcl
    rcases List.mem_append.mp hcl with hp | hz
    · simp only [List.mem_flatMap] at hp
      obtain ⟨a, _, b, _, m, _, hcl'⟩ := hp
      exact andClauses_varsBelow (varP_lt a.isLt b.isLt m.isLt) (varA_lt a.isLt m.isLt) (varB_lt b.isLt m.isLt) cl hcl'
    · simp only [List.mem_flatMap] at hz
      obtain ⟨a, _, b, _, c, _, m, _, hcl'⟩ := hz
      exact andClauses_varsBelow (varZ_lt a.isLt b.isLt c.isLt m.isLt) (varP_lt a.isLt b.isLt m.isLt) (varC_lt c.isLt m.isLt) cl hcl'

  have hProdSat : evalCNF σ0 (tseitinProductClauses d0 d1 d2 ts.length) = true := by
    rw [evalCNF_forall]
    intro cl hcl
    unfold tseitinProductClauses at hcl
    rcases List.mem_append.mp hcl with hp | hz
    · simp only [List.mem_flatMap] at hp
      obtain ⟨a, _, b, _, m, _, hcl'⟩ := hp
      have hsat := @andClauses_sound σ0 (varP d0 d1 d2 ts.length a.val b.val m.val)
        (varA ts.length a.val m.val) (varB d0 ts.length b.val m.val)
        (by unfold varP; omega) (by unfold varA; omega) (by unfold varB; omega)
        (by dsimp [σ0]; rw [baseAssign_varP, baseAssign_varA, baseAssign_varB])
      exact (evalCNF_forall _ _).mp hsat cl hcl'
    · simp only [List.mem_flatMap] at hz
      obtain ⟨a, _, b, _, c, _, m, _, hcl'⟩ := hz
      have hsat := @andClauses_sound σ0 (varZ d0 d1 d2 ts.length a.val b.val c.val m.val)
        (varP d0 d1 d2 ts.length a.val b.val m.val) (varC d0 d1 ts.length c.val m.val)
        (by unfold varZ; omega) (by unfold varP; omega) (by unfold varC; omega)
        (by dsimp [σ0]; rw [baseAssign_varZ, baseAssign_varP, baseAssign_varC])
      exact (evalCNF_forall _ _).mp hsat cl hcl'

  -- 2. XOR-tree clauses via `foldCNFGen_sound`
  have hXor := foldCNFGen_sound
    (fun (p : Fin d0 × Fin d1 × Fin d2) n =>
      let zs := (List.finRange ts.length).map fun m => varZ d0 d1 d2 ts.length p.1.val p.2.1.val p.2.2.val m.val
      xorTreeClauses zs (T p.1 p.2.1 p.2.2) n)
    ((List.finRange d0).flatMap fun a => (List.finRange d1).flatMap fun b => (List.finRange d2).map fun c => (a, b, c))
    n0 σ0 (fun ⟨a, b, c⟩ _ n hle => by
      let zs := (List.finRange ts.length).map fun m => varZ d0 d1 d2 ts.length a.val b.val c.val m.val
      have hpos : ∀ v ∈ zs, 1 ≤ v := by
        intro v hv; simp only [zs, List.mem_map] at hv
        obtain ⟨m, _, rfl⟩ := hv; unfold varZ; omega
      have hbel : ∀ v ∈ zs, v < n := by
        intro v hv; simp only [zs, List.mem_map] at hv
        obtain ⟨m, _, rfl⟩ := hv
        exact Nat.lt_of_lt_of_le (varZ_lt a.isLt b.isLt c.isLt m.isLt) hle
      have hxt := xorTreeClauses_sound zs (T a b c) n (by omega) hpos hbel
      refine ⟨hxt.1, hxt.2.1, fun σ hag => hxt.2.2 σ ?_⟩
      have hmap : zs.map σ = (List.finRange ts.length).map fun m =>
          (((ts[m.val]).u a && (ts[m.val]).v b) && (ts[m.val]).w c) := by
        simp only [zs, List.map_map]
        apply List.map_congr_left
        intro m _
        change σ (varZ d0 d1 d2 ts.length a.val b.val c.val m.val) = _
        rw [← hag _ (varZ_lt a.isLt b.isLt c.isLt m.isLt)]
        exact baseAssign_varZ ts a b c m
      rw [hmap, xorBools_eq_evalTerms ts a b c, hev a b c])
  obtain ⟨hle1, hXorVars, σ1, hag1, hXorSat⟩ := hXor

  -- 3. Nonzero, fixA0, fixB0, forbidA clauses: all vars `< n0` and satisfied by `σ0`
  have hNzVars : CNFVarsBelow n0 (if assumeMinimal then nonzeroColClauses d0 d1 d2 ts.length else []) := by
    cases assumeMinimal with
    | false => intro _ h; cases h
    | true =>
      intro cl hcl l hl
      simp only [↓reduceIte, nonzeroColClauses, List.mem_flatMap] at hcl
      obtain ⟨m, _, hcl'⟩ := hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl'
      rcases hcl' with rfl | rfl | rfl
      · simp only [colAVars, List.mem_map] at hl
        obtain ⟨_, ⟨a, _, rfl⟩, rfl⟩ := hl
        simpa [natAbs_posLit] using varA_lt a.isLt m.isLt
      · simp only [colBVars, List.mem_map] at hl
        obtain ⟨_, ⟨b, _, rfl⟩, rfl⟩ := hl
        simpa [natAbs_posLit] using varB_lt b.isLt m.isLt
      · simp only [colCVars, List.mem_map] at hl
        obtain ⟨_, ⟨c, _, rfl⟩, rfl⟩ := hl
        simpa [natAbs_posLit] using varC_lt c.isLt m.isLt

  have hNzSat : evalCNF σ0 (if assumeMinimal then nonzeroColClauses d0 d1 d2 ts.length else []) = true := by
    cases hminEq : assumeMinimal with
    | false => rfl
    | true =>
      rw [if_pos rfl, evalCNF_forall]
      intro cl hcl
      simp only [nonzeroColClauses, List.mem_flatMap] at hcl
      obtain ⟨m, _, hcl'⟩ := hcl
      have htm : ts[m.val] ∈ ts := List.getElem_mem m.isLt
      obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩, ⟨c0, hc0⟩⟩ := (hMin hminEq).1 ts[m.val] htm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl'
      rcases hcl' with rfl | rfl | rfl
      · rw [evalClause_exists]
        refine ⟨posLit (varA ts.length a0.val m.val),
                List.mem_map.mpr ⟨varA ts.length a0.val m.val,
                  List.mem_map.mpr ⟨a0, List.mem_finRange a0, rfl⟩, rfl⟩, ?_⟩
        rw [evalLit_posLit σ0 _ (by unfold varA; omega)]
        dsimp [σ0]; rw [baseAssign_varA]
        cases h : (ts[m.val]).u a0 <;> simp_all [CRing.zero]
      · rw [evalClause_exists]
        refine ⟨posLit (varB d0 ts.length b0.val m.val),
                List.mem_map.mpr ⟨varB d0 ts.length b0.val m.val,
                  List.mem_map.mpr ⟨b0, List.mem_finRange b0, rfl⟩, rfl⟩, ?_⟩
        rw [evalLit_posLit σ0 _ (by unfold varB; omega)]
        dsimp [σ0]; rw [baseAssign_varB]
        cases h : (ts[m.val]).v b0 <;> simp_all [CRing.zero]
      · rw [evalClause_exists]
        refine ⟨posLit (varC d0 d1 ts.length c0.val m.val),
                List.mem_map.mpr ⟨varC d0 d1 ts.length c0.val m.val,
                  List.mem_map.mpr ⟨c0, List.mem_finRange c0, rfl⟩, rfl⟩, ?_⟩
        rw [evalLit_posLit σ0 _ (by unfold varC; omega)]
        dsimp [σ0]; rw [baseAssign_varC]
        cases h : (ts[m.val]).w c0 <;> simp_all [CRing.zero]

  have hFixAVars : CNFVarsBelow n0 (optFixAClauses ts.length fixedA0) := by
    cases fixedA0 with
    | none => intro _ h; cases h
    | some v =>
      obtain ⟨h0, _⟩ := hFixA v rfl
      intro cl hcl l hl
      simp only [optFixAClauses, fixA0Clauses, List.mem_map] at hcl
      obtain ⟨a, _, rfl⟩ := hcl
      simp only [List.mem_singleton] at hl; subst hl
      cases v a <;> simpa [natAbs_posLit, natAbs_negLit] using varA_lt a.isLt h0

  have hFixASat : evalCNF σ0 (optFixAClauses ts.length fixedA0) = true := by
    cases fixedA0 with
    | none => rfl
    | some v =>
      obtain ⟨h0, hu0⟩ := hFixA v rfl
      rw [evalCNF_forall]
      intro cl hcl
      simp only [optFixAClauses, fixA0Clauses, List.mem_map] at hcl
      obtain ⟨a, _, rfl⟩ := hcl
      simp only [evalClause, Bool.or_false]
      have hEq : σ0 (varA ts.length a.val 0) = v a := by
        dsimp [σ0]; rw [baseAssign_varA ts a ⟨0, h0⟩, hu0]
      cases hva : v a with
      | true => rw [if_pos rfl, evalLit_posLit σ0 _ (by unfold varA; omega), hEq, hva]
      | false => rw [if_neg (by decide), evalLit_negLit σ0 _ (by unfold varA; omega), hEq, hva]; rfl

  have hFixBVars : CNFVarsBelow n0 (optFixBClauses d0 ts.length fixedB0) := by
    cases fixedB0 with
    | none => intro _ h; cases h
    | some v =>
      obtain ⟨h0, _⟩ := hFixB v rfl
      intro cl hcl l hl
      simp only [optFixBClauses, fixB0Clauses, List.mem_map] at hcl
      obtain ⟨b, _, rfl⟩ := hcl
      simp only [List.mem_singleton] at hl; subst hl
      cases v b <;> simpa [natAbs_posLit, natAbs_negLit] using varB_lt b.isLt h0

  have hFixBSat : evalCNF σ0 (optFixBClauses d0 ts.length fixedB0) = true := by
    cases fixedB0 with
    | none => rfl
    | some v =>
      obtain ⟨h0, hv0⟩ := hFixB v rfl
      rw [evalCNF_forall]
      intro cl hcl
      simp only [optFixBClauses, fixB0Clauses, List.mem_map] at hcl
      obtain ⟨b, _, rfl⟩ := hcl
      simp only [evalClause, Bool.or_false]
      have hEq : σ0 (varB d0 ts.length b.val 0) = v b := by
        dsimp [σ0]; rw [baseAssign_varB ts b ⟨0, h0⟩, hv0]
      cases hvb : v b with
      | true => rw [if_pos rfl, evalLit_posLit σ0 _ (by unfold varB; omega), hEq, hvb]
      | false => rw [if_neg (by decide), evalLit_negLit σ0 _ (by unfold varB; omega), hEq, hvb]; rfl

  have hForbVars : CNFVarsBelow n0 (forbidAClauses ts.length forbA) := by
    intro cl hcl
    simp only [forbidAClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
    obtain ⟨v, _, m, ⟨_, _⟩, rfl⟩ := hcl
    apply blockVecClause_varsBelow
    intro w hw
    simp only [colAVars, List.mem_map] at hw
    obtain ⟨a, _, rfl⟩ := hw
    exact varA_lt a.isLt m.isLt

  have hForbSat : evalCNF σ0 (forbidAClauses ts.length forbA) = true := by
    rw [evalCNF_forall]
    intro cl hcl
    simp only [forbidAClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
    obtain ⟨v, hvMem, m, ⟨_, hm1⟩, rfl⟩ := hcl
    apply blockVecClause_sound σ0 (colAVars d0 ts.length m.val) (vecToBits v)
    · intro w hw; simp only [colAVars, List.mem_map] at hw
      obtain ⟨a, _, rfl⟩ := hw; unfold varA; omega
    · simp [colAVars, vecToBits_length]
    · intro heq
      have hmap : (colAVars d0 ts.length m.val).map σ0 = vecToBits (ts[m.val]).u := by
        simp only [colAVars, vecToBits, List.map_map]
        apply List.map_congr_left
        intro a _; exact baseAssign_varA ts a m
      rw [hmap] at heq
      exact hForb v hvMem m (by simpa using hm1) (vecToBits_inj heq)

  -- 4. Lex-leader clauses via `foldCNFGen_sound` starting at `n1 := (allXorClauses T ts.length n0).1`
  let n1 := (allXorClauses T ts.length n0).1
  have hLex := foldCNFGen_sound
    (fun m n =>
      let xs := colAVars d0 ts.length m ++ colBVars d0 d1 ts.length m
      let ys := colAVars d0 ts.length (m + 1) ++ colBVars d0 d1 ts.length (m + 1)
      lexClauses xs ys assumeMinimal n)
    (((List.finRange ts.length).map Fin.val).filter fun m => lexStart ≤ m ∧ m + 1 < ts.length)
    n1 σ1 (fun m hm n hle => by
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
      obtain ⟨⟨mf, _, rfl⟩, hls, hm1⟩ := hm
      let xs := colAVars d0 ts.length mf.val ++ colBVars d0 d1 ts.length mf.val
      let ys := colAVars d0 ts.length (mf.val + 1) ++ colBVars d0 d1 ts.length (mf.val + 1)
      have hlenXY : xs.length = ys.length := by simp [xs, ys, colAVars, colBVars]
      have hneX : xs ≠ [] := by
        intro hnil
        have : xs.length = 0 := by rw [hnil]; rfl
        simp [xs, colAVars, colBVars] at this; omega
      have hposX : ∀ v ∈ xs, 1 ≤ v := by
        intro v hv; rcases List.mem_append.mp hv with ha | hb
        · simp only [colAVars, List.mem_map] at ha; obtain ⟨a, _, rfl⟩ := ha; unfold varA; omega
        · simp only [colBVars, List.mem_map] at hb; obtain ⟨b, _, rfl⟩ := hb; unfold varB; omega
      have hposY : ∀ v ∈ ys, 1 ≤ v := by
        intro v hv; rcases List.mem_append.mp hv with ha | hb
        · simp only [colAVars, List.mem_map] at ha; obtain ⟨a, _, rfl⟩ := ha; unfold varA; omega
        · simp only [colBVars, List.mem_map] at hb; obtain ⟨b, _, rfl⟩ := hb; unfold varB; omega
      have hbelX : ∀ v ∈ xs, v < n := by
        intro v hv; rcases List.mem_append.mp hv with ha | hb
        · simp only [colAVars, List.mem_map] at ha; obtain ⟨a, _, rfl⟩ := ha
          exact Nat.lt_of_lt_of_le (varA_lt a.isLt mf.isLt) (Nat.le_trans hle1 hle)
        · simp only [colBVars, List.mem_map] at hb; obtain ⟨b, _, rfl⟩ := hb
          exact Nat.lt_of_lt_of_le (varB_lt b.isLt mf.isLt) (Nat.le_trans hle1 hle)
      have hbelY : ∀ v ∈ ys, v < n := by
        intro v hv; rcases List.mem_append.mp hv with ha | hb
        · simp only [colAVars, List.mem_map] at ha; obtain ⟨a, _, rfl⟩ := ha
          exact Nat.lt_of_lt_of_le (varA_lt a.isLt hm1) (Nat.le_trans hle1 hle)
        · simp only [colBVars, List.mem_map] at hb; obtain ⟨b, _, rfl⟩ := hb
          exact Nat.lt_of_lt_of_le (varB_lt b.isLt hm1) (Nat.le_trans hle1 hle)
      have hlc := lexClauses_sound xs ys assumeMinimal n (Nat.le_trans hn0pos (Nat.le_trans hle1 hle))
        hlenXY hneX hposX hposY hbelX hbelY
      refine ⟨hlc.1, hlc.2.1, fun σ hag => hlc.2.2 σ ?_⟩
      have hag0 : AgreeBelow n0 σ0 σ := agreeBelow_trans (Nat.le_refl _) hag1 (agreeBelow_mono hle1 hag)
      have hmapX : xs.map σ = termKey ts[mf.val] := by
        simp only [xs, termKey, vecToBits, colAVars, colBVars, List.map_append, List.map_map]
        congr 1
        · apply List.map_congr_left; intro a _
          change σ (varA ts.length a.val mf.val) = _; rw [← hag0 _ (varA_lt a.isLt mf.isLt)]
          exact baseAssign_varA ts a mf
        · apply List.map_congr_left; intro b _
          change σ (varB d0 ts.length b.val mf.val) = _; rw [← hag0 _ (varB_lt b.isLt mf.isLt)]
          exact baseAssign_varB ts b mf
      have hmapY : ys.map σ = termKey ts[mf.val + 1] := by
        simp only [ys, termKey, vecToBits, colAVars, colBVars, List.map_append, List.map_map]
        congr 1
        · apply List.map_congr_left; intro a _
          change σ (varA ts.length a.val (mf.val + 1)) = _; rw [← hag0 _ (varA_lt a.isLt hm1)]
          exact baseAssign_varA ts a ⟨mf.val + 1, hm1⟩
        · apply List.map_congr_left; intro b _
          change σ (varB d0 ts.length b.val (mf.val + 1)) = _; rw [← hag0 _ (varB_lt b.isLt hm1)]
          exact baseAssign_varB ts b ⟨mf.val + 1, hm1⟩
      rw [hmapX, hmapY]
      have hleKey := hSorted mf.val mf.isLt hm1 hls
      cases hminEq : assumeMinimal with
      | false => exact hleKey
      | true =>
        exact lexLt_of_lexLe_ne _ _ hleKey ((hMin hminEq).2 mf.val mf.isLt hm1 hls))
  obtain ⟨_, _, σ2, hag2, hLexSat⟩ := hLex

  -- Combine all clauses under `σ2`!
  have hag02 : AgreeBelow n0 σ0 σ2 := agreeBelow_trans (Nat.le_refl _) hag1 (agreeBelow_mono hle1 hag2)
  refine ⟨σ2, ?_⟩
  unfold encodeF2RankCNF
  repeat rw [evalCNF_append]
  have h1 : evalCNF σ2 (tseitinProductClauses d0 d1 d2 ts.length) = true := by
    rw [← evalCNF_congr hag02 hProdVars]; exact hProdSat
  have h2 : evalCNF σ2 (allXorClauses T ts.length n0).2 = true := by
    unfold allXorClauses
    rw [← evalCNF_congr hag2 hXorVars]; exact hXorSat
  have h3 : evalCNF σ2 (if assumeMinimal then nonzeroColClauses d0 d1 d2 ts.length else []) = true := by
    rw [← evalCNF_congr hag02 hNzVars]; exact hNzSat
  have h4 : evalCNF σ2 (optFixAClauses ts.length fixedA0) = true := by
    rw [← evalCNF_congr hag02 hFixAVars]; exact hFixASat
  have h5 : evalCNF σ2 (optFixBClauses d0 ts.length fixedB0) = true := by
    rw [← evalCNF_congr hag02 hFixBVars]; exact hFixBSat
  have h6 : evalCNF σ2 (forbidAClauses ts.length forbA) = true := by
    rw [← evalCNF_congr hag02 hForbVars]; exact hForbSat
  have h7 : evalCNF σ2 (allLexClauses d0 d1 ts.length assumeMinimal lexStart n1).2 = true := hLexSat
  simp only [n0, n1, h1, h2, h3, h4, h5, h6, h7, Bool.and_true]

/-- Helper: extract distinct adjacent keys from `assume_minimal_sound` on any list `ts`. -/
private theorem distinct_adj_of_minimal {d0 d1 d2 r : Nat}
    {T : Tensor3 F2 d0 d1 d2} (hr : 1 ≤ r) (hNoLess : ¬ HasRank F2 T (r - 1))
    {ts : List (Rank1Term F2 d0 d1 d2)} (hlen : ts.length = r)
    (hev : ∀ a b c, evalTerms ts a b c = T a b c) :
    ∀ m (h1 : m < ts.length) (h2 : m + 1 < ts.length), termKey ts[m] ≠ termKey ts[m + 1] := by
  have hmin := assume_minimal_sound hr hNoLess hlen hev
  intro m h1 h2 heq
  obtain ⟨hu, hv⟩ := termKey_inj heq
  have hsplit : ts = ts.take m ++ ts[m] :: [] ++ ts[m + 1] :: ts.drop (m + 2) := by
    have h1' := (List.take_append_drop m ts).symm
    have hdrop1 : ts.drop m = ts[m] :: ts.drop (m + 1) := List.drop_eq_getElem_cons h1
    have hdrop2 : ts.drop (m + 1) = ts[m + 1] :: ts.drop (m + 2) := List.drop_eq_getElem_cons h2
    rw [hdrop1, hdrop2] at h1'
    simpa using h1'
  exact (hmin.2 (ts.take m) [] (ts.drop (m + 2)) ts[m] ts[m + 1] hsplit).1 ⟨hu, hv⟩

/-- **Theorem 7a (`f2_encoding_sound_base`)**: Unconstrained `encodeF2RankCNF` (`assumeMinimal = false`)
is 100% sound for ANY rank `r`: UNSAT implies `¬ HasRank F2 T r`. -/
theorem f2_encoding_sound_base {d0 d1 d2 r : Nat} (hd01 : 0 < d0 + d1)
    {T : Tensor3 F2 d0 d1 d2}
    (hUnsat : UnsatCNF (encodeF2RankCNF T r false none none [] 0)) :
    ¬ HasRank F2 T r := by
  intro ⟨ts, hlen, hev⟩
  apply hUnsat
  let tsS := sortTerms ts
  exact sat_encodeF2RankCNF_of_terms hd01 false none none [] 0 tsS
    (by rw [sortTerms_length, hlen])
    (fun a b c => by rw [sortTerms_eval, hev])
    (fun h => by cases h)
    (fun _ h => by cases h)
    (fun _ h => by cases h)
    (fun _ h => by cases h)
    (fun m h1 h2 _ => isLexSorted_adj tsS (sortTerms_sorted ts) m h1 h2)

/-- **Theorem 7b (`f2_encoding_sound_minimal`)**: Minimal `encodeF2RankCNF` (`assumeMinimal = true`,
with nonzero-vector clauses and strict lex-leader ordering) is 100% sound whenever `¬ HasRank F2 T (r - 1)`. -/
theorem f2_encoding_sound_minimal {d0 d1 d2 r : Nat} (hd01 : 0 < d0 + d1) (hr : 1 ≤ r)
    {T : Tensor3 F2 d0 d1 d2} (hNoLess : ¬ HasRank F2 T (r - 1))
    (hUnsat : UnsatCNF (encodeF2RankCNF T r true none none [] 0)) :
    ¬ HasRank F2 T r := by
  intro ⟨ts, hlen, hev⟩
  apply hUnsat
  let tsS := sortTerms ts
  have hlenS : tsS.length = r := by rw [sortTerms_length, hlen]
  have hevS : ∀ a b c, evalTerms tsS a b c = T a b c := fun a b c => by rw [sortTerms_eval, hev]
  exact sat_encodeF2RankCNF_of_terms hd01 true none none [] 0 tsS hlenS hevS
    (fun _ => ⟨(assume_minimal_sound hr hNoLess hlenS hevS).1,
               fun m h1 h2 _ => distinct_adj_of_minimal hr hNoLess hlenS hevS m h1 h2⟩)
    (fun _ h => by cases h)
    (fun _ h => by cases h)
    (fun _ h => by cases h)
    (fun m h1 h2 _ => isLexSorted_adj tsS (sortTerms_sorted ts) m h1 h2)

/-- **Theorem 7c (`f2_orbit_partition_sound`)**: Sequential `G`-orbit decomposition with `fixed_A0`,
`G`-invariant `forbidden_A_vecs` blocking clauses, `assume_minimal = true`, and `lex_start = 1`!
If every nonzero mode-0 vector belongs to some orbit branch `b ∈ branches`, where each branch
fixes `A[:, 0] = b.rep` via a verified `G`-automorphism and forbids a `G`-invariant set `b.forb`
that covers all strictly earlier orbits, and EVERY branch CNF is UNSAT, then `¬ HasRank F2 T r`! -/
structure OrbitBranch (d0 : Nat) where
  rep : Fin d0 → F2
  forb : List (Fin d0 → F2)

private theorem evalTerms_swap_to_front {R : Type} [CRing R] {d0 d1 d2 : Nat}
    (l1 l2 : List (Rank1Term R d0 d1 d2)) (t : Rank1Term R d0 d1 d2)
    (a : Fin d0) (b : Fin d1) (c : Fin d2) :
    evalTerms (t :: (l1 ++ l2)) a b c = evalTerms (l1 ++ t :: l2) a b c := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, evalTerms] at ih ⊢
    rw [← ih, ← CRing.add_assoc,
        CRing.add_comm (CRing.mul (CRing.mul (t.u a) (t.v b)) (t.w c)),
        CRing.add_assoc]

theorem f2_orbit_partition_sound {d0 d1 d2 r : Nat} (hd01 : 0 < d0 + d1) (hr : 1 ≤ r)
    {T : Tensor3 F2 d0 d1 d2} (hNoLess : ¬ HasRank F2 T (r - 1))
    (G : List (TensorAut F2 T))
    (branches : List (OrbitBranch d0))
    -- Every nonzero mode-0 vector is either in `b.forb` of a later branch or maps to `b.rep`:
    -- Specifically, given any non-empty list of nonzero mode-0 vectors (the columns of `A`),
    -- some branch `b ∈ branches` has NO column in `b.forb` AND some column mapping via `g ∈ G` to `b.rep`
    -- while `g.P` preserves `b.forb` (i.e. `x ∉ b.forb → g.P * x ∉ b.forb`).
    (hPartition : ∀ (us : List (Fin d0 → F2)), us ≠ [] → (∀ u ∈ us, VecNonzero u) →
      ∃ b ∈ branches, ∃ g ∈ G, ∃ u ∈ us,
        (∀ i, matVec g.P u i = b.rep i) ∧
        (∀ w ∈ us, matVec g.P w ∉ b.forb))
    (hBranchesUnsat : ∀ b ∈ branches,
      UnsatCNF (encodeF2RankCNF T r true (some b.rep) none b.forb 1)) :
    ¬ HasRank F2 T r := by
  intro ⟨ts, hlen, hev⟩
  have hMin0 := (assume_minimal_sound hr hNoLess hlen hev).1
  have hne : ts ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have husNe : (ts.map Rank1Term.u) ≠ [] := by
    cases ts with | nil => exact absurd rfl hne | cons _ _ => simp
  have husNz : ∀ u ∈ ts.map Rank1Term.u, VecNonzero u := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact (hMin0 t ht).1
  obtain ⟨b, hbMem, g, _, u0, hu0Mem, hMapU0, hNotForb⟩ := hPartition (ts.map Rank1Term.u) husNe husNz
  obtain ⟨t0, ht0Mem, rfl⟩ := List.mem_map.mp hu0Mem
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem ht0Mem
  -- Move `t0` to index 0, apply automorphism `g`, then lex-sort the tail `1 .. r - 1`!
  let ts0 := t0 :: (l1 ++ l2)
  have hlen0 : ts0.length = r := by
    have : (l1 ++ t0 :: l2).length = r := by rw [← hsplit, hlen]
    simp [ts0] at this ⊢; omega
  have hev0 : ∀ a b' c, evalTerms ts0 a b' c = T a b' c := by
    intro a b' c
    dsimp [ts0]
    rw [evalTerms_swap_to_front, ← hsplit, hev]
  let t0g : Rank1Term F2 d0 d1 d2 := restrictTerm g.P g.Q g.S t0
  let tailG : List (Rank1Term F2 d0 d1 d2) := sortTerms ((l1 ++ l2).map (restrictTerm g.P g.Q g.S))
  let tsFinal : List (Rank1Term F2 d0 d1 d2) := t0g :: tailG
  have hlenF : tsFinal.length = r := by
    simp [tsFinal, tailG, sortTerms_length]
    simp [ts0] at hlen0; omega
  have hevF : ∀ a b' c, evalTerms tsFinal a b' c = T a b' c := by
    intro a b' c
    simp only [tsFinal, evalTerms, tailG, sortTerms_eval]
    change evalTerms (ts0.map (restrictTerm g.P g.Q g.S)) a b' c = T a b' c
    rw [evalTerms_restrict]
    have hEq : restrictTensor g.P g.Q g.S (evalTerms ts0) a b' c =
               restrictTensor g.P g.Q g.S T a b' c := by
      unfold restrictTensor
      congr 1; funext x; congr 1; funext y; congr 1; funext z; rw [hev0]
    rw [hEq, g.preserves]
  apply hBranchesUnsat b hbMem
  exact sat_encodeF2RankCNF_of_terms hd01 true (some b.rep) none b.forb 1 tsFinal hlenF hevF
    (fun _ => ⟨(assume_minimal_sound hr hNoLess hlenF hevF).1,
               fun m h1 h2 _ => distinct_adj_of_minimal hr hNoLess hlenF hevF m h1 h2⟩)
    (fun v hv => by
      injection hv with hv'; subst hv'
      refine ⟨by simp [tsFinal], ?_⟩
      funext i; exact hMapU0 i)
    (fun _ h => by cases h)
    (fun v hv m hm1 => by
      rcases m with ⟨mVal, hmLt⟩
      cases mVal with
      | zero => simp at hm1
      | succ k =>
        have hk : k < tailG.length := by simp [tsFinal] at hmLt; omega
        have hmem : tailG[k] ∈ tailG := List.getElem_mem hk
        have hmem2 : tailG[k] ∈ (l1 ++ l2).map (restrictTerm g.P g.Q g.S) := (sortTerms_mem _ _).mp hmem
        obtain ⟨tOrig, htOrig, hteq⟩ := List.mem_map.mp hmem2
        have htInTs : tOrig ∈ ts := by
          rw [hsplit]; simp only [List.mem_append, List.mem_cons] at htOrig ⊢
          rcases htOrig with h | h
          · left; exact h
          · right; right; exact h
        have huInUs : tOrig.u ∈ ts.map Rank1Term.u := List.mem_map.mpr ⟨tOrig, htInTs, rfl⟩
        have hnf := hNotForb tOrig.u huInUs
        intro hEqV
        apply hnf
        have hgu : matVec g.P tOrig.u = v := by
          have : (tsFinal[k + 1]).u = tailG[k].u := rfl
          rw [← hEqV, this, ← hteq]; rfl
        rw [hgu]; exact hv)
    (fun m h1 h2 hls => by
      cases m with
      | zero => omega
      | succ k =>
        have hk1 : k < tailG.length := by simp [tsFinal] at h1; omega
        have hk2 : k + 1 < tailG.length := by simp [tsFinal] at h2; omega
        exact isLexSorted_adj tailG (sortTerms_sorted _) k hk1 hk2)

end StructuredMM.LowerBounds
