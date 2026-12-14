/-!
  PolarizedBKMulticategory.lean
  Sprint 35 — Track 35A (`Candidate 101` / `s8s10-cdd101`) — Division I (Algebraic & Categorical Foundations)
  Standalone `Init`-only Lean 4.24.0 Formalization (zero Mathlib, zero `import`,
  zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `admit`, zero `unsafe`).

  Builds the exact **schedule-independent categorical foundation** of S8S10 optimal bookkeeping:
  the **Polarized Resource Multicategory / Dagger-Groupoid `B_S8S10`**.

  Architecture (6 Parts):
  - **Part 0**: Constructive `ExpGrade := Int × Int` abelianization algebra, Pure-$F^+$ positive monoid
              `FPosWord`, freely reduced Thompson-$F$ ropes `FRope` (with 0-axiom Van der Waerden
              group laws, exact `lift` endomorphism, exact `chi` homomorphism), exact Thompson-$F$
              relation congruence `ThompsonEquiv`, and faithful dyadic rational action on `Z[1/2]`.
  - **Part 1**: Polarized Objects `BKObj` (`Pol := Pos | Neg`, Girard exponential `boxDepth : Int`,
              active binder-slot signature `SlotSig`), strict polarity involution `dual`
              (`dual (dual A) = A`, `dual A ≠ A`), and exact box-shift actions `enter0`/`exit0`.
  - **Part 2**: Typed Morphisms `BKMorph A B` carrying an `FRope`, abelianization drift `χ : Int × Int`,
              and exact interface conservation (`boxDepth`, `slot0Depth`, `arity`). Proves strict
              category laws, strict groupoid laws, exact **polarity-flipping dagger involution**
              `dag : BKMorph A B → BKMorph B.dual A.dual` (`dag (dag g) = g`,
              `dag (g ∘ h) = dag h ∘ dag g`, `χ(dag g) = -χ(g)`), and Thompson-$F$ quotient congruence.
  - **Part 3**: Traced Symmetric Monoidal Multicategory of S8S10 String Diagrams `BKDiagram Γ Δ`
              (`wire`, `idI`, `seq`, `par`, `commSwap`, `trace`, `dupFork`, `dupJoin`, `eraDrop`,
              `eraUnit`, `demandGate`, `lamBox`, `appBox`, derived `annWire` & `betaCut`). Proves
              that EVERY S8S10 local rewrite rule (`era`, `demand`, `dupAnn`, `dupComm`, `dupLam`,
              `dupApp`, `beta`) is a **typed interface-preserving 2-cell**, with exact schedule-free
              monoidal/sequential diamond properties and traced context congruence.
  - **Part 4**: Ill-Typed Endomorphism Obstruction & Schedule-Free Explanation of `BFLW` and `R_zz = 0`:
              (a) Any polarity-reversing morphism `g : A → A⊥` CANNOT self-compose (`g ∘ g` ill-typed);
              (b) Any non-zero box-grade morphism (`χ(g) ≠ (0, 0)`) CANNOT be a typed endomorphism `A → A`;
              (c) Forming groupoid commutators `[g, h]`, dagger commutators `[g, h]_†`, or `BFLW`
                  commutator squares `[g, h]^2` from ANY non-zero-grade morphism (such as `beta`
                  dereliction `D_0` with `χ(D_0) = (-1, -1)`) is **statically ill-typed**;
              (d) Exact 3-way typed endomorphism cut dichotomy + unconditional `R_zz = 0` in every
                  polarized acyclic box-typed diagram;
              (e) Exact Separation Theorem contrasting untyped $F$-SLPs (where `[D_0, D_1]^(2^d)` is
                  genuinely non-trivial in Thompson's group $F$ for ALL `d` with `χ = (0,0)` and
                  unbounded `R_zz = d → ∞`) against typed `B_S8S10` morphisms!
  - **Part 5**: Honest `[开放]` Frontier Obligations (pure `Prop`, zero custom axioms) for untyped
              traced circular feedback + Grand Synthesis Master Theorem
              (`track35a_polarized_bk_multicategory_master`).
-/

namespace S8S10.PolarizedBKMulticategory

-- =============================================================================
-- PART 0: Constructive `ExpGrade`, Pure-F⁺ Monoid, Van der Waerden `FRope`
--         Group, Thompson-F Congruence & Exact Dyadic Action on Z[1/2]
-- =============================================================================

/-- Exact Thompson-$F$ abelianization / Girard exponential-box drift grade `χ = (a0, sh) ∈ ℤ × ℤ`:
    - `.1` (`a0`): active slot-0 binder-depth / left-boundary slope exponent,
    - `.2` (`sh`): total Girard exponential box-depth / right-boundary slope exponent. -/
abbrev ExpGrade := Int × Int

def gradeZero : ExpGrade := (0, 0)

def gradeAdd (g1 g2 : ExpGrade) : ExpGrade := (g1.1 + g2.1, g1.2 + g2.2)

def gradeNeg (g : ExpGrade) : ExpGrade := (-g.1, -g.2)

/-- Exact action of Girard exponential-box promotion (`lift` by `m` slots) on `ExpGrade`:
    `m = 0` is the identity; `m ≥ 1` fixes slot `0` (`a0 := 0`) while preserving total box-depth `sh`. -/
def gradeLift : Nat → ExpGrade → ExpGrade
  | 0, g     => g
  | _ + 1, g => (0, g.2)

def isZeroGrade (g : ExpGrade) : Bool := (g.1 == 0) && (g.2 == 0)

theorem isZeroGrade_iff (g : ExpGrade) : isZeroGrade g = true ↔ g = gradeZero := by
  rcases g with ⟨a, b⟩
  simp [isZeroGrade, gradeZero]

theorem gradeAdd_assoc (g1 g2 g3 : ExpGrade) :
    gradeAdd (gradeAdd g1 g2) g3 = gradeAdd g1 (gradeAdd g2 g3) := by
  rcases g1 with ⟨a1, b1⟩; rcases g2 with ⟨a2, b2⟩; rcases g3 with ⟨a3, b3⟩
  simp only [gradeAdd, Prod.mk.injEq]
  exact ⟨Int.add_assoc a1 a2 a3, Int.add_assoc b1 b2 b3⟩

theorem gradeAdd_comm (g1 g2 : ExpGrade) : gradeAdd g1 g2 = gradeAdd g2 g1 := by
  rcases g1 with ⟨a1, b1⟩; rcases g2 with ⟨a2, b2⟩
  simp only [gradeAdd, Prod.mk.injEq]
  exact ⟨Int.add_comm a1 a2, Int.add_comm b1 b2⟩

theorem gradeAdd_zero_left (g : ExpGrade) : gradeAdd gradeZero g = g := by
  rcases g with ⟨a, b⟩
  simp [gradeAdd, gradeZero]

theorem gradeAdd_zero_right (g : ExpGrade) : gradeAdd g gradeZero = g := by
  rcases g with ⟨a, b⟩
  simp [gradeAdd, gradeZero]

theorem gradeAdd_neg_right (g : ExpGrade) : gradeAdd g (gradeNeg g) = gradeZero := by
  rcases g with ⟨a, b⟩
  simp only [gradeAdd, gradeNeg, gradeZero, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

theorem gradeAdd_neg_left (g : ExpGrade) : gradeAdd (gradeNeg g) g = gradeZero := by
  rw [gradeAdd_comm, gradeAdd_neg_right]

theorem gradeNeg_involutive (g : ExpGrade) : gradeNeg (gradeNeg g) = g := by
  rcases g with ⟨a, b⟩
  simp [gradeNeg]

theorem gradeNeg_add (g1 g2 : ExpGrade) :
    gradeNeg (gradeAdd g1 g2) = gradeAdd (gradeNeg g1) (gradeNeg g2) := by
  rcases g1 with ⟨a1, b1⟩; rcases g2 with ⟨a2, b2⟩
  simp only [gradeNeg, gradeAdd, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

theorem gradeNeg_zero : gradeNeg gradeZero = gradeZero := rfl

theorem gradeNeg_ne_zero {g : ExpGrade} (h : g ≠ gradeZero) : gradeNeg g ≠ gradeZero := by
  intro h0
  apply h
  have h1 := congrArg gradeNeg h0
  rw [gradeNeg_involutive, gradeNeg_zero] at h1
  exact h1

theorem gradeAdd_eq_zero_iff (g1 g2 : ExpGrade) :
    gradeAdd g1 g2 = gradeZero ↔ g2 = gradeNeg g1 := by
  rcases g1 with ⟨a1, b1⟩; rcases g2 with ⟨a2, b2⟩
  simp only [gradeAdd, gradeNeg, gradeZero, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩

theorem gradeLift_zero (g : ExpGrade) : gradeLift 0 g = g := rfl

theorem gradeLift_succ (m : Nat) (g : ExpGrade) : gradeLift (m + 1) g = (0, g.2) := rfl

theorem gradeLift_add (m : Nat) (g1 g2 : ExpGrade) :
    gradeLift m (gradeAdd g1 g2) = gradeAdd (gradeLift m g1) (gradeLift m g2) := by
  cases m with
  | zero => rfl
  | succ k =>
    rcases g1 with ⟨a1, b1⟩; rcases g2 with ⟨a2, b2⟩
    rfl

theorem gradeLift_neg (m : Nat) (g : ExpGrade) :
    gradeLift m (gradeNeg g) = gradeNeg (gradeLift m g) := by
  cases m with
  | zero => rfl
  | succ k =>
    rcases g with ⟨a, b⟩
    rfl

theorem gradeLift_zero_grade (m : Nat) : gradeLift m gradeZero = gradeZero := by
  cases m <;> rfl

theorem gradeLift_comp (m1 m2 : Nat) (g : ExpGrade) :
    gradeLift m1 (gradeLift m2 g) = gradeLift (m1 + m2) g := by
  cases m1 with
  | zero => simp [gradeLift]
  | succ k1 =>
    cases m2 with
    | zero => rfl
    | succ k2 =>
      change (0, g.2) = gradeLift (k1 + k2 + 2) g
      rfl

/-! ### 0.1 Pure-$F^+$ Positive Monoid & Signed Thompson-$F$ Generators -/

/-- Pure-$F^+$ positive word: finite sequence of positive box-entry generators `x_{slot}`. -/
abbrev FPosWord := List Nat

/-- Signed atomic Thompson-$F$ / S8S10 bookkeeping generator:
    - `isPos = true`:  `x_{slot}` (box entry / digging, `bshift(slot, 1, false)`),
    - `isPos = false`: `D_{slot} = x_{slot}⁻¹` (box exit / dereliction, `bshift(slot, 1, true)`). -/
structure FGen where
  slot  : Nat
  isPos : Bool
  deriving Repr, DecidableEq

def FGen.inv (g : FGen) : FGen :=
  { g with isPos := !g.isPos }

def FGen.lift (m : Nat) (g : FGen) : FGen :=
  { g with slot := g.slot + m }

def FGen.chi (g : FGen) : ExpGrade :=
  let s : Int := if g.isPos then 1 else -1
  match g.slot with
  | 0     => (s, s)
  | _ + 1 => (0, s)

def isInvPair (a b : FGen) : Bool :=
  (a.slot == b.slot) && (a.isPos != b.isPos)

theorem FGen.inv_inv (g : FGen) : g.inv.inv = g := by
  rcases g with ⟨s, p⟩
  cases p <;> rfl

theorem FGen.inv_ne_self (g : FGen) : g.inv ≠ g := by
  rcases g with ⟨s, p⟩
  cases p <;> intro h <;> cases h

theorem FGen.lift_zero (g : FGen) : g.lift 0 = g := by
  rcases g with ⟨s, p⟩
  simp [FGen.lift]

theorem FGen.lift_add (m1 m2 : Nat) (g : FGen) :
    (g.lift m2).lift m1 = g.lift (m1 + m2) := by
  rcases g with ⟨s, p⟩
  simp only [FGen.lift, FGen.mk.injEq, and_true]
  omega

theorem FGen.lift_inv (m : Nat) (g : FGen) : (g.inv).lift m = (g.lift m).inv := rfl

theorem FGen.chi_inv (g : FGen) : g.inv.chi = gradeNeg g.chi := by
  rcases g with ⟨s, p⟩
  cases s <;> cases p <;> rfl

theorem FGen.chi_lift (m : Nat) (g : FGen) : (g.lift m).chi = gradeLift m g.chi := by
  rcases g with ⟨s, p⟩
  cases m with
  | zero =>
    cases s <;> cases p <;> rfl
  | succ k =>
    cases s <;> cases p <;> rfl

theorem FGen.chi_ne_zero (g : FGen) : g.chi ≠ gradeZero := by
  rcases g with ⟨s, p⟩
  cases s <;> cases p <;> intro h <;> cases h

theorem isInvPair_iff (a b : FGen) : isInvPair a b = true ↔ b = a.inv := by
  rcases a with ⟨sa, pa⟩
  rcases b with ⟨sb, pb⟩
  cases pa <;> cases pb <;> simp [isInvPair, FGen.inv] <;> exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem isInvPair_symm (a b : FGen) : isInvPair a b = isInvPair b a := by
  rcases a with ⟨sa, pa⟩
  rcases b with ⟨sb, pb⟩
  by_cases h : sa = sb
  · subst h; cases pa <;> cases pb <;> rfl
  · have h' : sb ≠ sa := fun e => h e.symm
    cases pa <;> cases pb <;> simp only [isInvPair, beq_false_of_ne h, beq_false_of_ne h'] <;> rfl

theorem isInvPair_self_inv (g : FGen) : isInvPair g g.inv = true := by
  rw [isInvPair_iff]

theorem isInvPair_inv_self (g : FGen) : isInvPair g.inv g = true := by
  rw [isInvPair_symm, isInvPair_self_inv]

private theorem nat_beq_add_right (a b m : Nat) : (a + m == b + m) = (a == b) := by
  change decide (a + m = b + m) = decide (a = b)
  cases h : decide (a = b) with
  | true =>
    have hab : a = b := of_decide_eq_true h
    subst hab
    exact decide_eq_true rfl
  | false =>
    have hab : a ≠ b := of_decide_eq_false h
    exact decide_eq_false (fun h' => hab (Nat.add_right_cancel h'))

theorem isInvPair_lift (m : Nat) (a b : FGen) :
    isInvPair (a.lift m) (b.lift m) = isInvPair a b := by
  rcases a with ⟨sa, pa⟩
  rcases b with ⟨sb, pb⟩
  simp only [isInvPair, FGen.lift, nat_beq_add_right]

theorem isInvPair_inv_inv (a b : FGen) : isInvPair a.inv b.inv = isInvPair a b := by
  rcases a with ⟨sa, pa⟩
  rcases b with ⟨sb, pb⟩
  cases pa <;> cases pb <;> simp [isInvPair, FGen.inv]

/-! ### 0.2 Freely Reduced Thompson-$F$ Ropes (`FRope`) with Van der Waerden Group Laws -/

/-- Exact decidable free-reduction predicate: no adjacent inverse pairs `x_m · x_m⁻¹` or `x_m⁻¹ · x_m`. -/
def isReduced : List FGen → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (!isInvPair a b) && isReduced (b :: rest)

def wordChi : List FGen → ExpGrade
  | [] => gradeZero
  | g :: gs => gradeAdd g.chi (wordChi gs)

theorem wordChi_append (u v : List FGen) :
    wordChi (u ++ v) = gradeAdd (wordChi u) (wordChi v) := by
  induction u with
  | nil => simp [wordChi, gradeAdd_zero_left]
  | cons g gs ih => simp [wordChi, ih, gradeAdd_assoc]

theorem wordChi_reverse (w : List FGen) : wordChi w.reverse = wordChi w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, wordChi_append, ih]
    simp only [wordChi, gradeAdd_zero_right]
    exact gradeAdd_comm (wordChi gs) g.chi

theorem wordChi_map_inv (w : List FGen) :
    wordChi (w.map FGen.inv) = gradeNeg (wordChi w) := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, wordChi, FGen.chi_inv, ih, gradeNeg_add]

theorem wordChi_map_lift (m : Nat) (w : List FGen) :
    wordChi (w.map (FGen.lift m)) = gradeLift m (wordChi w) := by
  induction w with
  | nil => simp [wordChi, gradeLift_zero_grade]
  | cons g gs ih =>
    simp only [List.map_cons, wordChi, FGen.chi_lift, ih, gradeLift_add]

/-- Van der Waerden left-action of a single generator `g` on a reduced word. -/
def actList (g : FGen) : List FGen → List FGen
  | [] => [g]
  | h :: rest => if isInvPair g h then rest else g :: h :: rest

/-- Extend `actList` to arbitrary generator lists (functional composition order). -/
def evalList : List FGen → List FGen → List FGen
  | [], acc => acc
  | g :: gs, acc => actList g (evalList gs acc)

def invList (w : List FGen) : List FGen :=
  (w.map FGen.inv).reverse

theorem isReduced_tail {a : FGen} {w : List FGen} (h : isReduced (a :: w) = true) :
    isReduced w = true := by
  cases w with
  | nil => rfl
  | cons b rest =>
    simp only [isReduced, Bool.and_eq_true] at h
    exact h.2

theorem isReduced_cons_of_ne {a b : FGen} {rest : List FGen}
    (hne : isInvPair a b = false) (hr : isReduced (b :: rest) = true) :
    isReduced (a :: b :: rest) = true := by
  simp [isReduced, hne, hr]

theorem actList_preserves_reduced (g : FGen) {w : List FGen} (hw : isReduced w = true) :
    isReduced (actList g w) = true := by
  cases w with
  | nil => rfl
  | cons h rest =>
    simp only [actList]
    cases hp : isInvPair g h with
    | true =>
      simp only [↓reduceIte]
      exact isReduced_tail hw
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact isReduced_cons_of_ne hp hw

theorem actList_inv_cancel (g : FGen) {w : List FGen} (hw : isReduced w = true) :
    actList g (actList g.inv w) = w := by
  cases w with
  | nil =>
    simp [actList, isInvPair_self_inv]
  | cons h rest =>
    simp only [actList]
    cases hp : isInvPair g.inv h with
    | true =>
      simp only [↓reduceIte]
      have hEq : h = g := by
        have h1 := (isInvPair_iff g.inv h).mp hp
        rw [FGen.inv_inv] at h1
        exact h1
      subst hEq
      cases rest with
      | nil => rfl
      | cons k r' =>
        simp only [isReduced, Bool.and_eq_true, Bool.not_eq_true'] at hw
        simp [hw.1]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, isInvPair_self_inv]

theorem actList_self_inv_cancel (g : FGen) {w : List FGen} (hw : isReduced w = true) :
    actList g.inv (actList g w) = w := by
  have h := actList_inv_cancel g.inv hw
  rw [FGen.inv_inv] at h
  exact h

theorem wordChi_actList (g : FGen) (w : List FGen) :
    wordChi (actList g w) = gradeAdd g.chi (wordChi w) := by
  cases w with
  | nil => simp [actList, wordChi]
  | cons h rest =>
    simp only [actList]
    cases hp : isInvPair g h with
    | true =>
      simp only [↓reduceIte, wordChi]
      have hEq : h = g.inv := (isInvPair_iff g h).mp hp
      subst hEq
      rw [FGen.chi_inv, ← gradeAdd_assoc, gradeAdd_neg_right, gradeAdd_zero_left]
    | false =>
      simp [wordChi]

theorem evalList_preserves_reduced (u : List FGen) {acc : List FGen} (h : isReduced acc = true) :
    isReduced (evalList u acc) = true := by
  induction u with
  | nil => exact h
  | cons g gs ih => exact actList_preserves_reduced g ih

theorem evalList_append (u v acc : List FGen) :
    evalList (u ++ v) acc = evalList u (evalList v acc) := by
  induction u with
  | nil => rfl
  | cons g gs ih => simp [evalList, ih]

theorem evalList_reduced_nil {u : List FGen} (hu : isReduced u = true) :
    evalList u [] = u := by
  induction u with
  | nil => rfl
  | cons g gs ih =>
    cases gs with
    | nil => rfl
    | cons h rest =>
      simp only [isReduced, Bool.and_eq_true, Bool.not_eq_true'] at hu
      have hih := ih hu.2
      rw [evalList, hih]
      simp [actList, hu.1]

theorem evalList_actList (g : FGen) {x acc : List FGen}
    (hacc : isReduced acc = true) :
    evalList (actList g x) acc = actList g (evalList x acc) := by
  cases x with
  | nil => rfl
  | cons h rest =>
    change evalList (if isInvPair g h then rest else g :: h :: rest) acc =
      actList g (actList h (evalList rest acc))
    cases hp : isInvPair g h with
    | true =>
      simp only [↓reduceIte]
      have hEq : h = g.inv := (isInvPair_iff g h).mp hp
      subst hEq
      exact (actList_inv_cancel g (evalList_preserves_reduced rest hacc)).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rfl

theorem evalList_evalList (u : List FGen) {v w : List FGen}
    (hw : isReduced w = true) :
    evalList (evalList u v) w = evalList u (evalList v w) := by
  induction u with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalList]
    rw [evalList_actList g hw, ih]

theorem wordChi_evalList (u acc : List FGen) :
    wordChi (evalList u acc) = gradeAdd (wordChi u) (wordChi acc) := by
  induction u with
  | nil => simp [evalList, wordChi, gradeAdd_zero_left]
  | cons g gs ih =>
    simp only [evalList, wordChi, wordChi_actList, ih, gradeAdd_assoc]

theorem isReduced_map_inv (w : List FGen) (hw : isReduced w = true) :
    isReduced (w.map FGen.inv) = true := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b r' =>
      simp only [isReduced, Bool.and_eq_true, Bool.not_eq_true'] at hw
      simp only [List.map_cons, isReduced, isInvPair_inv_inv, hw.1, Bool.not_false, Bool.true_and]
      exact ih hw.2

theorem isReduced_append_singleton {w : List FGen} {x : FGen}
    (hw : isReduced w = true)
    (hlast : ∀ a, w.getLast? = some a → isInvPair a x = false) :
    isReduced (w ++ [x]) = true := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha : isInvPair a x = false := hlast a rfl
      simp [isReduced, ha]
    | cons b r' =>
      simp only [isReduced, Bool.and_eq_true] at hw
      simp only [List.cons_append, isReduced, hw.1, Bool.true_and]
      exact ih hw.2 (fun z hz => hlast z (by simpa [List.getLast?] using hz))

private theorem getLast?_append_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).getLast? = some x := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b r' =>
      simpa [List.getLast?] using ih

theorem isReduced_reverse (w : List FGen) (hw : isReduced w = true) :
    isReduced w.reverse = true := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rw [List.reverse_cons]
    apply isReduced_append_singleton (ih (isReduced_tail hw))
    intro b hb
    cases rest with
    | nil => simp at hb
    | cons c r' =>
      rw [List.reverse_cons, getLast?_append_singleton] at hb
      cases hb
      simp only [isReduced, Bool.and_eq_true, Bool.not_eq_true'] at hw
      rw [isInvPair_symm]
      exact hw.1

theorem isReduced_map_lift (m : Nat) (w : List FGen) (hw : isReduced w = true) :
    isReduced (w.map (FGen.lift m)) = true := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b r' =>
      simp only [isReduced, Bool.and_eq_true, Bool.not_eq_true'] at hw
      simp only [List.map_cons, isReduced, isInvPair_lift, hw.1, Bool.not_false, Bool.true_and]
      exact ih hw.2

theorem actList_map_lift (m : Nat) (g : FGen) (w : List FGen) :
    actList (g.lift m) (w.map (FGen.lift m)) = (actList g w).map (FGen.lift m) := by
  cases w with
  | nil => rfl
  | cons h rest =>
    simp only [List.map_cons, actList, isInvPair_lift]
    cases isInvPair g h <;> rfl

theorem evalList_map_lift (m : Nat) (u acc : List FGen) :
    evalList (u.map (FGen.lift m)) (acc.map (FGen.lift m)) =
      (evalList u acc).map (FGen.lift m) := by
  induction u with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalList, ih, actList_map_lift]

theorem invList_preserves_reduced {w : List FGen} (hw : isReduced w = true) :
    isReduced (invList w) = true :=
  isReduced_reverse _ (isReduced_map_inv w hw)

theorem invList_invList (w : List FGen) : invList (invList w) = w := by
  unfold invList
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  induction w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, Function.comp_apply, FGen.inv_inv]
    exact congrArg (List.cons g) ih

theorem invList_map_lift (m : Nat) (w : List FGen) :
    invList (w.map (FGen.lift m)) = (invList w).map (FGen.lift m) := by
  unfold invList
  rw [List.map_reverse, List.map_map, List.map_map]
  rfl

theorem evalList_cancel_right (w : List FGen) :
    ∀ acc, isReduced acc = true → evalList (w ++ invList w) acc = acc := by
  induction w with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hacc
    have hinv : invList (g :: gs) = invList gs ++ [g.inv] := by simp [invList]
    rw [List.cons_append, hinv, ← List.append_assoc, evalList, evalList_append]
    rw [ih (evalList [g.inv] acc) (evalList_preserves_reduced [g.inv] hacc)]
    exact actList_inv_cancel g hacc

theorem evalList_cancel_left (w : List FGen) (acc : List FGen) (hacc : isReduced acc = true) :
    evalList (invList w ++ w) acc = acc := by
  have h := evalList_cancel_right (invList w) acc hacc
  rw [invList_invList] at h
  exact h

theorem evalList_self_invList {w : List FGen} (hw : isReduced w = true) :
    evalList w (invList w) = [] := by
  have h := evalList_cancel_right w [] rfl
  rw [evalList_append, evalList_reduced_nil (invList_preserves_reduced hw)] at h
  exact h

theorem evalList_invList_self {w : List FGen} (hw : isReduced w = true) :
    evalList (invList w) w = [] := by
  have h := evalList_cancel_left w [] rfl
  rw [evalList_append, evalList_reduced_nil hw] at h
  exact h

theorem isReduced_posWord (p : FPosWord) :
    isReduced (p.map (fun m => { slot := m, isPos := true })) = true := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b r' =>
      have hpair : isInvPair { slot := a, isPos := true } { slot := b, isPos := true } = false := by
        simp [isInvPair]
      simp only [List.map_cons, isReduced, hpair, Bool.not_false, Bool.true_and]
      exact ih

/-- **Freely Reduced Pure-$F$ Bookkeeping Rope (`FRope`)**:
    canonical element of the group generated by Pure-$F^+$ (`x_m`) and its inverses (`D_m = x_m⁻¹`),
    satisfying EXACT strict group laws via the Van der Waerden reduction action. -/
structure FRope where
  word    : List FGen
  reduced : isReduced word = true
  deriving Repr

theorem FRope.ext {u v : FRope} (h : u.word = v.word) : u = v := by
  rcases u with ⟨wu, hu⟩
  rcases v with ⟨wv, hv⟩
  subst h
  rfl

instance : DecidableEq FRope := fun a b =>
  match decEq a.word b.word with
  | isTrue h  => isTrue (FRope.ext h)
  | isFalse h => isFalse (fun heq => h (congrArg FRope.word heq))

def FRope.one : FRope :=
  ⟨[], rfl⟩

def FRope.gen (slot : Nat) (isPos : Bool) : FRope :=
  ⟨[{ slot := slot, isPos := isPos }], rfl⟩

/-- Box-entry generator `x_0` (`χ = (+1, +1)`). -/
def FRope.enter0 : FRope := FRope.gen 0 true

/-- Beta-dereliction / box-exit generator `D_0 = x_0⁻¹` (`χ = (-1, -1)`). -/
def FRope.exit0 : FRope := FRope.gen 0 false

/-- Canonical embedding of the Pure-$F^+$ positive monoid `FPosWord` into `FRope`. -/
def FRope.ofPos (p : FPosWord) : FRope :=
  ⟨p.map (fun m => { slot := m, isPos := true }), isReduced_posWord p⟩

/-- Predicate identifying ropes in the Pure-$F^+$ positive submonoid (opening-only wires). -/
def FRope.IsPureFPos (r : FRope) : Prop :=
  ∀ g ∈ r.word, g.isPos = true

def FRope.mul (u v : FRope) : FRope :=
  ⟨evalList u.word v.word, evalList_preserves_reduced u.word v.reduced⟩

def FRope.inv (u : FRope) : FRope :=
  ⟨invList u.word, invList_preserves_reduced u.reduced⟩

def FRope.lift (m : Nat) (u : FRope) : FRope :=
  ⟨u.word.map (FGen.lift m), isReduced_map_lift m u.word u.reduced⟩

def FRope.chi (u : FRope) : ExpGrade :=
  wordChi u.word

/-- Untyped group commutator `[u, v] := u · v · u⁻¹ · v⁻¹`. -/
def FRope.comm (u v : FRope) : FRope :=
  FRope.mul u (FRope.mul v (FRope.mul u.inv v.inv))

/-- Untyped self-square `u² := u · u`. -/
def FRope.sq (u : FRope) : FRope :=
  FRope.mul u u

theorem FRope.mul_assoc (u v w : FRope) :
    FRope.mul (FRope.mul u v) w = FRope.mul u (FRope.mul v w) :=
  FRope.ext (evalList_evalList u.word w.reduced)

theorem FRope.one_mul (u : FRope) : FRope.mul FRope.one u = u :=
  FRope.ext rfl

theorem FRope.mul_one (u : FRope) : FRope.mul u FRope.one = u :=
  FRope.ext (evalList_reduced_nil u.reduced)

theorem FRope.mul_inv_self (u : FRope) : FRope.mul u u.inv = FRope.one :=
  FRope.ext (evalList_self_invList u.reduced)

theorem FRope.inv_mul_self (u : FRope) : FRope.mul u.inv u = FRope.one :=
  FRope.ext (evalList_invList_self u.reduced)

theorem FRope.inv_inv (u : FRope) : u.inv.inv = u :=
  FRope.ext (invList_invList u.word)

theorem FRope.inv_one : FRope.one.inv = FRope.one :=
  FRope.ext rfl

theorem FRope.inv_mul (u v : FRope) :
    (FRope.mul u v).inv = FRope.mul v.inv u.inv := by
  have hL : FRope.mul (FRope.mul v.inv u.inv) (FRope.mul u v) = FRope.one := by
    rw [FRope.mul_assoc, ← FRope.mul_assoc u.inv u v, FRope.inv_mul_self, FRope.one_mul,
        FRope.inv_mul_self]
  calc
    (FRope.mul u v).inv
        = FRope.mul FRope.one (FRope.mul u v).inv := (FRope.one_mul _).symm
    _   = FRope.mul (FRope.mul (FRope.mul v.inv u.inv) (FRope.mul u v)) (FRope.mul u v).inv := by
          rw [hL]
    _   = FRope.mul (FRope.mul v.inv u.inv) (FRope.mul (FRope.mul u v) (FRope.mul u v).inv) :=
          FRope.mul_assoc _ _ _
    _   = FRope.mul (FRope.mul v.inv u.inv) FRope.one := by rw [FRope.mul_inv_self]
    _   = FRope.mul v.inv u.inv := FRope.mul_one _

theorem FRope.lift_zero (u : FRope) : u.lift 0 = u := by
  apply FRope.ext
  change u.word.map (FGen.lift 0) = u.word
  induction u.word with
  | nil => rfl
  | cons g gs ih => simp [FGen.lift_zero, ih]

theorem FRope.lift_add (m1 m2 : Nat) (u : FRope) :
    (u.lift m2).lift m1 = u.lift (m1 + m2) := by
  apply FRope.ext
  change (u.word.map (FGen.lift m2)).map (FGen.lift m1) = u.word.map (FGen.lift (m1 + m2))
  rw [List.map_map]
  induction u.word with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, Function.comp_apply, FGen.lift_add]
    exact congrArg (List.cons _) ih

theorem FRope.lift_one (m : Nat) : FRope.one.lift m = FRope.one :=
  FRope.ext rfl

theorem FRope.lift_mul (m : Nat) (u v : FRope) :
    (FRope.mul u v).lift m = FRope.mul (u.lift m) (v.lift m) :=
  FRope.ext (evalList_map_lift m u.word v.word).symm

theorem FRope.lift_inv (m : Nat) (u : FRope) :
    u.inv.lift m = (u.lift m).inv :=
  FRope.ext (invList_map_lift m u.word).symm

theorem FRope.chi_one : FRope.one.chi = gradeZero := rfl

theorem FRope.chi_enter0 : FRope.enter0.chi = (1, 1) := rfl

theorem FRope.chi_exit0 : FRope.exit0.chi = (-1, -1) := rfl

theorem FRope.chi_mul (u v : FRope) :
    (FRope.mul u v).chi = gradeAdd u.chi v.chi :=
  wordChi_evalList u.word v.word

theorem FRope.chi_inv (u : FRope) :
    u.inv.chi = gradeNeg u.chi := by
  unfold FRope.chi FRope.inv invList
  rw [wordChi_reverse, wordChi_map_inv]

theorem FRope.chi_lift (m : Nat) (u : FRope) :
    (u.lift m).chi = gradeLift m u.chi :=
  wordChi_map_lift m u.word

theorem FRope.chi_comm (u v : FRope) : (FRope.comm u v).chi = gradeZero := by
  unfold FRope.comm
  rw [FRope.chi_mul, FRope.chi_mul, FRope.chi_mul, FRope.chi_inv, FRope.chi_inv]
  rcases u.chi with ⟨a1, b1⟩
  rcases v.chi with ⟨a2, b2⟩
  simp only [gradeAdd, gradeNeg, gradeZero, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

theorem FRope.ofPos_isPureFPos (p : FPosWord) : (FRope.ofPos p).IsPureFPos := by
  intro g hg
  simp only [FRope.ofPos, List.mem_map] at hg
  rcases hg with ⟨m, _, rfl⟩
  rfl

theorem FRope.ofPos_mul (p q : FPosWord) :
    FRope.mul (FRope.ofPos p) (FRope.ofPos q) = FRope.ofPos (p ++ q) := by
  apply FRope.ext
  change evalList (p.map _) (q.map _) = (p ++ q).map _
  rw [List.map_append]
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.cons_append, evalList, ih]
    cases h : rest.map (fun m => ({ slot := m, isPos := true } : FGen)) ++
              q.map (fun m => ({ slot := m, isPos := true } : FGen)) with
    | nil => rfl
    | cons b bs =>
      have hb : b.isPos = true := by
        have hmem : b ∈ rest.map (fun m => ({ slot := m, isPos := true } : FGen)) ++
                        q.map (fun m => ({ slot := m, isPos := true } : FGen)) := by
          rw [h]; exact List.Mem.head bs
        simp only [List.mem_append, List.mem_map] at hmem
        rcases hmem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      simp [actList, isInvPair, hb]

theorem FRope.ofPos_injective {p q : FPosWord} (h : FRope.ofPos p = FRope.ofPos q) : p = q := by
  have hw := congrArg FRope.word h
  change p.map (fun m => ({ slot := m, isPos := true } : FGen)) =
         q.map (fun m => ({ slot := m, isPos := true } : FGen)) at hw
  clear h
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hw
  | cons a rest ih =>
    cases q with
    | nil => simp at hw
    | cons b rest' =>
      simp only [List.map_cons, List.cons.injEq, FGen.mk.injEq, and_true] at hw
      rw [hw.1, ih hw.2]

/-! ### 0.3 Exact Thompson-$F$ Congruence (`ThompsonEquiv`) & Faithful Action on `Z[1/2]` -/

/-- Exact Thompson-$F$ group congruence generated by `x_{j+1} · x_i ≡ x_i · x_j` for all `i < j`
    (in functional composition order: `x_i⁻¹ · x_{j+1} · x_i = x_j`). -/
inductive ThompsonEquiv : FRope → FRope → Prop where
  | rel (i j : Nat) (hij : i < j) :
      ThompsonEquiv
        (FRope.mul (FRope.gen (j + 1) true) (FRope.gen i true))
        (FRope.mul (FRope.gen i true) (FRope.gen j true))
  | refl (u : FRope) : ThompsonEquiv u u
  | symm {u v : FRope} : ThompsonEquiv u v → ThompsonEquiv v u
  | trans {u v w : FRope} : ThompsonEquiv u v → ThompsonEquiv v w → ThompsonEquiv u w
  | mulCong {u1 u2 v1 v2 : FRope} :
      ThompsonEquiv u1 u2 → ThompsonEquiv v1 v2 →
      ThompsonEquiv (FRope.mul u1 v1) (FRope.mul u2 v2)
  | invCong {u v : FRope} : ThompsonEquiv u v → ThompsonEquiv u.inv v.inv

theorem theorem_thompsonEquiv_preserves_chi {u v : FRope} (h : ThompsonEquiv u v) :
    u.chi = v.chi := by
  induction h with
  | rel i j hij =>
    rw [FRope.chi_mul, FRope.chi_mul]
    cases j with
    | zero => omega
    | succ k =>
      have hgj : (FRope.gen (k + 1) true).chi = (0, 1) := rfl
      have hgj1 : (FRope.gen (k + 2) true).chi = (0, 1) := rfl
      rw [hgj1, hgj, gradeAdd_comm]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | mulCong _ _ ih1 ih2 => rw [FRope.chi_mul, FRope.chi_mul, ih1, ih2]
  | invCong _ ih => rw [FRope.chi_inv, FRope.chi_inv, ih]

theorem thompsonEquiv_lift (m : Nat) {u v : FRope} (h : ThompsonEquiv u v) :
    ThompsonEquiv (u.lift m) (v.lift m) := by
  induction h with
  | rel i j hij =>
    rw [FRope.lift_mul, FRope.lift_mul]
    have hge : i + m < j + m := by omega
    have heq : j + 1 + m = (j + m) + 1 := by omega
    have hrel := ThompsonEquiv.rel (i + m) (j + m) hge
    have h1 : (FRope.gen (j + 1) true).lift m = FRope.gen ((j + m) + 1) true := by
      apply FRope.ext; simp [FRope.gen, FRope.lift, FGen.lift, heq]
    have h2 : (FRope.gen i true).lift m = FRope.gen (i + m) true := by
      apply FRope.ext; simp [FRope.gen, FRope.lift, FGen.lift]
    have h3 : (FRope.gen j true).lift m = FRope.gen (j + m) true := by
      apply FRope.ext; simp [FRope.gen, FRope.lift, FGen.lift]
    rw [h1, h2, h3]
    exact hrel
  | refl u => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | mulCong _ _ ih1 ih2 =>
    rw [FRope.lift_mul, FRope.lift_mul]
    exact .mulCong ih1 ih2
  | invCong _ ih =>
    rw [FRope.lift_inv, FRope.lift_inv]
    exact .invCong ih

/-- Exact dyadic rational `p / 2^k ∈ ℤ[1/2]` for faithful Thompson-$F$ semantics. -/
structure Dyadic where
  p : Int
  k : Nat
  deriving Repr, DecidableEq

def dyadicScale (k : Nat) : Int := ((2 ^ k : Nat) : Int)

theorem dyadicScale_pos (k : Nat) : 0 < dyadicScale k := by
  unfold dyadicScale
  have h : 0 < 2 ^ k := by
    induction k with
    | zero => simp
    | succ m ih => rw [Nat.pow_succ]; omega
  omega

theorem dyadicScale_succ (k : Nat) : dyadicScale (k + 1) = 2 * dyadicScale k := by
  unfold dyadicScale
  rw [Nat.pow_succ]
  omega

/-- Exact rational equality on `Dyadic`: `p1 / 2^k1 = p2 / 2^k2`. -/
def dyadicEq (d1 d2 : Dyadic) : Prop :=
  d1.p * dyadicScale d2.k = d2.p * dyadicScale d1.k

theorem dyadicEq_refl (d : Dyadic) : dyadicEq d d := rfl

theorem dyadicEq_symm {d1 d2 : Dyadic} (h : dyadicEq d1 d2) : dyadicEq d2 d1 := h.symm

theorem dyadicEq_trans {d1 d2 d3 : Dyadic} (h12 : dyadicEq d1 d2) (h23 : dyadicEq d2 d3) :
    dyadicEq d1 d3 := by
  unfold dyadicEq at h12 h23 ⊢
  have hs2 : dyadicScale d2.k ≠ 0 := by have := dyadicScale_pos d2.k; omega
  have hmul : (d1.p * dyadicScale d3.k) * dyadicScale d2.k =
      (d3.p * dyadicScale d1.k) * dyadicScale d2.k := by
    calc
      (d1.p * dyadicScale d3.k) * dyadicScale d2.k
          = (d1.p * dyadicScale d2.k) * dyadicScale d3.k := by
            rw [Int.mul_assoc, Int.mul_comm (dyadicScale d3.k), ← Int.mul_assoc]
      _   = (d2.p * dyadicScale d1.k) * dyadicScale d3.k := by rw [h12]
      _   = (d2.p * dyadicScale d3.k) * dyadicScale d1.k := by
            rw [Int.mul_assoc, Int.mul_comm (dyadicScale d1.k), ← Int.mul_assoc]
      _   = (d3.p * dyadicScale d2.k) * dyadicScale d1.k := by rw [h23]
      _   = (d3.p * dyadicScale d1.k) * dyadicScale d2.k := by
            rw [Int.mul_assoc, Int.mul_comm (dyadicScale d2.k), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hs2 hmul

private theorem int_le_iff_mul_pos {a b s : Int} (hs : 0 < s) : a ≤ b ↔ a * s ≤ b * s := by
  constructor
  · intro h
    have hdiff : 0 ≤ (b - a) * s := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hdiff
    omega
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have hgt : 0 < (a - b) * s := Int.mul_pos (by omega) hs
      rw [Int.sub_mul] at hgt
      omega

private theorem dyadicEq_le_iff {d1 d2 : Dyadic} (h : dyadicEq d1 d2) (c : Int) :
    d1.p ≤ c * dyadicScale d1.k ↔ d2.p ≤ c * dyadicScale d2.k := by
  have hs1 := dyadicScale_pos d1.k
  have hs2 := dyadicScale_pos d2.k
  have h1 : d1.p ≤ c * dyadicScale d1.k ↔ d1.p * dyadicScale d2.k ≤ (c * dyadicScale d1.k) * dyadicScale d2.k :=
    int_le_iff_mul_pos hs2
  have h2 : d2.p ≤ c * dyadicScale d2.k ↔ d2.p * dyadicScale d1.k ≤ (c * dyadicScale d2.k) * dyadicScale d1.k :=
    int_le_iff_mul_pos hs1
  have hr : (c * dyadicScale d1.k) * dyadicScale d2.k = (c * dyadicScale d2.k) * dyadicScale d1.k := by
    rw [Int.mul_assoc, Int.mul_comm (dyadicScale d1.k), ← Int.mul_assoc]
  rw [h1, h2, h, hr]

/-- Exact piecewise-linear Thompson-$F$ generator action on `Dyadic` (`ℤ[1/2]`):
    - `x_n(t)` fixes `t ≤ n`, maps `[n, n+1] ↦ [n, n+2]` via `2t - n`, and shifts `t ≥ n+1` by `+1`.
    - `D_n(t) = x_n⁻¹(t)` is its exact two-sided inverse. -/
def dyadicGen (g : FGen) (d : Dyadic) : Dyadic :=
  let M : Int := dyadicScale d.k
  let n : Int := (g.slot : Int)
  if g.isPos then
    if d.p ≤ n * M then d
    else if d.p ≤ (n + 1) * M then { p := 2 * d.p - n * M, k := d.k }
    else { p := d.p + M, k := d.k }
  else
    if d.p ≤ n * M then d
    else if d.p ≤ (n + 2) * M then { p := d.p + n * M, k := d.k + 1 }
    else { p := d.p - M, k := d.k }

def dyadicEvalList : List FGen → Dyadic → Dyadic
  | [], d => d
  | g :: gs, d => dyadicGen g (dyadicEvalList gs d)

def dyadicEval (r : FRope) (d : Dyadic) : Dyadic :=
  dyadicEvalList r.word d

theorem dyadicGen_congr (g : FGen) {d1 d2 : Dyadic} (h : dyadicEq d1 d2) :
    dyadicEq (dyadicGen g d1) (dyadicGen g d2) := by
  have hn := dyadicEq_le_iff h (g.slot : Int)
  have hn1 := dyadicEq_le_iff h ((g.slot : Int) + 1)
  have hn2 := dyadicEq_le_iff h ((g.slot : Int) + 2)
  unfold dyadicGen
  cases g.isPos with
  | true =>
    simp only [↓reduceIte]
    by_cases c1 : d1.p ≤ (g.slot : Int) * dyadicScale d1.k
    · have c1' : d2.p ≤ (g.slot : Int) * dyadicScale d2.k := hn.mp c1
      simp only [c1, c1', ↓reduceIte]; exact h
    · have c1' : ¬ d2.p ≤ (g.slot : Int) * dyadicScale d2.k := fun x => c1 (hn.mpr x)
      simp only [c1, c1', ↓reduceIte]
      by_cases c2 : d1.p ≤ ((g.slot : Int) + 1) * dyadicScale d1.k
      · have c2' : d2.p ≤ ((g.slot : Int) + 1) * dyadicScale d2.k := hn1.mp c2
        simp only [c2, c2', ↓reduceIte, dyadicEq]
        rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc, h, Int.mul_assoc (g.slot : Int),
            Int.mul_comm (dyadicScale d1.k), ← Int.mul_assoc (g.slot : Int), ← Int.mul_assoc]
      · have c2' : ¬ d2.p ≤ ((g.slot : Int) + 1) * dyadicScale d2.k := fun x => c2 (hn1.mpr x)
        simp only [c2, c2', ↓reduceIte, dyadicEq]
        rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (dyadicScale d1.k)]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : d1.p ≤ (g.slot : Int) * dyadicScale d1.k
    · have c1' : d2.p ≤ (g.slot : Int) * dyadicScale d2.k := hn.mp c1
      simp only [c1, c1', ↓reduceIte]; exact h
    · have c1' : ¬ d2.p ≤ (g.slot : Int) * dyadicScale d2.k := fun x => c1 (hn.mpr x)
      simp only [c1, c1', ↓reduceIte]
      by_cases c2 : d1.p ≤ ((g.slot : Int) + 2) * dyadicScale d1.k
      · have c2' : d2.p ≤ ((g.slot : Int) + 2) * dyadicScale d2.k := hn2.mp c2
        simp only [c2, c2', ↓reduceIte, dyadicEq, dyadicScale_succ]
        have hcomm : dyadicScale d1.k * (2 * dyadicScale d2.k) =
            dyadicScale d2.k * (2 * dyadicScale d1.k) := by
          rw [← Int.mul_assoc, Int.mul_comm (dyadicScale d1.k) 2, Int.mul_assoc,
              Int.mul_comm (dyadicScale d1.k), ← Int.mul_assoc,
              Int.mul_comm 2 (dyadicScale d2.k), Int.mul_assoc]
        have hp : d1.p * (2 * dyadicScale d2.k) = d2.p * (2 * dyadicScale d1.k) := by
          calc
            d1.p * (2 * dyadicScale d2.k) = 2 * (d1.p * dyadicScale d2.k) := by
              rw [← Int.mul_assoc, Int.mul_comm d1.p 2, Int.mul_assoc]
            _ = 2 * (d2.p * dyadicScale d1.k) := by rw [h]
            _ = d2.p * (2 * dyadicScale d1.k) := by
              rw [← Int.mul_assoc, Int.mul_comm 2 d2.p, Int.mul_assoc]
        rw [Int.add_mul, Int.add_mul, hp, Int.mul_assoc (g.slot : Int), hcomm,
            ← Int.mul_assoc (g.slot : Int)]
      · have c2' : ¬ d2.p ≤ ((g.slot : Int) + 2) * dyadicScale d2.k := fun x => c2 (hn2.mpr x)
        simp only [c2, c2', ↓reduceIte, dyadicEq]
        rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (dyadicScale d1.k)]

theorem dyadicGen_inv_cancel (g : FGen) (d : Dyadic) :
    dyadicEq (dyadicGen g (dyadicGen g.inv d)) d := by
  have hM := dyadicScale_pos d.k
  rcases g with ⟨s, p⟩
  cases p with
  | true =>
    unfold FGen.inv dyadicGen
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : d.p ≤ (s : Int) * dyadicScale d.k
    · simp only [c1, ↓reduceIte]; exact dyadicEq_refl d
    · simp only [c1, ↓reduceIte]
      by_cases c2 : d.p ≤ ((s : Int) + 2) * dyadicScale d.k
      · simp only [c2, ↓reduceIte, dyadicScale_succ]
        have hb1 : ¬ (d.p + (s : Int) * dyadicScale d.k ≤ (s : Int) * (2 * dyadicScale d.k)) := by
          have : (s : Int) * (2 * dyadicScale d.k) = (s : Int) * dyadicScale d.k + (s : Int) * dyadicScale d.k := by
            rw [Int.two_mul, Int.mul_add]
          omega
        have hb2 : d.p + (s : Int) * dyadicScale d.k ≤ ((s : Int) + 1) * (2 * dyadicScale d.k) := by
          have h1 : ((s : Int) + 1) * (2 * dyadicScale d.k) =
              ((s : Int) + 2) * dyadicScale d.k + (s : Int) * dyadicScale d.k := by
            rw [Int.add_mul, Int.one_mul, Int.two_mul, Int.mul_add, Int.add_mul]
            omega
          omega
        simp only [hb1, hb2, ↓reduceIte, dyadicEq, dyadicScale_succ]
        have hlin : 2 * (d.p + (s : Int) * dyadicScale d.k) - (s : Int) * (2 * dyadicScale d.k) = 2 * d.p := by
          rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm 2 (s : Int), Int.mul_assoc]
          omega
        rw [hlin, ← Int.mul_assoc, Int.mul_comm 2 d.p, Int.mul_assoc]
      · simp only [c2, ↓reduceIte]
        have hb1 : ¬ (d.p - dyadicScale d.k ≤ (s : Int) * dyadicScale d.k) := by
          have h1 : ((s : Int) + 2) * dyadicScale d.k = (s : Int) * dyadicScale d.k + 2 * dyadicScale d.k := by
            rw [Int.add_mul]
          omega
        have hb2 : ¬ (d.p - dyadicScale d.k ≤ ((s : Int) + 1) * dyadicScale d.k) := by
          have h1 : ((s : Int) + 2) * dyadicScale d.k = ((s : Int) + 1) * dyadicScale d.k + dyadicScale d.k := by
            rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega
          omega
        simp only [hb1, hb2, ↓reduceIte, dyadicEq]
        have : d.p - dyadicScale d.k + dyadicScale d.k = d.p := by omega
        rw [this]
  | false =>
    unfold FGen.inv dyadicGen
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : d.p ≤ (s : Int) * dyadicScale d.k
    · simp only [c1, ↓reduceIte]; exact dyadicEq_refl d
    · simp only [c1, ↓reduceIte]
      by_cases c2 : d.p ≤ ((s : Int) + 1) * dyadicScale d.k
      · simp only [c2, ↓reduceIte]
        have hb1 : ¬ (2 * d.p - (s : Int) * dyadicScale d.k ≤ (s : Int) * dyadicScale d.k) := by omega
        have hb2 : 2 * d.p - (s : Int) * dyadicScale d.k ≤ ((s : Int) + 2) * dyadicScale d.k := by
          have h1 : ((s : Int) + 1) * dyadicScale d.k = (s : Int) * dyadicScale d.k + dyadicScale d.k := by
            rw [Int.add_mul, Int.one_mul]
          have h2 : ((s : Int) + 2) * dyadicScale d.k = (s : Int) * dyadicScale d.k + 2 * dyadicScale d.k := by
            rw [Int.add_mul]
          omega
        simp only [hb1, hb2, ↓reduceIte, dyadicEq, dyadicScale_succ]
        have hlin : 2 * d.p - (s : Int) * dyadicScale d.k + (s : Int) * dyadicScale d.k = 2 * d.p := by omega
        rw [hlin, ← Int.mul_assoc, Int.mul_comm 2 d.p, Int.mul_assoc]
      · simp only [c2, ↓reduceIte]
        have hb1 : ¬ (d.p + dyadicScale d.k ≤ (s : Int) * dyadicScale d.k) := by
          have h1 : ((s : Int) + 1) * dyadicScale d.k = (s : Int) * dyadicScale d.k + dyadicScale d.k := by
            rw [Int.add_mul, Int.one_mul]
          omega
        have hb2 : ¬ (d.p + dyadicScale d.k ≤ ((s : Int) + 2) * dyadicScale d.k) := by
          have h1 : ((s : Int) + 2) * dyadicScale d.k = ((s : Int) + 1) * dyadicScale d.k + dyadicScale d.k := by
            rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega
          omega
        simp only [hb1, hb2, ↓reduceIte, dyadicEq]
        have : d.p + dyadicScale d.k - dyadicScale d.k = d.p := by omega
        rw [this]

theorem dyadicEvalList_congr (u : List FGen) {d1 d2 : Dyadic} (h : dyadicEq d1 d2) :
    dyadicEq (dyadicEvalList u d1) (dyadicEvalList u d2) := by
  induction u with
  | nil => exact h
  | cons g gs ih => exact dyadicGen_congr g ih

theorem dyadicEvalList_actList (g : FGen) (w : List FGen) (d : Dyadic) :
    dyadicEq (dyadicEvalList (actList g w) d) (dyadicGen g (dyadicEvalList w d)) := by
  cases w with
  | nil => exact dyadicEq_refl _
  | cons h rest =>
    simp only [actList]
    cases hp : isInvPair g h with
    | true =>
      simp only [↓reduceIte, dyadicEvalList]
      have hEq : h = g.inv := (isInvPair_iff g h).mp hp
      subst hEq
      exact dyadicEq_symm (dyadicGen_inv_cancel g (dyadicEvalList rest d))
    | false =>
      exact dyadicEq_refl _

theorem dyadicEvalList_evalList (u v : List FGen) (d : Dyadic) :
    dyadicEq (dyadicEvalList (evalList u v) d) (dyadicEvalList u (dyadicEvalList v d)) := by
  induction u with
  | nil => exact dyadicEq_refl _
  | cons g gs ih =>
    simp only [evalList, dyadicEvalList]
    exact dyadicEq_trans (dyadicEvalList_actList g _ d) (dyadicGen_congr g ih)

theorem dyadicEval_mul (u v : FRope) (d : Dyadic) :
    dyadicEq (dyadicEval (FRope.mul u v) d) (dyadicEval u (dyadicEval v d)) :=
  dyadicEvalList_evalList u.word v.word d

theorem dyadicEval_inv_cancel (u : FRope) (d : Dyadic) :
    dyadicEq (dyadicEval u (dyadicEval u.inv d)) d := by
  have h1 := dyadicEval_mul u u.inv d
  rw [FRope.mul_inv_self] at h1
  exact dyadicEq_symm h1

theorem dyadicEval_inv_congr {u v : FRope}
    (h : ∀ d, dyadicEq (dyadicEval u d) (dyadicEval v d)) (d : Dyadic) :
    dyadicEq (dyadicEval u.inv d) (dyadicEval v.inv d) := by
  have h1 := dyadicEval_inv_cancel u.inv d
  rw [FRope.inv_inv] at h1
  have h2 := dyadicEval_mul v.inv u (dyadicEval u.inv d)
  have h3 : dyadicEq (dyadicEval v.inv (dyadicEval u (dyadicEval u.inv d))) (dyadicEval v.inv d) :=
    dyadicEvalList_congr v.inv.word (dyadicEval_inv_cancel u d)
  have h4 : dyadicEq (dyadicEval v.inv (dyadicEval u (dyadicEval u.inv d)))
      (dyadicEval v.inv (dyadicEval v (dyadicEval u.inv d))) :=
    dyadicEvalList_congr v.inv.word (h (dyadicEval u.inv d))
  have h5 : dyadicEq (dyadicEval v.inv (dyadicEval v (dyadicEval u.inv d))) (dyadicEval u.inv d) := by
    have hm := dyadicEval_mul v.inv v (dyadicEval u.inv d)
    rw [FRope.inv_mul_self] at hm
    exact dyadicEq_symm hm
  exact dyadicEq_trans (dyadicEq_symm h5) (dyadicEq_trans (dyadicEq_symm h4) h3)

/-- Exact Thompson-$F$ relation `x_{j+1} (x_i d) = x_i (x_j d)` for `i < j` on `Dyadic`! -/
theorem dyadicGen_thompson_rel (i j : Nat) (hij : i < j) (d : Dyadic) :
    dyadicGen { slot := j + 1, isPos := true } (dyadicGen { slot := i, isPos := true } d) =
    dyadicGen { slot := i, isPos := true } (dyadicGen { slot := j, isPos := true } d) := by
  have hM := dyadicScale_pos d.k
  have hM_ge1 : 1 ≤ dyadicScale d.k := by omega
  have hij_le : (i : Int) + 1 ≤ (j : Int) := by omega
  have h_i_lt_j : (i : Int) * dyadicScale d.k < (j : Int) * dyadicScale d.k := by
    have hdiff : 0 < ((j : Int) - (i : Int)) * dyadicScale d.k := Int.mul_pos (by omega) hM
    rw [Int.sub_mul] at hdiff; omega
  have h_i1_le_j : ((i : Int) + 1) * dyadicScale d.k ≤ (j : Int) * dyadicScale d.k := by
    have hdiff : 0 ≤ ((j : Int) - ((i : Int) + 1)) * dyadicScale d.k := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hdiff; omega
  have h_j_eq : ((j + 1 : Nat) : Int) * dyadicScale d.k = (j : Int) * dyadicScale d.k + dyadicScale d.k := by
    have : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
  have h_j2_eq : (((j + 1 : Nat) : Int) + 1) * dyadicScale d.k =
      ((j : Int) + 1) * dyadicScale d.k + dyadicScale d.k := by
    have : (((j + 1 : Nat) : Int) + 1) = ((j : Int) + 1) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
  have h_i1_eq : ((i : Int) + 1) * dyadicScale d.k = (i : Int) * dyadicScale d.k + dyadicScale d.k := by
    rw [Int.add_mul, Int.one_mul]
  have h_j1_eq : ((j : Int) + 1) * dyadicScale d.k = (j : Int) * dyadicScale d.k + dyadicScale d.k := by
    rw [Int.add_mul, Int.one_mul]
  unfold dyadicGen
  simp only [↓reduceIte]
  by_cases c1 : d.p ≤ (i : Int) * dyadicScale d.k
  · have cj : d.p ≤ (j : Int) * dyadicScale d.k := by omega
    have cj1 : d.p ≤ ((j + 1 : Nat) : Int) * dyadicScale d.k := by omega
    simp only [c1, cj, cj1, ↓reduceIte]
  · by_cases c2 : d.p ≤ ((i : Int) + 1) * dyadicScale d.k
    · have cj : d.p ≤ (j : Int) * dyadicScale d.k := by omega
      have h2p : 2 * d.p - (i : Int) * dyadicScale d.k ≤ ((j + 1 : Nat) : Int) * dyadicScale d.k := by omega
      simp only [c1, c2, cj, h2p, ↓reduceIte]
    · by_cases c3 : d.p ≤ (j : Int) * dyadicScale d.k
      · have hpM : d.p + dyadicScale d.k ≤ ((j + 1 : Nat) : Int) * dyadicScale d.k := by omega
        simp only [c1, c2, c3, hpM, ↓reduceIte]
      · by_cases c4 : d.p ≤ ((j : Int) + 1) * dyadicScale d.k
        · have hb1 : ¬ (d.p + dyadicScale d.k ≤ ((j + 1 : Nat) : Int) * dyadicScale d.k) := by omega
          have hb2 : d.p + dyadicScale d.k ≤ (((j + 1 : Nat) : Int) + 1) * dyadicScale d.k := by omega
          have hr1 : ¬ (2 * d.p - (j : Int) * dyadicScale d.k ≤ (i : Int) * dyadicScale d.k) := by omega
          have hr2 : ¬ (2 * d.p - (j : Int) * dyadicScale d.k ≤ ((i : Int) + 1) * dyadicScale d.k) := by omega
          simp only [c1, c2, c3, c4, hb1, hb2, hr1, hr2, ↓reduceIte, Dyadic.mk.injEq, and_true]
          omega
        · have hb1 : ¬ (d.p + dyadicScale d.k ≤ ((j + 1 : Nat) : Int) * dyadicScale d.k) := by omega
          have hb2 : ¬ (d.p + dyadicScale d.k ≤ (((j + 1 : Nat) : Int) + 1) * dyadicScale d.k) := by omega
          have hr1 : ¬ (d.p + dyadicScale d.k ≤ (i : Int) * dyadicScale d.k) := by omega
          have hr2 : ¬ (d.p + dyadicScale d.k ≤ ((i : Int) + 1) * dyadicScale d.k) := by omega
          simp only [c1, c2, c3, c4, hb1, hb2, hr1, hr2, ↓reduceIte]

/-- **Exact Thompson-$F$ Dyadic Soundness**:
    Every Thompson-$F$-equivalent pair of ropes induces the IDENTICAL action on `ℤ[1/2]`! -/
theorem theorem_thompsonEquiv_preserves_dyadic {u v : FRope} (h : ThompsonEquiv u v) :
    ∀ d : Dyadic, dyadicEq (dyadicEval u d) (dyadicEval v d) := by
  induction h with
  | rel i j hij =>
    intro d
    have hl := dyadicEval_mul (FRope.gen (j + 1) true) (FRope.gen i true) d
    have hr := dyadicEval_mul (FRope.gen i true) (FRope.gen j true) d
    have hrel : dyadicEval (FRope.gen (j + 1) true) (dyadicEval (FRope.gen i true) d) =
        dyadicEval (FRope.gen i true) (dyadicEval (FRope.gen j true) d) :=
      dyadicGen_thompson_rel i j hij d
    rw [hrel] at hl
    exact dyadicEq_trans hl (dyadicEq_symm hr)
  | refl _ => intro d; exact dyadicEq_refl _
  | symm _ ih => intro d; exact dyadicEq_symm (ih d)
  | trans _ _ ih1 ih2 => intro d; exact dyadicEq_trans (ih1 d) (ih2 d)
  | @mulCong u1 u2 v1 v2 _ _ ih1 ih2 =>
    intro d
    have h1 := dyadicEval_mul u1 v1 d
    have h2 := dyadicEval_mul u2 v2 d
    have hmid := dyadicEq_trans (dyadicEvalList_congr u1.word (ih2 d)) (ih1 (dyadicEval v2 d))
    exact dyadicEq_trans h1 (dyadicEq_trans hmid (dyadicEq_symm h2))
  | invCong _ ih => exact dyadicEval_inv_congr ih


-- =============================================================================
-- PART 1: Polarized Objects (`BKObj`), Involution (`dual`) & Box-Shift Actions
-- =============================================================================

/-- Girard / S8S10 polarity of a bookkeeping interface port. -/
inductive Pol where
  | Pos
  | Neg
  deriving Repr, DecidableEq

def Pol.flip : Pol → Pol
  | .Pos => .Neg
  | .Neg => .Pos

theorem Pol.flip_flip (p : Pol) : p.flip.flip = p := by
  cases p <;> rfl

theorem Pol.flip_ne_self (p : Pol) : p.flip ≠ p := by
  cases p <;> intro h <;> cases h

theorem Pol.flip_inj {p1 p2 : Pol} (h : p1.flip = p2.flip) : p1 = p2 := by
  cases p1 <;> cases p2 <;> simp [Pol.flip] at h ⊢

/-- Active binder-slot signature of an S8S10 interface port:
    - `slot0Depth`: active slot-0 binder depth (matching `χ.1 = a0`),
    - `arity`: active binder-slot width / arity. -/
structure SlotSig where
  slot0Depth : Int
  arity      : Nat
  deriving Repr, DecidableEq

/-- **Object of the Polarized Resource Multicategory `B_S8S10` (`BKObj`)**:
    carries polarity (`Pos | Neg`), Girard exponential box-depth (`boxDepth : Int`),
    and active binder-slot signature (`slotSig : SlotSig`). -/
structure BKObj where
  pol      : Pol
  boxDepth : Int
  slotSig  : SlotSig
  deriving Repr, DecidableEq

/-- Exact polarity duality involution `A ↦ A⊥`: flips `Pos ↔ Neg` while preserving
    `boxDepth` and `slotSig` (unique grade-compatible involution for `dag : A → B ↦ B⊥ → A⊥`). -/
def BKObj.dual (A : BKObj) : BKObj :=
  { pol := A.pol.flip, boxDepth := A.boxDepth, slotSig := A.slotSig }

theorem BKObj.dual_dual (A : BKObj) : A.dual.dual = A := by
  rcases A with ⟨p, d, s⟩
  cases p <;> rfl

theorem BKObj.dual_ne_self (A : BKObj) : A.dual ≠ A := by
  intro h
  have hp := congrArg BKObj.pol h
  exact Pol.flip_ne_self A.pol hp

theorem BKObj.dual_inj {A B : BKObj} (h : A.dual = B.dual) : A = B := by
  have h2 := congrArg BKObj.dual h
  rw [BKObj.dual_dual, BKObj.dual_dual] at h2
  exact h2

/-- Shift an object's 2D Girard exponential grade by `g : ExpGrade`. -/
def BKObj.shiftGrade (A : BKObj) (g : ExpGrade) : BKObj :=
  { A with
    boxDepth := A.boxDepth + g.2
    slotSig := { A.slotSig with slot0Depth := A.slotSig.slot0Depth + g.1 } }

/-- Enter a λ-box at slot 0 (`χ(x_0) = (+1, +1)`). -/
def BKObj.enter0 (A : BKObj) : BKObj := A.shiftGrade (1, 1)

/-- Exit a λ-box at slot 0 (`χ(D_0) = (-1, -1)`). -/
def BKObj.exit0 (A : BKObj) : BKObj := A.shiftGrade (-1, -1)

theorem BKObj.shiftGrade_zero (A : BKObj) : A.shiftGrade gradeZero = A := by
  rcases A with ⟨p, d, ⟨s0, ar⟩⟩
  simp [BKObj.shiftGrade, gradeZero]

theorem BKObj.shiftGrade_add (A : BKObj) (g1 g2 : ExpGrade) :
    (A.shiftGrade g1).shiftGrade g2 = A.shiftGrade (gradeAdd g1 g2) := by
  rcases A with ⟨p, d, ⟨s0, ar⟩⟩
  rcases g1 with ⟨a1, b1⟩
  rcases g2 with ⟨a2, b2⟩
  simp only [BKObj.shiftGrade, gradeAdd, BKObj.mk.injEq, SlotSig.mk.injEq, true_and, and_true]
  exact ⟨by omega, by omega⟩

theorem BKObj.dual_shiftGrade (A : BKObj) (g : ExpGrade) :
    (A.shiftGrade g).dual = A.dual.shiftGrade g := rfl

theorem BKObj.exit0_enter0 (A : BKObj) : A.enter0.exit0 = A := by
  unfold BKObj.exit0 BKObj.enter0
  rw [BKObj.shiftGrade_add]
  exact BKObj.shiftGrade_zero A

theorem BKObj.enter0_exit0 (A : BKObj) : A.exit0.enter0 = A := by
  unfold BKObj.exit0 BKObj.enter0
  rw [BKObj.shiftGrade_add]
  exact BKObj.shiftGrade_zero A

theorem BKObj.shiftGrade_ne_self {A : BKObj} {g : ExpGrade} (hg : g ≠ gradeZero) :
    A.shiftGrade g ≠ A := by
  intro heq
  rcases g with ⟨a, b⟩
  have hbox := congrArg BKObj.boxDepth heq
  have hs0 := congrArg (fun X => X.slotSig.slot0Depth) heq
  simp only [BKObj.shiftGrade] at hbox hs0
  apply hg
  simp only [gradeZero, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

theorem BKObj.enter0_ne_self (A : BKObj) : A.enter0 ≠ A :=
  BKObj.shiftGrade_ne_self (by decide)

theorem BKObj.exit0_ne_self (A : BKObj) : A.exit0 ≠ A :=
  BKObj.shiftGrade_ne_self (by decide)


-- =============================================================================
-- PART 2: Typed Morphisms (`BKMorph A B`) & Polarized Dagger-Groupoid `B_S8S10`
-- =============================================================================

/-- **Typed Morphism `BKMorph A B` in the Polarized Dagger-Groupoid `B_S8S10`**:
    carries a Pure-$F$ bookkeeping rope `rope : FRope`, its exact abelianization drift
    `chi : Int × Int`, and kernel-enforced interface typing:
    - `B.boxDepth = A.boxDepth + chi.2` (Girard exponential box-depth conservation),
    - `B.slotSig.slot0Depth = A.slotSig.slot0Depth + chi.1` (slot-0 binder-depth conservation),
    - `B.slotSig.arity = A.slotSig.arity` (active binder-slot arity conservation). -/
structure BKMorph (A B : BKObj) where
  rope    : FRope
  chi     : ExpGrade
  chiEq   : chi = rope.chi
  boxOk   : B.boxDepth = A.boxDepth + chi.2
  slot0Ok : B.slotSig.slot0Depth = A.slotSig.slot0Depth + chi.1
  arityOk : B.slotSig.arity = A.slotSig.arity
  deriving Repr

theorem BKMorph.ext {A B : BKObj} {f g : BKMorph A B} (h : f.rope = g.rope) : f = g := by
  rcases f with ⟨rf, cf, hcf, hbf, hsf, haf⟩
  rcases g with ⟨rg, cg, hcg, hbg, hsg, hag⟩
  dsimp only at h
  subst h
  have hchi : cf = cg := hcf.trans hcg.symm
  subst hchi
  rfl

/-- Identity morphism `id_A : A → A` (empty rope, zero drift `χ = (0, 0)`). -/
def BKMorph.id (A : BKObj) : BKMorph A A where
  rope    := FRope.one
  chi     := gradeZero
  chiEq   := rfl
  boxOk   := by simp [gradeZero]
  slot0Ok := by simp [gradeZero]
  arityOk := rfl

/-- Categorical composition `g ∘ₘ h : A → C` for `g : B → C` and `h : A → B`. -/
def BKMorph.comp {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B) : BKMorph A C where
  rope    := FRope.mul g.rope h.rope
  chi     := gradeAdd g.chi h.chi
  chiEq   := by rw [FRope.chi_mul, g.chiEq, h.chiEq]
  boxOk   := by
    have hb1 := g.boxOk
    have hb2 := h.boxOk
    simp only [gradeAdd]
    omega
  slot0Ok := by
    have hs1 := g.slot0Ok
    have hs2 := h.slot0Ok
    simp only [gradeAdd]
    omega
  arityOk := g.arityOk.trans h.arityOk

infixr:90 " ∘ₘ " => BKMorph.comp

/-- Strict groupoid inverse `inv g : B → A` for `g : A → B`. -/
def BKMorph.inv {A B : BKObj} (g : BKMorph A B) : BKMorph B A where
  rope    := g.rope.inv
  chi     := gradeNeg g.chi
  chiEq   := by rw [FRope.chi_inv, g.chiEq]
  boxOk   := by
    have hb := g.boxOk
    simp only [gradeNeg]
    omega
  slot0Ok := by
    have hs := g.slot0Ok
    simp only [gradeNeg]
    omega
  arityOk := g.arityOk.symm

/-- Covariant polarity-duality functor `polFlip : (A → B) → (A⊥ → B⊥)`. -/
def BKMorph.polFlip {A B : BKObj} (g : BKMorph A B) : BKMorph A.dual B.dual where
  rope    := g.rope
  chi     := g.chi
  chiEq   := g.chiEq
  boxOk   := g.boxOk
  slot0Ok := g.slot0Ok
  arityOk := g.arityOk

/-- **Polarized Dagger Involution `dag : BKMorph A B → BKMorph B.dual A.dual`**:
    reverses the wire AND flips polarity (`A → B ↦ B⊥ → A⊥`), negating abelianization drift `χ(g†) = -χ(g)`. -/
def BKMorph.dag {A B : BKObj} (g : BKMorph A B) : BKMorph B.dual A.dual where
  rope    := g.rope.inv
  chi     := gradeNeg g.chi
  chiEq   := by rw [FRope.chi_inv, g.chiEq]
  boxOk   := by
    have hb := g.boxOk
    simp only [BKObj.dual, gradeNeg]
    omega
  slot0Ok := by
    have hs := g.slot0Ok
    simp only [BKObj.dual, gradeNeg]
    omega
  arityOk := g.arityOk.symm

/-- Atomic typed generator `x_m` (`isPos = true`) or `D_m = x_m⁻¹` (`isPos = false`). -/
def BKMorph.shiftGen (m : Nat) (isPos : Bool) (A : BKObj) :
    BKMorph A (A.shiftGrade (FRope.gen m isPos).chi) where
  rope    := FRope.gen m isPos
  chi     := (FRope.gen m isPos).chi
  chiEq   := rfl
  boxOk   := rfl
  slot0Ok := rfl
  arityOk := rfl

/-- Typed box-entry morphism `x_0 : A → A.enter0` (`χ = (+1, +1)`). -/
def BKMorph.boxEnter0 (A : BKObj) : BKMorph A A.enter0 where
  rope    := FRope.enter0
  chi     := (1, 1)
  chiEq   := rfl
  boxOk   := rfl
  slot0Ok := rfl
  arityOk := rfl

/-- Typed beta-dereliction / box-exit morphism `D_0 : A.enter0 → A` (`χ = (-1, -1)`). -/
def BKMorph.boxExit0 (A : BKObj) : BKMorph A.enter0 A where
  rope    := FRope.exit0
  chi     := (-1, -1)
  chiEq   := rfl
  boxOk   := by simp [BKObj.enter0, BKObj.shiftGrade]; omega
  slot0Ok := by simp [BKObj.enter0, BKObj.shiftGrade]; omega
  arityOk := rfl

/-- Typed beta-dereliction morphism `D_0 : A → A.exit0` (`χ = (-1, -1)`). -/
def BKMorph.betaDerelict (A : BKObj) : BKMorph A A.exit0 where
  rope    := FRope.exit0
  chi     := (-1, -1)
  chiEq   := rfl
  boxOk   := rfl
  slot0Ok := rfl
  arityOk := rfl

/-- Girard exponential-box promotion (`lift 1`) on typed morphisms:
    lifts `g : A → B` into a box at target `A.shiftGrade (0, g.chi.2)` (zeroing slot-0 drift!). -/
def BKMorph.liftSucc {A B : BKObj} (g : BKMorph A B) :
    BKMorph A (A.shiftGrade (0, g.chi.2)) where
  rope    := g.rope.lift 1
  chi     := gradeLift 1 g.chi
  chiEq   := by rw [FRope.chi_lift, g.chiEq]
  boxOk   := rfl
  slot0Ok := rfl
  arityOk := rfl

/-! ### 2.1 Strict Category, Groupoid & Polarized Dagger-Involution Laws (`[机证]`) -/

theorem BKMorph.comp_assoc {A B C D : BKObj}
    (f : BKMorph C D) (g : BKMorph B C) (h : BKMorph A B) :
    (f ∘ₘ g) ∘ₘ h = f ∘ₘ (g ∘ₘ h) :=
  BKMorph.ext (FRope.mul_assoc f.rope g.rope h.rope)

theorem BKMorph.id_comp {A B : BKObj} (f : BKMorph A B) :
    BKMorph.id B ∘ₘ f = f :=
  BKMorph.ext (FRope.one_mul f.rope)

theorem BKMorph.comp_id {A B : BKObj} (f : BKMorph A B) :
    f ∘ₘ BKMorph.id A = f :=
  BKMorph.ext (FRope.mul_one f.rope)

theorem BKMorph.inv_inv {A B : BKObj} (g : BKMorph A B) :
    g.inv.inv = g :=
  BKMorph.ext (FRope.inv_inv g.rope)

theorem BKMorph.inv_comp {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B) :
    (g ∘ₘ h).inv = h.inv ∘ₘ g.inv :=
  BKMorph.ext (FRope.inv_mul g.rope h.rope)

theorem BKMorph.comp_inv_right {A B : BKObj} (g : BKMorph A B) :
    g ∘ₘ g.inv = BKMorph.id B :=
  BKMorph.ext (FRope.mul_inv_self g.rope)

theorem BKMorph.comp_inv_left {A B : BKObj} (g : BKMorph A B) :
    g.inv ∘ₘ g = BKMorph.id A :=
  BKMorph.ext (FRope.inv_mul_self g.rope)

/-- Explicit type transport on `BKMorph` along object equalities. -/
def BKMorph.cast {A B A' B' : BKObj} (hA : A = A') (hB : B = B') (g : BKMorph A B) :
    BKMorph A' B' :=
  hA ▸ hB ▸ g

theorem BKMorph.polFlip_polFlip {A B : BKObj} (g : BKMorph A B) :
    BKMorph.cast (BKObj.dual_dual A) (BKObj.dual_dual B) g.polFlip.polFlip = g := by
  rcases A with ⟨pa, da, sa⟩
  rcases B with ⟨pb, db, sb⟩
  cases pa <;> cases pb <;> rfl

theorem BKMorph.dag_dag {A B : BKObj} (g : BKMorph A B) :
    BKMorph.cast (BKObj.dual_dual A) (BKObj.dual_dual B) g.dag.dag = g := by
  rcases A with ⟨pa, da, sa⟩
  rcases B with ⟨pb, db, sb⟩
  cases pa <;> cases pb <;> exact BKMorph.ext (FRope.inv_inv g.rope)

/-- Clean transport-free form of `dag (dag g) = g` via exact definitional involution on `Pol`. -/
theorem BKMorph.dag_dag_eq {A B : BKObj} (g : BKMorph A B) :
    g.dag.dag.rope = g.rope ∧ g.dag.dag.chi = g.chi :=
  ⟨FRope.inv_inv g.rope, gradeNeg_involutive g.chi⟩

theorem BKMorph.dag_comp {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B) :
    (g ∘ₘ h).dag = h.dag ∘ₘ g.dag :=
  BKMorph.ext (FRope.inv_mul g.rope h.rope)

theorem BKMorph.dag_id (A : BKObj) :
    (BKMorph.id A).dag = BKMorph.id A.dual :=
  BKMorph.ext FRope.inv_one

theorem BKMorph.chi_dag {A B : BKObj} (g : BKMorph A B) :
    g.dag.chi = gradeNeg g.chi := rfl

theorem BKMorph.chi_comp {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B) :
    (g ∘ₘ h).chi = gradeAdd g.chi h.chi := rfl

theorem BKMorph.dag_eq_polFlip_inv {A B : BKObj} (g : BKMorph A B) :
    g.dag = g.inv.polFlip := rfl

theorem BKMorph.dag_unitary_right {A B : BKObj} (g : BKMorph A B) :
    g.polFlip ∘ₘ g.dag = BKMorph.id B.dual :=
  BKMorph.ext (FRope.mul_inv_self g.rope)

theorem BKMorph.dag_unitary_left {A B : BKObj} (g : BKMorph A B) :
    g.dag ∘ₘ g.polFlip = BKMorph.id A.dual :=
  BKMorph.ext (FRope.inv_mul_self g.rope)

theorem BKMorph.boxExit0_comp_boxEnter0 (A : BKObj) :
    BKMorph.boxExit0 A ∘ₘ BKMorph.boxEnter0 A = BKMorph.id A :=
  BKMorph.ext rfl

theorem BKMorph.boxEnter0_comp_boxExit0 (A : BKObj) :
    BKMorph.boxEnter0 A ∘ₘ BKMorph.boxExit0 A = BKMorph.id A.enter0 :=
  BKMorph.ext rfl

/-- **HEADLINE THEOREM 2.1 (`theorem_bk_dagger_groupoid_laws`)**:
    `B_S8S10` (`BKObj`, `BKMorph`) forms an exact **Polarized Dagger-Groupoid**:
    1. Strict category laws (`comp_assoc`, `id_comp`, `comp_id`),
    2. Strict groupoid inverse laws (`inv_inv`, `inv_comp`, `g ∘ g⁻¹ = id`, `g⁻¹ ∘ g = id`),
    3. Exact polarity-flipping dagger involution `dag : Hom(A, B) → Hom(B⊥, A⊥)` satisfying
       `dag (dag g) = g`, `dag (g ∘ h) = dag h ∘ dag g`, `dag (id A) = id (A⊥)`,
       `χ(dag g) = -χ(g)`, and polarized unitarity (`polFlip g ∘ dag g = id (B⊥)`). -/
theorem theorem_bk_dagger_groupoid_laws :
    (∀ {A B C D : BKObj} (f : BKMorph C D) (g : BKMorph B C) (h : BKMorph A B),
      (f ∘ₘ g) ∘ₘ h = f ∘ₘ (g ∘ₘ h)) ∧
    (∀ {A B : BKObj} (f : BKMorph A B), BKMorph.id B ∘ₘ f = f ∧ f ∘ₘ BKMorph.id A = f) ∧
    (∀ {A B : BKObj} (g : BKMorph A B),
      g.inv.inv = g ∧ g ∘ₘ g.inv = BKMorph.id B ∧ g.inv ∘ₘ g = BKMorph.id A) ∧
    (∀ {A B : BKObj} (g : BKMorph A B),
      BKMorph.cast (BKObj.dual_dual A) (BKObj.dual_dual B) g.dag.dag = g ∧
      g.dag.chi = gradeNeg g.chi ∧
      g.polFlip ∘ₘ g.dag = BKMorph.id B.dual ∧
      g.dag ∘ₘ g.polFlip = BKMorph.id A.dual) ∧
    (∀ {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B),
      (g ∘ₘ h).dag = h.dag ∘ₘ g.dag) ∧
    (∀ A : BKObj, (BKMorph.id A).dag = BKMorph.id A.dual) :=
  ⟨fun f g h => BKMorph.comp_assoc f g h,
   fun f => ⟨BKMorph.id_comp f, BKMorph.comp_id f⟩,
   fun g => ⟨BKMorph.inv_inv g, BKMorph.comp_inv_right g, BKMorph.comp_inv_left g⟩,
   fun g => ⟨BKMorph.dag_dag g, BKMorph.chi_dag g, BKMorph.dag_unitary_right g, BKMorph.dag_unitary_left g⟩,
   fun g h => BKMorph.dag_comp g h,
   fun A => BKMorph.dag_id A⟩

/-- Thompson-$F$ morphism congruence on `BKMorph A B`. -/
def BKMorph.ThompsonEquiv {A B : BKObj} (f g : BKMorph A B) : Prop :=
  PolarizedBKMulticategory.ThompsonEquiv f.rope g.rope

/-- **Theorem 2.2 (`theorem_bk_thompson_congruence`)**:
    Thompson-$F$ equivalence on `BKMorph` is a full polarized dagger-groupoid congruence
    preserving `chi` identically! -/
theorem theorem_bk_thompson_congruence :
    (∀ {A B : BKObj} (f : BKMorph A B), BKMorph.ThompsonEquiv f f) ∧
    (∀ {A B : BKObj} {f g : BKMorph A B},
      BKMorph.ThompsonEquiv f g → BKMorph.ThompsonEquiv g f) ∧
    (∀ {A B : BKObj} {f g h : BKMorph A B},
      BKMorph.ThompsonEquiv f g → BKMorph.ThompsonEquiv g h → BKMorph.ThompsonEquiv f h) ∧
    (∀ {A B C : BKObj} {g1 g2 : BKMorph B C} {h1 h2 : BKMorph A B},
      BKMorph.ThompsonEquiv g1 g2 → BKMorph.ThompsonEquiv h1 h2 →
      BKMorph.ThompsonEquiv (g1 ∘ₘ h1) (g2 ∘ₘ h2)) ∧
    (∀ {A B : BKObj} {f g : BKMorph A B},
      BKMorph.ThompsonEquiv f g → BKMorph.ThompsonEquiv f.dag g.dag) ∧
    (∀ {A B : BKObj} {f g : BKMorph A B},
      BKMorph.ThompsonEquiv f g → f.chi = g.chi) :=
  ⟨fun f => .refl f.rope,
   fun h => .symm h,
   fun h1 h2 => .trans h1 h2,
   fun h1 h2 => .mulCong h1 h2,
   fun h => .invCong h,
   fun {A B f g} h => by rw [f.chiEq, g.chiEq]; exact theorem_thompsonEquiv_preserves_chi h⟩


-- =============================================================================
-- PART 3: Traced Monoidal Multicategory of S8S10 String Diagrams & Typed 2-Cells
-- =============================================================================

/-- Monoidal interface (tensor product of polarized `BKObj` ports; `[]` = unit `I`). -/
abbrev BKInterface := List BKObj

def unitI : BKInterface := []
def tensorI (Γ Δ : BKInterface) : BKInterface := Γ ++ Δ
def dualI (Γ : BKInterface) : BKInterface := Γ.map BKObj.dual

theorem dualI_dualI (Γ : BKInterface) : dualI (dualI Γ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons A rest ih =>
    simp only [dualI, List.map_cons, BKObj.dual_dual]
    exact congrArg (List.cons A) ih

theorem dualI_tensor (Γ Δ : BKInterface) :
    dualI (tensorI Γ Δ) = tensorI (dualI Γ) (dualI Δ) :=
  List.map_append

/-- **Traced Symmetric Monoidal Multicategory of Polarized S8S10 String Diagrams (`BKDiagram Γ Δ`)**:
    Every constructor is statically interface-typed (`Γ → Δ`):
    - `wire g`:       1-to-1 polarized `B_S8S10` morphism wire `[A] → [B]`,
    - `idI Γ`:        identity diagram `Γ → Γ`,
    - `seq f g`:      sequential wiring `f ; g : Γ → Θ`,
    - `par f g`:      monoidal tensor `f ⊗ g : Γ₁ ⊗ Γ₂ → Δ₁ ⊗ Δ₂`,
    - `commSwap A B`: symmetric braiding `σ_{A,B} : A ⊗ B → B ⊗ A`,
    - `trace f`:      Joyal–Street–Verity monoidal trace `Tr^X(f) : Γ → Δ` for `f : X ⊗ Γ → X ⊗ Δ`,
    - `dupFork ℓ A`:  resource duplication multi-morphism `dupPos(ℓ) : A → A ⊗ A`,
    - `dupJoin ℓ A`:  co-duplication / fan-in multi-morphism `dupNeg(ℓ) : A ⊗ A → A`,
    - `eraDrop A`:    resource erasure multi-morphism `eraPos : A → I`,
    - `eraUnit A`:    dual erasure co-unit `eraNeg : I → A`,
    - `demandGate A`: polarized demand propagation gate `frc / lapp : A → A`,
    - `lamBox A B F`: Girard exponential λ-abstraction box `[B.enter0] → [A.enter0, F]`,
    - `appBox A B F`: polarized application node `[F, A] → [B]`. -/
inductive BKDiagram : BKInterface → BKInterface → Type where
  | wire       {A B : BKObj} (g : BKMorph A B) : BKDiagram [A] [B]
  | idI        (Γ : BKInterface) : BKDiagram Γ Γ
  | seq        {Γ Δ Θ : BKInterface} (f : BKDiagram Γ Δ) (g : BKDiagram Δ Θ) : BKDiagram Γ Θ
  | par        {Γ₁ Δ₁ Γ₂ Δ₂ : BKInterface}
               (f : BKDiagram Γ₁ Δ₁) (g : BKDiagram Γ₂ Δ₂) : BKDiagram (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)
  | commSwap   (A B : BKObj) : BKDiagram [A, B] [B, A]
  | trace      {X Γ Δ : BKInterface} (f : BKDiagram (X ++ Γ) (X ++ Δ)) : BKDiagram Γ Δ
  | dupFork    (label : Nat) (A : BKObj) : BKDiagram [A] [A, A]
  | dupJoin    (label : Nat) (A : BKObj) : BKDiagram [A, A] [A]
  | eraDrop    (A : BKObj) : BKDiagram [A] []
  | eraUnit    (A : BKObj) : BKDiagram [] [A]
  | demandGate (A : BKObj) : BKDiagram [A] [A]
  | lamBox     (A B F : BKObj) : BKDiagram [B.enter0] [A.enter0, F]
  | appBox     (A B F : BKObj) : BKDiagram [F, A] [B]

/-- Identity wire `[A] → [A]`. -/
def idWire (A : BKObj) : BKDiagram [A] [A] :=
  BKDiagram.wire (BKMorph.id A)

/-- Annihilation wire `annWire A : A → A` produced by same-label `dupAnn`. -/
def annWire (A : BKObj) : BKDiagram [A] [A] :=
  BKDiagram.wire (BKMorph.id A)

/-- Groupoid-cancelled annihilation wire `g⁻¹ ∘ₘ g : A → A` (propositionally equal to `annWire A`). -/
def annWirePair {A B : BKObj} (g : BKMorph A B) : BKDiagram [A] [A] :=
  BKDiagram.wire (g.inv ∘ₘ g)

theorem annWirePair_eq_annWire {A B : BKObj} (g : BKMorph A B) :
    annWirePair g = annWire A := by
  unfold annWirePair annWire
  rw [BKMorph.comp_inv_left]

/-- Exact S8S10 `betaCut` multi-morphism `[B.enter0, A] → [A.enter0, B]`:
    routes argument `A` into the λ-box via `x_0` (`χ = (+1,+1)`) and routes body `B.enter0`
    out of the λ-box via dereliction `D_0` (`χ = (-1,-1)`). -/
def betaCut (A B : BKObj) : BKDiagram [B.enter0, A] [A.enter0, B] :=
  BKDiagram.seq
    (BKDiagram.commSwap B.enter0 A)
    (BKDiagram.par (BKDiagram.wire (BKMorph.boxEnter0 A)) (BKDiagram.wire (BKMorph.boxExit0 B)))

/-- Exact S8S10 `beta` redex (`lamBox >< appBox`) with identical interface `[B.enter0, A] → [A.enter0, B]`. -/
def betaLHS (A B F : BKObj) : BKDiagram [B.enter0, A] [A.enter0, B] :=
  BKDiagram.seq
    (BKDiagram.par (BKDiagram.lamBox A B F) (BKDiagram.idI [A]))
    (BKDiagram.par (BKDiagram.idI [A.enter0]) (BKDiagram.appBox A B F))

/-- Symmetric middle-wire swap `[A, B, C, D] → [A, C, B, D]` (used in `dupComm`, `dupLam`, `dupApp`). -/
def swapMid (A B C D : BKObj) : BKDiagram [A, B, C, D] [A, C, B, D] :=
  BKDiagram.par (BKDiagram.idI [A]) (BKDiagram.par (BKDiagram.commSwap B C) (BKDiagram.idI [D]))

/-- Exact S8S10 `dupComm` RHS (symmetric monoidal bialgebra commutation square `[A, A] → [A, A]`). -/
def dupCommRHS (ℓ₁ ℓ₂ : Nat) (A : BKObj) : BKDiagram [A, A] [A, A] :=
  BKDiagram.seq
    (BKDiagram.par (BKDiagram.dupFork ℓ₂ A) (BKDiagram.dupFork ℓ₂ A))
    (BKDiagram.seq
      (swapMid A A A A)
      (BKDiagram.par (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.dupJoin ℓ₁ A)))

/-- Exact S8S10 `dupLam` RHS (`[B.enter0] → [A.enter0, F, F]` with `+1` box-level lift!). -/
def dupLamRHS (ℓ : Nat) (A B F : BKObj) : BKDiagram [B.enter0] [A.enter0, F, F] :=
  BKDiagram.seq
    (BKDiagram.dupFork (ℓ + 1) B.enter0)
    (BKDiagram.seq
      (BKDiagram.par (BKDiagram.lamBox A B F) (BKDiagram.lamBox A B F))
      (BKDiagram.seq
        (swapMid A.enter0 F A.enter0 F)
        (BKDiagram.par (BKDiagram.dupJoin (ℓ + 1) A.enter0) (BKDiagram.idI [F, F]))))

/-- Exact S8S10 `dupApp` RHS (`[F, A] → [B, B]`). -/
def dupAppRHS (ℓ : Nat) (A B F : BKObj) : BKDiagram [F, A] [B, B] :=
  BKDiagram.seq
    (BKDiagram.par (BKDiagram.dupFork ℓ F) (BKDiagram.dupFork ℓ A))
    (BKDiagram.seq
      (swapMid F F A A)
      (BKDiagram.par (BKDiagram.appBox A B F) (BKDiagram.appBox A B F)))

/-- The 7 S8S10 local rewrite rule families. -/
inductive S8S10RuleFamily where
  | era
  | demand
  | dupAnn
  | dupComm
  | dupLam
  | dupApp
  | beta
  deriving Repr, DecidableEq

/-- **Typed 2-Cells (`BKRewrite d₁ d₂`) in the Polarized Resource Multicategory `B_S8S10`**:
    Every single S8S10 local rewrite rule (`era`, `demand`, `dupAnn`, `dupComm`, `dupLam`,
    `dupApp`, `beta`) plus wire fusion and monoidal/traced context congruence is a statically
    interface-preserving 2-cell `d₁ ⇒ d₂` between diagrams of the **EXACT SAME** type `BKDiagram Γ Δ`! -/
inductive BKRewrite : {Γ Δ : BKInterface} → BKDiagram Γ Δ → BKDiagram Γ Δ → Prop where
  -- (1) `era` rules (resource erasure)
  | era_wire {A B : BKObj} (g : BKMorph A B) :
      BKRewrite (BKDiagram.seq (BKDiagram.wire g) (BKDiagram.eraDrop B)) (BKDiagram.eraDrop A)
  | era_dup (ℓ : Nat) (A : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.dupFork ℓ A) (BKDiagram.par (BKDiagram.eraDrop A) (BKDiagram.eraDrop A)))
        (BKDiagram.eraDrop A)
  | era_demand (A : BKObj) :
      BKRewrite (BKDiagram.seq (BKDiagram.demandGate A) (BKDiagram.eraDrop A)) (BKDiagram.eraDrop A)
  | era_app (A B F : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.appBox A B F) (BKDiagram.eraDrop B))
        (BKDiagram.par (BKDiagram.eraDrop F) (BKDiagram.eraDrop A))
  -- (2) `demand` rules (demand propagation)
  | demand_id (A : BKObj) :
      BKRewrite (BKDiagram.demandGate A) (idWire A)
  | demand_wire {A B : BKObj} (g : BKMorph A B) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.wire g) (BKDiagram.demandGate B))
        (BKDiagram.seq (BKDiagram.demandGate A) (BKDiagram.wire g))
  | demand_dup (ℓ : Nat) (A : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.demandGate A) (BKDiagram.dupFork ℓ A))
        (BKDiagram.seq (BKDiagram.dupFork ℓ A) (BKDiagram.par (BKDiagram.demandGate A) (BKDiagram.demandGate A)))
  -- (3) `dupAnn` rules (same-label `dupPos >< dupNeg` annihilation)
  | dupAnn_id (ℓ : Nat) (A : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.dupJoin ℓ A) (BKDiagram.dupFork ℓ A))
        (BKDiagram.par (annWire A) (annWire A))
  | dupAnn_wire (ℓ : Nat) {A B : BKObj} (g : BKMorph A B) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.seq (BKDiagram.dupJoin ℓ A) (BKDiagram.wire g)) (BKDiagram.dupFork ℓ B))
        (BKDiagram.par (BKDiagram.wire g) (BKDiagram.wire g))
  | dupAnn_dual (ℓ : Nat) (A : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.dupFork ℓ A) (BKDiagram.dupJoin ℓ A))
        (annWire A)
  -- (4) `dupComm` rule (distinct-label `dupPos(ℓ₁) >< dupNeg(ℓ₂)` bialgebra commutation)
  | dupComm (ℓ₁ ℓ₂ : Nat) (hne : ℓ₁ ≠ ℓ₂) (A : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.dupFork ℓ₂ A))
        (dupCommRHS ℓ₁ ℓ₂ A)
  -- (5) `dupLam` rule (`lam >< dupNeg` box duplication with +1 lift)
  | dupLam (ℓ : Nat) (A B F : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.lamBox A B F) (BKDiagram.par (BKDiagram.idI [A.enter0]) (BKDiagram.dupFork ℓ F)))
        (dupLamRHS ℓ A B F)
  -- (6) `dupApp` rule (`dupPos >< app` fan propagation)
  | dupApp (ℓ : Nat) (A B F : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.appBox A B F) (BKDiagram.dupFork ℓ B))
        (dupAppRHS ℓ A B F)
  -- (7) `beta` rule (`lam >< app` → `betaCut` emitting `x_0` and `D_0`)
  | beta (A B F : BKObj) :
      BKRewrite (betaLHS A B F) (betaCut A B)
  -- Wire functoriality (fusion in `B_S8S10`)
  | wire_fuse {A B C : BKObj} (h : BKMorph A B) (g : BKMorph B C) :
      BKRewrite (BKDiagram.seq (BKDiagram.wire h) (BKDiagram.wire g)) (BKDiagram.wire (g ∘ₘ h))
  -- Horizontal, vertical & traced monoidal context congruences (2-categorical whiskering)
  | congSeqL {Γ Δ Θ : BKInterface} {f f' : BKDiagram Γ Δ} (g : BKDiagram Δ Θ) :
      BKRewrite f f' → BKRewrite (BKDiagram.seq f g) (BKDiagram.seq f' g)
  | congSeqR {Γ Δ Θ : BKInterface} (f : BKDiagram Γ Δ) {g g' : BKDiagram Δ Θ} :
      BKRewrite g g' → BKRewrite (BKDiagram.seq f g) (BKDiagram.seq f g')
  | congParL {Γ₁ Δ₁ Γ₂ Δ₂ : BKInterface} {f f' : BKDiagram Γ₁ Δ₁} (g : BKDiagram Γ₂ Δ₂) :
      BKRewrite f f' → BKRewrite (BKDiagram.par f g) (BKDiagram.par f' g)
  | congParR {Γ₁ Δ₁ Γ₂ Δ₂ : BKInterface} (f : BKDiagram Γ₁ Δ₁) {g g' : BKDiagram Γ₂ Δ₂} :
      BKRewrite g g' → BKRewrite (BKDiagram.par f g) (BKDiagram.par f g')
  | congTrace {X Γ Δ : BKInterface} {f f' : BKDiagram (X ++ Γ) (X ++ Δ)} :
      BKRewrite f f' → BKRewrite (BKDiagram.trace f) (BKDiagram.trace f')

/-- Multi-step typed 2-cell reduction (reflexive-transitive closure of `BKRewrite`). -/
inductive BKRewriteStar : {Γ Δ : BKInterface} → BKDiagram Γ Δ → BKDiagram Γ Δ → Prop where
  | refl {Γ Δ : BKInterface} (d : BKDiagram Γ Δ) : BKRewriteStar d d
  | step {Γ Δ : BKInterface} {d1 d2 d3 : BKDiagram Γ Δ} :
      BKRewrite d1 d2 → BKRewriteStar d2 d3 → BKRewriteStar d1 d3

theorem BKRewriteStar.single {Γ Δ : BKInterface} {d1 d2 : BKDiagram Γ Δ}
    (h : BKRewrite d1 d2) : BKRewriteStar d1 d2 :=
  .step h (.refl d2)

theorem BKRewriteStar.trans {Γ Δ : BKInterface} {d1 d2 d3 : BKDiagram Γ Δ}
    (h12 : BKRewriteStar d1 d2) (h23 : BKRewriteStar d2 d3) : BKRewriteStar d1 d3 := by
  induction h12 with
  | refl _ => exact h23
  | step r _ ih => exact .step r (ih h23)

theorem BKRewriteStar.congSeqL {Γ Δ Θ : BKInterface} {f f' : BKDiagram Γ Δ}
    (g : BKDiagram Δ Θ) (h : BKRewriteStar f f') :
    BKRewriteStar (BKDiagram.seq f g) (BKDiagram.seq f' g) := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.congSeqL g r) ih

theorem BKRewriteStar.congSeqR {Γ Δ Θ : BKInterface} (f : BKDiagram Γ Δ)
    {g g' : BKDiagram Δ Θ} (h : BKRewriteStar g g') :
    BKRewriteStar (BKDiagram.seq f g) (BKDiagram.seq f g') := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.congSeqR f r) ih

theorem BKRewriteStar.congParL {Γ₁ Δ₁ Γ₂ Δ₂ : BKInterface} {f f' : BKDiagram Γ₁ Δ₁}
    (g : BKDiagram Γ₂ Δ₂) (h : BKRewriteStar f f') :
    BKRewriteStar (BKDiagram.par f g) (BKDiagram.par f' g) := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.congParL g r) ih

theorem BKRewriteStar.congParR {Γ₁ Δ₁ Γ₂ Δ₂ : BKInterface} (f : BKDiagram Γ₁ Δ₁)
    {g g' : BKDiagram Γ₂ Δ₂} (h : BKRewriteStar g g') :
    BKRewriteStar (BKDiagram.par f g) (BKDiagram.par f g') := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.congParR f r) ih

theorem theorem_trace_2cell_congruence {X Γ Δ : BKInterface}
    {f f' : BKDiagram (X ++ Γ) (X ++ Δ)} (h : BKRewriteStar f f') :
    BKRewriteStar (BKDiagram.trace f) (BKDiagram.trace f') := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.congTrace r) ih

/-- Exact domain interface for each of the 7 S8S10 local rewrite rule families. -/
def ruleDom (A B F : BKObj) : S8S10RuleFamily → BKInterface
  | .era     => [A]
  | .demand  => [A]
  | .dupAnn  => [A, A]
  | .dupComm => [A, A]
  | .dupLam  => [B.enter0]
  | .dupApp  => [F, A]
  | .beta    => [B.enter0, A]

/-- Exact codomain interface for each of the 7 S8S10 local rewrite rule families. -/
def ruleCod (A B F : BKObj) : S8S10RuleFamily → BKInterface
  | .era     => []
  | .demand  => [A, A]
  | .dupAnn  => [A, A]
  | .dupComm => [A, A]
  | .dupLam  => [A.enter0, F, F]
  | .dupApp  => [B, B]
  | .beta    => [A.enter0, B]

/-- Canonical LHS string diagram for each S8S10 local rewrite rule family. -/
def ruleLHS (A B F : BKObj) (ℓ₁ ℓ₂ : Nat) :
    (r : S8S10RuleFamily) → BKDiagram (ruleDom A B F r) (ruleCod A B F r)
  | .era     => BKDiagram.seq (BKDiagram.dupFork ℓ₁ A) (BKDiagram.par (BKDiagram.eraDrop A) (BKDiagram.eraDrop A))
  | .demand  => BKDiagram.seq (BKDiagram.demandGate A) (BKDiagram.dupFork ℓ₁ A)
  | .dupAnn  => BKDiagram.seq (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.dupFork ℓ₁ A)
  | .dupComm => BKDiagram.seq (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.dupFork ℓ₂ A)
  | .dupLam  => BKDiagram.seq (BKDiagram.lamBox A B F) (BKDiagram.par (BKDiagram.idI [A.enter0]) (BKDiagram.dupFork ℓ₁ F))
  | .dupApp  => BKDiagram.seq (BKDiagram.appBox A B F) (BKDiagram.dupFork ℓ₁ B)
  | .beta    => betaLHS A B F

/-- Canonical RHS string diagram for each S8S10 local rewrite rule family. -/
def ruleRHS (A B F : BKObj) (ℓ₁ ℓ₂ : Nat) :
    (r : S8S10RuleFamily) → BKDiagram (ruleDom A B F r) (ruleCod A B F r)
  | .era     => BKDiagram.eraDrop A
  | .demand  => BKDiagram.seq (BKDiagram.dupFork ℓ₁ A) (BKDiagram.par (BKDiagram.demandGate A) (BKDiagram.demandGate A))
  | .dupAnn  => BKDiagram.par (annWire A) (annWire A)
  | .dupComm => dupCommRHS ℓ₁ ℓ₂ A
  | .dupLam  => dupLamRHS ℓ₁ A B F
  | .dupApp  => dupAppRHS ℓ₁ A B F
  | .beta    => betaCut A B

/-- **HEADLINE THEOREM 3.1 (`theorem_all_s8s10_rules_are_typed_2cells`)**:
    EVERY one of the 7 S8S10 local rewrite rule families (`era`, `demand`, `dupAnn`, `dupComm`,
    `dupLam`, `dupApp`, `beta`) is an exact interface-preserving typed 2-cell
    `BKRewrite (ruleLHS A B F ℓ₁ ℓ₂ r) (ruleRHS A B F ℓ₁ ℓ₂ r)` in `B_S8S10`! -/
theorem theorem_all_s8s10_rules_are_typed_2cells
    (A B F : BKObj) (ℓ₁ ℓ₂ : Nat) (hne : ℓ₁ ≠ ℓ₂) (r : S8S10RuleFamily) :
    BKRewrite (ruleLHS A B F ℓ₁ ℓ₂ r) (ruleRHS A B F ℓ₁ ℓ₂ r) := by
  cases r with
  | era     => exact BKRewrite.era_dup ℓ₁ A
  | demand  => exact BKRewrite.demand_dup ℓ₁ A
  | dupAnn  => exact BKRewrite.dupAnn_id ℓ₁ A
  | dupComm => exact BKRewrite.dupComm ℓ₁ ℓ₂ hne A
  | dupLam  => exact BKRewrite.dupLam ℓ₁ A B F
  | dupApp  => exact BKRewrite.dupApp ℓ₁ A B F
  | beta    => exact BKRewrite.beta A B F

/-- **HEADLINE THEOREM 3.2 (`theorem_disjoint_redexes_diamond`) — Schedule-Independence (Parallel)**:
    For ANY two disjoint parallel typed 2-cells `r₁ : f ⇒ f'` and `r₂ : g ⇒ g'`,
    reducing left-then-right (`f ⊗ g ⇒ f' ⊗ g ⇒ f' ⊗ g'`) and reducing right-then-left
    (`f ⊗ g ⇒ f ⊗ g' ⇒ f' ⊗ g'`) converge to the IDENTICAL typed diagram `f' ⊗ g'`! -/
theorem theorem_disjoint_redexes_diamond
    {Γ₁ Δ₁ Γ₂ Δ₂ : BKInterface}
    {f f' : BKDiagram Γ₁ Δ₁} {g g' : BKDiagram Γ₂ Δ₂}
    (r₁ : BKRewrite f f') (r₂ : BKRewrite g g') :
    ∃ dFinal : BKDiagram (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂),
      -- Schedule A: left redex first, then right redex
      (BKRewrite (BKDiagram.par f g) (BKDiagram.par f' g) ∧
       BKRewrite (BKDiagram.par f' g) dFinal) ∧
      -- Schedule B: right redex first, then left redex
      (BKRewrite (BKDiagram.par f g) (BKDiagram.par f g') ∧
       BKRewrite (BKDiagram.par f g') dFinal) :=
  ⟨BKDiagram.par f' g',
   ⟨BKRewrite.congParL g r₁, BKRewrite.congParR f' r₂⟩,
   ⟨BKRewrite.congParR f r₂, BKRewrite.congParL g' r₁⟩⟩

/-- **HEADLINE THEOREM 3.3 (`theorem_sequential_redexes_diamond`) — Schedule-Independence (Sequential)**:
    For ANY two independent sequential typed 2-cells `r₁ : f ⇒ f'` and `r₂ : g ⇒ g'`,
    both schedules converge to the IDENTICAL typed diagram `f' ; g'`! -/
theorem theorem_sequential_redexes_diamond
    {Γ Δ Θ : BKInterface}
    {f f' : BKDiagram Γ Δ} {g g' : BKDiagram Δ Θ}
    (r₁ : BKRewrite f f') (r₂ : BKRewrite g g') :
    ∃ dFinal : BKDiagram Γ Θ,
      (BKRewrite (BKDiagram.seq f g) (BKDiagram.seq f' g) ∧
       BKRewrite (BKDiagram.seq f' g) dFinal) ∧
      (BKRewrite (BKDiagram.seq f g) (BKDiagram.seq f g') ∧
       BKRewrite (BKDiagram.seq f g') dFinal) :=
  ⟨BKDiagram.seq f' g',
   ⟨BKRewrite.congSeqL g r₁, BKRewrite.congSeqR f' r₂⟩,
   ⟨BKRewrite.congSeqR f r₂, BKRewrite.congSeqL g' r₁⟩⟩

/-- Packed diagram exposing its explicit domain and codomain interfaces. -/
structure PackedDiagram where
  dom  : BKInterface
  cod  : BKInterface
  diag : BKDiagram dom cod

def PackedDiagram.of {Γ Δ : BKInterface} (d : BKDiagram Γ Δ) : PackedDiagram :=
  ⟨Γ, Δ, d⟩

/-- **Theorem 3.4 (`theorem_2cell_interface_invariant`)**:
    Every single-step and multi-step typed 2-cell preserves exact input & output interfaces
    identically (`dom` and `cod` are strict rewrite invariants across all schedules!). -/
theorem theorem_2cell_interface_invariant {Γ Δ : BKInterface} {d1 d2 : BKDiagram Γ Δ}
    (_h : BKRewriteStar d1 d2) :
    (PackedDiagram.of d1).dom = (PackedDiagram.of d2).dom ∧
    (PackedDiagram.of d1).cod = (PackedDiagram.of d2).cod :=
  ⟨rfl, rfl⟩


-- =============================================================================
-- PART 4: Ill-Typed Endomorphism Obstruction & Schedule-Free Explanation of
--         `BFLW` and `R_zz = 0` (Typed `B_S8S10` vs. Untyped `F`-SLPs)
-- =============================================================================

/-- Packed typed morphism in `B_S8S10` (for explicit static type-checking of untyped
    composition, commutator, and squaring attempts!). -/
structure TypedWire where
  dom   : BKObj
  cod   : BKObj
  morph : BKMorph dom cod
  deriving Repr

def TypedWire.pack {A B : BKObj} (g : BKMorph A B) : TypedWire :=
  ⟨A, B, g⟩

def TypedWire.chi (w : TypedWire) : ExpGrade :=
  w.morph.chi

def TypedWire.inv (w : TypedWire) : TypedWire :=
  ⟨w.cod, w.dom, w.morph.inv⟩

def TypedWire.dag (w : TypedWire) : TypedWire :=
  ⟨w.cod.dual, w.dom.dual, w.morph.dag⟩

/-- Static type-checked categorical composition `w1 ∘ w2` in `B_S8S10`:
    returns `some (w1 ∘ₘ w2)` iff `w2.cod = w1.dom`, and `none` (STATICALLY ILL-TYPED) otherwise! -/
def tryComp (w1 w2 : TypedWire) : Option TypedWire :=
  if h : w2.cod = w1.dom then
    some ⟨w2.dom, w1.cod, w1.morph ∘ₘ (h ▸ w2.morph)⟩
  else
    none

/-- Attempt to form the untyped groupoid commutator `[w1, w2] = w1 ∘ w2 ∘ w1⁻¹ ∘ w2⁻¹` in `B_S8S10`. -/
def tryComm (w1 w2 : TypedWire) : Option TypedWire :=
  match tryComp w1.inv w2.inv with
  | none => none
  | some c1 =>
    match tryComp w2 c1 with
    | none => none
    | some c2 => tryComp w1 c2

/-- Attempt to form the untyped `BFLW` commutator square `[w1, w2]² = [w1, w2] ∘ [w1, w2]` in `B_S8S10`. -/
def tryCommSq (w1 w2 : TypedWire) : Option TypedWire :=
  match tryComm w1 w2 with
  | none => none
  | some c => tryComp c c

/-- Attempt to form the polarity-flipped dagger commutator `[w1, w2]_† = w1 ∘ w2 ∘ w1† ∘ w2†`. -/
def tryDagComm (w1 w2 : TypedWire) : Option TypedWire :=
  match tryComp w1.dag w2.dag with
  | none => none
  | some c1 =>
    match tryComp w2 c1 with
    | none => none
    | some c2 => tryComp w1 c2

/-- Attempt to form the `k`-fold self-composition `w^k` (`k ≥ 1`) in `B_S8S10`. -/
def tryPow (w : TypedWire) : Nat → Option TypedWire
  | 0 => some (TypedWire.pack (BKMorph.id w.dom))
  | 1 => some w
  | k + 2 =>
    match tryPow w (k + 1) with
    | none => none
    | some prev => tryComp w prev

theorem tryComp_eq_none_of_ne {w1 w2 : TypedWire} (hne : w2.cod ≠ w1.dom) :
    tryComp w1 w2 = none := by
  unfold tryComp
  simp [hne]

theorem tryComp_some_spec {w1 w2 wOut : TypedWire} (h : tryComp w1 w2 = some wOut) :
    w2.cod = w1.dom ∧ wOut.dom = w2.dom ∧ wOut.cod = w1.cod := by
  unfold tryComp at h
  split at h
  · rename_i heq
    cases h
    exact ⟨heq, rfl, rfl⟩
  · cases h

/-! ### 4.1 HEADLINE 4A: Polarity-Reversing Self-Composition Obstruction (`[机证]`) -/

/-- **HEADLINE THEOREM 4A (`theorem_polarity_reversing_cannot_self_compose`)**:
    ANY polarity-reversing morphism `g : A → A⊥` (or more generally ANY wire with `dom.pol ≠ cod.pol`,
    such as a cross-polarity `beta` or `dupPos–dupNeg` wire) **CANNOT** self-compose:
    1. `A ≠ A.dual` (dependent type of self-composition `g ∘ₘ g` is uninhabited),
    2. `tryComp (pack g) (pack g) = none` (statically ill-typed!),
    3. `tryComp (pack g.dag) (pack g.dag) = none`,
    4. `tryPow (pack g) (n + 2) = none` for EVERY `n : Nat`! -/
theorem theorem_polarity_reversing_cannot_self_compose
    {A B : BKObj} (g : BKMorph A B) (hpol : A.pol ≠ B.pol) :
    A ≠ B ∧
    tryComp (TypedWire.pack g) (TypedWire.pack g) = none ∧
    tryComp (TypedWire.pack g.dag) (TypedWire.pack g.dag) = none ∧
    (∀ n : Nat, tryPow (TypedWire.pack g) (n + 2) = none) := by
  have hne : B ≠ A := fun heq => hpol (congrArg BKObj.pol heq).symm
  have hneAB : A ≠ B := fun heq => hne heq.symm
  have hneDag : A.dual ≠ B.dual := fun heq => hneAB (BKObj.dual_inj heq)
  have hself : tryComp (TypedWire.pack g) (TypedWire.pack g) = none :=
    tryComp_eq_none_of_ne hne
  have hdag : tryComp (TypedWire.pack g.dag) (TypedWire.pack g.dag) = none :=
    tryComp_eq_none_of_ne hneDag
  refine ⟨hneAB, hself, hdag, ?_⟩
  intro n
  induction n with
  | zero => exact hself
  | succ k ih =>
    rw [tryPow, ih]

/-- Direct corollary for any morphism `g : BKMorph A A.dual` (`A → A⊥`). -/
theorem theorem_dual_target_cannot_self_compose {A : BKObj} (g : BKMorph A A.dual) :
    A ≠ A.dual ∧
    tryComp (TypedWire.pack g) (TypedWire.pack g) = none ∧
    (∀ n : Nat, tryPow (TypedWire.pack g) (n + 2) = none) := by
  have hpol : A.pol ≠ A.dual.pol := fun h => Pol.flip_ne_self A.pol h.symm
  have h := theorem_polarity_reversing_cannot_self_compose g hpol
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ### 4.2 HEADLINE 4B: Non-Zero Box-Grade Endomorphism Obstruction (`[机证]`) -/

/-- **Theorem 4.1 (`theorem_endo_implies_zero_grade`)**:
    EVERY typed endomorphism `g : BKMorph A A` in `B_S8S10` MUST have zero abelianization grade
    `g.chi = (0, 0)`! -/
theorem theorem_endo_implies_zero_grade {A : BKObj} (g : BKMorph A A) :
    g.chi = gradeZero := by
  have hb := g.boxOk
  have hs := g.slot0Ok
  rcases hchi : g.chi with ⟨a, b⟩
  rw [hchi] at hb hs
  simp only [gradeZero, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

/-- **HEADLINE THEOREM 4B (`theorem_nonzero_grade_no_endomorphism`)**:
    ANY morphism `g : BKMorph A B` with non-zero box-grade `χ(g) ≠ (0, 0)` **CANNOT** be a typed
    endomorphism `A → A` (`A ≠ B`, `tryComp (pack g) (pack g) = none`, and `tryPow (pack g) (n+2) = none`)! -/
theorem theorem_nonzero_grade_no_endomorphism {A B : BKObj} (g : BKMorph A B)
    (hchi : g.chi ≠ gradeZero) :
    A ≠ B ∧
    tryComp (TypedWire.pack g) (TypedWire.pack g) = none ∧
    (∀ n : Nat, tryPow (TypedWire.pack g) (n + 2) = none) := by
  have hne : A ≠ B := by
    intro heq
    subst heq
    exact hchi (theorem_endo_implies_zero_grade g)
  have hself : tryComp (TypedWire.pack g) (TypedWire.pack g) = none :=
    tryComp_eq_none_of_ne (fun h => hne h.symm)
  refine ⟨hne, hself, ?_⟩
  intro n
  induction n with
  | zero => exact hself
  | succ k ih => rw [tryPow, ih]

/-- Specialization to S8S10 `beta` dereliction `D_0` (`χ(D_0) = (-1, -1)`) and box entry `x_0` (`χ(x_0) = (+1, +1)`). -/
theorem theorem_beta_derelict_and_enter_no_endomorphism (A : BKObj) :
    (BKMorph.betaDerelict A).chi = (-1, -1) ∧
    A ≠ A.exit0 ∧
    tryComp (TypedWire.pack (BKMorph.betaDerelict A)) (TypedWire.pack (BKMorph.betaDerelict A)) = none ∧
    (BKMorph.boxEnter0 A).chi = (1, 1) ∧
    A ≠ A.enter0 ∧
    tryComp (TypedWire.pack (BKMorph.boxEnter0 A)) (TypedWire.pack (BKMorph.boxEnter0 A)) = none := by
  have h1 := theorem_nonzero_grade_no_endomorphism (BKMorph.betaDerelict A) (fun h => by cases h)
  have h2 := theorem_nonzero_grade_no_endomorphism (BKMorph.boxEnter0 A) (fun h => by cases h)
  exact ⟨rfl, h1.1, h1.2.1, rfl, h2.1, h2.2.1⟩

/-! ### 4.3 HEADLINE 4C: Static Ill-Typedness of Commutators & `BFLW` Squares (`[机证]`) -/

/-- **Theorem 4.2 (`theorem_commutator_forces_endo_and_zero_grade`)**:
    In `B_S8S10`, if the groupoid commutator `tryComm w1 w2` (`w1 ∘ w2 ∘ w1⁻¹ ∘ w2⁻¹`) is well-typed
    (`= some c`), then BOTH `w1` and `w2` MUST ALREADY be typed endomorphisms at the EXACT SAME
    object (`w1.dom = w1.cod = w2.dom = w2.cod`) with **`w1.chi = (0, 0)` AND `w2.chi = (0, 0)`**! -/
theorem theorem_commutator_forces_endo_and_zero_grade
    {w1 w2 c : TypedWire} (h : tryComm w1 w2 = some c) :
    w1.dom = w1.cod ∧ w2.dom = w2.cod ∧ w1.dom = w2.dom ∧
    w1.chi = gradeZero ∧ w2.chi = gradeZero := by
  unfold tryComm at h
  cases h1 : tryComp w1.inv w2.inv with
  | none => rw [h1] at h; cases h
  | some c1 =>
    rw [h1] at h
    dsimp only at h
    cases h2 : tryComp w2 c1 with
    | none => rw [h2] at h; cases h
    | some c2 =>
      rw [h2] at h
      dsimp only at h
      have s1 := tryComp_some_spec h1
      have s2 := tryComp_some_spec h2
      have s3 := tryComp_some_spec h
      -- s1: w2.dom = w1.cod, c1.dom = w2.cod, c1.cod = w1.dom
      -- s2: c1.cod = w2.dom, c2.dom = c1.dom, c2.cod = w2.cod
      -- s3: c2.cod = w1.dom
      have h_w2d_w1c : w2.dom = w1.cod := s1.1
      have h_w1d_w2d : w1.dom = w2.dom := s1.2.2.symm.trans s2.1
      have h_w2c_w1d : w2.cod = w1.dom := s2.2.2.symm.trans s3.1
      have h_w1_eq : w1.dom = w1.cod := h_w1d_w2d.trans h_w2d_w1c
      have h_w2_eq : w2.dom = w2.cod := h_w1d_w2d.symm.trans h_w2c_w1d.symm
      rcases w1 with ⟨d1, c1o, m1⟩
      rcases w2 with ⟨d2, c2o, m2⟩
      dsimp only [TypedWire.chi] at h_w1_eq h_w2_eq h_w1d_w2d ⊢
      subst h_w1_eq
      subst h_w2_eq
      exact ⟨rfl, rfl, h_w1d_w2d, theorem_endo_implies_zero_grade m1, theorem_endo_implies_zero_grade m2⟩

/-- **Theorem 4.3 (`theorem_dag_commutator_forces_zero_grade`)**:
    Even with polarity-flipping `dag` (`tryDagComm w1 w2 = w1 ∘ w2 ∘ w1† ∘ w2†`),
    type-checking forces `w1.cod = w1.dom.dual`, `w2.dom = w1.dom.dual`, `w2.cod = w1.dom`,
    AND STILL forces **`w1.chi = (0, 0)` AND `w2.chi = (0, 0)`**! -/
theorem theorem_dag_commutator_forces_zero_grade
    {w1 w2 c : TypedWire} (h : tryDagComm w1 w2 = some c) :
    w1.cod = w1.dom.dual ∧ w2.dom = w1.dom.dual ∧ w2.cod = w1.dom ∧
    w1.chi = gradeZero ∧ w2.chi = gradeZero := by
  unfold tryDagComm at h
  cases h1 : tryComp w1.dag w2.dag with
  | none => rw [h1] at h; cases h
  | some c1 =>
    rw [h1] at h
    dsimp only at h
    cases h2 : tryComp w2 c1 with
    | none => rw [h2] at h; cases h
    | some c2 =>
      rw [h2] at h
      dsimp only at h
      have s1 := tryComp_some_spec h1
      have s2 := tryComp_some_spec h2
      have s3 := tryComp_some_spec h
      -- s1: w2.dom.dual = w1.cod.dual, c1.dom = w2.cod.dual, c1.cod = w1.dom.dual
      -- s2: c1.cod = w2.dom, c2.dom = c1.dom, c2.cod = w2.cod
      -- s3: c2.cod = w1.dom
      have h_w2d_w1c : w2.dom = w1.cod := BKObj.dual_inj s1.1
      have h_w2d_eq : w2.dom = w1.dom.dual := s2.1.symm.trans s1.2.2
      have h_w1c_eq : w1.cod = w1.dom.dual := h_w2d_w1c.symm.trans h_w2d_eq
      have h_w2c_eq : w2.cod = w1.dom := s2.2.2.symm.trans s3.1
      have hchi1 : w1.chi = gradeZero := by
        have hb := w1.morph.boxOk
        have hs := w1.morph.slot0Ok
        have hbox_eq : w1.cod.boxDepth = w1.dom.boxDepth := by
          simpa [BKObj.dual] using congrArg BKObj.boxDepth h_w1c_eq
        have hs0_eq : w1.cod.slotSig.slot0Depth = w1.dom.slotSig.slot0Depth := by
          simpa [BKObj.dual] using congrArg (fun X => X.slotSig.slot0Depth) h_w1c_eq
        rcases hcw : w1.morph.chi with ⟨a, b⟩
        rw [hcw] at hb hs
        simp only [TypedWire.chi, hcw, gradeZero, Prod.mk.injEq]
        exact ⟨by omega, by omega⟩
      have hchi2 : w2.chi = gradeZero := by
        have hb := w2.morph.boxOk
        have hs := w2.morph.slot0Ok
        have hbox_d : w2.dom.boxDepth = w1.dom.boxDepth := by
          simpa [BKObj.dual] using congrArg BKObj.boxDepth h_w2d_eq
        have hbox_c : w2.cod.boxDepth = w1.dom.boxDepth :=
          congrArg BKObj.boxDepth h_w2c_eq
        have hs0_d : w2.dom.slotSig.slot0Depth = w1.dom.slotSig.slot0Depth := by
          simpa [BKObj.dual] using congrArg (fun X => X.slotSig.slot0Depth) h_w2d_eq
        have hs0_c : w2.cod.slotSig.slot0Depth = w1.dom.slotSig.slot0Depth :=
          congrArg (fun X => X.slotSig.slot0Depth) h_w2c_eq
        rcases hcw : w2.morph.chi with ⟨a, b⟩
        rw [hcw] at hb hs
        simp only [TypedWire.chi, hcw, gradeZero, Prod.mk.injEq]
        exact ⟨by omega, by omega⟩
      exact ⟨h_w1c_eq, h_w2d_eq, h_w2c_eq, hchi1, hchi2⟩

/-- **HEADLINE THEOREM 4C (`theorem_bflw_commutator_square_ill_typed`)**:
    Whenever EITHER `w1` OR `w2` carries non-zero box-grade drift (`w1.chi ≠ (0, 0) ∨ w2.chi ≠ (0, 0)`
    — in particular, whenever either morphism is a `beta` dereliction `D_0` with `χ(D_0) = (-1, -1)`):
    1. Groupoid commutator `tryComm w1 w2 = none` (STATICALLY ILL-TYPED),
    2. `BFLW` commutator square `tryCommSq w1 w2 = none` (STATICALLY ILL-TYPED),
    3. Polarity-flipped dagger commutator `tryDagComm w1 w2 = none` (STATICALLY ILL-TYPED)! -/
theorem theorem_bflw_commutator_square_ill_typed
    (w1 w2 : TypedWire) (hdrift : w1.chi ≠ gradeZero ∨ w2.chi ≠ gradeZero) :
    tryComm w1 w2 = none ∧
    tryCommSq w1 w2 = none ∧
    tryDagComm w1 w2 = none := by
  have hc : tryComm w1 w2 = none := by
    cases h : tryComm w1 w2 with
    | none => rfl
    | some c =>
      have hf := theorem_commutator_forces_endo_and_zero_grade h
      rcases hdrift with h1 | h2
      · exact False.elim (h1 hf.2.2.2.1)
      · exact False.elim (h2 hf.2.2.2.2)
  have hsq : tryCommSq w1 w2 = none := by
    simp [tryCommSq, hc]
  have hd : tryDagComm w1 w2 = none := by
    cases h : tryDagComm w1 w2 with
    | none => rfl
    | some c =>
      have hf := theorem_dag_commutator_forces_zero_grade h
      rcases hdrift with h1 | h2
      · exact False.elim (h1 hf.2.2.2.1)
      · exact False.elim (h2 hf.2.2.2.2)
  exact ⟨hc, hsq, hd⟩

/-! ### 4.4 HEADLINE 4D: Typed Endomorphism Cut Dichotomy & Polarized Acyclic Box-Typed `R_zz = 0` -/

/-- Exact 3-way classification of any typed composition `g ∘ₘ h : BKMorph A A` landing at fixed `A`. -/
def isTypedDirectZeroCut {A B : BKObj} (h : BKMorph A B) (g : BKMorph B A) : Prop :=
  B = A ∧ h.chi = gradeZero ∧ g.chi = gradeZero

def isTypedOppDriftCut {A B : BKObj} (h : BKMorph A B) (g : BKMorph B A) : Prop :=
  B ≠ A ∧ h.chi ≠ gradeZero ∧ g.chi ≠ gradeZero ∧ g.chi = gradeNeg h.chi

def isTypedPolFlipZeroCut {A B : BKObj} (h : BKMorph A B) (g : BKMorph B A) : Prop :=
  B = A.dual ∧ h.chi = gradeZero ∧ g.chi = gradeZero ∧
  tryComp (TypedWire.pack h) (TypedWire.pack h) = none ∧
  tryComp (TypedWire.pack g) (TypedWire.pack g) = none

/-- **Theorem 4.4 (`theorem_typed_endo_cut_dichotomy`)**:
    EVERY typed composition `g ∘ₘ h : BKMorph A A` (with intermediate interface `B`) falls into
    EXACTLY ONE of three mutually exclusive regimes:
    1. `isTypedDirectZeroCut` (`B = A`, `(0,0) + (0,0)` — direct `R_zz` cut at fixed `A`),
    2. `isTypedOppDriftCut` (`B ≠ A`, `χ(h) ≠ (0,0) ∧ χ(g) = -χ(h) ≠ (0,0)` — exact opposite-grade drift compensation!),
    3. `isTypedPolFlipZeroCut` (`B = A.dual`, `χ = (0,0)` — cross-polarity pair where NEITHER `h` nor `g` can self-compose!). -/
theorem theorem_typed_endo_cut_dichotomy {A B : BKObj}
    (h : BKMorph A B) (g : BKMorph B A) :
    isTypedDirectZeroCut h g ∨ isTypedOppDriftCut h g ∨ isTypedPolFlipZeroCut h g := by
  have hcomp0 : gradeAdd g.chi h.chi = gradeZero := by
    have := theorem_endo_implies_zero_grade (g ∘ₘ h)
    exact this
  have hg_neg : g.chi = gradeNeg h.chi := by
    rw [gradeAdd_comm] at hcomp0
    exact (gradeAdd_eq_zero_iff h.chi g.chi).mp hcomp0
  by_cases hchi : h.chi = gradeZero
  · have hg0 : g.chi = gradeZero := by rw [hg_neg, hchi, gradeNeg_zero]
    have hbox : B.boxDepth = A.boxDepth := by
      have := h.boxOk; rw [hchi] at this; simp [gradeZero] at this; exact this
    have hs0 : B.slotSig.slot0Depth = A.slotSig.slot0Depth := by
      have := h.slot0Ok; rw [hchi] at this; simp [gradeZero] at this; exact this
    have har : B.slotSig.arity = A.slotSig.arity := h.arityOk
    have hsig : B.slotSig = A.slotSig := by
      rcases A with ⟨pa, da, ⟨s0a, ara⟩⟩
      rcases B with ⟨pb, db, ⟨s0b, arb⟩⟩
      dsimp only at hs0 har
      subst hs0; subst har; rfl
    by_cases hpol : B.pol = A.pol
    · left
      have hBA : B = A := by
        rcases A with ⟨pa, da, sa⟩; rcases B with ⟨pb, db, sb⟩
        dsimp only at hpol hbox hsig
        subst hpol; subst hbox; subst hsig; rfl
      exact ⟨hBA, hchi, hg0⟩
    · right; right
      have hpol_flip : B.pol = A.pol.flip := by
        cases hpa : A.pol <;> cases hpb : B.pol <;> simp [hpa, hpb, Pol.flip] at hpol ⊢
      have hBdual : B = A.dual := by
        rcases A with ⟨pa, da, sa⟩; rcases B with ⟨pb, db, sb⟩
        dsimp only [BKObj.dual] at hpol_flip hbox hsig ⊢
        subst hpol_flip; subst hbox; subst hsig; rfl
      have hh_no := (theorem_polarity_reversing_cannot_self_compose h (fun hp => hpol hp.symm)).2.1
      have hg_no := (theorem_polarity_reversing_cannot_self_compose g hpol).2.1
      exact ⟨hBdual, hchi, hg0, hh_no, hg_no⟩
  · right; left
    have hne : B ≠ A := fun heq => (theorem_nonzero_grade_no_endomorphism h hchi).1 heq.symm
    have hgnz : g.chi ≠ gradeZero := by rw [hg_neg]; exact gradeNeg_ne_zero hchi
    exact ⟨hne, hchi, hgnz, hg_neg⟩

/-- Node in a **Polarized Acyclic Box-Typed Diagram (`PolarizedAcyclicBoxDAG`)**:
    models schedule-free bookkeeping composition in `B_S8S10` where every `beta` carries
    non-zero drift `χ(D_0) = (-1, -1)` and every node carries an exact `TypedWire`. -/
inductive BoxTypedNode where
  | betaLeaf  (A : BKObj)                                        -- `betaDerelict A : A → A.exit0`, `χ = (-1,-1)`
  | enterLeaf (A : BKObj)                                        -- `boxEnter0 A : A → A.enter0`, `χ = (+1,+1)`
  | driftLeaf (A : BKObj) (m : Nat) (isPos : Bool)               -- `shiftGen m isPos A`, `χ ≠ (0,0)`
  | dualNode  (src : Nat)                                        -- `dag` involution
  | compNode  (gIdx hIdx : Nat)                                  -- typed composition `g ∘ₘ h`
  deriving Repr, DecidableEq

/-- Exact `TypedWire` semantics of a node in a `PolarizedAcyclicBoxDAG`. -/
structure PolarizedAcyclicBoxDAG where
  size      : Nat
  node      : Nat → BoxTypedNode
  wire      : Nat → TypedWire
  -- Strict topological acyclicity of the DAG
  topOrd    : ∀ i, i < size → match node i with
    | .betaLeaf _      => True
    | .enterLeaf _     => True
    | .driftLeaf _ _ _ => True
    | .dualNode s      => s < i
    | .compNode g h    => g < i ∧ h < i
  -- Exact static typing of every node in `B_S8S10`
  wireOk    : ∀ i, i < size → match node i with
    | .betaLeaf A        => wire i = TypedWire.pack (BKMorph.betaDerelict A)
    | .enterLeaf A       => wire i = TypedWire.pack (BKMorph.boxEnter0 A)
    | .driftLeaf A m p   => wire i = TypedWire.pack (BKMorph.shiftGen m p A)
    | .dualNode s        => wire i = (wire s).dag
    | .compNode g h      => tryComp (wire g) (wire h) = some (wire i)
  -- Polarized Acyclic Box-Typing Discipline:
  -- Every composed wire has strictly distinct intermediate interface (`cod(h) ≠ dom(h)` OR
  -- `cod(g) ≠ dom(g)`), enforced whenever the object-level box-transition graph is acyclic
  -- (equivalently: every wire carries a strict non-looping interface or `opp_drift_comp` cut,
  -- blocking fixed-object `(0,0) + (0,0)` self-composition!).
  boxAcyclic : ∀ i, i < size → match node i with
    | .compNode g h =>
        (wire h).dom ≠ (wire h).cod ∨ (wire g).dom ≠ (wire g).cod
    | _ => True

/-- Exact direct zero-plus-zero resonance depth `R_zz(i)` on a `PolarizedAcyclicBoxDAG`:
    counts nested `compNode g h` where BOTH children have `chi = (0, 0)` AND fixed-polarity
    endomorphism typing (`dom = cod`, i.e., `isTypedDirectZeroCut`). -/
def PolarizedAcyclicBoxDAG.rzzAt (D : PolarizedAcyclicBoxDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .betaLeaf _      => 0
      | .enterLeaf _     => 0
      | .driftLeaf _ _ _ => 0
      | .dualNode s      =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.rzzAt s
      | .compNode g hIdx =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1
        have _ : hIdx < i := hgh.2
        let base := max (D.rzzAt g) (D.rzzAt hIdx)
        if isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi &&
           ((D.wire g).dom == (D.wire g).cod) && ((D.wire hIdx).dom == (D.wire hIdx).cod) then
          base + 1
        else
          base
    else 0
termination_by i => i

/-- **Object-Acyclic Potential Sufficiency**:
    ANY typed DAG whose wires strictly advance a box/object rank potential `Φ : BKObj → Int`
    (`Φ(dom) ≠ Φ(cod)` on every wire) AUTOMATICALLY satisfies `boxAcyclic`! -/
theorem strict_object_rank_implies_boxAcyclic
    (wire : Nat → TypedWire) (Φ : BKObj → Int) (size : Nat)
    (hstrict : ∀ i, i < size → Φ (wire i).dom ≠ Φ (wire i).cod) :
    ∀ g h, g < size → h < size → (wire h).dom ≠ (wire h).cod ∨ (wire g).dom ≠ (wire g).cod := by
  intro g h _ hh
  left
  intro heq
  exact hstrict h hh (congrArg Φ heq)

/-- **HEADLINE THEOREM 4D (`theorem_acyclic_box_diagram_rzz_zero`) — Schedule-Free `R_zz = 0`**:
    In EVERY `PolarizedAcyclicBoxDAG` (where every `beta` carries `χ(D_0) = (-1, -1)` and every
    cut obeys polarized acyclic box-typing):
    1. Every `betaLeaf A` has `χ = (-1, -1) ≠ (0, 0)`, cannot self-compose, and blocks `BFLW`
       commutator squares (`tryCommSq = none`),
    2. **Direct zero-plus-zero resonance depth is IDENTICALLY ZERO: `∀ i < D.size, D.rzzAt i = 0`**
       — completely schedule-independent! -/
theorem theorem_acyclic_box_diagram_rzz_zero (D : PolarizedAcyclicBoxDAG) :
    (∀ i, i < D.size → D.rzzAt i = 0) ∧
    (∀ i A, i < D.size → D.node i = .betaLeaf A →
      (D.wire i).chi = (-1, -1) ∧
      tryComp (D.wire i) (D.wire i) = none ∧
      (∀ w2, tryCommSq (D.wire i) w2 = none)) := by
  refine ⟨?_, ?_⟩
  · intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      rw [PolarizedAcyclicBoxDAG.rzzAt]
      simp only [hi, dite_true]
      have htop := D.topOrd i hi
      have hacy := D.boxAcyclic i hi
      split
      · rfl
      · rfl
      · rfl
      · rename_i s hnd
        rw [hnd] at htop
        exact ih s htop (Nat.lt_trans htop hi)
      · rename_i g hIdx hnd
        rw [hnd] at htop hacy
        have hg0 := ih g htop.1 (Nat.lt_trans htop.1 hi)
        have hh0 := ih hIdx htop.2 (Nat.lt_trans htop.2 hi)
        have hfalse :
            (isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi &&
             ((D.wire g).dom == (D.wire g).cod) && ((D.wire hIdx).dom == (D.wire hIdx).cod)) = false := by
          rcases hacy with hneH | hneG
          · have hb : ((D.wire hIdx).dom == (D.wire hIdx).cod) = false := beq_false_of_ne hneH
            simp [hb]
          · have hb : ((D.wire g).dom == (D.wire g).cod) = false := beq_false_of_ne hneG
            simp [hb]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hg0, hh0]
        rfl
  · intro i A hi hnd
    have hw := D.wireOk i hi
    rw [hnd] at hw
    rw [hw]
    have hbeta := theorem_beta_derelict_and_enter_no_endomorphism A
    refine ⟨hbeta.1, hbeta.2.2.1, ?_⟩
    intro w2
    exact (theorem_bflw_commutator_square_ill_typed _ w2
      (Or.inl (fun hc => by cases hc))).2.1

/-! ### 4.5 HEADLINE 4E: Exact Separation — Untyped `F`-SLPs vs. Typed `B_S8S10` (`[机证]`) -/

/-- Untyped Straight-Line Program over Thompson's group `F` (`UntypedFSLP`):
    permits unconstrained composition, commutators `[g, h]`, and iterated squaring `[g, h]^(2^d)`
    with ZERO polarity or box-depth typing! -/
inductive UntypedFSLP where
  | gen  (slot : Nat) (isPos : Bool)
  | inv  (u : UntypedFSLP)
  | comp (u v : UntypedFSLP)
  | comm (u v : UntypedFSLP)
  | sq   (u : UntypedFSLP)
  deriving Repr, DecidableEq

def UntypedFSLP.eval : UntypedFSLP → FRope
  | .gen m p  => FRope.gen m p
  | .inv u    => u.eval.inv
  | .comp u v => FRope.mul u.eval v.eval
  | .comm u v => FRope.comm u.eval v.eval
  | .sq u     => FRope.sq u.eval

/-- Direct `(0, 0) + (0, 0)` resonance depth `R_zz` on an `UntypedFSLP`. -/
def UntypedFSLP.rzzDepth : UntypedFSLP → Nat
  | .gen _ _  => 0
  | .inv u    => u.rzzDepth
  | .comp u v =>
      let b := max u.rzzDepth v.rzzDepth
      if isZeroGrade u.eval.chi && isZeroGrade v.eval.chi then b + 1 else b
  | .comm u v => max u.rzzDepth v.rzzDepth
  | .sq u     =>
      if isZeroGrade u.eval.chi then u.rzzDepth + 1 else u.rzzDepth

/-- Concrete untyped `BFLW` base commutator `c := [D_0, D_1]` (using beta dereliction `D_0` and `D_1`). -/
def bflwBaseCommSLP : UntypedFSLP :=
  .comm (.gen 0 false) (.gen 1 false)

/-- Iterated untyped `BFLW` commutator squares `[D_0, D_1]^(2^d)` (`d = 1` is literally `[D_0, D_1]^2`!). -/
def bflwIterSqSLP : Nat → UntypedFSLP
  | 0     => bflwBaseCommSLP
  | d + 1 => .sq (bflwIterSqSLP d)

theorem bflwBaseCommSLP_chi : bflwBaseCommSLP.eval.chi = gradeZero :=
  FRope.chi_comm (FRope.gen 0 false) (FRope.gen 1 false)

theorem bflwIterSqSLP_chi (d : Nat) : (bflwIterSqSLP d).eval.chi = gradeZero := by
  induction d with
  | zero => exact bflwBaseCommSLP_chi
  | succ k ih =>
    simp only [bflwIterSqSLP, UntypedFSLP.eval, FRope.sq, FRope.chi_mul, ih, gradeAdd_zero_left]

theorem bflwIterSqSLP_rzzDepth (d : Nat) : (bflwIterSqSLP d).rzzDepth = d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    change (if isZeroGrade (bflwIterSqSLP k).eval.chi then (bflwIterSqSLP k).rzzDepth + 1
            else (bflwIterSqSLP k).rzzDepth) = k + 1
    rw [bflwIterSqSLP_chi k, ih]
    rfl

/-- Open-closed dyadic interval `(1/2, 1]`: `2^k < 2p ∧ p ≤ 2^k`. -/
def InHalfOne (d : Dyadic) : Prop :=
  dyadicScale d.k < 2 * d.p ∧ d.p ≤ dyadicScale d.k

/-- Strict rational order `d1 < d2` on `Dyadic`. -/
def dyadicLt (d1 d2 : Dyadic) : Prop :=
  d1.p * dyadicScale d2.k < d2.p * dyadicScale d1.k

theorem dyadicLt_ne {d1 d2 : Dyadic} (h : dyadicLt d1 d2) : ¬ dyadicEq d1 d2 := by
  unfold dyadicLt at h
  unfold dyadicEq
  omega

theorem dyadicLt_trans {d1 d2 d3 : Dyadic} (h12 : dyadicLt d1 d2) (h23 : dyadicLt d2 d3) :
    dyadicLt d1 d3 := by
  unfold dyadicLt at h12 h23 ⊢
  have hs1 := dyadicScale_pos d1.k
  have hs2 := dyadicScale_pos d2.k
  have hs3 := dyadicScale_pos d3.k
  have h1 : (d1.p * dyadicScale d2.k) * dyadicScale d3.k <
      (d2.p * dyadicScale d1.k) * dyadicScale d3.k := by
    have hd : 0 < (d2.p * dyadicScale d1.k - d1.p * dyadicScale d2.k) * dyadicScale d3.k :=
      Int.mul_pos (by omega) hs3
    rw [Int.sub_mul] at hd; omega
  have h2 : (d2.p * dyadicScale d3.k) * dyadicScale d1.k <
      (d3.p * dyadicScale d2.k) * dyadicScale d1.k := by
    have hd : 0 < (d3.p * dyadicScale d2.k - d2.p * dyadicScale d3.k) * dyadicScale d1.k :=
      Int.mul_pos (by omega) hs1
    rw [Int.sub_mul] at hd; omega
  have ha : (d1.p * dyadicScale d2.k) * dyadicScale d3.k =
      (d1.p * dyadicScale d3.k) * dyadicScale d2.k := by
    rw [Int.mul_assoc, Int.mul_comm (dyadicScale d2.k), ← Int.mul_assoc]
  have hb : (d2.p * dyadicScale d1.k) * dyadicScale d3.k =
      (d2.p * dyadicScale d3.k) * dyadicScale d1.k := by
    rw [Int.mul_assoc, Int.mul_comm (dyadicScale d1.k), ← Int.mul_assoc]
  have hc : (d3.p * dyadicScale d2.k) * dyadicScale d1.k =
      (d3.p * dyadicScale d1.k) * dyadicScale d2.k := by
    rw [Int.mul_assoc, Int.mul_comm (dyadicScale d2.k), ← Int.mul_assoc]
  have hlt : (d1.p * dyadicScale d3.k) * dyadicScale d2.k <
      (d3.p * dyadicScale d1.k) * dyadicScale d2.k := by omega
  by_cases hres : d1.p * dyadicScale d3.k < d3.p * dyadicScale d1.k
  · exact hres
  · have hge : 0 ≤ (d1.p * dyadicScale d3.k - d3.p * dyadicScale d1.k) * dyadicScale d2.k :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hge; omega

theorem dyadicLt_of_eq_left {d1 d1' d2 : Dyadic} (heq : dyadicEq d1 d1') (hlt : dyadicLt d1' d2) :
    dyadicLt d1 d2 := by
  unfold dyadicEq at heq
  unfold dyadicLt at hlt ⊢
  have hs1 := dyadicScale_pos d1.k
  have hs1' := dyadicScale_pos d1'.k
  have hs2 := dyadicScale_pos d2.k
  have hmul : (d1'.p * dyadicScale d2.k) * dyadicScale d1.k <
      (d2.p * dyadicScale d1'.k) * dyadicScale d1.k := by
    have hd : 0 < (d2.p * dyadicScale d1'.k - d1'.p * dyadicScale d2.k) * dyadicScale d1.k :=
      Int.mul_pos (by omega) hs1
    rw [Int.sub_mul] at hd; omega
  have hL : (d1'.p * dyadicScale d2.k) * dyadicScale d1.k =
      (d1.p * dyadicScale d2.k) * dyadicScale d1'.k := by
    calc
      (d1'.p * dyadicScale d2.k) * dyadicScale d1.k
          = (d1'.p * dyadicScale d1.k) * dyadicScale d2.k := by
            rw [Int.mul_assoc, Int.mul_comm (dyadicScale d2.k), ← Int.mul_assoc]
      _   = (d1.p * dyadicScale d1'.k) * dyadicScale d2.k := by rw [← heq]
      _   = (d1.p * dyadicScale d2.k) * dyadicScale d1'.k := by
            rw [Int.mul_assoc, Int.mul_comm (dyadicScale d1'.k), ← Int.mul_assoc]
  have hR : (d2.p * dyadicScale d1'.k) * dyadicScale d1.k =
      (d2.p * dyadicScale d1.k) * dyadicScale d1'.k := by
    rw [Int.mul_assoc, Int.mul_comm (dyadicScale d1'.k), ← Int.mul_assoc]
  rw [hL, hR] at hmul
  by_cases hres : d1.p * dyadicScale d2.k < d2.p * dyadicScale d1.k
  · exact hres
  · have hge : 0 ≤ (d1.p * dyadicScale d2.k - d2.p * dyadicScale d1.k) * dyadicScale d1'.k :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hge; omega

theorem InHalfOne_of_dyadicEq {d1 d2 : Dyadic} (heq : dyadicEq d1 d2) (h2 : InHalfOne d2) :
    InHalfOne d1 := by
  rcases h2 with ⟨hlo, hhi⟩
  have hs1 := dyadicScale_pos d1.k
  have hs2 := dyadicScale_pos d2.k
  have h1hi : d1.p ≤ dyadicScale d1.k := by
    have := (dyadicEq_le_iff heq 1).mpr (by simpa [Int.one_mul] using hhi)
    simpa [Int.one_mul] using this
  have h1lo : dyadicScale d1.k < 2 * d1.p := by
    by_cases h : dyadicScale d1.k < 2 * d1.p
    · exact h
    · have hge : 0 ≤ (dyadicScale d1.k - 2 * d1.p) * dyadicScale d2.k :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul, Int.mul_assoc, heq] at hge
      have hgt : 0 < (2 * d2.p - dyadicScale d2.k) * dyadicScale d1.k :=
        Int.mul_pos (by omega) hs1
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm (dyadicScale d2.k)] at hgt
      omega
  exact ⟨h1lo, h1hi⟩

/-- Exact contraction lemma: `c = [D_0, D_1]` maps `(1/2, 1]` strictly downward into `(1/2, 1]`! -/
theorem bflwBaseComm_contracts_halfOne (d : Dyadic) (hd : InHalfOne d) :
    InHalfOne (dyadicEval bflwBaseCommSLP.eval d) ∧
    dyadicLt (dyadicEval bflwBaseCommSLP.eval d) d := by
  rcases hd with ⟨hlo, hhi⟩
  have hM := dyadicScale_pos d.k
  -- Compute `bflwBaseCommSLP.eval.word`: `[D_0, D_1, x_0, x_1]`
  have hw : bflwBaseCommSLP.eval.word =
      [{ slot := 0, isPos := false }, { slot := 1, isPos := false },
       { slot := 0, isPos := true }, { slot := 1, isPos := true }] := rfl
  unfold dyadicEval
  rw [hw]
  simp only [dyadicEvalList]
  -- Step 1: x_1(d) = d since d.p ≤ 1 * M
  have s1 : dyadicGen { slot := 1, isPos := true } d = d := by
    unfold dyadicGen
    have hle : d.p ≤ ((1 : Nat) : Int) * dyadicScale d.k := by
      rw [Int.natCast_one, Int.one_mul]; exact hhi
    simp only [↓reduceIte, hle]
  rw [s1]
  -- Step 2: x_0(d) = (2 * d.p, d.k) since 0 < d.p ≤ M
  have s2 : dyadicGen { slot := 0, isPos := true } d = { p := 2 * d.p, k := d.k } := by
    unfold dyadicGen
    simp only [↓reduceIte, Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.one_mul, Int.sub_zero]
    rw [if_neg (by omega : ¬ d.p ≤ 0), if_pos hhi]
  rw [s2]
  -- Step 3: D_1(2*d.p, d.k) = (2*d.p + M, d.k + 1) since M < 2*d.p ≤ 3*M
  have s3 : dyadicGen { slot := 1, isPos := false } { p := 2 * d.p, k := d.k } =
      { p := 2 * d.p + dyadicScale d.k, k := d.k + 1 } := by
    unfold dyadicGen
    simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_one, Int.one_mul]
    rw [if_neg (by omega : ¬ 2 * d.p ≤ dyadicScale d.k),
        if_pos (by have : (1 + 2 : Int) * dyadicScale d.k = 3 * dyadicScale d.k := rfl; rw [this]; omega)]
  rw [s3]
  -- Step 4: D_0(2*d.p + M, d.k + 1) = (2*d.p + M, d.k + 2) since 0 < 2*d.p + M ≤ 2 * (2*M) = 4*M
  have s4 : dyadicGen { slot := 0, isPos := false } { p := 2 * d.p + dyadicScale d.k, k := d.k + 1 } =
      { p := 2 * d.p + dyadicScale d.k, k := d.k + 2 } := by
    unfold dyadicGen
    simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.add_zero]
    rw [if_neg (by omega : ¬ 2 * d.p + dyadicScale d.k ≤ 0),
        if_pos (by rw [dyadicScale_succ]; omega)]
  rw [s4]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only; rw [dyadicScale_succ, dyadicScale_succ]; omega
  · dsimp only; rw [dyadicScale_succ, dyadicScale_succ]; omega
  · unfold dyadicLt
    dsimp only
    rw [dyadicScale_succ, dyadicScale_succ]
    have hdiff : 0 < (2 * d.p - dyadicScale d.k) * dyadicScale d.k := Int.mul_pos (by omega) hM
    rw [Int.sub_mul] at hdiff
    rw [Int.add_mul]
    have h4 : d.p * (2 * (2 * dyadicScale d.k)) = 4 * (d.p * dyadicScale d.k) := by
      rw [← Int.mul_assoc, Int.mul_comm d.p 2, Int.mul_assoc, ← Int.mul_assoc d.p 2,
          Int.mul_comm d.p 2, Int.mul_assoc, ← Int.mul_assoc]; rfl
    have h2 : (2 * d.p) * dyadicScale d.k = 2 * (d.p * dyadicScale d.k) := Int.mul_assoc 2 d.p _
    rw [h2] at hdiff
    rw [h4, h2]
    omega

/-- **Theorem 4.5 (`bflwIterSqSLP_nontrivial_in_thompsonF`)**:
    For EVERY `d : Nat`, the untyped `BFLW` iterated commutator square `[D_0, D_1]^(2^d)` is
    **GENUINELY NON-TRIVIAL IN THOMPSON'S GROUP `F`** (`¬ ThompsonEquiv (bflwIterSqSLP d).eval FRope.one`)! -/
theorem bflwIterSqSLP_nontrivial_in_thompsonF (d : Nat) :
    ¬ ThompsonEquiv (bflwIterSqSLP d).eval FRope.one := by
  have hcontract : ∀ m : Nat, ∀ x : Dyadic, InHalfOne x →
      InHalfOne (dyadicEval (bflwIterSqSLP m).eval x) ∧
      dyadicLt (dyadicEval (bflwIterSqSLP m).eval x) x := by
    intro m
    induction m with
    | zero => exact bflwBaseComm_contracts_halfOne
    | succ k ih =>
      intro x hx
      have h1 := ih x hx
      have h2 := ih (dyadicEval (bflwIterSqSLP k).eval x) h1.1
      have hmul : dyadicEq (dyadicEval (bflwIterSqSLP (k + 1)).eval x)
          (dyadicEval (bflwIterSqSLP k).eval (dyadicEval (bflwIterSqSLP k).eval x)) :=
        dyadicEval_mul (bflwIterSqSLP k).eval (bflwIterSqSLP k).eval x
      exact ⟨InHalfOne_of_dyadicEq hmul h2.1,
             dyadicLt_of_eq_left hmul (dyadicLt_trans h2.2 h1.2)⟩
  intro hEq
  have h1 : InHalfOne { p := 1, k := 0 } := by
    unfold InHalfOne dyadicScale; simp
  have hlt := (hcontract d { p := 1, k := 0 } h1).2
  have hev := theorem_thompsonEquiv_preserves_dyadic hEq { p := 1, k := 0 }
  exact dyadicLt_ne hlt hev

/-- **HEADLINE THEOREM 4E (`theorem_typed_vs_untyped_bflw_separation`) —
    Exact Separation between Typed `B_S8S10` and Untyped `F`-SLPs**:
    For EVERY depth `d : Nat`, EVERY pair of objects `A, C : BKObj`, and EVERY typed realizations
    `g : BKMorph A B` of `D_0` (`χ = (-1, -1)`) and `h : BKMorph C D` of `D_1` (`χ = (0, -1)`):
    1. **Untyped `F`-SLP (`bflwIterSqSLP d`)**: succeeds freely with `χ = (0, 0)`, unbounded
       direct zero-drift resonance depth **`R_zz = d → ∞`**, and is **genuinely non-trivial in
       Thompson's group `F`** (`¬ ThompsonEquiv _ FRope.one`);
    2. **Typed `B_S8S10` (`TypedWire.pack g`, `TypedWire.pack h`)**:
       - `tryComp (pack g) (pack g) = none` (cannot self-compose `D_0`),
       - `tryComm (pack g) (pack h) = none` (`[D_0, D_1]` is STATICALLY ILL-TYPED),
       - `tryCommSq (pack g) (pack h) = none` (`[D_0, D_1]^2` is STATICALLY ILL-TYPED),
       - `tryDagComm (pack g) (pack h) = none` (`[D_0, D_1]_†` is STATICALLY ILL-TYPED)! -/
theorem theorem_typed_vs_untyped_bflw_separation
    (d : Nat) {A B C D : BKObj}
    (g : BKMorph A B) (hg : g.chi = (-1, -1))
    (h : BKMorph C D) (hh : h.chi = (0, -1)) :
    -- Untyped F-SLP side: genuinely non-trivial in Thompson F with chi = (0,0) and R_zz = d
    ((bflwIterSqSLP d).eval.chi = gradeZero ∧
     (bflwIterSqSLP d).rzzDepth = d ∧
     ¬ ThompsonEquiv (bflwIterSqSLP d).eval FRope.one) ∧
    -- Typed B_S8S10 side: every untyped BFLW construction is statically ill-typed!
    (tryComp (TypedWire.pack g) (TypedWire.pack g) = none ∧
     tryComp (TypedWire.pack h) (TypedWire.pack h) = none ∧
     tryComm (TypedWire.pack g) (TypedWire.pack h) = none ∧
     tryCommSq (TypedWire.pack g) (TypedWire.pack h) = none ∧
     tryDagComm (TypedWire.pack g) (TypedWire.pack h) = none) := by
  have hgnz : g.chi ≠ gradeZero := by rw [hg]; decide
  have hhnz : h.chi ≠ gradeZero := by rw [hh]; decide
  have hno1 := (theorem_nonzero_grade_no_endomorphism g hgnz).2.1
  have hno2 := (theorem_nonzero_grade_no_endomorphism h hhnz).2.1
  have hcomm := theorem_bflw_commutator_square_ill_typed
    (TypedWire.pack g) (TypedWire.pack h) (Or.inl hgnz)
  exact ⟨⟨bflwIterSqSLP_chi d, bflwIterSqSLP_rzzDepth d, bflwIterSqSLP_nontrivial_in_thompsonF d⟩,
         ⟨hno1, hno2, hcomm.1, hcomm.2.1, hcomm.2.2⟩⟩


-- =============================================================================
-- PART 5: Honest `[开放]` Open Frontier Obligations (Zero Custom Axioms!) &
--         Grand Synthesis Master Theorem (`track35a_polarized_bk_multicategory_master`)
-- =============================================================================

/-- `[开放]` Open Frontier Obligation A (`OpenObligation_UntypedClosedUTLC_BoxAcyclicity`):
    Stated purely as a Lean `Prop` (ZERO custom axioms!).
    While Part 4 proves unconditionally that EVERY `PolarizedAcyclicBoxDAG` obeys `R_zz = 0`
    and statically rejects untyped `BFLW` commutator squares, arbitrary untyped closed λ-terms
    (`Y`, `Θ`, `(λm. m m)`) invoke the monoidal `trace` feedback operator, which CAN dynamically
    close opposite-drift loops (`opp_drift_comp` returning to a previously visited `BKObj`).
    Proving unconditionally that every reachable closed-UTLC traced diagram in `B_S8S10` admits a
    `PolarizedAcyclicBoxDAG` realization (hence `R_zz = 0` for ALL closed UTLC!) remains the
    exact `[开放]` categorical bridge to unconditional `R_zz = 0`. -/
def OpenObligation_UntypedClosedUTLC_BoxAcyclicity
    (ClosedUTLCTraces : Type) (realizes : ClosedUTLCTraces → PolarizedAcyclicBoxDAG → Prop) : Prop :=
  ∀ τ : ClosedUTLCTraces, ∃ D : PolarizedAcyclicBoxDAG, realizes τ D

/-- Conditional bridge (`[机证]`): closing `OpenObligation_UntypedClosedUTLC_BoxAcyclicity`
    immediately yields unconditional `R_zz = 0` across the ENTIRE closed-UTLC trace family! -/
theorem theorem_open_boxAcyclicity_implies_universal_rzz_zero
    {ClosedUTLCTraces : Type}
    {realizes : ClosedUTLCTraces → PolarizedAcyclicBoxDAG → Prop}
    (hOpen : OpenObligation_UntypedClosedUTLC_BoxAcyclicity ClosedUTLCTraces realizes) :
    ∀ τ : ClosedUTLCTraces, ∃ D : PolarizedAcyclicBoxDAG,
      realizes τ D ∧ (∀ i, i < D.size → D.rzzAt i = 0) := by
  intro τ
  rcases hOpen τ with ⟨D, hD⟩
  exact ⟨D, hD, (theorem_acyclic_box_diagram_rzz_zero D).1⟩

/-- `[开放]` Open Frontier Obligation B (`OpenObligation_TracedLoopAmplificationCap`):
    Pure `Prop` (ZERO custom axioms!): states that opposite-drift traced loops (`opp_drift_comp`
    returning to `A` via `B ≠ A`) in reachable closed-UTLC diagrams admit a constant (`O(1)`)
    amplifying nesting bound (empirically `R_ca ≤ 1` in Sprint 34). -/
def OpenObligation_TracedLoopAmplificationCap
    (ClosedUTLCTraces : Type) (ampDepth : ClosedUTLCTraces → Nat) : Prop :=
  ∃ C : Nat, ∀ τ : ClosedUTLCTraces, ampDepth τ ≤ C

/-- **GRAND SYNTHESIS MASTER THEOREM (`track35a_polarized_bk_multicategory_master`)**:
    Bundles all five headline machine-checked theorems of Track 35A (`B_S8S10`) into a single
    standalone `Init`-only Lean 4.24.0 theorem with ZERO `sorry` and ZERO custom axioms:
    1. Exact Polarized Dagger-Groupoid laws on `B_S8S10` (`comp_assoc`, `id`, `inv`,
       polarity-flipping `dag` involution with `χ(dag g) = -χ(g)` and Thompson-$F$ congruence);
    2. All 7 S8S10 local rewrite rules (`era`, `demand`, `dupAnn`, `dupComm`, `dupLam`, `dupApp`,
       `beta`) are interface-preserving typed 2-cells in the traced monoidal multicategory `BKDiagram`,
       satisfying exact schedule-independent parallel & sequential diamond properties;
    3. Polarity-reversing (`A → A⊥`) and non-zero box-grade (`χ ≠ (0,0)`) endomorphism obstructions
       (`tryComp = none`, `tryPow (n+2) = none`, `tryComm = none`, `tryCommSq = none`, `tryDagComm = none`);
    4. Schedule-free `R_zz = 0` in every `PolarizedAcyclicBoxDAG` + exact 3-way typed cut dichotomy;
    5. Exact Separation between untyped `F`-SLPs (`[D_0, D_1]^(2^d)` genuinely non-trivial in
       Thompson's group `F` with `χ = (0,0)` and `R_zz = d → ∞`) and typed `B_S8S10` morphisms! -/
theorem track35a_polarized_bk_multicategory_master :
    -- (1) Polarity involution & Polarized Dagger-Groupoid B_S8S10
    (∀ A : BKObj, A.dual.dual = A ∧ A.dual ≠ A) ∧
    (∀ {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B),
      (g ∘ₘ h).dag = h.dag ∘ₘ g.dag ∧ g.dag.chi = gradeNeg g.chi) ∧
    -- (2) All 7 S8S10 rules are typed 2-cells + schedule-free parallel diamond
    (∀ (A B F : BKObj) (ℓ₁ ℓ₂ : Nat), ℓ₁ ≠ ℓ₂ → ∀ r : S8S10RuleFamily,
      BKRewrite (ruleLHS A B F ℓ₁ ℓ₂ r) (ruleRHS A B F ℓ₁ ℓ₂ r)) ∧
    (∀ {Γ₁ Δ₁ Γ₂ Δ₂ : BKInterface} {f f' : BKDiagram Γ₁ Δ₁} {g g' : BKDiagram Γ₂ Δ₂},
      BKRewrite f f' → BKRewrite g g' →
      ∃ dFinal : BKDiagram (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂),
        BKRewrite (BKDiagram.par f' g) dFinal ∧ BKRewrite (BKDiagram.par f g') dFinal) ∧
    -- (3) Polarity-reversing & non-zero-grade endomorphism obstructions
    (∀ {A : BKObj} (g : BKMorph A A.dual),
      tryComp (TypedWire.pack g) (TypedWire.pack g) = none) ∧
    (∀ {A B : BKObj} (g : BKMorph A B), g.chi ≠ gradeZero →
      A ≠ B ∧ tryComp (TypedWire.pack g) (TypedWire.pack g) = none) ∧
    -- (4) Schedule-free R_zz = 0 in every PolarizedAcyclicBoxDAG
    (∀ D : PolarizedAcyclicBoxDAG, ∀ i, i < D.size → D.rzzAt i = 0) ∧
    -- (5) Exact Typed B_S8S10 vs. Untyped F-SLP BFLW Separation for all d
    (∀ (d : Nat) {A B C D : BKObj} (g : BKMorph A B) (h : BKMorph C D),
      g.chi = (-1, -1) → h.chi = (0, -1) →
      ((bflwIterSqSLP d).rzzDepth = d ∧ ¬ ThompsonEquiv (bflwIterSqSLP d).eval FRope.one) ∧
      (tryComm (TypedWire.pack g) (TypedWire.pack h) = none ∧
       tryCommSq (TypedWire.pack g) (TypedWire.pack h) = none ∧
       tryDagComm (TypedWire.pack g) (TypedWire.pack h) = none)) := by
  refine ⟨fun A => ⟨BKObj.dual_dual A, BKObj.dual_ne_self A⟩,
          fun g h => ⟨BKMorph.dag_comp g h, BKMorph.chi_dag g⟩,
          fun A B F ℓ₁ ℓ₂ hne r => theorem_all_s8s10_rules_are_typed_2cells A B F ℓ₁ ℓ₂ hne r,
          ?_,
          fun g => (theorem_dual_target_cannot_self_compose g).2.1,
          fun g hnz => ⟨(theorem_nonzero_grade_no_endomorphism g hnz).1,
                        (theorem_nonzero_grade_no_endomorphism g hnz).2.1⟩,
          fun D => (theorem_acyclic_box_diagram_rzz_zero D).1,
          ?_⟩
  · intro Γ₁ Δ₁ Γ₂ Δ₂ f f' g g' r₁ r₂
    rcases theorem_disjoint_redexes_diamond r₁ r₂ with ⟨dF, ⟨_, hA⟩, ⟨_, hB⟩⟩
    exact ⟨dF, hA, hB⟩
  · intro d A B C D g h hg hh
    have hsep := theorem_typed_vs_untyped_bflw_separation d g hg h hh
    exact ⟨⟨hsep.1.2.1, hsep.1.2.2⟩, ⟨hsep.2.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2⟩⟩

end S8S10.PolarizedBKMulticategory
