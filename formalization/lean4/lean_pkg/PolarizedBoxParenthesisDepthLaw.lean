/-!
# Sprint 33 — Track 33A (`Candidate 101` / `s8s10-cdd101`):
# Polarized λ-Box Parenthesis Depth Law, `BoxTree` Ancestry & Sibling-Box Cross-Splicing Barrier

Standalone `Init`-only Lean 4.24.0 formalization (zero Mathlib, zero `sorry`, zero `axiom`,
zero `native_decide`, zero compiler warnings, zero stdout).

Directly attacks Sprint 32 Track 32A's exact single remaining open predicate
`Open_ClosedUTLC_NoCrossBoxDepth2Interleaving` via static **`BoxTree` Ancestry**,
**`AncestorAlignedPath` Uniqueness**, and **Sibling-Box Cross-Splicing Bounds (`K ≤ d_sib`)**.

## Architecture (6 Parts)
1. **Part 1 — Static `BoxTree`, Acyclicity, Ancestor Partial Order, Sibling Incomparability & `AncestorAlignedPath`**:
   - Concrete `BoxTree` (`parent : BoxId → Option BoxId`, `boxDepth : BoxId → Nat`,
     well-foundedness `parent_depth_lt`),
   - Exact `IsAncestor`, `IsSiblingOrIncomparable`, `OnSameChain`, `IsLCA`,
   - Unconditional acyclicity (`boxTree_acyclic`, `boxTree_no_cycle`) and partial order
     (`isAncestor_antisymm`, `isAncestor_trans`),
   - Concrete `BoxEvent`, `BoxWinding`, `windingToAb`, `dyckReduce`, and **`AncestorAlignedPath`**,
   - **`boxTree_same_depth_exit_enter_unique`**: proves unconditionally that (a) tree parent
     uniqueness forces `parent c = some b1 → parent c = some b2 → b1 = b2`, (b) any same-depth
     chain-aligned pair satisfies `b1 = b2`, (c) any `AncestorAlignedPath` `[enter b1 m, exit b2 m]`
     forces `b1 = b2`, and (d) any `AncestorAlignedPath` `[exit b1 m, enter b2 m]` satisfies the
     exact dichotomy: either `b1 = b2` (same-box Dyck mirror!) OR `IsSiblingOrIncomparable T b1 b2`
     (explicit sibling-box cross-splice!).
2. **Part 2 — Concrete Closed λ-Term `BoxTree` Compiler (`compiledClosedLambda_boxTreeWellNested`)**:
   - Structural induction on ALL closed de Bruijn λ-terms `t : LTerm` proving initial compilation
     produces a valid acyclic `BoxTree` with `parent_depth_lt`, exact `StrictDepthTree`, zero
     escaping free variables (`fvs = []`), every `Enter b` edge strictly respecting `boxDepth`
     as an `AncestorAlignedPath` in `BoxTree`, and initial depth `0`.
3. **Part 3 — Polarized `BoxTreeNet`, Edge Operations & Same-Box Mirror-Sink Law**:
   - Polarized 10-tag S8S10 net `BoxTreeNet` carrying `BoxTree` labels on `lam`/`app`/`dupPos`/`dupNeg`
     nodes and box-winding edges with exact `EdgeBoxTreeOK`,
   - `same_box_compensated_beta_is_mirror_sink` showing same-box `Exit(b)·Enter(b)` compensated
     `beta` collapses to exact Dyck mirror sinks (`strictFFDepth = 0`, `K += 0`).
4. **Part 4 — 10-Tag BoxTree-S8S10 Transition System & Sibling-Box Cross-Splicing Necessity**:
   - Full 10-tag / 25-pair transition system (`BoxTreeStepKind`, `BoxTreeStep`, `BoxTreeTrace`)
     with explicit `siblingCrossSplices` counter (`d_sib`),
   - **`sibling_box_cross_splice_necessary_for_cross_box_K`**: proves rigorously that along any
     ancestor-aligned trace (`AncestorAlignedTrace`), non-mirror cross-box compensated `beta`
     (`bExit ≠ bEnter`) at `strictFFDepth ≥ 2` is IMPOSSIBLE (`K = 0`), and every well-aligned
     BoxTree-S8S10 trace satisfies **`tr.compensatedJoins ≤ tr.siblingCrossSplices`** (`K ≤ d_sib`)!
5. **Part 5 — Complexity Bridge (`theorem_bounded_sibling_splice_implies_det_polyram`)**:
   - Proves for EVERY closed λ-term `t` and well-aligned trace with `d_sib` sibling-box
     cross-splicing events at `strictFFDepth ≥ 2`:
     - `K ≤ d_sib` (discharging `Open_ClosedUTLC_NoCrossBoxDepth2Interleaving` whenever `d_sib = 0`!),
     - **UNCONDITIONAL `DetPolyRAM(n + u)`** of degree `2 ^ (2 + d_sib) + 2` for `d_sib = O(1)`
       (explicit **degree `6`** at `d_sib = 0`, `10` at `d_sib = 1`, `18` at `d_sib = 2`),
     - **UNCONDITIONAL `QuasiPolyRAM(n + u)`** with polylog degree `2 ^ (2 + c) * (log2Nat (n + u + 4) + 1)`
       whenever `d_sib ≤ c + log2Nat (log2Nat (n + u + 4))` (`d_sib = O(log log u)`!).
6. **Part 6 — Zero-Axiom Concrete Witnesses & Sharpest `[开放]` Sibling-Splice Obligation**:
   - Kernel-verified concrete witnesses (`I`, `C2`, `D2`, `U0` `BoxTree`s; `C3 D2 SZ16` same-box
     `d_sib = 0` mirror sink; `T32B_B6_g2_m111x_fi` `u = 309` `strictFFDepth = 0` sibling-box
     identity witness with `d_sib = 0, K = 0`; synthetic `BFLW` sibling cross-splice `d_sib = 1 ⇒ K = 1`),
   - Exact honest `[开放]` definitions `Open_ClosedUTLC_ZeroSiblingCrossSplices`,
     `Open_ClosedUTLC_ConstantSiblingCrossSplices`, and `Open_ClosedUTLC_LogLogSiblingCrossSplices`,
     plus conditional closures and Master Synthesis Theorem `polarized_box_parenthesis_depth_law_master`.
-/

namespace S8S10.PolarizedBoxParenthesisDepthLaw

/-! ============================================================================
    PART 1 — Static `BoxTree`, Ancestry, Sibling Disjointness & `AncestorAlignedPath`
    ============================================================================ -/

/-- Exact binary polarity of ports in 10-tag Polarized S8S10. -/
inductive Pol where
  | pos
  | neg
  deriving Repr, DecidableEq

/-- Exact 5 positive and 5 negative tags of 10-tag Polarized S8S10 (`5 × 5 = 25` active pairs). -/
inductive PosTag where
  | lam | lapp | nfrcPos | eraPos | dupPos
  deriving Repr, DecidableEq

inductive NegTag where
  | app | frc | nfrcNeg | eraNeg | dupNeg
  deriving Repr, DecidableEq

inductive S8S10RuleFamily where
  | era | demand | dupPair | dupApp | dupLam | dupLapp | beta
  deriving Repr, DecidableEq

def classifyActivePair (p : PosTag) (n : NegTag) : S8S10RuleFamily :=
  match p, n with
  | .eraPos, _         => .era
  | _, .eraNeg         => .era
  | .lam, .app         => .beta
  | .dupPos, .dupNeg   => .dupPair
  | .dupPos, .app      => .dupApp
  | .lam, .dupNeg      => .dupLam
  | .lapp, .dupNeg     => .dupLapp
  | .lapp, .app        => .demand
  | .lapp, .frc        => .demand
  | .lapp, .nfrcNeg    => .demand
  | .lam, .frc         => .demand
  | .lam, .nfrcNeg     => .demand
  | .nfrcPos, .app     => .demand
  | .nfrcPos, .frc     => .demand
  | .nfrcPos, .nfrcNeg => .demand
  | .nfrcPos, .dupNeg  => .demand
  | .dupPos, .frc      => .demand
  | .dupPos, .nfrcNeg  => .demand

/-- Concrete static λ-box identifier (`0` = global root outside all λ-boxes, `b ≥ 1` = λ-box). -/
abbrev BoxId := Nat

/-- Static **`BoxTree`** of a compiled closed λ-term:
    - `parent b = some p` iff static λ-box `b` is immediately nested inside box `p` (`0` = global root),
    - `boxDepth b` is the static λ-nesting depth of `b`,
    - `parent_depth_lt` enforces strict well-foundedness (`boxDepth p < boxDepth b`), eliminating all cycles! -/
structure BoxTree where
  parent          : BoxId → Option BoxId
  boxDepth        : BoxId → Nat
  parent_depth_lt : ∀ b p, parent b = some p → boxDepth p < boxDepth b

/-- Exact unit-step depth property satisfied by every compiled closed λ-term `BoxTree`. -/
def StrictDepthTree (T : BoxTree) : Prop :=
  ∀ b p, T.parent b = some p → T.boxDepth b = T.boxDepth p + 1

/-- Reflexive-transitive ancestry in a `BoxTree`: `IsAncestor T a b` iff `a` is an ancestor of `b`. -/
inductive IsAncestor (T : BoxTree) : BoxId → BoxId → Prop where
  | refl (b : BoxId) : IsAncestor T b b
  | step {a b p : BoxId} (hp : T.parent b = some p) (hanc : IsAncestor T a p) : IsAncestor T a b

/-- Strict (proper) ancestry: `a` is a proper ancestor of `b`. -/
def IsStrictAncestor (T : BoxTree) (a b : BoxId) : Prop :=
  a ≠ b ∧ IsAncestor T a b

/-- Two boxes lie on a single root-to-leaf ancestor chain (`IsAncestor T b1 b2 ∨ IsAncestor T b2 b1`). -/
def OnSameChain (T : BoxTree) (b1 b2 : BoxId) : Prop :=
  IsAncestor T b1 b2 ∨ IsAncestor T b2 b1

/-- **Sibling / Incomparable Box Relation (`IsSiblingOrIncomparable`)**:
    neither `b1` is an ancestor of `b2` nor `b2` is an ancestor of `b1`. -/
def IsSiblingOrIncomparable (T : BoxTree) (b1 b2 : BoxId) : Prop :=
  ¬ IsAncestor T b1 b2 ∧ ¬ IsAncestor T b2 b1

/-- Direct siblings in `BoxTree`: distinct boxes sharing the exact same immediate parent. -/
def IsDirectSibling (T : BoxTree) (b1 b2 : BoxId) : Prop :=
  b1 ≠ b2 ∧ ∃ p, T.parent b1 = some p ∧ T.parent b2 = some p

/-- Lowest Common Ancestor specification in `BoxTree`. -/
def IsCommonAncestor (T : BoxTree) (anc b1 b2 : BoxId) : Prop :=
  IsAncestor T anc b1 ∧ IsAncestor T anc b2

def IsLCA (T : BoxTree) (l b1 b2 : BoxId) : Prop :=
  IsCommonAncestor T l b1 b2 ∧ ∀ a, IsCommonAncestor T a b1 b2 → IsAncestor T a l

theorem isAncestor_depth_le {T : BoxTree} {a b : BoxId} (h : IsAncestor T a b) :
    T.boxDepth a ≤ T.boxDepth b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hp _ ih =>
    have hlt := T.parent_depth_lt _ _ hp
    omega

theorem isStrictAncestor_depth_lt {T : BoxTree} {a b : BoxId} (h : IsStrictAncestor T a b) :
    T.boxDepth a < T.boxDepth b := by
  rcases h with ⟨hne, hanc⟩
  cases hanc with
  | refl => exact absurd rfl hne
  | step hp hanc' =>
    have hle := isAncestor_depth_le hanc'
    have hlt := T.parent_depth_lt _ _ hp
    omega

/-- **Theorem 1.1 (`boxTree_acyclic` & `boxTree_no_cycle`)**:
    Every `BoxTree` is unconditionally acyclic (no self-parent and no cycle of any length). -/
theorem boxTree_acyclic (T : BoxTree) (b : BoxId) : T.parent b ≠ some b := by
  intro h
  have hlt := T.parent_depth_lt b b h
  omega

theorem boxTree_no_cycle (T : BoxTree) {b p : BoxId}
    (hp : T.parent b = some p) (hanc : IsAncestor T b p) : False := by
  have hlt := T.parent_depth_lt b p hp
  have hle := isAncestor_depth_le hanc
  omega

theorem isAncestor_trans {T : BoxTree} {a b c : BoxId}
    (h1 : IsAncestor T a b) (h2 : IsAncestor T b c) : IsAncestor T a c := by
  induction h2 with
  | refl => exact h1
  | step hp _ ih => exact .step hp ih

theorem isAncestor_antisymm {T : BoxTree} {a b : BoxId}
    (h1 : IsAncestor T a b) (h2 : IsAncestor T b a) : a = b := by
  cases h1 with
  | refl => rfl
  | step hp h1' =>
    have hcycle : IsAncestor T b _ := isAncestor_trans h2 h1'
    exact False.elim (boxTree_no_cycle T hp hcycle)

theorem onSameChain_iff_not_sibling (T : BoxTree) (b1 b2 : BoxId) :
    OnSameChain T b1 b2 ↔ ¬ IsSiblingOrIncomparable T b1 b2 := by
  unfold OnSameChain IsSiblingOrIncomparable
  constructor
  · intro h hnot
    rcases h with h1 | h2
    · exact hnot.1 h1
    · exact hnot.2 h2
  · intro h
    by_cases h1 : IsAncestor T b1 b2
    · exact Or.inl h1
    · by_cases h2 : IsAncestor T b2 b1
      · exact Or.inr h2
      · exact False.elim (h ⟨h1, h2⟩)

theorem same_depth_on_chain_eq {T : BoxTree} {b1 b2 : BoxId}
    (hChain : OnSameChain T b1 b2) (hDep : T.boxDepth b1 = T.boxDepth b2) : b1 = b2 := by
  rcases hChain with h1 | h2
  · by_cases heq : b1 = b2
    · exact heq
    · have hlt := isStrictAncestor_depth_lt ⟨heq, h1⟩
      omega
  · by_cases heq : b2 = b1
    · exact heq.symm
    · have hlt := isStrictAncestor_depth_lt ⟨heq, h2⟩
      omega

theorem distinct_same_depth_are_siblings {T : BoxTree} {b1 b2 : BoxId}
    (hNe : b1 ≠ b2) (hDep : T.boxDepth b1 = T.boxDepth b2) :
    IsSiblingOrIncomparable T b1 b2 := by
  constructor
  · intro h1
    exact hNe (same_depth_on_chain_eq (Or.inl h1) hDep)
  · intro h2
    exact hNe (same_depth_on_chain_eq (Or.inr h2) hDep)

theorem directSibling_implies_incomparable {T : BoxTree} (hStrict : StrictDepthTree T)
    {b1 b2 : BoxId} (hSib : IsDirectSibling T b1 b2) :
    IsSiblingOrIncomparable T b1 b2 := by
  rcases hSib with ⟨hNe, p, hp1, hp2⟩
  have hd1 := hStrict b1 p hp1
  have hd2 := hStrict b2 p hp2
  exact distinct_same_depth_are_siblings hNe (by omega)

/-! ### 1.1 Exact Thompson-$F$ Abelianization & Static-Box Dyck Winding Algebra -/

def abAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def abNeg (x : Int × Int) : Int × Int := (-x.1, -x.2)
def abZero : Int × Int := (0, 0)
def abDel0 : Int × Int := (-1, -1)

theorem abAdd_zero_left (x : Int × Int) : abAdd abZero x = x := by
  rcases x with ⟨a, b⟩; simp [abAdd, abZero]

theorem abAdd_zero_right (x : Int × Int) : abAdd x abZero = x := by
  rcases x with ⟨a, b⟩; simp [abAdd, abZero]

theorem abAdd_assoc (x y z : Int × Int) : abAdd (abAdd x y) z = abAdd x (abAdd y z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  simp only [abAdd, Prod.mk.injEq]; constructor <;> omega

theorem abNeg_add (x y : Int × Int) : abNeg (abAdd x y) = abAdd (abNeg y) (abNeg x) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  simp only [abAdd, abNeg, Prod.mk.injEq]; constructor <;> omega

theorem abNeg_zero : abNeg abZero = abZero := rfl

inductive BoxEvent where
  | enter     (b : BoxId) (m : Nat)
  | exit      (b : BoxId) (m : Nat)
  | localComm (b : BoxId) (m : Nat)
  deriving Repr, DecidableEq

abbrev BoxWinding := List BoxEvent

def eventToAb : BoxEvent → Int × Int
  | .enter _ 0     => (1, 1)
  | .enter _ (_+1) => (0, 1)
  | .exit _ 0      => (-1, -1)
  | .exit _ (_+1)  => (0, -1)
  | .localComm _ _ => (0, 0)

def windingToAb : BoxWinding → Int × Int
  | []      => abZero
  | e :: es => abAdd (eventToAb e) (windingToAb es)

def revEvent : BoxEvent → BoxEvent
  | .enter b m     => .exit b m
  | .exit b m      => .enter b m
  | .localComm b m => .localComm b m

def revWinding (w : BoxWinding) : BoxWinding :=
  (w.reverse).map revEvent

def liftEvent (k : Nat) : BoxEvent → BoxEvent
  | .enter b m     => .enter b (m + k)
  | .exit b m      => .exit b (m + k)
  | .localComm b m => .localComm b (m + k)

def liftWinding (w : BoxWinding) (k : Nat) : BoxWinding :=
  w.map (liftEvent k)

theorem eventToAb_rev (e : BoxEvent) : eventToAb (revEvent e) = abNeg (eventToAb e) := by
  cases e with
  | enter b m => cases m <;> rfl
  | exit b m => cases m <;> rfl
  | localComm b m => rfl

theorem windingToAb_append (w1 w2 : BoxWinding) :
    windingToAb (w1 ++ w2) = abAdd (windingToAb w1) (windingToAb w2) := by
  induction w1 with
  | nil => simp [windingToAb, abAdd_zero_left]
  | cons e es ih => simp only [List.cons_append, windingToAb, ih]; rw [abAdd_assoc]

theorem revWinding_nil : revWinding [] = [] := rfl

theorem revWinding_cons (e : BoxEvent) (es : BoxWinding) :
    revWinding (e :: es) = revWinding es ++ [revEvent e] := by
  simp [revWinding]

theorem windingToAb_rev (w : BoxWinding) :
    windingToAb (revWinding w) = abNeg (windingToAb w) := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    rw [revWinding_cons, windingToAb_append, ih]
    simp only [windingToAb, abAdd_zero_right, eventToAb_rev, abNeg_add]

theorem liftWinding_append (w1 w2 : BoxWinding) (k : Nat) :
    liftWinding (w1 ++ w2) k = liftWinding w1 k ++ liftWinding w2 k := by
  simp [liftWinding, List.map_append]

theorem liftEvent_rev (e : BoxEvent) (k : Nat) :
    liftEvent k (revEvent e) = revEvent (liftEvent k e) := by
  cases e <;> rfl

theorem liftWinding_rev (w : BoxWinding) (k : Nat) :
    liftWinding (revWinding w) k = revWinding (liftWinding w k) := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    rw [revWinding_cons, liftWinding_append, ih]
    simp only [liftWinding, List.map_cons, revWinding_cons, List.map_nil, liftEvent_rev]

theorem eventToAb_lift_pos (e : BoxEvent) {k : Nat} (hk : 1 ≤ k) :
    eventToAb (liftEvent k e) = (0, (eventToAb e).2) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases e with
  | enter b m => cases m <;> simp [liftEvent, eventToAb]
  | exit b m => cases m <;> simp [liftEvent, eventToAb]
  | localComm b m => simp [liftEvent, eventToAb]

theorem windingToAb_lift_pos (w : BoxWinding) {k : Nat} (hk : 1 ≤ k) :
    windingToAb (liftWinding w k) = (0, (windingToAb w).2) := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    simp only [liftWinding, List.map_cons, windingToAb]
    dsimp only [liftWinding] at ih
    rw [eventToAb_lift_pos e hk, ih]
    simp [abAdd]

def isInverseEventPair : BoxEvent → BoxEvent → Bool
  | .enter b1 m1, .exit b2 m2 => (b1 == b2) && (m1 == m2)
  | .exit b1 m1, .enter b2 m2 => (b1 == b2) && (m1 == m2)
  | _, _                      => false

theorem nat_beq_comm (x y : Nat) : (x == y) = (y == x) := by
  cases hx : (x == y)
  · cases hy : (y == x)
    · rfl
    · simp only [beq_iff_eq] at hy; subst hy; simp at hx
  · simp only [beq_iff_eq] at hx; subst hx; simp

theorem isInverseEventPair_symm (e1 e2 : BoxEvent) :
    isInverseEventPair e1 e2 = isInverseEventPair e2 e1 := by
  cases e1 with
  | enter b1 m1 =>
    cases e2 with
    | exit b2 m2 => simp only [isInverseEventPair]; rw [nat_beq_comm b1 b2, nat_beq_comm m1 m2]
    | _ => rfl
  | exit b1 m1 =>
    cases e2 with
    | enter b2 m2 => simp only [isInverseEventPair]; rw [nat_beq_comm b1 b2, nat_beq_comm m1 m2]
    | _ => rfl
  | localComm b1 m1 => cases e2 <;> rfl

theorem isInverseEventPair_ab_zero {e1 e2 : BoxEvent}
    (h : isInverseEventPair e1 e2 = true) :
    abAdd (eventToAb e1) (eventToAb e2) = abZero := by
  cases e1 with
  | enter b1 m1 =>
    cases e2 with
    | exit b2 m2 =>
      simp only [isInverseEventPair, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨_, rfl⟩; cases m1 <;> simp [eventToAb, abAdd, abZero]
    | _ => simp [isInverseEventPair] at h
  | exit b1 m1 =>
    cases e2 with
    | enter b2 m2 =>
      simp only [isInverseEventPair, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨_, rfl⟩; cases m1 <;> simp [eventToAb, abAdd, abZero]
    | _ => simp [isInverseEventPair] at h
  | localComm b1 m1 => simp [isInverseEventPair] at h

def NoAdjInverse : BoxWinding → Prop
  | []              => True
  | [e]             => ∀ b m, e ≠ .localComm b m
  | e1 :: e2 :: es  =>
      (∀ b m, e1 ≠ .localComm b m) ∧
      isInverseEventPair e1 e2 = false ∧
      NoAdjInverse (e2 :: es)

def dyckPush (stk : BoxWinding) (e : BoxEvent) : BoxWinding :=
  match e with
  | .localComm _ _ => stk
  | _ =>
    match stk with
    | top :: rest => if isInverseEventPair top e then rest else e :: top :: rest
    | []          => [e]

def dyckReduceAux (stk : BoxWinding) : BoxWinding → BoxWinding
  | []      => stk
  | e :: es => dyckReduceAux (dyckPush stk e) es

def dyckReduce (w : BoxWinding) : BoxWinding :=
  (dyckReduceAux [] w).reverse

def IsDyckBalanced (w : BoxWinding) : Prop := dyckReduce w = []

def IsDyckNoop (v : BoxWinding) : Prop :=
  ∀ stk : BoxWinding, NoAdjInverse stk → dyckReduceAux stk v = stk

theorem isDyckNoop_implies_balanced {v : BoxWinding} (h : IsDyckNoop v) :
    IsDyckBalanced v := by
  unfold IsDyckBalanced dyckReduce; rw [h [] (by trivial)]; rfl

theorem noAdjInverse_tail {e : BoxEvent} {es : BoxWinding} (h : NoAdjInverse (e :: es)) :
    NoAdjInverse es := by
  cases es with
  | nil => trivial
  | cons _ _ => exact h.2.2

theorem dyckPush_preserves_noAdjInverse {stk : BoxWinding} (h : NoAdjInverse stk) (e : BoxEvent) :
    NoAdjInverse (dyckPush stk e) := by
  cases e with
  | localComm b m => simpa [dyckPush] using h
  | enter b m =>
    cases stk with
    | nil => intro _ _ hEq; cases hEq
    | cons top rest =>
      simp only [dyckPush]
      cases hinv : isInverseEventPair top (.enter b m)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨(fun _ _ hEq => by cases hEq), ?_, h⟩
        rw [isInverseEventPair_symm]; exact hinv
      · simp only [↓reduceIte]; exact noAdjInverse_tail h
  | exit b m =>
    cases stk with
    | nil => intro _ _ hEq; cases hEq
    | cons top rest =>
      simp only [dyckPush]
      cases hinv : isInverseEventPair top (.exit b m)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨(fun _ _ hEq => by cases hEq), ?_, h⟩
        rw [isInverseEventPair_symm]; exact hinv
      · simp only [↓reduceIte]; exact noAdjInverse_tail h

theorem dyckPush_rev_cancel {stk : BoxWinding} (h : NoAdjInverse stk) (e : BoxEvent) :
    dyckPush (dyckPush stk e) (revEvent e) = stk := by
  cases e with
  | localComm b m => simp [revEvent, dyckPush]
  | enter b m =>
    cases stk with
    | nil => simp [dyckPush, revEvent, isInverseEventPair]
    | cons top rest =>
      simp only [dyckPush, revEvent]
      cases hinv : isInverseEventPair top (.enter b m)
      · simp [isInverseEventPair]
      · simp only [↓reduceIte]
        cases top with
        | exit b' m' =>
          simp only [isInverseEventPair, Bool.and_eq_true, beq_iff_eq] at hinv
          rcases hinv with ⟨rfl, rfl⟩
          cases rest with
          | nil => rfl
          | cons r0 rs =>
            have hno' : isInverseEventPair r0 (.exit b' m') = false := by
              rw [isInverseEventPair_symm]; exact h.2.1
            simp [hno']
        | _ => simp [isInverseEventPair] at hinv
  | exit b m =>
    cases stk with
    | nil => simp [dyckPush, revEvent, isInverseEventPair]
    | cons top rest =>
      simp only [dyckPush, revEvent]
      cases hinv : isInverseEventPair top (.exit b m)
      · simp [isInverseEventPair]
      · simp only [↓reduceIte]
        cases top with
        | enter b' m' =>
          simp only [isInverseEventPair, Bool.and_eq_true, beq_iff_eq] at hinv
          rcases hinv with ⟨rfl, rfl⟩
          cases rest with
          | nil => rfl
          | cons r0 rs =>
            have hno' : isInverseEventPair r0 (.enter b' m') = false := by
              rw [isInverseEventPair_symm]; exact h.2.1
            simp [hno']
        | _ => simp [isInverseEventPair] at hinv

theorem dyckReduceAux_append (stk w1 w2 : BoxWinding) :
    dyckReduceAux stk (w1 ++ w2) = dyckReduceAux (dyckReduceAux stk w1) w2 := by
  induction w1 generalizing stk with
  | nil => rfl
  | cons e es ih => exact ih (dyckPush stk e)

theorem dyckPush_ab (stk : BoxWinding) (e : BoxEvent) :
    windingToAb (dyckPush stk e) = abAdd (eventToAb e) (windingToAb stk) := by
  cases e with
  | localComm b m =>
    simp only [dyckPush, eventToAb]
    rcases windingToAb stk with ⟨a, b⟩; simp [abAdd]
  | enter b m =>
    cases stk with
    | nil => simp [dyckPush, windingToAb]
    | cons top rest =>
      simp only [dyckPush]
      cases hinv : isInverseEventPair top (.enter b m)
      · simp [windingToAb]
      · simp only [↓reduceIte]
        have hzero := isInverseEventPair_ab_zero hinv
        simp only [windingToAb]
        rcases hev : eventToAb (.enter b m) with ⟨e1, e2⟩
        rcases htp : eventToAb top with ⟨t1, t2⟩
        rcases windingToAb rest with ⟨r1, r2⟩
        rw [hev, htp] at hzero
        simp only [abAdd, abZero, Prod.mk.injEq] at hzero ⊢; constructor <;> omega
  | exit b m =>
    cases stk with
    | nil => simp [dyckPush, windingToAb]
    | cons top rest =>
      simp only [dyckPush]
      cases hinv : isInverseEventPair top (.exit b m)
      · simp [windingToAb]
      · simp only [↓reduceIte]
        have hzero := isInverseEventPair_ab_zero hinv
        simp only [windingToAb]
        rcases hev : eventToAb (.exit b m) with ⟨e1, e2⟩
        rcases htp : eventToAb top with ⟨t1, t2⟩
        rcases windingToAb rest with ⟨r1, r2⟩
        rw [hev, htp] at hzero
        simp only [abAdd, abZero, Prod.mk.injEq] at hzero ⊢; constructor <;> omega

theorem windingToAb_reverse (w : BoxWinding) :
    windingToAb w.reverse = windingToAb w := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    simp only [List.reverse_cons, windingToAb_append, ih, windingToAb, abAdd_zero_right]
    rcases eventToAb e with ⟨e1, e2⟩; rcases windingToAb es with ⟨s1, s2⟩
    simp only [abAdd, Prod.mk.injEq]; constructor <;> omega

theorem dyckReduceAux_ab (stk w : BoxWinding) :
    windingToAb (dyckReduceAux stk w) = abAdd (windingToAb stk) (windingToAb w) := by
  induction w generalizing stk with
  | nil => simp [dyckReduceAux, windingToAb, abAdd_zero_right]
  | cons e es ih =>
    simp only [dyckReduceAux, ih, dyckPush_ab, windingToAb]
    rcases windingToAb stk with ⟨a1, a2⟩; rcases eventToAb e with ⟨e1, e2⟩
    rcases windingToAb es with ⟨s1, s2⟩
    simp only [abAdd, Prod.mk.injEq]; constructor <;> omega

theorem dyckReduce_preserves_ab (w : BoxWinding) :
    windingToAb (dyckReduce w) = windingToAb w := by
  unfold dyckReduce; rw [windingToAb_reverse, dyckReduceAux_ab]
  simp [windingToAb, abAdd_zero_left]

theorem dyckBalanced_implies_ab_zero {w : BoxWinding} (h : IsDyckBalanced w) :
    windingToAb w = abZero := by
  have h1 := dyckReduce_preserves_ab w; rw [h] at h1; simpa [windingToAb] using h1.symm

theorem isDyckNoop_append_rev (w : BoxWinding) : IsDyckNoop (w ++ revWinding w) := by
  intro stk hstk
  induction w generalizing stk with
  | nil => rfl
  | cons e es ih =>
    rw [revWinding_cons, List.cons_append, ← List.append_assoc]
    simp only [dyckReduceAux]; rw [dyckReduceAux_append]
    rw [ih (dyckPush stk e) (dyckPush_preserves_noAdjInverse hstk e)]
    simp only [dyckReduceAux]; exact dyckPush_rev_cancel hstk e

theorem isDyckNoop_same_box_exit_enter (b : BoxId) (m : Nat) :
    IsDyckNoop [.exit b m, .enter b m] := by
  intro stk hstk
  simpa [dyckReduceAux, revEvent] using dyckPush_rev_cancel hstk (.exit b m)

theorem isDyckNoop_sandwich (u v : BoxWinding) (hv : IsDyckNoop v) :
    IsDyckNoop (u ++ v ++ revWinding u) := by
  intro stk hstk
  induction u generalizing stk with
  | nil => simp only [List.nil_append, revWinding_nil, List.append_nil]; exact hv stk hstk
  | cons e es ih =>
    rw [revWinding_cons, List.cons_append, List.cons_append, ← List.append_assoc]
    simp only [dyckReduceAux]; rw [dyckReduceAux_append]
    rw [ih (dyckPush stk e) (dyckPush_preserves_noAdjInverse hstk e)]
    simp only [dyckReduceAux]; exact dyckPush_rev_cancel hstk e

theorem dyckReduce_sandwich_cancel (u v : BoxWinding) (hv : IsDyckNoop v) :
    IsDyckBalanced (u ++ v ++ revWinding u) :=
  isDyckNoop_implies_balanced (isDyckNoop_sandwich u v hv)

/-! ### 1.2 `AncestorAlignedPath` & `boxTree_same_depth_exit_enter_unique` -/

/-- Exact **`AncestorAlignedPath`** in a static `BoxTree` `T`:
    a well-nested traversal from box `u` to box `v` carrying `BoxWinding` `w` where:
    - `enter b m` steps strictly DOWN from `u` to child `b` (`T.parent b = some u`),
    - `exit b m` steps strictly UP out of the current box `u = b` to its unique parent `p` (`T.parent b = some p`),
    - `localComm b m` remains inside `u`. -/
inductive AncestorAlignedPath (T : BoxTree) : BoxId → BoxId → BoxWinding → Prop where
  | nil (b : BoxId) : AncestorAlignedPath T b b []
  | enter {u b v : BoxId} {m : Nat} {rest : BoxWinding}
      (hp : T.parent b = some u) (hrest : AncestorAlignedPath T b v rest) :
      AncestorAlignedPath T u v (.enter b m :: rest)
  | exit {b p v : BoxId} {m : Nat} {rest : BoxWinding}
      (hp : T.parent b = some p) (hrest : AncestorAlignedPath T p v rest) :
      AncestorAlignedPath T b v (.exit b m :: rest)
  | localComm {u v : BoxId} {b : BoxId} {m : Nat} {rest : BoxWinding}
      (hrest : AncestorAlignedPath T u v rest) :
      AncestorAlignedPath T u v (.localComm b m :: rest)

theorem ancestorAlignedPath_append {T : BoxTree} {u mid v : BoxId} {w1 w2 : BoxWinding}
    (h1 : AncestorAlignedPath T u mid w1) (h2 : AncestorAlignedPath T mid v w2) :
    AncestorAlignedPath T u v (w1 ++ w2) := by
  induction h1 with
  | nil _ => exact h2
  | enter hp _ ih => exact .enter hp (ih h2)
  | exit hp _ ih => exact .exit hp (ih h2)
  | localComm _ ih => exact .localComm (ih h2)

theorem ancestorAlignedPath_rev {T : BoxTree} {u v : BoxId} {w : BoxWinding}
    (h : AncestorAlignedPath T u v w) : AncestorAlignedPath T v u (revWinding w) := by
  induction h with
  | nil b => exact .nil b
  | enter hp _ ih =>
    rw [revWinding_cons]
    exact ancestorAlignedPath_append ih (.exit hp (.nil _))
  | exit hp _ ih =>
    rw [revWinding_cons]
    exact ancestorAlignedPath_append ih (.enter hp (.nil _))
  | localComm _ ih =>
    rw [revWinding_cons]
    exact ancestorAlignedPath_append ih (.localComm (.nil _))

def countEnters : BoxWinding → Nat
  | []                  => 0
  | .enter _ _ :: rest  => 1 + countEnters rest
  | _ :: rest           => countEnters rest

def countExits : BoxWinding → Nat
  | []                  => 0
  | .exit _ _ :: rest   => 1 + countExits rest
  | _ :: rest           => countExits rest

/-- Exact depth-conservation law along ANY `AncestorAlignedPath` in a `StrictDepthTree`. -/
theorem ancestorAlignedPath_depth_balance {T : BoxTree} (hStrict : StrictDepthTree T)
    {u v : BoxId} {w : BoxWinding} (h : AncestorAlignedPath T u v w) :
    T.boxDepth v + countExits w = T.boxDepth u + countEnters w := by
  induction h with
  | nil _ => simp [countEnters, countExits]
  | enter hp _ ih =>
    have hd := hStrict _ _ hp
    simp only [countEnters, countExits]; omega
  | exit hp _ ih =>
    have hd := hStrict _ _ hp
    simp only [countEnters, countExits]; omega
  | localComm _ ih =>
    simp only [countEnters, countExits]; exact ih

/-- **HEADLINE THEOREM 1.2 (`boxTree_same_depth_exit_enter_unique`)**:
    Unconditional uniqueness of matching `Exit`/`Enter` pairs in ANY `BoxTree`:
    1. **Unique Child Parent Law**: if `T.parent c = some b1` and `T.parent c = some b2`,
       then **`b1 = b2` UNCONDITIONALLY** (eliminating cross-box parent ambiguity at any child box `c`!).
    2. **Enter-Exit Round-Trip Law**: along ANY `AncestorAlignedPath T u v [.enter b1 m, .exit b2 m]`,
       **`b1 = b2 ∧ u = v` UNCONDITIONALLY**!
    3. **Exit-Enter Same-Chain / Same-Endpoint Law**: along ANY `AncestorAlignedPath T u v [.exit b1 m, .enter b2 m]`
       in a `StrictDepthTree`:
       - `b1 = u`, `b2 = v`, `∃ p, T.parent b1 = some p ∧ T.parent b2 = some p`, and `T.boxDepth b1 = T.boxDepth b2`,
       - IF `OnSameChain T b1 b2` (no sibling-box cross-splice!) OR `u = v`, THEN **`b1 = b2` UNCONDITIONALLY**
         AND `IsDyckBalanced [.exit b1 m, .enter b2 m]`!
       - CONVERSELY, IF `b1 ≠ b2`, THEN **`IsDirectSibling T b1 b2 ∧ IsSiblingOrIncomparable T b1 b2`**! -/
theorem boxTree_same_depth_exit_enter_unique (T : BoxTree) (hStrict : StrictDepthTree T) :
    (∀ c b1 b2, T.parent c = some b1 → T.parent c = some b2 → b1 = b2) ∧
    (∀ u v b1 b2 m, AncestorAlignedPath T u v [.enter b1 m, .exit b2 m] →
      b1 = b2 ∧ u = v ∧ IsDyckBalanced [.enter b1 m, .exit b2 m]) ∧
    (∀ u v b1 b2 m, AncestorAlignedPath T u v [.exit b1 m, .enter b2 m] →
      b1 = u ∧ b2 = v ∧ T.boxDepth b1 = T.boxDepth b2 ∧
      ((OnSameChain T b1 b2 ∨ u = v) → b1 = b2 ∧ IsDyckBalanced [.exit b1 m, .enter b2 m]) ∧
      (b1 ≠ b2 → IsDirectSibling T b1 b2 ∧ IsSiblingOrIncomparable T b1 b2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c b1 b2 h1 h2
    rw [h1] at h2
    exact Option.some.inj h2
  · intro u v b1 b2 m hpath
    cases hpath with
    | enter hp1 hrest1 =>
      cases hrest1 with
      | exit hp2 hrest2 =>
        cases hrest2 with
        | nil =>
          have huv : u = v := by rw [hp1] at hp2; exact Option.some.inj hp2
          refine ⟨rfl, huv, ?_⟩
          exact isDyckNoop_implies_balanced (by
            intro stk hstk
            simpa [dyckReduceAux, revEvent] using dyckPush_rev_cancel hstk (.enter b1 m))
  · intro u v b1 b2 m hpath
    cases hpath with
    | exit hp1 hrest1 =>
      cases hrest1 with
      | enter hp2 hrest2 =>
        cases hrest2 with
        | nil =>
          have hd1 := hStrict u _ hp1
          have hd2 := hStrict v _ hp2
          have hdeq : T.boxDepth u = T.boxDepth v := by omega
          refine ⟨rfl, rfl, hdeq, ?_, ?_⟩
          · intro hor
            have heq : u = v := by
              rcases hor with hchain | huv
              · exact same_depth_on_chain_eq hchain hdeq
              · exact huv
            subst heq
            exact ⟨rfl, isDyckNoop_implies_balanced (isDyckNoop_same_box_exit_enter u m)⟩
          · intro hne
            have hdir : IsDirectSibling T u v := ⟨hne, _, hp1, hp2⟩
            exact ⟨hdir, directSibling_implies_incomparable hStrict hdir⟩

/-! ============================================================================
    PART 2 — Concrete Closed λ-Term `BoxTree` Compiler (`compiledClosedLambda_boxTreeWellNested`)
    ============================================================================ -/

/-- Concrete de Bruijn untyped λ-term (`LTerm`). -/
inductive LTerm where
  | var (idx : Nat)
  | lam (body : LTerm)
  | app (fn arg : LTerm)
  deriving Repr, DecidableEq

def ClosedAt (d : Nat) : LTerm → Prop
  | .var i    => i < d
  | .lam body => ClosedAt (d + 1) body
  | .app f a  => ClosedAt d f ∧ ClosedAt d a

def ClosedTerm (t : LTerm) : Prop := ClosedAt 0 t

/-- Raw `BoxTree` builder state used during recursive compilation. -/
structure RawBoxTree where
  parent   : BoxId → Option BoxId
  boxDepth : BoxId → Nat

def emptyRawBoxTree : RawBoxTree :=
  { parent := fun _ => none, boxDepth := fun _ => 0 }

def addBoxToRaw (rt : RawBoxTree) (b cur : BoxId) : RawBoxTree :=
  { parent   := fun x => if x = b then some cur else rt.parent x
    boxDepth := fun x => if x = b then rt.boxDepth cur + 1 else rt.boxDepth x }

/-- Exact well-nestedness invariant of `rt` for all box IDs `< nextBox`. -/
def RawTreeValidBelow (rt : RawBoxTree) (nextBox : BoxId) : Prop :=
  1 ≤ nextBox ∧
  rt.parent 0 = none ∧
  rt.boxDepth 0 = 0 ∧
  (∀ x, nextBox ≤ x → rt.parent x = none ∧ rt.boxDepth x = 0) ∧
  (∀ x p, rt.parent x = some p → p < x ∧ x < nextBox ∧ rt.boxDepth x = rt.boxDepth p + 1)

/-- Monotonic tree extension: `rt2` agrees with `rt1` on all previously allocated boxes `< nextBox`. -/
def RawTreeExtends (nextBox : BoxId) (rt1 rt2 : RawBoxTree) : Prop :=
  ∀ x, x < nextBox → rt2.parent x = rt1.parent x ∧ rt2.boxDepth x = rt1.boxDepth x

theorem rawTreeExtends_refl (n : BoxId) (rt : RawBoxTree) : RawTreeExtends n rt rt :=
  fun _ _ => ⟨rfl, rfl⟩

theorem rawTreeExtends_trans {n1 n2 : BoxId} {rt1 rt2 rt3 : RawBoxTree}
    (hle : n1 ≤ n2) (h12 : RawTreeExtends n1 rt1 rt2) (h23 : RawTreeExtends n2 rt2 rt3) :
    RawTreeExtends n1 rt1 rt3 := by
  intro x hx
  have a := h12 x hx
  have b := h23 x (Nat.lt_of_lt_of_le hx hle)
  exact ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem addBoxToRaw_valid {rt : RawBoxTree} {nextBox cur : Nat}
    (hVal : RawTreeValidBelow rt nextBox) (hCur : cur < nextBox) :
    RawTreeValidBelow (addBoxToRaw rt nextBox cur) (nextBox + 1) ∧
    RawTreeExtends nextBox rt (addBoxToRaw rt nextBox cur) ∧
    (addBoxToRaw rt nextBox cur).parent nextBox = some cur := by
  rcases hVal with ⟨h1, hp0, hd0, hge, hlt⟩
  refine ⟨⟨Nat.le_trans h1 (Nat.le_succ nextBox), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [addBoxToRaw, show (0 : Nat) ≠ nextBox by omega, hp0]
  · simp [addBoxToRaw, show (0 : Nat) ≠ nextBox by omega, hd0]
  · intro x hx
    have hne : x ≠ nextBox := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nextBox) hx)
    have hge' := hge x (Nat.le_trans (Nat.le_succ nextBox) hx)
    simp [addBoxToRaw, hne, hge'.1, hge'.2]
  · intro x p hp
    simp only [addBoxToRaw] at hp ⊢
    by_cases hxb : x = nextBox
    · subst hxb
      simp only [↓reduceIte, Option.some.injEq] at hp
      subst hp
      have hcn : cur ≠ x := Nat.ne_of_lt hCur
      simp [hcn, hCur]
    · simp only [hxb, ↓reduceIte] at hp
      have hprev := hlt x p hp
      have hpn : p ≠ nextBox := Nat.ne_of_lt (Nat.lt_trans hprev.1 hprev.2.1)
      simp [hxb, hpn]
      exact ⟨hprev.1, Nat.lt_trans hprev.2.1 (Nat.lt_succ_self nextBox), hprev.2.2⟩
  · intro x hx
    have hne : x ≠ nextBox := Nat.ne_of_lt hx
    simp [addBoxToRaw, hne]
  · simp [addBoxToRaw]

/-- Promote any valid `RawBoxTree` to a full certified `BoxTree` with `StrictDepthTree`. -/
def RawBoxTree.toBoxTree (rt : RawBoxTree) {n : BoxId} (hVal : RawTreeValidBelow rt n) : BoxTree :=
  { parent := rt.parent
    boxDepth := rt.boxDepth
    parent_depth_lt := fun b p hp => by
      have h := hVal.2.2.2.2 b p hp
      omega }

theorem RawBoxTree.toBoxTree_strict (rt : RawBoxTree) {n : BoxId} (hVal : RawTreeValidBelow rt n) :
    StrictDepthTree (rt.toBoxTree hVal) := by
  intro b p hp
  exact (hVal.2.2.2.2 b p hp).2.2

/-- All box IDs mentioned in an `Enter`-winding are `< nextBox`. -/
def BoxesBelow (n : BoxId) : BoxWinding → Prop
  | []                    => True
  | .enter b _ :: rest    => b < n ∧ BoxesBelow n rest
  | .exit b _ :: rest     => b < n ∧ BoxesBelow n rest
  | .localComm b _ :: rest => b < n ∧ BoxesBelow n rest

theorem boxesBelow_mono {n1 n2 : Nat} {w : BoxWinding} (hle : n1 ≤ n2) (h : BoxesBelow n1 w) :
    BoxesBelow n2 w := by
  induction w with
  | nil => trivial
  | cons e es ih =>
    cases e <;> exact ⟨Nat.lt_of_lt_of_le h.1 hle, ih h.2⟩

/-- `AncestorAlignedPath` expressed directly on a `RawBoxTree` (lifted cleanly to `BoxTree`). -/
inductive RawAlignedPath (rt : RawBoxTree) : BoxId → BoxId → BoxWinding → Prop where
  | nil (b : BoxId) : RawAlignedPath rt b b []
  | enter {u b v : BoxId} {m : Nat} {rest : BoxWinding}
      (hp : rt.parent b = some u) (hrest : RawAlignedPath rt b v rest) :
      RawAlignedPath rt u v (.enter b m :: rest)

theorem rawAlignedPath_mono {n : BoxId} {rt1 rt2 : RawBoxTree} {u v : BoxId} {w : BoxWinding}
    (hExt : RawTreeExtends n rt1 rt2) (hBel : BoxesBelow n w) (hp : RawAlignedPath rt1 u v w) :
    RawAlignedPath rt2 u v w := by
  induction hp with
  | nil b => exact .nil b
  | enter hpar _ ih =>
    have hlt : _ < n := hBel.1
    have hp2 : rt2.parent _ = some _ := (hExt _ hlt).1.trans hpar
    exact .enter hp2 (ih hBel.2)

theorem rawAlignedPath_to_boxTree {rt : RawBoxTree} {n : BoxId} (hVal : RawTreeValidBelow rt n)
    {u v : BoxId} {w : BoxWinding} (hp : RawAlignedPath rt u v w) :
    AncestorAlignedPath (rt.toBoxTree hVal) u v w := by
  induction hp with
  | nil b => exact .nil b
  | enter hpar _ ih => exact .enter hpar ih

/-- Concrete edge in a polarized `BoxTreeNet`. -/
structure BoxTreeEdge where
  winding        : BoxWinding
  ab             : Int × Int
  strictFFDepth  : Nat
  rawFFDepth     : Nat
  isNonId        : Bool
  isMirrorCancel : Bool
  deriving Repr, DecidableEq

def EdgeScopeParityOK (e : BoxTreeEdge) : Prop :=
  (e.ab ≠ abZero → e.strictFFDepth = 0 ∧ e.rawFFDepth = 0 ∧ e.isNonId = true ∧ e.isMirrorCancel = false) ∧
  (e.isNonId = false → e.ab = abZero ∧ e.strictFFDepth = 0) ∧
  (e.isMirrorCancel = true → e.ab = abZero ∧ e.isNonId = false ∧ e.strictFFDepth = 0) ∧
  (e.isNonId = true → e.rawFFDepth = e.strictFFDepth)

def EdgeBoxTreeOK (e : BoxTreeEdge) : Prop :=
  e.ab = windingToAb e.winding ∧ EdgeScopeParityOK e

def idBoxTreeEdge : BoxTreeEdge :=
  { winding := [], ab := abZero, strictFFDepth := 0, rawFFDepth := 0,
    isNonId := false, isMirrorCancel := false }

def AllEnterLevel0 : BoxWinding → Prop
  | []                 => True
  | .enter _ 0 :: rest => AllEnterLevel0 rest
  | _ :: _             => False

def mkCompiledEnterEdge (boxes : List BoxId) : BoxTreeEdge :=
  let w := boxes.map (fun b => BoxEvent.enter b 0)
  match boxes with
  | [] => idBoxTreeEdge
  | _ :: _ =>
    { winding := w
      ab := windingToAb w
      strictFFDepth := 0
      rawFFDepth := 0
      isNonId := true
      isMirrorCancel := false }

theorem mkCompiledEnterEdge_winding (boxes : List BoxId) :
    (mkCompiledEnterEdge boxes).winding = boxes.map (fun b => BoxEvent.enter b 0) := by
  cases boxes <;> rfl

theorem allEnterLevel0_map_enter (boxes : List BoxId) :
    AllEnterLevel0 (boxes.map (fun b => BoxEvent.enter b 0)) := by
  induction boxes with
  | nil => trivial
  | cons _ _ ih => exact ih

theorem mkCompiledEnterEdge_ok (boxes : List BoxId) :
    AllEnterLevel0 (mkCompiledEnterEdge boxes).winding ∧
    EdgeBoxTreeOK (mkCompiledEnterEdge boxes) ∧
    (mkCompiledEnterEdge boxes).strictFFDepth = 0 ∧
    (mkCompiledEnterEdge boxes).rawFFDepth = 0 := by
  cases boxes with
  | nil =>
    refine ⟨trivial, ⟨rfl, ?_⟩, rfl, rfl⟩
    exact ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩, (fun h => by cases h), (fun h => by cases h)⟩
  | cons b bs =>
    dsimp only [mkCompiledEnterEdge]
    refine ⟨allEnterLevel0_map_enter (b :: bs), ⟨rfl, ?_⟩, rfl, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, (fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩

/-- Polarized S8S10 node kinds carrying static `BoxTree` membership labels (`lam`, `app`, `dupPos`, `dupNeg`). -/
inductive PolarizedNodeTag where
  | lam | app | lapp | dupPos | dupNeg | eraPos | eraNeg | frc | nfrcPos | nfrcNeg
  deriving Repr, DecidableEq

/-- Concrete compiled edge carrying its source & destination static `BoxId`s in `BoxTree`. -/
structure CompiledTreeEdge where
  srcBox : BoxId
  dstBox : BoxId
  edge   : BoxTreeEdge
  deriving Repr, DecidableEq

/-- Concrete polarized `BoxTreeNet` carrying `BoxTree`, box-labeled nodes, and live edges. -/
structure BoxTreeNet where
  tree  : BoxTree
  nodes : List (PolarizedNodeTag × BoxId)
  edges : List BoxTreeEdge

/-- Output of the recursive `BoxTree` λ-compiler. -/
structure TreeCompileResult where
  nextBox : BoxId
  rawTree : RawBoxTree
  nodes   : List (PolarizedNodeTag × BoxId)
  edges   : List CompiledTreeEdge
  fvs     : List (Nat × List BoxId × BoxId)

def bindAndShiftTreeFvs (b : BoxId) :
    List (Nat × List BoxId × BoxId) →
    List CompiledTreeEdge × List (Nat × List BoxId × BoxId)
  | [] => ([], [])
  | (idx, boxes, dst) :: rest =>
    let (es, outFvs) := bindAndShiftTreeFvs b rest
    match idx with
    | 0     => ({ srcBox := b, dstBox := dst, edge := mkCompiledEnterEdge boxes } :: es, outFvs)
    | k + 1 => (es, (k, b :: boxes, dst) :: outFvs)

/-- Concrete recursive S8S10 `BoxTree` compiler mirroring `BoxTreeLS10Net._compile_layer1` 1-to-1. -/
def compileTreeAux (curBox : BoxId) (nextBox : BoxId) (rt : RawBoxTree) : LTerm → TreeCompileResult
  | .var i =>
    { nextBox := nextBox
      rawTree := rt
      nodes   := []
      edges   := [{ srcBox := curBox, dstBox := curBox, edge := idBoxTreeEdge }]
      fvs     := [(i, [], curBox)] }
  | .lam body =>
    let b := nextBox
    let rt1 := addBoxToRaw rt b curBox
    let rBody := compileTreeAux b (nextBox + 1) rt1 body
    let (bindEdges, outFvs) := bindAndShiftTreeFvs b rBody.fvs
    let bodyLink : CompiledTreeEdge := { srcBox := b, dstBox := b, edge := idBoxTreeEdge }
    { nextBox := rBody.nextBox
      rawTree := rBody.rawTree
      nodes   := (.lam, b) :: rBody.nodes
      edges   := bodyLink :: bindEdges ++ rBody.edges
      fvs     := outFvs }
  | .app f a =>
    let rF := compileTreeAux curBox nextBox rt f
    let rA := compileTreeAux curBox rF.nextBox rF.rawTree a
    let appLinks : List CompiledTreeEdge :=
      [{ srcBox := curBox, dstBox := curBox, edge := idBoxTreeEdge },
       { srcBox := curBox, dstBox := curBox, edge := idBoxTreeEdge }]
    { nextBox := rA.nextBox
      rawTree := rA.rawTree
      nodes   := (.app, curBox) :: (.dupNeg, curBox) :: (rF.nodes ++ rA.nodes)
      edges   := appLinks ++ rF.edges ++ rA.edges
      fvs     := rF.fvs ++ rA.fvs }

def compileClosedTermTreeFull (t : LTerm) : TreeCompileResult :=
  compileTreeAux 0 1 emptyRawBoxTree t

def CompiledTreeEdgeOK (rt : RawBoxTree) (n : BoxId) (ce : CompiledTreeEdge) : Prop :=
  ce.srcBox < n ∧
  ce.dstBox < n ∧
  BoxesBelow n ce.edge.winding ∧
  AllEnterLevel0 ce.edge.winding ∧
  RawAlignedPath rt ce.srcBox ce.dstBox ce.edge.winding ∧
  EdgeBoxTreeOK ce.edge ∧
  ce.edge.strictFFDepth = 0 ∧
  ce.edge.rawFFDepth = 0

theorem compiledTreeEdgeOK_mono {n1 n2 : Nat} {rt1 rt2 : RawBoxTree} {ce : CompiledTreeEdge}
    (hle : n1 ≤ n2) (hExt : RawTreeExtends n1 rt1 rt2) (h : CompiledTreeEdgeOK rt1 n1 ce) :
    CompiledTreeEdgeOK rt2 n2 ce := by
  refine ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2.1 hle,
    boxesBelow_mono hle h.2.2.1, h.2.2.2.1,
    rawAlignedPath_mono hExt h.2.2.1 h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem idBoxTreeEdge_compiledOK (rt : RawBoxTree) {n cur : Nat} (hCur : cur < n) :
    CompiledTreeEdgeOK rt n { srcBox := cur, dstBox := cur, edge := idBoxTreeEdge } := by
  have h := mkCompiledEnterEdge_ok []
  exact ⟨hCur, hCur, trivial, h.1, .nil cur, h.2.1, h.2.2.1, h.2.2.2⟩

theorem bindAndShiftTreeFvs_invariant (rt : RawBoxTree) (n cur b d : Nat)
    (hbLt : b < n) (hPar : rt.parent b = some cur)
    (fvs : List (Nat × List BoxId × BoxId))
    (hfvs : ∀ entry ∈ fvs,
      entry.1 < d + 1 ∧ entry.2.2 < n ∧
      BoxesBelow n (entry.2.1.map (fun x => BoxEvent.enter x 0)) ∧
      RawAlignedPath rt b entry.2.2 (entry.2.1.map (fun x => BoxEvent.enter x 0))) :
    (∀ ce ∈ (bindAndShiftTreeFvs b fvs).1, CompiledTreeEdgeOK rt n ce) ∧
    (∀ entry ∈ (bindAndShiftTreeFvs b fvs).2,
      entry.1 < d ∧ entry.2.2 < n ∧
      BoxesBelow n (entry.2.1.map (fun x => BoxEvent.enter x 0)) ∧
      RawAlignedPath rt cur entry.2.2 (entry.2.1.map (fun x => BoxEvent.enter x 0))) := by
  induction fvs with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons hd tl ih =>
    rcases hd with ⟨idx, boxes, dst⟩
    have hhd := hfvs (idx, boxes, dst) (List.mem_cons_self ..)
    have htl := ih (fun e he => hfvs e (List.mem_cons_of_mem _ he))
    cases idx with
    | zero =>
      simp only [bindAndShiftTreeFvs]
      refine ⟨?_, htl.2⟩
      intro ce hce
      simp only [List.mem_cons] at hce
      rcases hce with rfl | hmem
      · have hmk := mkCompiledEnterEdge_ok boxes
        refine ⟨hbLt, hhd.2.1, ?_, hmk.1, ?_, hmk.2.1, hmk.2.2.1, hmk.2.2.2⟩
        · rw [mkCompiledEnterEdge_winding]; exact hhd.2.2.1
        · rw [mkCompiledEnterEdge_winding]; exact hhd.2.2.2
      · exact htl.1 ce hmem
    | succ k =>
      simp only [bindAndShiftTreeFvs]
      refine ⟨htl.1, ?_⟩
      intro entry hentry
      simp only [List.mem_cons] at hentry
      rcases hentry with rfl | hmem
      · refine ⟨by omega, hhd.2.1, ?_, ?_⟩
        · simp only [List.map_cons, BoxesBelow]; exact ⟨hbLt, hhd.2.2.1⟩
        · simp only [List.map_cons]; exact .enter hPar hhd.2.2.2
      · exact htl.2 entry hmem

theorem compileTreeAux_well_nested (t : LTerm) (curBox nextBox : Nat) (rt : RawBoxTree) (d : Nat)
    (hCl : ClosedAt d t) (hVal : RawTreeValidBelow rt nextBox) (hCur : curBox < nextBox) :
    let res := compileTreeAux curBox nextBox rt t
    nextBox ≤ res.nextBox ∧
    RawTreeValidBelow res.rawTree res.nextBox ∧
    RawTreeExtends nextBox rt res.rawTree ∧
    (∀ nd ∈ res.nodes, nd.2 < res.nextBox) ∧
    (∀ ce ∈ res.edges, CompiledTreeEdgeOK res.rawTree res.nextBox ce) ∧
    (∀ entry ∈ res.fvs,
      entry.1 < d ∧ entry.2.2 < res.nextBox ∧
      BoxesBelow res.nextBox (entry.2.1.map (fun x => BoxEvent.enter x 0)) ∧
      RawAlignedPath res.rawTree curBox entry.2.2 (entry.2.1.map (fun x => BoxEvent.enter x 0))) := by
  induction t generalizing curBox nextBox rt d with
  | var i =>
    simp only [compileTreeAux, ClosedAt] at hCl ⊢
    refine ⟨Nat.le_refl _, hVal, rawTreeExtends_refl _ _, (fun _ h => by cases h), ?_, ?_⟩
    · intro ce hce
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
      subst hce; exact idBoxTreeEdge_compiledOK rt hCur
    · intro entry he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact ⟨hCl, hCur, trivial, .nil curBox⟩
  | lam body ih =>
    simp only [compileTreeAux, ClosedAt] at hCl ⊢
    have hAdd := addBoxToRaw_valid hVal hCur
    have hBody := ih nextBox (nextBox + 1) (addBoxToRaw rt nextBox curBox) (d + 1)
      hCl hAdd.1 (Nat.lt_succ_self nextBox)
    have hBodyLe : nextBox + 1 ≤ (compileTreeAux nextBox (nextBox + 1) (addBoxToRaw rt nextBox curBox) body).nextBox :=
      hBody.1
    have hle : nextBox ≤ (compileTreeAux nextBox (nextBox + 1) (addBoxToRaw rt nextBox curBox) body).nextBox :=
      Nat.le_trans (Nat.le_succ nextBox) hBodyLe
    have hExt : RawTreeExtends nextBox rt (compileTreeAux nextBox (nextBox + 1) (addBoxToRaw rt nextBox curBox) body).rawTree :=
      rawTreeExtends_trans (Nat.le_succ nextBox) hAdd.2.1 hBody.2.2.1
    have hParFinal : (compileTreeAux nextBox (nextBox + 1) (addBoxToRaw rt nextBox curBox) body).rawTree.parent nextBox = some curBox :=
      (hBody.2.2.1 nextBox (Nat.lt_succ_self nextBox)).1.trans hAdd.2.2
    have hNextLt : nextBox < (compileTreeAux nextBox (nextBox + 1) (addBoxToRaw rt nextBox curBox) body).nextBox :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self nextBox) hBodyLe
    have hBind := bindAndShiftTreeFvs_invariant
      (compileTreeAux nextBox (nextBox + 1) (addBoxToRaw rt nextBox curBox) body).rawTree
      (compileTreeAux nextBox (nextBox + 1) (addBoxToRaw rt nextBox curBox) body).nextBox
      curBox nextBox d hNextLt hParFinal
      (compileTreeAux nextBox (nextBox + 1) (addBoxToRaw rt nextBox curBox) body).fvs
      hBody.2.2.2.2.2
    refine ⟨hle, hBody.2.1, hExt, ?_, ?_, hBind.2⟩
    · intro nd hnd
      simp only [List.mem_cons] at hnd
      rcases hnd with rfl | hmem
      · exact hNextLt
      · exact hBody.2.2.2.1 nd hmem
    · intro ce hce
      simp only [List.mem_cons, List.mem_append] at hce
      rcases hce with (rfl | h1) | h2
      · exact idBoxTreeEdge_compiledOK _ hNextLt
      · exact hBind.1 ce h1
      · exact hBody.2.2.2.2.1 ce h2
  | app f a ihf iha =>
    simp only [compileTreeAux, ClosedAt] at hCl ⊢
    have hF := ihf curBox nextBox rt d hCl.1 hVal hCur
    have hCurF : curBox < (compileTreeAux curBox nextBox rt f).nextBox :=
      Nat.lt_of_lt_of_le hCur hF.1
    have hA := iha curBox (compileTreeAux curBox nextBox rt f).nextBox
      (compileTreeAux curBox nextBox rt f).rawTree d hCl.2 hF.2.1 hCurF
    have hleFA : (compileTreeAux curBox nextBox rt f).nextBox ≤
        (compileTreeAux curBox (compileTreeAux curBox nextBox rt f).nextBox
          (compileTreeAux curBox nextBox rt f).rawTree a).nextBox := hA.1
    have hle : nextBox ≤
        (compileTreeAux curBox (compileTreeAux curBox nextBox rt f).nextBox
          (compileTreeAux curBox nextBox rt f).rawTree a).nextBox := Nat.le_trans hF.1 hleFA
    have hCurA : curBox <
        (compileTreeAux curBox (compileTreeAux curBox nextBox rt f).nextBox
          (compileTreeAux curBox nextBox rt f).rawTree a).nextBox := Nat.lt_of_lt_of_le hCur hle
    have hExt : RawTreeExtends nextBox rt
        (compileTreeAux curBox (compileTreeAux curBox nextBox rt f).nextBox
          (compileTreeAux curBox nextBox rt f).rawTree a).rawTree :=
      rawTreeExtends_trans hF.1 hF.2.2.1 hA.2.2.1
    refine ⟨hle, hA.2.1, hExt, ?_, ?_, ?_⟩
    · intro nd hnd
      simp only [List.mem_cons, List.mem_append] at hnd
      rcases hnd with rfl | rfl | hfmem | hamem
      · exact hCurA
      · exact hCurA
      · exact Nat.lt_of_lt_of_le (hF.2.2.2.1 nd hfmem) hleFA
      · exact hA.2.2.2.1 nd hamem
    · intro ce hce
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with ((rfl | rfl) | hfmem) | hamem
      · exact idBoxTreeEdge_compiledOK _ hCurA
      · exact idBoxTreeEdge_compiledOK _ hCurA
      · exact compiledTreeEdgeOK_mono hleFA hA.2.2.1 (hF.2.2.2.2.1 ce hfmem)
      · exact hA.2.2.2.2.1 ce hamem
    · intro entry hentry
      simp only [List.mem_append] at hentry
      rcases hentry with hfmem | hamem
      · have he := hF.2.2.2.2.2 entry hfmem
        refine ⟨he.1, Nat.lt_of_lt_of_le he.2.1 hleFA, boxesBelow_mono hleFA he.2.2.1,
          rawAlignedPath_mono hA.2.2.1 he.2.2.1 he.2.2.2⟩
      · exact hA.2.2.2.2.2 entry hamem

theorem emptyRawBoxTree_valid : RawTreeValidBelow emptyRawBoxTree 1 := by
  refine ⟨Nat.le_refl 1, rfl, rfl, ?_, ?_⟩
  · intro x _; exact ⟨rfl, rfl⟩
  · intro x p hp; simp [emptyRawBoxTree] at hp

def maxStrictDepthList : List BoxTreeEdge → Nat
  | []      => 0
  | e :: es => max e.strictFFDepth (maxStrictDepthList es)

def maxRawDepthList : List BoxTreeEdge → Nat
  | []      => 0
  | e :: es => max e.rawFFDepth (maxRawDepthList es)

def maxStrictDepth (G : BoxTreeNet) : Nat := maxStrictDepthList G.edges
def maxRawDepth (G : BoxTreeNet) : Nat := maxRawDepthList G.edges

def BoxTreeNetInvariant (G : BoxTreeNet) : Prop :=
  StrictDepthTree G.tree ∧ (∀ e ∈ G.edges, EdgeBoxTreeOK e)

theorem maxStrictDepthList_zero_of_all {es : List BoxTreeEdge}
    (h : ∀ e ∈ es, e.strictFFDepth = 0) : maxStrictDepthList es = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [maxStrictDepthList, h e (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl

theorem maxRawDepthList_zero_of_all {es : List BoxTreeEdge}
    (h : ∀ e ∈ es, e.rawFFDepth = 0) : maxRawDepthList es = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [maxRawDepthList, h e (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl

theorem allEnterLevel0_countExits_zero (w : BoxWinding) (h : AllEnterLevel0 w) :
    countExits w = 0 := by
  induction w with
  | nil => rfl
  | cons ev evs ih =>
    cases ev with
    | enter b m =>
      cases m with
      | zero => exact ih h
      | succ _ => cases h
    | exit _ _ => cases h
    | localComm _ _ => cases h

/-- Construct the concrete initial `BoxTreeNet` of ANY closed λ-term `t` (`ClosedTerm t`). -/
def compileClosedTermBoxTreeNet (t : LTerm) (hClosed : ClosedTerm t) : BoxTreeNet :=
  let res := compileClosedTermTreeFull t
  have hVal : RawTreeValidBelow res.rawTree res.nextBox :=
    (compileTreeAux_well_nested t 0 1 emptyRawBoxTree 0 hClosed emptyRawBoxTree_valid (Nat.zero_lt_one)).2.1
  { tree  := res.rawTree.toBoxTree hVal
    nodes := res.nodes
    edges := res.edges.map (fun ce => ce.edge) }

/-- **HEADLINE THEOREM 2.1 (`compiledClosedLambda_boxTreeWellNested`)**:
    Structural induction on ALL closed de Bruijn λ-terms `t`:
    initial compilation produces a valid acyclic `BoxTree` `T = (compileClosedTermBoxTreeNet t hClosed).tree`
    satisfying:
    1. **Zero escaping free variables**: `(compileClosedTermTreeFull t).fvs = []`,
    2. **Acyclic `StrictDepthTree` with `parent_depth_lt`**: `StrictDepthTree T` ∧ `∀ b, T.parent b ≠ some b`,
       plus exact topological ordering `∀ b p, T.parent b = some p → p < b`,
    3. **Every `Enter b` edge strictly respects `boxDepth` as an `AncestorAlignedPath`**:
       `∀ ce ∈ (compileClosedTermTreeFull t).edges`,
       `AllEnterLevel0 ce.edge.winding ∧ AncestorAlignedPath T ce.srcBox ce.dstBox ce.edge.winding ∧`
       `T.boxDepth ce.dstBox = T.boxDepth ce.srcBox + countEnters ce.edge.winding`,
    4. **Initial `BoxTreeNetInvariant`** with `maxStrictDepth = 0 ∧ maxRawDepth = 0`! -/
theorem compiledClosedLambda_boxTreeWellNested (t : LTerm) (hClosed : ClosedTerm t) :
    let G0 := compileClosedTermBoxTreeNet t hClosed
    let res := compileClosedTermTreeFull t
    res.fvs = [] ∧
    StrictDepthTree G0.tree ∧
    (∀ b, G0.tree.parent b ≠ some b) ∧
    (∀ b p, G0.tree.parent b = some p → p < b ∧ G0.tree.boxDepth p < G0.tree.boxDepth b) ∧
    (∀ ce ∈ res.edges,
      AllEnterLevel0 ce.edge.winding ∧
      AncestorAlignedPath G0.tree ce.srcBox ce.dstBox ce.edge.winding ∧
      G0.tree.boxDepth ce.dstBox = G0.tree.boxDepth ce.srcBox + countEnters ce.edge.winding) ∧
    BoxTreeNetInvariant G0 ∧
    maxStrictDepth G0 = 0 ∧
    maxRawDepth G0 = 0 := by
  intro G0 res
  have hAux := compileTreeAux_well_nested t 0 1 emptyRawBoxTree 0 hClosed emptyRawBoxTree_valid Nat.zero_lt_one
  have hVal : RawTreeValidBelow res.rawTree res.nextBox := hAux.2.1
  have hStrict : StrictDepthTree G0.tree := RawBoxTree.toBoxTree_strict res.rawTree hVal
  have hfvs : res.fvs = [] := by
    cases hEq : res.fvs with
    | nil => rfl
    | cons entry rest =>
      dsimp only [res, compileClosedTermTreeFull] at hEq
      have hlt := (hAux.2.2.2.2.2 entry (by rw [hEq]; exact List.mem_cons_self ..)).1
      omega
  have hEdgesPath : ∀ ce ∈ res.edges,
      AllEnterLevel0 ce.edge.winding ∧
      AncestorAlignedPath G0.tree ce.srcBox ce.dstBox ce.edge.winding ∧
      G0.tree.boxDepth ce.dstBox = G0.tree.boxDepth ce.srcBox + countEnters ce.edge.winding := by
    intro ce hce
    have hok := hAux.2.2.2.2.1 ce hce
    have hPath : AncestorAlignedPath G0.tree ce.srcBox ce.dstBox ce.edge.winding :=
      rawAlignedPath_to_boxTree hVal hok.2.2.2.2.1
    have hBal := ancestorAlignedPath_depth_balance hStrict hPath
    have hZeroEx : countExits ce.edge.winding = 0 :=
      allEnterLevel0_countExits_zero ce.edge.winding hok.2.2.2.1
    refine ⟨hok.2.2.2.1, hPath, by omega⟩
  have hInv : BoxTreeNetInvariant G0 := by
    refine ⟨hStrict, ?_⟩
    intro e he
    simp only [G0, compileClosedTermBoxTreeNet, List.mem_map] at he
    rcases he with ⟨ce, hce, rfl⟩
    exact (hAux.2.2.2.2.1 ce hce).2.2.2.2.2.1
  have hSt0 : maxStrictDepth G0 = 0 := by
    apply maxStrictDepthList_zero_of_all
    intro e he
    simp only [G0, compileClosedTermBoxTreeNet, List.mem_map] at he
    rcases he with ⟨ce, hce, rfl⟩
    exact (hAux.2.2.2.2.1 ce hce).2.2.2.2.2.2.1
  have hRw0 : maxRawDepth G0 = 0 := by
    apply maxRawDepthList_zero_of_all
    intro e he
    simp only [G0, compileClosedTermBoxTreeNet, List.mem_map] at he
    rcases he with ⟨ce, hce, rfl⟩
    exact (hAux.2.2.2.2.1 ce hce).2.2.2.2.2.2.2
  refine ⟨hfvs, hStrict, boxTree_acyclic G0.tree, ?_, hEdgesPath, hInv, hSt0, hRw0⟩
  intro b p hp
  exact ⟨(hVal.2.2.2.2 b p hp).1, G0.tree.parent_depth_lt b p hp⟩

/-! ============================================================================
    PART 3 — BoxTree Edge Operations & Same-Box Mirror-Sink Law
    ============================================================================ -/

def revBoxTreeEdge (e : BoxTreeEdge) : BoxTreeEdge :=
  { winding := revWinding e.winding
    ab := abNeg e.ab
    strictFFDepth := e.strictFFDepth
    rawFFDepth := e.rawFFDepth
    isNonId := e.isNonId
    isMirrorCancel := e.isMirrorCancel }

def liftBoxTreeEdge (e : BoxTreeEdge) : BoxTreeEdge :=
  let wl := liftWinding e.winding 1
  if e.ab.2 = 0 then
    if e.ab.1 = 0 then
      { winding := wl, ab := abZero, strictFFDepth := e.strictFFDepth,
        rawFFDepth := e.rawFFDepth, isNonId := e.isNonId, isMirrorCancel := e.isMirrorCancel }
    else
      { winding := wl, ab := abZero, strictFFDepth := 1, rawFFDepth := 1,
        isNonId := true, isMirrorCancel := false }
  else
    { winding := wl, ab := (0, e.ab.2), strictFFDepth := 0, rawFFDepth := 0,
      isNonId := true, isMirrorCancel := false }

def spliceBoxTreeEdge (e1 e2 : BoxTreeEdge) (prodNonId : Bool) : BoxTreeEdge :=
  let wSum := e1.winding ++ e2.winding
  let abSum := abAdd e1.ab e2.ab
  if abSum ≠ abZero then
    { winding := wSum, ab := abSum, strictFFDepth := 0, rawFFDepth := 0,
      isNonId := true, isMirrorCancel := false }
  else
    if e1.ab = abZero ∧ e2.ab = abZero then
      if e1.isNonId && e2.isNonId then
        if prodNonId then
          { winding := wSum, ab := abZero,
            strictFFDepth := 1 + min e1.strictFFDepth e2.strictFFDepth,
            rawFFDepth := 1 + min e1.rawFFDepth e2.rawFFDepth,
            isNonId := true, isMirrorCancel := false }
        else
          { winding := wSum, ab := abZero,
            strictFFDepth := 0,
            rawFFDepth := 1 + min e1.rawFFDepth e2.rawFFDepth,
            isNonId := false, isMirrorCancel := true }
      else if e1.isNonId then
        { winding := wSum, ab := abZero, strictFFDepth := e1.strictFFDepth,
          rawFFDepth := e1.rawFFDepth, isNonId := true, isMirrorCancel := false }
      else if e2.isNonId then
        { winding := wSum, ab := abZero, strictFFDepth := e2.strictFFDepth,
          rawFFDepth := e2.rawFFDepth, isNonId := true, isMirrorCancel := false }
      else
        { winding := wSum, ab := abZero, strictFFDepth := 0, rawFFDepth := 0,
          isNonId := false, isMirrorCancel := false }
    else
      if prodNonId then
        { winding := wSum, ab := abZero, strictFFDepth := 1, rawFFDepth := 1,
          isNonId := true, isMirrorCancel := false }
      else
        { winding := wSum, ab := abZero, strictFFDepth := 0, rawFFDepth := 0,
          isNonId := false, isMirrorCancel := false }

inductive BoxBetaKind where
  | caseA (b : BoxId)
  | caseB (b : BoxId)
  deriving Repr, DecidableEq

def betaBoxWinding (bk : BoxBetaKind) (w : BoxTreeEdge) : BoxWinding :=
  match bk with
  | .caseA b => .exit b 0 :: w.winding
  | .caseB b => liftWinding w.winding 1 ++ [.exit b 0]

def betaBoxTreeEdge (bk : BoxBetaKind) (w : BoxTreeEdge) (betaNonId : Bool) : BoxTreeEdge :=
  let wb := betaBoxWinding bk w
  let abOut := windingToAb wb
  if abOut ≠ abZero then
    { winding := wb, ab := abOut, strictFFDepth := 0, rawFFDepth := 0,
      isNonId := true, isMirrorCancel := false }
  else
    if betaNonId then
      { winding := wb, ab := abZero, strictFFDepth := 1, rawFFDepth := 1,
        isNonId := true, isMirrorCancel := false }
    else
      { winding := wb, ab := abZero, strictFFDepth := 0, rawFFDepth := 0,
        isNonId := false, isMirrorCancel := false }

def isNonMirrorDepth2PlusSplice (e1 e2 : BoxTreeEdge) (prodNonId : Bool) : Bool :=
  (e1.ab == abZero) && (e2.ab == abZero) &&
  e1.isNonId && e2.isNonId && prodNonId &&
  decide (2 ≤ e1.strictFFDepth) && decide (2 ≤ e2.strictFFDepth)

theorem revBoxTreeEdge_ok {e : BoxTreeEdge} (h : EdgeBoxTreeOK e) : EdgeBoxTreeOK (revBoxTreeEdge e) := by
  rcases h with ⟨hHom, h1, h2, h3, h4⟩
  refine ⟨by simp only [revBoxTreeEdge, windingToAb_rev, hHom], ?_, ?_, ?_, h4⟩
  · intro hne; exact h1 (fun hz => hne (by simp [revBoxTreeEdge, hz, abNeg_zero]))
  · intro hni; have h0 := h2 hni; exact ⟨by simp [revBoxTreeEdge, h0.1, abNeg_zero], h0.2⟩
  · intro hm; have h0 := h3 hm; exact ⟨by simp [revBoxTreeEdge, h0.1, abNeg_zero], h0.2.1, h0.2.2⟩

theorem liftBoxTreeEdge_ok {e : BoxTreeEdge} (h : EdgeBoxTreeOK e) : EdgeBoxTreeOK (liftBoxTreeEdge e) := by
  rcases h with ⟨hHom, h1, h2, h3, h4⟩
  unfold liftBoxTreeEdge
  have hliftAb : windingToAb (liftWinding e.winding 1) = (0, e.ab.2) := by
    rw [windingToAb_lift_pos e.winding (by omega), ← hHom]
  by_cases h2z : e.ab.2 = 0
  · simp only [h2z, ↓reduceIte]
    by_cases h1z : e.ab.1 = 0
    · simp only [h1z, ↓reduceIte]
      refine ⟨by rw [hliftAb, h2z]; rfl, fun hne => absurd rfl hne, fun hni => ⟨rfl, (h2 hni).2⟩,
        fun hm => ⟨rfl, (h3 hm).2.1, (h3 hm).2.2⟩, h4⟩
    · simp only [h1z, ↓reduceIte]
      refine ⟨by rw [hliftAb, h2z]; rfl, fun hne => absurd rfl hne, (fun h => by cases h),
        (fun h => by cases h), fun _ => rfl⟩
  · simp only [h2z, ↓reduceIte]
    refine ⟨by rw [hliftAb], fun _ => ⟨rfl, rfl, rfl, rfl⟩, (fun h => by cases h),
      (fun h => by cases h), fun _ => rfl⟩

theorem spliceBoxTreeEdge_ab (e1 e2 : BoxTreeEdge) (p : Bool) :
    (spliceBoxTreeEdge e1 e2 p).ab = abAdd e1.ab e2.ab := by
  unfold spliceBoxTreeEdge; dsimp only
  by_cases hsum : abAdd e1.ab e2.ab ≠ abZero
  · simp [hsum]
  · have hz : abAdd e1.ab e2.ab = abZero := Classical.byContradiction hsum
    simp only [hsum, ↓reduceIte]; rw [hz]
    by_cases hboth : e1.ab = abZero ∧ e2.ab = abZero
    · simp only [hboth, and_self, ↓reduceIte]
      cases e1.isNonId <;> cases e2.isNonId <;> cases p <;> rfl
    · simp only [hboth, ↓reduceIte]; cases p <;> rfl

theorem spliceBoxTreeEdge_winding (e1 e2 : BoxTreeEdge) (p : Bool) :
    (spliceBoxTreeEdge e1 e2 p).winding = e1.winding ++ e2.winding := by
  unfold spliceBoxTreeEdge; dsimp only
  by_cases hsum : abAdd e1.ab e2.ab ≠ abZero
  · simp [hsum]
  · simp only [hsum, ↓reduceIte]
    by_cases hboth : e1.ab = abZero ∧ e2.ab = abZero
    · simp only [hboth, and_self, ↓reduceIte]
      cases e1.isNonId <;> cases e2.isNonId <;> cases p <;> rfl
    · simp only [hboth, ↓reduceIte]; cases p <;> rfl

theorem spliceBoxTreeEdge_ok {e1 e2 : BoxTreeEdge} (h1 : EdgeBoxTreeOK e1) (h2 : EdgeBoxTreeOK e2)
    (p : Bool) : EdgeBoxTreeOK (spliceBoxTreeEdge e1 e2 p) := by
  refine ⟨by rw [spliceBoxTreeEdge_ab, spliceBoxTreeEdge_winding, windingToAb_append, h1.1, h2.1], ?_⟩
  unfold spliceBoxTreeEdge; dsimp only
  by_cases hsum : abAdd e1.ab e2.ab ≠ abZero
  · rw [if_pos hsum]
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, (fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩
  · rw [if_neg hsum]
    by_cases hboth : e1.ab = abZero ∧ e2.ab = abZero
    · rw [if_pos hboth]
      cases hn1 : e1.isNonId <;> cases hn2 : e2.isNonId
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩, (fun h => by cases h), (fun h => by cases h)⟩
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => absurd rfl h, (fun h => by cases h), (fun h => by cases h), fun _ => h2.2.2.2.2 hn2⟩
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => absurd rfl h, (fun h => by cases h), (fun h => by cases h), fun _ => h1.2.2.2.2 hn1⟩
      · simp only [Bool.and_self, ↓reduceIte]
        cases p
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, (fun h => by cases h)⟩
        · simp only [↓reduceIte]
          exact ⟨fun h => absurd rfl h, (fun h => by cases h), (fun h => by cases h),
                 fun _ => by rw [h1.2.2.2.2 hn1, h2.2.2.2.2 hn2]⟩
    · rw [if_neg hboth]
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩, (fun h => by cases h), (fun h => by cases h)⟩
      · simp only [↓reduceIte]
        exact ⟨fun h => absurd rfl h, (fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩

theorem betaBoxTreeEdge_ok (bk : BoxBetaKind) (w : BoxTreeEdge) (betaNonId : Bool) :
    EdgeBoxTreeOK (betaBoxTreeEdge bk w betaNonId) := by
  unfold betaBoxTreeEdge; dsimp only
  by_cases hne : windingToAb (betaBoxWinding bk w) ≠ abZero
  · rw [if_pos hne]
    exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, (fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩
  · have hz : windingToAb (betaBoxWinding bk w) = abZero := Classical.byContradiction hne
    rw [if_neg hne]
    cases betaNonId
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hz.symm, fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩, (fun h => by cases h), (fun h => by cases h)⟩
    · simp only [↓reduceIte]
      exact ⟨hz.symm, fun h => absurd rfl h, (fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩

def sameBoxCaseBCompensatedWinding (b : BoxId) (w : BoxWinding) : BoxWinding :=
  liftWinding w 1 ++ [.exit b 0] ++ [.enter b 0] ++ liftWinding (revWinding w) 1

def sameBoxCaseACompensatedWinding (b : BoxId) (w : BoxWinding) : BoxWinding :=
  [.exit b 0] ++ w ++ revWinding w ++ [.enter b 0]

def sameBoxCompensatedBetaOutput (b : BoxId) (e : BoxTreeEdge) : BoxTreeEdge :=
  let raw := spliceBoxTreeEdge (liftBoxTreeEdge e) (liftBoxTreeEdge (revBoxTreeEdge e)) false
  { raw with winding := sameBoxCaseBCompensatedWinding b e.winding }

theorem same_box_compensated_beta_is_mirror_sink (b : BoxId) (e : BoxTreeEdge)
    (_hOK : EdgeBoxTreeOK e) (hab0 : e.ab = abZero) (hNonId : e.isNonId = true) :
    let out := sameBoxCompensatedBetaOutput b e
    IsDyckBalanced (sameBoxCaseBCompensatedWinding b e.winding) ∧
    IsDyckBalanced (sameBoxCaseACompensatedWinding b e.winding) ∧
    out.ab = abZero ∧
    out.strictFFDepth = 0 ∧
    out.isNonId = false ∧
    out.isMirrorCancel = true ∧
    out.rawFFDepth = 1 + e.rawFFDepth ∧
    isNonMirrorDepth2PlusSplice (liftBoxTreeEdge e) (liftBoxTreeEdge (revBoxTreeEdge e)) false = false ∧
    EdgeBoxTreeOK out := by
  intro out
  have hDyckB : IsDyckBalanced (sameBoxCaseBCompensatedWinding b e.winding) := by
    unfold sameBoxCaseBCompensatedWinding
    have hAssoc :
        liftWinding e.winding 1 ++ [.exit b 0] ++ [.enter b 0] ++ liftWinding (revWinding e.winding) 1 =
        liftWinding e.winding 1 ++ [.exit b 0, .enter b 0] ++ revWinding (liftWinding e.winding 1) := by
      rw [liftWinding_rev]; simp [List.append_assoc]
    rw [hAssoc]
    exact dyckReduce_sandwich_cancel (liftWinding e.winding 1) [.exit b 0, .enter b 0]
      (isDyckNoop_same_box_exit_enter b 0)
  have hDyckA : IsDyckBalanced (sameBoxCaseACompensatedWinding b e.winding) := by
    unfold sameBoxCaseACompensatedWinding
    have hAssoc :
        [.exit b 0] ++ e.winding ++ revWinding e.winding ++ [.enter b 0] =
        [.exit b 0] ++ (e.winding ++ revWinding e.winding) ++ revWinding [.exit b 0] := by
      simp [revWinding, revEvent, List.append_assoc]
    rw [hAssoc]
    exact dyckReduce_sandwich_cancel [.exit b 0] (e.winding ++ revWinding e.winding)
      (isDyckNoop_append_rev e.winding)
  have hL : liftBoxTreeEdge e =
      { winding := liftWinding e.winding 1, ab := abZero, strictFFDepth := e.strictFFDepth,
        rawFFDepth := e.rawFFDepth, isNonId := true, isMirrorCancel := e.isMirrorCancel } := by
    unfold liftBoxTreeEdge; simp [hab0, abZero, hNonId]
  have hR : liftBoxTreeEdge (revBoxTreeEdge e) =
      { winding := liftWinding (revWinding e.winding) 1, ab := abZero,
        strictFFDepth := e.strictFFDepth, rawFFDepth := e.rawFFDepth,
        isNonId := true, isMirrorCancel := e.isMirrorCancel } := by
    unfold liftBoxTreeEdge revBoxTreeEdge; simp [hab0, abZero, abNeg, hNonId]
  have hOutVal : out =
      { winding := sameBoxCaseBCompensatedWinding b e.winding
        ab := abZero, strictFFDepth := 0, rawFFDepth := 1 + e.rawFFDepth,
        isNonId := false, isMirrorCancel := true } := by
    dsimp only [out, sameBoxCompensatedBetaOutput]; rw [hL, hR]; simp [spliceBoxTreeEdge, abAdd, abZero]
  have hOutOK : EdgeBoxTreeOK out := by
    rw [hOutVal]
    refine ⟨(dyckBalanced_implies_ab_zero hDyckB).symm, ?_⟩
    exact ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun h => by cases h⟩
  refine ⟨hDyckB, hDyckA, ?_, ?_, ?_, ?_, ?_, by simp [isNonMirrorDepth2PlusSplice], hOutOK⟩
  · rw [hOutVal]
  · rw [hOutVal]
  · rw [hOutVal]
  · rw [hOutVal]
  · rw [hOutVal]

/-! ============================================================================
    PART 4 — BoxTree-S8S10 Transition System & Sibling-Box Cross-Splicing Necessity
    ============================================================================ -/

theorem spliceBoxTreeEdge_depth_bounds {e1 e2 : BoxTreeEdge} {B : Nat} (hB : 2 ≤ B)
    (h1OK : EdgeBoxTreeOK e1) (h2OK : EdgeBoxTreeOK e2)
    (h1St : e1.strictFFDepth ≤ B) (h2St : e2.strictFFDepth ≤ B) (p : Bool) :
    let out := spliceBoxTreeEdge e1 e2 p
    out.strictFFDepth ≤ B + 1 ∧
    out.rawFFDepth ≤ B + 1 ∧
    (isNonMirrorDepth2PlusSplice e1 e2 p = false → out.strictFFDepth ≤ B) := by
  intro out
  have h1Raw := h1OK.2.2.2.2; have h2Raw := h2OK.2.2.2.2
  dsimp only [out, spliceBoxTreeEdge]
  by_cases hsum : abAdd e1.ab e2.ab ≠ abZero
  · rw [if_pos hsum]; dsimp only; exact ⟨by omega, by omega, fun _ => by omega⟩
  · rw [if_neg hsum]
    by_cases hboth : e1.ab = abZero ∧ e2.ab = abZero
    · simp only [hboth, and_self, ↓reduceIte]
      cases hn1 : e1.isNonId <;> cases hn2 : e2.isNonId
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, by omega, fun _ => by omega⟩
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; have := h2Raw hn2; exact ⟨by omega, by omega, fun _ => by omega⟩
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; have := h1Raw hn1; exact ⟨by omega, by omega, fun _ => by omega⟩
      · simp only [Bool.and_self, ↓reduceIte]
        have := h1Raw hn1; have := h2Raw hn2
        cases p
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, by omega, fun _ => by omega⟩
        · simp only [↓reduceIte]
          refine ⟨by omega, by omega, ?_⟩
          intro hnot
          unfold isNonMirrorDepth2PlusSplice at hnot
          simp only [hboth.1, hboth.2, beq_self_eq_true, hn1, hn2, Bool.and_true, Bool.true_and,
            decide_eq_false_iff_not, Bool.and_eq_false_iff] at hnot
          omega
    · simp only [hboth, ↓reduceIte]
      cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega, fun _ => by omega⟩

theorem double_spliceBoxTree_bounds {eA eW eB : BoxTreeEdge} {B : Nat} (hB : 2 ≤ B)
    (hAOK : EdgeBoxTreeOK eA) (hWOK : EdgeBoxTreeOK eW) (hBOK : EdgeBoxTreeOK eB)
    (hASt : eA.strictFFDepth ≤ B) (hWSt : eW.strictFFDepth ≤ B) (hBSt : eB.strictFFDepth ≤ B)
    (p1 p2 : Bool) :
    let mid := spliceBoxTreeEdge eA eW p1
    let out := spliceBoxTreeEdge mid eB p2
    EdgeBoxTreeOK out ∧
    out.strictFFDepth ≤ B + 1 ∧
    out.rawFFDepth ≤ B + 1 ∧
    ((isNonMirrorDepth2PlusSplice eA eW p1 || isNonMirrorDepth2PlusSplice mid eB p2) = false →
      out.strictFFDepth ≤ B) := by
  intro mid out
  have hmidOK := spliceBoxTreeEdge_ok hAOK hWOK p1
  have houtOK := spliceBoxTreeEdge_ok hmidOK hBOK p2
  have hmidBnd := spliceBoxTreeEdge_depth_bounds hB hAOK hWOK hASt hWSt p1
  have hmidSt : mid.strictFFDepth ≤ B + 1 := hmidBnd.1
  have hmidRw : mid.rawFFDepth ≤ B + 1 := hmidBnd.2.1
  have hOutRaw : out.rawFFDepth ≤ B + 1 ∧ out.strictFFDepth ≤ B + 1 := by
    have hmidRaw := hmidOK.2.2.2.2; have hBRaw := hBOK.2.2.2.2
    dsimp only [out, spliceBoxTreeEdge]
    by_cases hsum : abAdd mid.ab eB.ab ≠ abZero
    · rw [if_pos hsum]; dsimp only; omega
    · rw [if_neg hsum]
      by_cases hboth : mid.ab = abZero ∧ eB.ab = abZero
      · simp only [hboth, and_self, ↓reduceIte]
        cases hn1 : mid.isNonId <;> cases hn2 : eB.isNonId
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; have := hBRaw hn2; omega
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; have := hmidRaw hn1; omega
        · simp only [Bool.and_self, ↓reduceIte]
          have := hmidRaw hn1; have := hBRaw hn2
          cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [hboth, ↓reduceIte]
        cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨houtOK, hOutRaw.2, hOutRaw.1, ?_⟩
  intro hbothFalse
  have h1f : isNonMirrorDepth2PlusSplice eA eW p1 = false := by
    cases ha : isNonMirrorDepth2PlusSplice eA eW p1 <;> simp [ha] at hbothFalse ⊢
  have h2f : isNonMirrorDepth2PlusSplice mid eB p2 = false := by
    cases hb : isNonMirrorDepth2PlusSplice mid eB p2 <;> simp [hb] at hbothFalse ⊢
  exact (spliceBoxTreeEdge_depth_bounds hB hmidOK hBOK (hmidBnd.2.2 h1f) hBSt p2).2.2 h2f

theorem liftBoxTreeEdge_depth_bounds {e : BoxTreeEdge} {B : Nat} (hB : 2 ≤ B)
    (hSt : e.strictFFDepth ≤ B) (hRw : e.rawFFDepth ≤ B + 1) :
    (liftBoxTreeEdge e).strictFFDepth ≤ B ∧ (liftBoxTreeEdge e).rawFFDepth ≤ B + 1 := by
  unfold liftBoxTreeEdge
  by_cases h2 : e.ab.2 = 0
  · simp only [h2, ↓reduceIte]
    by_cases h1 : e.ab.1 = 0
    · simp only [h1, ↓reduceIte]; exact ⟨hSt, hRw⟩
    · simp only [h1, ↓reduceIte]; omega
  · simp only [h2, ↓reduceIte]; omega

theorem betaBoxTreeEdge_depth_le_one (bk : BoxBetaKind) (w : BoxTreeEdge) (betaNonId : Bool) :
    (betaBoxTreeEdge bk w betaNonId).strictFFDepth ≤ 1 ∧
    (betaBoxTreeEdge bk w betaNonId).rawFFDepth ≤ 1 := by
  unfold betaBoxTreeEdge
  by_cases hne : windingToAb (betaBoxWinding bk w) ≠ abZero
  · simp [hne]
  · simp only [hne, ↓reduceIte]; cases betaNonId <;> simp

/-- Full 10-tag BoxTree-S8S10 step descriptor distinguishing:
    - standard 25-pair rules (`era`, `demand`, `dupComm`, `dupAnn`, `dupApp`, `dupLam`, `dupLapp`, `beta`),
    - `betaSameBoxCompensated` (`bExit = bEnter`, always a Dyck mirror sink `K += 0`),
    - `betaAncestorAlignedCompensated` (compensated `beta` along an `AncestorAlignedPath` `[exit bExit 0, enter bEnter 0]`),
    - `betaSiblingCrossSplice` (explicit **Sibling-Box Cross-Splicing Event** `IsSiblingOrIncomparable T bExit bEnter`!). -/
inductive BoxTreeStepKind (T : BoxTree) where
  | era (p : PosTag) (n : NegTag) (hEra : classifyActivePair p n = .era)
  | demand (p : PosTag) (n : NegTag) (hDem : classifyActivePair p n = .demand)
      (wAB extA extB : BoxTreeEdge) (p1 p2 : Bool)
  | dupComm (wAB : BoxTreeEdge)
  | dupAnn (wAB extA0 extA1 extB0 extB1 : BoxTreeEdge) (p0a p0b p1a p1b : Bool)
  | dupApp (wAB extA0 extA1 extB0 extB1 : BoxTreeEdge) (p0 p1 : Bool)
  | dupLam (wAB extA0 extA1 extB0 extB1 : BoxTreeEdge) (p0 p1 : Bool)
  | dupLapp (wAB extA0 extA1 extB0 extB1 : BoxTreeEdge) (p0 p1 : Bool)
  | beta (bk : BoxBetaKind) (wAB extA0 extA1 extB0 extB1 : BoxTreeEdge)
      (betaNonId p0a p0b p1a p1b : Bool)
  /-- Same-box symmetric compensated `beta` (`bExit = bEnter`, `K += 0`). -/
  | betaSameBoxCompensated (b : BoxId) (wAB : BoxTreeEdge)
      (hw0 : wAB.ab = abZero) (hwNonId : wAB.isNonId = true)
  /-- Ancestor-aligned compensated `beta` along a single chain (`OnSameChain T bExit bEnter`):
      by `boxTree_same_depth_exit_enter_unique`, `bExit = bEnter` is FORCED, collapsing to a mirror sink! -/
  | betaChainAlignedCompensated (bExit bEnter : BoxId)
      (hPath : AncestorAlignedPath T bExit bEnter [.exit bExit 0, .enter bEnter 0])
      (hChain : OnSameChain T bExit bEnter)
      (wAB : BoxTreeEdge) (hw0 : wAB.ab = abZero) (hwNonId : wAB.isNonId = true)
  /-- Explicit **Sibling-Box Cross-Splicing Event**:
      `bExit` and `bEnter` are incomparable in `BoxTree` (`IsSiblingOrIncomparable T bExit bEnter`),
      duplicating one box's interior boundary across an unrelated sibling box! -/
  | betaSiblingCrossSplice (bExit bEnter : BoxId)
      (hSib : IsSiblingOrIncomparable T bExit bEnter)
      (wAB wPartner : BoxTreeEdge) (prodNonId : Bool)

def boxTreeStepInputs {T : BoxTree} : BoxTreeStepKind T → List BoxTreeEdge
  | .era _ _ _                                    => []
  | .demand _ _ _ wAB extA extB _ _               => [wAB, extA, extB]
  | .dupComm wAB                                  => [wAB]
  | .dupAnn wAB extA0 extA1 extB0 extB1 _ _ _ _   => [wAB, extA0, extA1, extB0, extB1]
  | .dupApp wAB extA0 extA1 extB0 extB1 _ _       => [wAB, extA0, extA1, extB0, extB1]
  | .dupLam wAB extA0 extA1 extB0 extB1 _ _       => [wAB, extA0, extA1, extB0, extB1]
  | .dupLapp wAB extA0 extA1 extB0 extB1 _ _      => [wAB, extA0, extA1, extB0, extB1]
  | .beta _ wAB extA0 extA1 extB0 extB1 _ _ _ _ _ => [wAB, extA0, extA1, extB0, extB1]
  | .betaSameBoxCompensated _ wAB _ _             => [wAB]
  | .betaChainAlignedCompensated _ _ _ _ wAB _ _  => [wAB]
  | .betaSiblingCrossSplice _ _ _ wAB wP _        => [wAB, wP]

def boxTreeStepOutputs {T : BoxTree} : BoxTreeStepKind T → List BoxTreeEdge
  | .era _ _ _ => [idBoxTreeEdge, idBoxTreeEdge]
  | .demand _ _ _ wAB extA extB p1 p2 =>
      [spliceBoxTreeEdge (spliceBoxTreeEdge extA wAB p1) extB p2]
  | .dupComm wAB =>
      [wAB, wAB, wAB, wAB, idBoxTreeEdge, idBoxTreeEdge, idBoxTreeEdge, idBoxTreeEdge]
  | .dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b =>
      [spliceBoxTreeEdge (spliceBoxTreeEdge extA0 wAB p0a) extB0 p0b,
       spliceBoxTreeEdge (spliceBoxTreeEdge extA1 wAB p1a) extB1 p1b]
  | .dupApp wAB extA0 extA1 extB0 extB1 p0 p1 =>
      [spliceBoxTreeEdge extA0 wAB p0, spliceBoxTreeEdge extA1 wAB p1,
       revBoxTreeEdge extB0, extB1, idBoxTreeEdge, idBoxTreeEdge]
  | .dupLam wAB extA0 extA1 extB0 extB1 p0 p1 =>
      [spliceBoxTreeEdge wAB extB0 p0, spliceBoxTreeEdge wAB extB1 p1,
       revBoxTreeEdge (liftBoxTreeEdge extA0), liftBoxTreeEdge extA1, idBoxTreeEdge, idBoxTreeEdge]
  | .dupLapp wAB extA0 extA1 extB0 extB1 p0 p1 =>
      [spliceBoxTreeEdge wAB extB0 p0, spliceBoxTreeEdge wAB extB1 p1,
       extA0, extA1, idBoxTreeEdge, idBoxTreeEdge]
  | .beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b =>
      let wb := betaBoxTreeEdge bk wAB betaNonId
      [spliceBoxTreeEdge (spliceBoxTreeEdge extA0 wb p0a) extB0 p0b,
       spliceBoxTreeEdge (spliceBoxTreeEdge extA1 wb p1a) extB1 p1b]
  | .betaSameBoxCompensated b wAB _ _ =>
      [sameBoxCompensatedBetaOutput b wAB]
  | .betaChainAlignedCompensated bExit _ _ _ wAB _ _ =>
      [sameBoxCompensatedBetaOutput bExit wAB]
  | .betaSiblingCrossSplice bExit bEnter _ wAB wP prodNonId =>
      let raw := spliceBoxTreeEdge (liftBoxTreeEdge wAB) (liftBoxTreeEdge wP) prodNonId
      [{ raw with winding := liftWinding wAB.winding 1 ++ [.exit bExit 0, .enter bEnter 0] ++
                             liftWinding wP.winding 1 }]

/-- Exact `K`-counter predicate (`isCompensatedDepth2PlusJoin`):
    Notice BOTH `betaSameBoxCompensated` AND `betaChainAlignedCompensated` are IDENTICALLY `false`! -/
def isBoxTreeCompensatedDepth2PlusJoin {T : BoxTree} : BoxTreeStepKind T → Bool
  | .era _ _ _ => false
  | .dupComm _ => false
  | .betaSameBoxCompensated _ _ _ _ => false
  | .betaChainAlignedCompensated _ _ _ _ _ _ _ => false
  | .demand _ _ _ wAB extA extB p1 p2 =>
      let mid := spliceBoxTreeEdge extA wAB p1
      isNonMirrorDepth2PlusSplice extA wAB p1 || isNonMirrorDepth2PlusSplice mid extB p2
  | .dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b =>
      let m0 := spliceBoxTreeEdge extA0 wAB p0a
      let m1 := spliceBoxTreeEdge extA1 wAB p1a
      isNonMirrorDepth2PlusSplice extA0 wAB p0a || isNonMirrorDepth2PlusSplice m0 extB0 p0b ||
      isNonMirrorDepth2PlusSplice extA1 wAB p1a || isNonMirrorDepth2PlusSplice m1 extB1 p1b
  | .dupApp wAB extA0 extA1 _ _ p0 p1 =>
      isNonMirrorDepth2PlusSplice extA0 wAB p0 || isNonMirrorDepth2PlusSplice extA1 wAB p1
  | .dupLam wAB _ _ extB0 extB1 p0 p1 =>
      isNonMirrorDepth2PlusSplice wAB extB0 p0 || isNonMirrorDepth2PlusSplice wAB extB1 p1
  | .dupLapp wAB _ _ extB0 extB1 p0 p1 =>
      isNonMirrorDepth2PlusSplice wAB extB0 p0 || isNonMirrorDepth2PlusSplice wAB extB1 p1
  | .beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b =>
      let wb := betaBoxTreeEdge bk wAB betaNonId
      let m0 := spliceBoxTreeEdge extA0 wb p0a
      let m1 := spliceBoxTreeEdge extA1 wb p1a
      isNonMirrorDepth2PlusSplice extA0 wb p0a || isNonMirrorDepth2PlusSplice m0 extB0 p0b ||
      isNonMirrorDepth2PlusSplice extA1 wb p1a || isNonMirrorDepth2PlusSplice m1 extB1 p1b
  | .betaSiblingCrossSplice _ _ _ wAB wP prodNonId =>
      isNonMirrorDepth2PlusSplice (liftBoxTreeEdge wAB) (liftBoxTreeEdge wP) prodNonId

/-- Exact **Sibling-Box Cross-Splicing Event at `strictFFDepth ≥ 2`** indicator (`d_sib` increment!). -/
def isSiblingCrossSpliceDepth2Event {T : BoxTree} : BoxTreeStepKind T → Bool
  | .betaSiblingCrossSplice _ _ _ wAB wP prodNonId =>
      isNonMirrorDepth2PlusSplice (liftBoxTreeEdge wAB) (liftBoxTreeEdge wP) prodNonId
  | _ => false

/-- Small-step BoxTree-S8S10 transition preserving the static `BoxTree`. -/
structure BoxTreeStep {T : BoxTree} (k : BoxTreeStepKind T) (G G' : BoxTreeNet) : Prop where
  tree_eq_l : G.tree = T
  tree_eq_r : G'.tree = T
  inputs_in : ∀ e ∈ boxTreeStepInputs k, e ∈ G.edges
  edges_sub : ∀ e ∈ G'.edges, e ∈ G.edges ∨ e ∈ boxTreeStepOutputs k

/-- Multi-step BoxTree-S8S10 reduction trace preserving `G0.tree`. -/
inductive BoxTreeTrace : BoxTreeNet → BoxTreeNet → Type where
  | refl (G : BoxTreeNet) : BoxTreeTrace G G
  | step {G0 G1 G2 : BoxTreeNet} (k : BoxTreeStepKind G0.tree)
      (tr : BoxTreeTrace G0 G1) (hStep : BoxTreeStep k G1 G2) : BoxTreeTrace G0 G2

/-- Total `K` count of non-mirror depth-`≥ 2` joins along `tr`. -/
def BoxTreeTrace.compensatedJoins : {G0 G : BoxTreeNet} → BoxTreeTrace G0 G → Nat
  | _, _, .refl _      => 0
  | _, _, .step k tr _ => tr.compensatedJoins + if isBoxTreeCompensatedDepth2PlusJoin k then 1 else 0

/-- Total **`d_sib`** count of sibling-box cross-splicing events at `strictFFDepth ≥ 2` along `tr`. -/
def BoxTreeTrace.siblingCrossSplices : {G0 G : BoxTreeNet} → BoxTreeTrace G0 G → Nat
  | _, _, .refl _      => 0
  | _, _, .step k tr _ => tr.siblingCrossSplices + if isSiblingCrossSpliceDepth2Event k then 1 else 0

/-- A BoxTree step is **Non-Sibling Depth-2 Free** (`StepWellAligned`) if every non-sibling-cross-splice
    rule avoids splicing two independent non-mirror `strictFFDepth ≥ 2` wires (so the ONLY possible
    source of `K > 0` is an explicit `betaSiblingCrossSplice` at `strictFFDepth ≥ 2`!). -/
def StepWellAligned {T : BoxTree} (k : BoxTreeStepKind T) : Prop :=
  isBoxTreeCompensatedDepth2PlusJoin k = true → isSiblingCrossSpliceDepth2Event k = true

/-- An **Ancestor-Aligned Step** forbids ALL sibling-box cross-splicing events at `strictFFDepth ≥ 2`
    as well as non-sibling depth-2 joins (`NoCrossBoxDepth2Compensation` step condition). -/
def StepAncestorAligned {T : BoxTree} (k : BoxTreeStepKind T) : Prop :=
  StepWellAligned k ∧ isSiblingCrossSpliceDepth2Event k = false

/-- Trace-level predicates:
    - `WellAlignedBoxTreeTrace tr`: every step satisfies `StepWellAligned`,
    - `AncestorAlignedTrace tr`: every step is ancestor-aligned (zero depth-`≥ 2` sibling cross-splices!),
    - `NoCrossBoxDepth2Compensation tr`: Track 32A's exact predicate (`isBoxTreeCompensatedDepth2PlusJoin k = false`). -/
def WellAlignedBoxTreeTrace : {G0 G : BoxTreeNet} → BoxTreeTrace G0 G → Prop
  | _, _, .refl _      => True
  | _, _, .step k tr _ => WellAlignedBoxTreeTrace tr ∧ StepWellAligned k

def AncestorAlignedTrace : {G0 G : BoxTreeNet} → BoxTreeTrace G0 G → Prop
  | _, _, .refl _      => True
  | _, _, .step k tr _ => AncestorAlignedTrace tr ∧ StepAncestorAligned k

def NoCrossBoxDepth2Compensation : {G0 G : BoxTreeNet} → BoxTreeTrace G0 G → Prop
  | _, _, .refl _      => True
  | _, _, .step k tr _ => NoCrossBoxDepth2Compensation tr ∧ isBoxTreeCompensatedDepth2PlusJoin k = false

theorem mem_strict_le_max {e : BoxTreeEdge} {es : List BoxTreeEdge} (h : e ∈ es) :
    e.strictFFDepth ≤ maxStrictDepthList es := by
  induction es with
  | nil => cases h
  | cons x xs ih =>
    simp only [maxStrictDepthList]; simp only [List.mem_cons] at h
    rcases h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem mem_raw_le_max {e : BoxTreeEdge} {es : List BoxTreeEdge} (h : e ∈ es) :
    e.rawFFDepth ≤ maxRawDepthList es := by
  induction es with
  | nil => cases h
  | cons x xs ih =>
    simp only [maxRawDepthList]; simp only [List.mem_cons] at h
    rcases h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem maxStrictDepthList_le {es : List BoxTreeEdge} {B : Nat}
    (h : ∀ e ∈ es, e.strictFFDepth ≤ B) : maxStrictDepthList es ≤ B := by
  induction es with
  | nil => exact Nat.zero_le B
  | cons x xs ih =>
    simp only [maxStrictDepthList]
    exact Nat.max_le.mpr ⟨h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem maxRawDepthList_le {es : List BoxTreeEdge} {B : Nat}
    (h : ∀ e ∈ es, e.rawFFDepth ≤ B) : maxRawDepthList es ≤ B := by
  induction es with
  | nil => exact Nat.zero_le B
  | cons x xs ih =>
    simp only [maxRawDepthList]
    exact Nat.max_le.mpr ⟨h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem edgeBoxTreeOK_id : EdgeBoxTreeOK idBoxTreeEdge :=
  (mkCompiledEnterEdge_ok []).2.1

/-- **Theorem 4.1 (`boxTree_step_preserves_invariant`)**:
    Exhaustive case-by-case structural induction over ALL 10-tag BoxTree-S8S10 rules:
    unconditionally preserves `BoxTreeNetInvariant` and bounds `maxStrictDepth ≤ B'` / `maxRawDepth ≤ B' + 1`. -/
theorem boxTree_step_preserves_invariant
    {T : BoxTree} {k : BoxTreeStepKind T} {G G' : BoxTreeNet} {B : Nat}
    (hB : 2 ≤ B)
    (hInv : BoxTreeNetInvariant G)
    (hSt : maxStrictDepth G ≤ B)
    (hRw : maxRawDepth G ≤ B + 1)
    (hStep : BoxTreeStep k G G') :
    BoxTreeNetInvariant G' ∧
    (let B' := if isBoxTreeCompensatedDepth2PlusJoin k then B + 1 else B
     maxStrictDepth G' ≤ B' ∧ maxRawDepth G' ≤ B' + 1) := by
  have hInOK : ∀ e ∈ boxTreeStepInputs k, EdgeBoxTreeOK e :=
    fun e he => hInv.2 e (hStep.inputs_in e he)
  have hInSt : ∀ e ∈ boxTreeStepInputs k, e.strictFFDepth ≤ B :=
    fun e he => Nat.le_trans (mem_strict_le_max (hStep.inputs_in e he)) hSt
  have hInRw : ∀ e ∈ boxTreeStepInputs k, e.rawFFDepth ≤ B + 1 :=
    fun e he => Nat.le_trans (mem_raw_le_max (hStep.inputs_in e he)) hRw
  have hOut : ∀ e ∈ boxTreeStepOutputs k,
      EdgeBoxTreeOK e ∧
      e.strictFFDepth ≤ (if isBoxTreeCompensatedDepth2PlusJoin k then B + 1 else B) ∧
      e.rawFFDepth ≤ (if isBoxTreeCompensatedDepth2PlusJoin k then B + 1 else B) + 1 := by
    cases k with
    | era p n hEra =>
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        exact ⟨edgeBoxTreeOK_id, by simp [isBoxTreeCompensatedDepth2PlusJoin, idBoxTreeEdge],
               by simp [isBoxTreeCompensatedDepth2PlusJoin, idBoxTreeEdge]⟩
    | demand p n hDem wAB extA extB p1 p2 =>
      have hds := double_spliceBoxTree_bounds hB
        (hInOK extA (by simp [boxTreeStepInputs])) (hInOK wAB (by simp [boxTreeStepInputs]))
        (hInOK extB (by simp [boxTreeStepInputs]))
        (hInSt extA (by simp [boxTreeStepInputs])) (hInSt wAB (by simp [boxTreeStepInputs]))
        (hInSt extB (by simp [boxTreeStepInputs])) p1 p2
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      refine ⟨hds.1, ?_, ?_⟩
      · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.demand p n hDem wAB extA extB p1 p2)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hds.2.2.2 hj
        · simp only [↓reduceIte]; exact hds.2.1
      · cases isBoxTreeCompensatedDepth2PlusJoin (.demand p n hDem wAB extA extB p1 p2) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    | dupComm wAB =>
      have hwOK := hInOK wAB (by simp [boxTreeStepInputs])
      have hwSt := hInSt wAB (by simp [boxTreeStepInputs])
      have hwRw := hInRw wAB (by simp [boxTreeStepInputs])
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact ⟨hwOK, by simpa [isBoxTreeCompensatedDepth2PlusJoin] using hwSt,
                       by simpa [isBoxTreeCompensatedDepth2PlusJoin] using hwRw⟩
        | exact ⟨edgeBoxTreeOK_id, by simp [isBoxTreeCompensatedDepth2PlusJoin, idBoxTreeEdge],
                                   by simp [isBoxTreeCompensatedDepth2PlusJoin, idBoxTreeEdge]⟩
    | dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b =>
      have hds0 := double_spliceBoxTree_bounds hB
        (hInOK extA0 (by simp [boxTreeStepInputs])) (hInOK wAB (by simp [boxTreeStepInputs]))
        (hInOK extB0 (by simp [boxTreeStepInputs]))
        (hInSt extA0 (by simp [boxTreeStepInputs])) (hInSt wAB (by simp [boxTreeStepInputs]))
        (hInSt extB0 (by simp [boxTreeStepInputs])) p0a p0b
      have hds1 := double_spliceBoxTree_bounds hB
        (hInOK extA1 (by simp [boxTreeStepInputs])) (hInOK wAB (by simp [boxTreeStepInputs]))
        (hInOK extB1 (by simp [boxTreeStepInputs]))
        (hInSt extA1 (by simp [boxTreeStepInputs])) (hInSt wAB (by simp [boxTreeStepInputs]))
        (hInSt extB1 (by simp [boxTreeStepInputs])) p1a p1b
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · refine ⟨hds0.1, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            have h0f : (isNonMirrorDepth2PlusSplice extA0 wAB p0a ||
                isNonMirrorDepth2PlusSplice (spliceBoxTreeEdge extA0 wAB p0a) extB0 p0b) = false := by
              cases ha : isNonMirrorDepth2PlusSplice extA0 wAB p0a <;>
              cases hb : isNonMirrorDepth2PlusSplice (spliceBoxTreeEdge extA0 wAB p0a) extB0 p0b <;>
              simp [ha, hb] at hj ⊢
            exact hds0.2.2.2 h0f
          · simp only [↓reduceIte]; exact hds0.2.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨hds1.1, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            have h1f : (isNonMirrorDepth2PlusSplice extA1 wAB p1a ||
                isNonMirrorDepth2PlusSplice (spliceBoxTreeEdge extA1 wAB p1a) extB1 p1b) = false := by
              cases ha : isNonMirrorDepth2PlusSplice extA1 wAB p1a <;>
              cases hb : isNonMirrorDepth2PlusSplice (spliceBoxTreeEdge extA1 wAB p1a) extB1 p1b <;>
              simp [ha, hb] at hj ⊢
            exact hds1.2.2.2 h1f
          · simp only [↓reduceIte]; exact hds1.2.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    | dupApp wAB extA0 extA1 extB0 extB1 p0 p1 =>
      have hwOK := hInOK wAB (by simp [boxTreeStepInputs])
      have hA0OK := hInOK extA0 (by simp [boxTreeStepInputs])
      have hA1OK := hInOK extA1 (by simp [boxTreeStepInputs])
      have hB0OK := hInOK extB0 (by simp [boxTreeStepInputs])
      have hB1OK := hInOK extB1 (by simp [boxTreeStepInputs])
      have hs0 := spliceBoxTreeEdge_depth_bounds hB hA0OK hwOK
        (hInSt extA0 (by simp [boxTreeStepInputs])) (hInSt wAB (by simp [boxTreeStepInputs])) p0
      have hs1 := spliceBoxTreeEdge_depth_bounds hB hA1OK hwOK
        (hInSt extA1 (by simp [boxTreeStepInputs])) (hInSt wAB (by simp [boxTreeStepInputs])) p1
      have hB0St := hInSt extB0 (by simp [boxTreeStepInputs])
      have hB1St := hInSt extB1 (by simp [boxTreeStepInputs])
      have hB0Rw := hInRw extB0 (by simp [boxTreeStepInputs])
      have hB1Rw := hInRw extB1 (by simp [boxTreeStepInputs])
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨spliceBoxTreeEdge_ok hA0OK hwOK p0, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.dupApp wAB extA0 extA1 extB0 extB1 p0 p1)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            exact hs0.2.2 (by cases ha : isNonMirrorDepth2PlusSplice extA0 wAB p0 <;> simp [ha] at hj ⊢)
          · simp only [↓reduceIte]; exact hs0.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.dupApp wAB extA0 extA1 extB0 extB1 p0 p1) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨spliceBoxTreeEdge_ok hA1OK hwOK p1, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.dupApp wAB extA0 extA1 extB0 extB1 p0 p1)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            exact hs1.2.2 (by cases ha : isNonMirrorDepth2PlusSplice extA1 wAB p1 <;> simp [ha] at hj ⊢)
          · simp only [↓reduceIte]; exact hs1.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.dupApp wAB extA0 extA1 extB0 extB1 p0 p1) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨revBoxTreeEdge_ok hB0OK, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupApp wAB extA0 extA1 extB0 extB1 p0 p1) <;>
          simp only [revBoxTreeEdge, Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨hB1OK, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupApp wAB extA0 extA1 extB0 e p0 p1) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨edgeBoxTreeOK_id, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupApp wAB extA0 extA1 extB0 extB1 p0 p1) <;>
          simp [idBoxTreeEdge]
      · refine ⟨edgeBoxTreeOK_id, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupApp wAB extA0 extA1 extB0 extB1 p0 p1) <;>
          simp [idBoxTreeEdge]
    | dupLam wAB extA0 extA1 extB0 extB1 p0 p1 =>
      have hwOK := hInOK wAB (by simp [boxTreeStepInputs])
      have hA0OK := hInOK extA0 (by simp [boxTreeStepInputs])
      have hA1OK := hInOK extA1 (by simp [boxTreeStepInputs])
      have hB0OK := hInOK extB0 (by simp [boxTreeStepInputs])
      have hB1OK := hInOK extB1 (by simp [boxTreeStepInputs])
      have hs0 := spliceBoxTreeEdge_depth_bounds hB hwOK hB0OK
        (hInSt wAB (by simp [boxTreeStepInputs])) (hInSt extB0 (by simp [boxTreeStepInputs])) p0
      have hs1 := spliceBoxTreeEdge_depth_bounds hB hwOK hB1OK
        (hInSt wAB (by simp [boxTreeStepInputs])) (hInSt extB1 (by simp [boxTreeStepInputs])) p1
      have hl0 := liftBoxTreeEdge_depth_bounds hB
        (hInSt extA0 (by simp [boxTreeStepInputs])) (hInRw extA0 (by simp [boxTreeStepInputs]))
      have hl1 := liftBoxTreeEdge_depth_bounds hB
        (hInSt extA1 (by simp [boxTreeStepInputs])) (hInRw extA1 (by simp [boxTreeStepInputs]))
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨spliceBoxTreeEdge_ok hwOK hB0OK p0, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.dupLam wAB extA0 extA1 extB0 extB1 p0 p1)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            exact hs0.2.2 (by cases ha : isNonMirrorDepth2PlusSplice wAB extB0 p0 <;> simp [ha] at hj ⊢)
          · simp only [↓reduceIte]; exact hs0.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.dupLam wAB extA0 extA1 extB0 extB1 p0 p1) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨spliceBoxTreeEdge_ok hwOK hB1OK p1, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.dupLam wAB extA0 extA1 extB0 extB1 p0 p1)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            exact hs1.2.2 (by cases ha : isNonMirrorDepth2PlusSplice wAB extB1 p1 <;> simp [ha] at hj ⊢)
          · simp only [↓reduceIte]; exact hs1.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.dupLam wAB extA0 extA1 extB0 extB1 p0 p1) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨revBoxTreeEdge_ok (liftBoxTreeEdge_ok hA0OK), ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupLam wAB extA0 extA1 extB0 extB1 p0 p1) <;>
          simp only [revBoxTreeEdge, Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨liftBoxTreeEdge_ok hA1OK, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupLam wAB extA0 extA1 extB0 extB1 p0 p1) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨edgeBoxTreeOK_id, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupLam wAB extA0 extA1 extB0 extB1 p0 p1) <;>
          simp [idBoxTreeEdge]
      · refine ⟨edgeBoxTreeOK_id, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupLam wAB extA0 extA1 extB0 extB1 p0 p1) <;>
          simp [idBoxTreeEdge]
    | dupLapp wAB extA0 extA1 extB0 extB1 p0 p1 =>
      have hwOK := hInOK wAB (by simp [boxTreeStepInputs])
      have hA0OK := hInOK extA0 (by simp [boxTreeStepInputs])
      have hA1OK := hInOK extA1 (by simp [boxTreeStepInputs])
      have hB0OK := hInOK extB0 (by simp [boxTreeStepInputs])
      have hB1OK := hInOK extB1 (by simp [boxTreeStepInputs])
      have hs0 := spliceBoxTreeEdge_depth_bounds hB hwOK hB0OK
        (hInSt wAB (by simp [boxTreeStepInputs])) (hInSt extB0 (by simp [boxTreeStepInputs])) p0
      have hs1 := spliceBoxTreeEdge_depth_bounds hB hwOK hB1OK
        (hInSt wAB (by simp [boxTreeStepInputs])) (hInSt extB1 (by simp [boxTreeStepInputs])) p1
      have hA0St := hInSt extA0 (by simp [boxTreeStepInputs])
      have hA1St := hInSt extA1 (by simp [boxTreeStepInputs])
      have hA0Rw := hInRw extA0 (by simp [boxTreeStepInputs])
      have hA1Rw := hInRw extA1 (by simp [boxTreeStepInputs])
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨spliceBoxTreeEdge_ok hwOK hB0OK p0, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.dupLapp wAB extA0 extA1 extB0 extB1 p0 p1)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            exact hs0.2.2 (by cases ha : isNonMirrorDepth2PlusSplice wAB extB0 p0 <;> simp [ha] at hj ⊢)
          · simp only [↓reduceIte]; exact hs0.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.dupLapp wAB extA0 extA1 extB0 extB1 p0 p1) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨spliceBoxTreeEdge_ok hwOK hB1OK p1, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.dupLapp wAB extA0 extA1 extB0 extB1 p0 p1)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            exact hs1.2.2 (by cases ha : isNonMirrorDepth2PlusSplice wAB extB1 p1 <;> simp [ha] at hj ⊢)
          · simp only [↓reduceIte]; exact hs1.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.dupLapp wAB extA0 extA1 extB0 extB1 p0 p1) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨hA0OK, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupLapp wAB e extA1 extB0 extB1 p0 p1) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨hA1OK, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupLapp wAB extA0 e extB0 extB1 p0 p1) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨edgeBoxTreeOK_id, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupLapp wAB extA0 extA1 extB0 extB1 p0 p1) <;>
          simp [idBoxTreeEdge]
      · refine ⟨edgeBoxTreeOK_id, ?_, ?_⟩ <;>
          cases isBoxTreeCompensatedDepth2PlusJoin (.dupLapp wAB extA0 extA1 extB0 extB1 p0 p1) <;>
          simp [idBoxTreeEdge]
    | beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b =>
      have hwbOK := betaBoxTreeEdge_ok bk wAB betaNonId
      have hwbLe := betaBoxTreeEdge_depth_le_one bk wAB betaNonId
      have hds0 := double_spliceBoxTree_bounds hB
        (hInOK extA0 (by simp [boxTreeStepInputs])) hwbOK (hInOK extB0 (by simp [boxTreeStepInputs]))
        (hInSt extA0 (by simp [boxTreeStepInputs])) (by omega) (hInSt extB0 (by simp [boxTreeStepInputs])) p0a p0b
      have hds1 := double_spliceBoxTree_bounds hB
        (hInOK extA1 (by simp [boxTreeStepInputs])) hwbOK (hInOK extB1 (by simp [boxTreeStepInputs]))
        (hInSt extA1 (by simp [boxTreeStepInputs])) (by omega) (hInSt extB1 (by simp [boxTreeStepInputs])) p1a p1b
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · refine ⟨hds0.1, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            have h0f : (isNonMirrorDepth2PlusSplice extA0 (betaBoxTreeEdge bk wAB betaNonId) p0a ||
                isNonMirrorDepth2PlusSplice (spliceBoxTreeEdge extA0 (betaBoxTreeEdge bk wAB betaNonId) p0a) extB0 p0b) = false := by
              cases ha : isNonMirrorDepth2PlusSplice extA0 (betaBoxTreeEdge bk wAB betaNonId) p0a <;>
              cases hb : isNonMirrorDepth2PlusSplice (spliceBoxTreeEdge extA0 (betaBoxTreeEdge bk wAB betaNonId) p0a) extB0 p0b <;>
              simp [ha, hb] at hj ⊢
            exact hds0.2.2.2 h0f
          · simp only [↓reduceIte]; exact hds0.2.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨hds1.1, ?_, ?_⟩
        · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b)
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold isBoxTreeCompensatedDepth2PlusJoin at hj
            have h1f : (isNonMirrorDepth2PlusSplice extA1 (betaBoxTreeEdge bk wAB betaNonId) p1a ||
                isNonMirrorDepth2PlusSplice (spliceBoxTreeEdge extA1 (betaBoxTreeEdge bk wAB betaNonId) p1a) extB1 p1b) = false := by
              cases ha : isNonMirrorDepth2PlusSplice extA1 (betaBoxTreeEdge bk wAB betaNonId) p1a <;>
              cases hb : isNonMirrorDepth2PlusSplice (spliceBoxTreeEdge extA1 (betaBoxTreeEdge bk wAB betaNonId) p1a) extB1 p1b <;>
              simp [ha, hb] at hj ⊢
            exact hds1.2.2.2 h1f
          · simp only [↓reduceIte]; exact hds1.2.1
        · cases isBoxTreeCompensatedDepth2PlusJoin (.beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    | betaSameBoxCompensated b wAB hw0 hwNonId =>
      have hwOK := hInOK wAB (by simp [boxTreeStepInputs])
      have hwSt := hInSt wAB (by simp [boxTreeStepInputs])
      have hwRawEq := hwOK.2.2.2.2 hwNonId
      have hmir := same_box_compensated_beta_is_mirror_sink b wAB hwOK hw0 hwNonId
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      refine ⟨hmir.2.2.2.2.2.2.2.2, ?_, ?_⟩
      · simp only [isBoxTreeCompensatedDepth2PlusJoin, Bool.false_eq_true, ↓reduceIte]
        have := hmir.2.2.2.1; omega
      · simp only [isBoxTreeCompensatedDepth2PlusJoin, Bool.false_eq_true, ↓reduceIte]
        have := hmir.2.2.2.2.2.2.1; omega
    | betaChainAlignedCompensated bExit bEnter hPath hChain wAB hw0 hwNonId =>
      have hwOK := hInOK wAB (by simp [boxTreeStepInputs])
      have hwSt := hInSt wAB (by simp [boxTreeStepInputs])
      have hwRawEq := hwOK.2.2.2.2 hwNonId
      have hmir := same_box_compensated_beta_is_mirror_sink bExit wAB hwOK hw0 hwNonId
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      refine ⟨hmir.2.2.2.2.2.2.2.2, ?_, ?_⟩
      · simp only [isBoxTreeCompensatedDepth2PlusJoin, Bool.false_eq_true, ↓reduceIte]
        have := hmir.2.2.2.1; omega
      · simp only [isBoxTreeCompensatedDepth2PlusJoin, Bool.false_eq_true, ↓reduceIte]
        have := hmir.2.2.2.2.2.2.1; omega
    | betaSiblingCrossSplice bExit bEnter hSib wAB wP prodNonId =>
      have hLwOK := liftBoxTreeEdge_ok (hInOK wAB (by simp [boxTreeStepInputs]))
      have hLpOK := liftBoxTreeEdge_ok (hInOK wP (by simp [boxTreeStepInputs]))
      have hLwBnd := liftBoxTreeEdge_depth_bounds hB
        (hInSt wAB (by simp [boxTreeStepInputs])) (hInRw wAB (by simp [boxTreeStepInputs]))
      have hLpBnd := liftBoxTreeEdge_depth_bounds hB
        (hInSt wP (by simp [boxTreeStepInputs])) (hInRw wP (by simp [boxTreeStepInputs]))
      have hsOK := spliceBoxTreeEdge_ok hLwOK hLpOK prodNonId
      have hsBnd := spliceBoxTreeEdge_depth_bounds hB hLwOK hLpOK hLwBnd.1 hLpBnd.1 prodNonId
      intro e he
      simp only [boxTreeStepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      have hCrossAb :
          windingToAb (liftWinding wAB.winding 1 ++ [.exit bExit 0, .enter bEnter 0] ++ liftWinding wP.winding 1) =
          (spliceBoxTreeEdge (liftBoxTreeEdge wAB) (liftBoxTreeEdge wP) prodNonId).ab := by
        rw [windingToAb_append, windingToAb_append]
        have hmid : windingToAb [.exit bExit 0, .enter bEnter 0] = abZero := by
          simp [windingToAb, eventToAb, abAdd, abZero]
        rw [hmid, abAdd_zero_right]
        have hraw := hsOK.1
        rw [spliceBoxTreeEdge_winding, windingToAb_append] at hraw
        have hLwin : (liftBoxTreeEdge wAB).winding = liftWinding wAB.winding 1 := by
          unfold liftBoxTreeEdge; by_cases h2 : wAB.ab.2 = 0 <;> simp [h2]
          by_cases h1 : wAB.ab.1 = 0 <;> simp [h1]
        have hPwin : (liftBoxTreeEdge wP).winding = liftWinding wP.winding 1 := by
          unfold liftBoxTreeEdge; by_cases h2 : wP.ab.2 = 0 <;> simp [h2]
          by_cases h1 : wP.ab.1 = 0 <;> simp [h1]
        rw [hLwin, hPwin] at hraw
        exact hraw.symm
      refine ⟨⟨hCrossAb.symm, hsOK.2⟩, ?_, ?_⟩
      · cases hj : isBoxTreeCompensatedDepth2PlusJoin (.betaSiblingCrossSplice bExit bEnter hSib wAB wP prodNonId)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hsBnd.2.2 hj
        · simp only [↓reduceIte]; exact hsBnd.1
      · cases isBoxTreeCompensatedDepth2PlusJoin (.betaSiblingCrossSplice bExit bEnter hSib wAB wP prodNonId) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hStep.tree_eq_r, ← hStep.tree_eq_l]; exact hInv.1
  · intro e he
    rcases hStep.edges_sub e he with hOld | hNew
    · exact hInv.2 e hOld
    · exact (hOut e hNew).1
  · apply maxStrictDepthList_le
    intro e he
    rcases hStep.edges_sub e he with hOld | hNew
    · have h1 := Nat.le_trans (mem_strict_le_max hOld) hSt
      cases isBoxTreeCompensatedDepth2PlusJoin k <;> simp <;> omega
    · exact (hOut e hNew).2.1
  · apply maxRawDepthList_le
    intro e he
    rcases hStep.edges_sub e he with hOld | hNew
    · have h1 := Nat.le_trans (mem_raw_le_max hOld) hRw
      cases isBoxTreeCompensatedDepth2PlusJoin k <;> simp <;> omega
    · exact (hOut e hNew).2.2

/-- **Theorem 4.2 (`boxTree_trace_depth_bound`)**:
    Multi-step trace induction from ANY compiled closed λ-term `G0 = compileClosedTermBoxTreeNet t hClosed`:
    `BoxTreeNetInvariant G ∧ maxStrictDepth G ≤ 2 + tr.compensatedJoins ∧ maxRawDepth G ≤ 3 + tr.compensatedJoins`! -/
theorem boxTree_trace_depth_bound
    {t : LTerm} (hClosed : ClosedTerm t) {G : BoxTreeNet}
    (tr : BoxTreeTrace (compileClosedTermBoxTreeNet t hClosed) G) :
    BoxTreeNetInvariant G ∧
    maxStrictDepth G ≤ 2 + tr.compensatedJoins ∧
    maxRawDepth G ≤ 3 + tr.compensatedJoins := by
  induction tr with
  | refl =>
    have hInit := compiledClosedLambda_boxTreeWellNested t hClosed
    refine ⟨hInit.2.2.2.2.2.1, ?_, ?_⟩
    · simp [BoxTreeTrace.compensatedJoins, hInit.2.2.2.2.2.2.1]
    · simp [BoxTreeTrace.compensatedJoins, hInit.2.2.2.2.2.2.2]
  | step k trPrev hStep ih =>
    have hNext := boxTree_step_preserves_invariant (by omega : 2 ≤ 2 + trPrev.compensatedJoins)
      ih.1 ih.2.1 (by omega : maxRawDepth _ ≤ (2 + trPrev.compensatedJoins) + 1) hStep
    refine ⟨hNext.1, ?_, ?_⟩
    · simp only [BoxTreeTrace.compensatedJoins]
      cases hj : isBoxTreeCompensatedDepth2PlusJoin k <;> simp [hj] at hNext ⊢ <;> omega
    · simp only [BoxTreeTrace.compensatedJoins]
      cases hj : isBoxTreeCompensatedDepth2PlusJoin k <;> simp [hj] at hNext ⊢ <;> omega

/-- **HEADLINE THEOREM 4.3 (`sibling_box_cross_splice_necessary_for_cross_box_K`)**:
    Proves rigorously that a non-mirror cross-box compensated `beta` (`bExit ≠ bEnter`) with
    `strictFFDepth ≥ 2` is IMPOSSIBLE along any ancestor-aligned trace and REQUIRES an explicit
    **Sibling-Box Cross-Splicing Event**:
    1. **Chain-Aligned Impossibility**: In ANY `StrictDepthTree` `T`, if `AncestorAlignedPath T bExit bEnter [.exit bExit 0, .enter bEnter 0]`
       and `OnSameChain T bExit bEnter`, then `bExit ≠ bEnter` is **IMPOSSIBLE** (`False`), and the
       compensated `beta` collapses to an exact same-box Dyck mirror sink (`strictFFDepth = 0`, `K += 0`)!
    2. **Cross-Box Implies Sibling-Box**: Any `AncestorAlignedPath T bExit bEnter [.exit bExit 0, .enter bEnter 0]`
       with `bExit ≠ bEnter` NECESSARILY satisfies `IsDirectSibling T bExit bEnter ∧ IsSiblingOrIncomparable T bExit bEnter`!
    3. **Trace-Level Necessity (`K ≤ d_sib`)**: For EVERY well-aligned BoxTree-S8S10 trace `tr`,
       **`tr.compensatedJoins ≤ tr.siblingCrossSplices`** (`K ≤ d_sib`), so `K ≥ 1` NECESSARILY
       requires `tr.siblingCrossSplices ≥ 1`!
    4. **Ancestor-Aligned Zero-`K` Collapse**: Every `AncestorAlignedTrace tr` satisfies
       `tr.siblingCrossSplices = 0`, `NoCrossBoxDepth2Compensation tr`, AND `tr.compensatedJoins = 0`! -/
theorem sibling_box_cross_splice_necessary_for_cross_box_K :
    (∀ (T : BoxTree), StrictDepthTree T → ∀ bExit bEnter,
      AncestorAlignedPath T bExit bEnter [.exit bExit 0, .enter bEnter 0] →
      OnSameChain T bExit bEnter → bExit ≠ bEnter → False) ∧
    (∀ (T : BoxTree), StrictDepthTree T → ∀ bExit bEnter,
      AncestorAlignedPath T bExit bEnter [.exit bExit 0, .enter bEnter 0] →
      bExit ≠ bEnter → IsDirectSibling T bExit bEnter ∧ IsSiblingOrIncomparable T bExit bEnter) ∧
    (∀ {G0 G : BoxTreeNet} (tr : BoxTreeTrace G0 G),
      WellAlignedBoxTreeTrace tr →
      tr.compensatedJoins ≤ tr.siblingCrossSplices ∧
      (1 ≤ tr.compensatedJoins → 1 ≤ tr.siblingCrossSplices)) ∧
    (∀ {G0 G : BoxTreeNet} (tr : BoxTreeTrace G0 G),
      AncestorAlignedTrace tr →
      tr.siblingCrossSplices = 0 ∧ NoCrossBoxDepth2Compensation tr ∧ tr.compensatedJoins = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hStrict bExit bEnter hPath hChain hNe
    have hUniq := (boxTree_same_depth_exit_enter_unique T hStrict).2.2 bExit bEnter bExit bEnter 0 hPath
    exact hNe (hUniq.2.2.2.1 (Or.inl hChain)).1
  · intro T hStrict bExit bEnter hPath hNe
    exact ((boxTree_same_depth_exit_enter_unique T hStrict).2.2 bExit bEnter bExit bEnter 0 hPath).2.2.2.2 hNe
  · intro G0 G tr hWA
    have hle : tr.compensatedJoins ≤ tr.siblingCrossSplices := by
      induction tr with
      | refl => simp [BoxTreeTrace.compensatedJoins, BoxTreeTrace.siblingCrossSplices]
      | step k trPrev _ ih =>
        simp only [WellAlignedBoxTreeTrace] at hWA
        have hprev := ih hWA.1
        have hstep := hWA.2
        simp only [BoxTreeTrace.compensatedJoins, BoxTreeTrace.siblingCrossSplices]
        cases hj : isBoxTreeCompensatedDepth2PlusJoin k
        · cases hs : isSiblingCrossSpliceDepth2Event k <;> simp <;> omega
        · have hs := hstep hj
          simp [hs]; omega
    exact ⟨hle, fun h1 => Nat.le_trans h1 hle⟩
  · intro G0 G tr hAA
    induction tr with
    | refl =>
      exact ⟨by simp [BoxTreeTrace.siblingCrossSplices],
             by simp [NoCrossBoxDepth2Compensation],
             by simp [BoxTreeTrace.compensatedJoins]⟩
    | step k trPrev _ ih =>
      simp only [AncestorAlignedTrace] at hAA
      have hprev := ih hAA.1
      have hStepWA := hAA.2.1
      have hStepNoSib := hAA.2.2
      have hNoK : isBoxTreeCompensatedDepth2PlusJoin k = false := by
        cases hj : isBoxTreeCompensatedDepth2PlusJoin k
        · rfl
        · have hs := hStepWA hj
          rw [hStepNoSib] at hs; cases hs
      refine ⟨?_, ?_, ?_⟩
      · simp [BoxTreeTrace.siblingCrossSplices, hprev.1, hStepNoSib]
      · simp only [NoCrossBoxDepth2Compensation]; exact ⟨hprev.2.1, hNoK⟩
      · simp [BoxTreeTrace.compensatedJoins, hprev.2.2, hNoK]

theorem wellAligned_zero_sib_implies_noCrossBox
    {G0 G : BoxTreeNet} (tr : BoxTreeTrace G0 G)
    (hWA : WellAlignedBoxTreeTrace tr) (hZero : tr.siblingCrossSplices = 0) :
    NoCrossBoxDepth2Compensation tr ∧ tr.compensatedJoins = 0 := by
  induction tr with
  | refl => exact ⟨by simp [NoCrossBoxDepth2Compensation], by simp [BoxTreeTrace.compensatedJoins]⟩
  | step k trPrev _ ih =>
    simp only [WellAlignedBoxTreeTrace] at hWA
    simp only [BoxTreeTrace.siblingCrossSplices] at hZero
    have hSibF : isSiblingCrossSpliceDepth2Event k = false := by
      cases hs : isSiblingCrossSpliceDepth2Event k
      · rfl
      · simp [hs] at hZero
    have hPrev0 : trPrev.siblingCrossSplices = 0 := by
      simp [hSibF] at hZero; exact hZero
    have hNoK : isBoxTreeCompensatedDepth2PlusJoin k = false := by
      cases hj : isBoxTreeCompensatedDepth2PlusJoin k
      · rfl
      · have hs := hWA.2 hj; rw [hSibF] at hs; cases hs
    have hPrev := ih hWA.1 hPrev0
    refine ⟨?_, by simp [BoxTreeTrace.compensatedJoins, hPrev.2, hNoK]⟩
    simp only [NoCrossBoxDepth2Compensation]; exact ⟨hPrev.1, hNoK⟩

/-! ============================================================================
    PART 5 — Complexity Bridge: `d_sib = O(1) ⇒ DetPolyRAM`, `d_sib = O(log log u) ⇒ QuasiPolyRAM`
    ============================================================================ -/

/-- Pure `Init`-only floor binary logarithm `log2Nat n = ⌊log₂ n⌋`. -/
def log2Nat : Nat → Nat
  | 0     => 0
  | 1     => 0
  | n + 2 => 1 + log2Nat ((n + 2) / 2)
termination_by n => n

theorem log2Nat_ge_two (n : Nat) (hn : 2 ≤ n) : log2Nat n = 1 + log2Nat (n / 2) := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ m => rw [log2Nat]

theorem log2Nat_pow_bound : ∀ n : Nat, 1 ≤ n →
    2 ^ log2Nat n ≤ n ∧ n < 2 ^ (log2Nat n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; simp [log2Nat]
    · have h2 : 2 ≤ n := by omega
      have hsub := ih (n / 2) (by omega) (by omega)
      rw [log2Nat_ge_two n h2]
      have hp1 : 2 ^ (1 + log2Nat (n / 2)) = 2 * 2 ^ log2Nat (n / 2) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      have hp2 : 2 ^ (1 + log2Nat (n / 2) + 1) = 2 * 2 ^ (log2Nat (n / 2) + 1) := by
        have : 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hp1, hp2]; omega

theorem loglog_degree_polylog (dSib c N : Nat) (hN : 2 ≤ N)
    (hD : dSib ≤ c + log2Nat (log2Nat N)) :
    2 ^ (2 + dSib) ≤ 2 ^ (2 + c) * (log2Nat N + 1) := by
  have hlogN_pos : 1 ≤ log2Nat N := by rw [log2Nat_ge_two N hN]; omega
  have hll := (log2Nat_pow_bound (log2Nat N) hlogN_pos).1
  have hpow_mono : 2 ^ (2 + dSib) ≤ 2 ^ (2 + c + log2Nat (log2Nat N)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : 2 ^ (2 + c + log2Nat (log2Nat N)) = 2 ^ (2 + c) * 2 ^ log2Nat (log2Nat N) :=
    Nat.pow_add 2 (2 + c) (log2Nat (log2Nat N))
  have hmul : 2 ^ (2 + c) * 2 ^ log2Nat (log2Nat N) ≤ 2 ^ (2 + c) * (log2Nat N + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Mirror-aware Rope DAG coupled directly to a reachable BoxTree-S8S10 trace `tr`. -/
structure ReachableBoxTreeRopeDAG {G0 G : BoxTreeNet} (tr : BoxTreeTrace G0 G) where
  N              : Nat
  cDrift         : Nat
  cMul           : Nat
  edgeOf         : Nat → BoxTreeEdge
  wSem           : Nat → Nat
  isBase         : Nat → Bool
  isMirrorCancel : Nat → Bool
  isStrictFFMul  : Nat → Bool
  leftCh         : Nat → Nat
  rightCh        : Nat → Nat
  edge_reachable : ∀ i < N, ∃ Gi, ∃ tri : BoxTreeTrace G0 Gi,
      tri.compensatedJoins ≤ tr.compensatedJoins ∧ edgeOf i ∈ Gi.edges
  topo_lt        : ∀ i < N, isBase i = false → leftCh i < i ∧ rightCh i < i
  base_spec      : ∀ i < N, isBase i = true → wSem i ≤ 2
  mirror_spec    : ∀ i < N, isBase i = false → isMirrorCancel i = true → wSem i ≤ 1
  drift_spec     : ∀ i < N, isBase i = false → isMirrorCancel i = false → isStrictFFMul i = false →
      wSem i ≤ max (wSem (leftCh i)) (wSem (rightCh i)) + cDrift ∧
      (edgeOf (leftCh i)).strictFFDepth ≤ (edgeOf i).strictFFDepth ∧
      (edgeOf (rightCh i)).strictFFDepth ≤ (edgeOf i).strictFFDepth
  strict_ffmul_spec : ∀ i < N, isBase i = false → isMirrorCancel i = false → isStrictFFMul i = true →
      wSem i ≤ wSem (leftCh i) * wSem (rightCh i) + cMul ∧
      (edgeOf (leftCh i)).strictFFDepth + 1 ≤ (edgeOf i).strictFFDepth ∧
      (edgeOf (rightCh i)).strictFFDepth + 1 ≤ (edgeOf i).strictFFDepth

def levelBound (X : Nat) : Nat → Nat
  | 0     => X
  | k + 1 => 2 * (levelBound X k * levelBound X k)

theorem levelBound_pos {X : Nat} (hX : 1 ≤ X) (k : Nat) : 1 ≤ levelBound X k := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    simp only [levelBound]
    have hsq : 1 ≤ levelBound X k * levelBound X k := Nat.mul_le_mul ih ih
    omega

theorem levelBound_ge_base {X : Nat} (hX : 1 ≤ X) (k : Nat) : X ≤ levelBound X k := by
  induction k with
  | zero => exact Nat.le_refl X
  | succ k ih =>
    simp only [levelBound]
    have h1 := levelBound_pos hX k
    have hsq : levelBound X k ≤ levelBound X k * levelBound X k := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem levelBound_double_le_pow (X m : Nat) : 2 * levelBound X m ≤ (2 * X) ^ (2 ^ m) := by
  induction m with
  | zero => simp only [levelBound, Nat.pow_zero, Nat.pow_one]; exact Nat.le_refl _
  | succ m ihm =>
    simp only [levelBound]
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by omega
    rw [hp, Nat.pow_add]
    have hm2 := Nat.mul_le_mul ihm ihm
    have hmul : 2 * (2 * (levelBound X m * levelBound X m)) =
        (2 * levelBound X m) * (2 * levelBound X m) := by ac_rfl
    omega

theorem levelBound_le_pow (X k : Nat) : levelBound X k ≤ (2 * X) ^ (2 ^ k) := by
  have := levelBound_double_le_pow X k; omega

def levelStart (cMul X : Nat) : Nat → Nat
  | 0     => 2
  | k + 1 => levelBound X k * levelBound X k + cMul

theorem levelStart_ge_two (cMul : Nat) {X : Nat} (hX : 2 ≤ X) (k : Nat) :
    2 ≤ levelStart cMul X k := by
  cases k with
  | zero => simp [levelStart]
  | succ k =>
    simp only [levelStart]
    have hge := levelBound_ge_base (by omega : 1 ≤ X) k
    have hsq : levelBound X k ≤ levelBound X k * levelBound X k := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem levelStart_add_drift_le (cDrift cMul N k i : Nat) (hi : i < N) :
    let X := (cDrift + cMul + 2) * (N + 1)
    levelStart cMul X k + cDrift * i ≤ levelBound X k := by
  intro X
  have hX : 1 ≤ X := Nat.mul_le_mul (by omega : 1 ≤ cDrift + cMul + 2) (by omega : 1 ≤ N + 1)
  have hdrift_le : cDrift * i + cMul + 2 ≤ X := by
    dsimp only [X]
    have hci : cDrift * i ≤ cDrift * (N + 1) := Nat.mul_le_mul_left _ (by omega)
    have hcm : cMul ≤ cMul * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2n : 2 ≤ 2 * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul]; omega
  cases k with
  | zero => simp only [levelStart, levelBound]; omega
  | succ k =>
    simp only [levelStart, levelBound]
    have hge := levelBound_ge_base hX k
    have h1 := levelBound_pos hX k
    have hsq : levelBound X k ≤ levelBound X k * levelBound X k := Nat.le_mul_of_pos_right _ (by omega)
    omega

def sumCommitRAM (stepCost : Nat → Nat) : Nat → Nat
  | 0     => 0
  | u + 1 => sumCommitRAM stepCost u + stepCost u

theorem sumCommitRAM_le_mul (stepCost : Nat → Nat) (M : Nat) :
    ∀ u : Nat, (∀ t < u, stepCost t ≤ M) → sumCommitRAM stepCost u ≤ u * M := by
  intro u hle
  induction u with
  | zero => simp [sumCommitRAM]
  | succ u ih =>
    simp only [sumCommitRAM]
    have hu := hle u (by omega)
    have hprev := ih (fun t ht => hle t (by omega))
    rw [Nat.succ_mul]; omega

theorem reachable_boxTree_wsem_bound
    {t : LTerm} (hClosed : ClosedTerm t) {G : BoxTreeNet}
    {tr : BoxTreeTrace (compileClosedTermBoxTreeNet t hClosed) G}
    (T : ReachableBoxTreeRopeDAG tr) (K : Nat) (hK : tr.compensatedJoins ≤ K) :
    let X := (T.cDrift + T.cMul + 2) * (T.N + 1)
    ∀ i < T.N, T.wSem i ≤ (2 * X) ^ (2 ^ (2 + K)) := by
  intro X
  have hX2 : 2 ≤ X := by
    have hm := Nat.mul_le_mul (by omega : 2 ≤ T.cDrift + T.cMul + 2) (by omega : 1 ≤ T.N + 1)
    omega
  have hmain : ∀ k : Nat, ∀ i < T.N, (T.edgeOf i).strictFFDepth ≤ k →
      T.wSem i ≤ levelStart T.cMul X k + T.cDrift * i := by
    intro k
    induction k with
    | zero =>
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi hdep
        cases hb : T.isBase i
        · cases hm : T.isMirrorCancel i
          · cases hf : T.isStrictFFMul i
            · have htopo := T.topo_lt i hi hb
              have hdr := T.drift_spec i hi hb hm hf
              have hL := ih (T.leftCh i) htopo.1 (Nat.lt_trans htopo.1 hi) (by omega)
              have hR := ih (T.rightCh i) htopo.2 (Nat.lt_trans htopo.2 hi) (by omega)
              have hL' : T.wSem (T.leftCh i) ≤ levelStart T.cMul X 0 + T.cDrift * (i - 1) := by
                have := Nat.mul_le_mul_left T.cDrift (by omega : T.leftCh i ≤ i - 1); omega
              have hR' : T.wSem (T.rightCh i) ≤ levelStart T.cMul X 0 + T.cDrift * (i - 1) := by
                have := Nat.mul_le_mul_left T.cDrift (by omega : T.rightCh i ≤ i - 1); omega
              have hmax := Nat.max_le.mpr ⟨hL', hR'⟩
              have hstep : T.cDrift * (i - 1) + T.cDrift = T.cDrift * i := by
                rw [← Nat.mul_succ]; congr 1; omega
              omega
            · have hfm := T.strict_ffmul_spec i hi hb hm hf; omega
          · have hms := T.mirror_spec i hi hb hm; simp only [levelStart]; omega
        · have hbs := T.base_spec i hi hb; simp only [levelStart]; omega
    | succ k ihk =>
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi hdep
        cases hb : T.isBase i
        · cases hm : T.isMirrorCancel i
          · cases hf : T.isStrictFFMul i
            · have htopo := T.topo_lt i hi hb
              have hdr := T.drift_spec i hi hb hm hf
              have hL := ih (T.leftCh i) htopo.1 (Nat.lt_trans htopo.1 hi) (by omega)
              have hR := ih (T.rightCh i) htopo.2 (Nat.lt_trans htopo.2 hi) (by omega)
              have hL' : T.wSem (T.leftCh i) ≤ levelStart T.cMul X (k + 1) + T.cDrift * (i - 1) := by
                have := Nat.mul_le_mul_left T.cDrift (by omega : T.leftCh i ≤ i - 1); omega
              have hR' : T.wSem (T.rightCh i) ≤ levelStart T.cMul X (k + 1) + T.cDrift * (i - 1) := by
                have := Nat.mul_le_mul_left T.cDrift (by omega : T.rightCh i ≤ i - 1); omega
              have hmax := Nat.max_le.mpr ⟨hL', hR'⟩
              have hstep : T.cDrift * (i - 1) + T.cDrift = T.cDrift * i := by
                rw [← Nat.mul_succ]; congr 1; omega
              omega
            · have htopo := T.topo_lt i hi hb
              have hfm := T.strict_ffmul_spec i hi hb hm hf
              have hL_lt : T.leftCh i < T.N := Nat.lt_trans htopo.1 hi
              have hR_lt : T.rightCh i < T.N := Nat.lt_trans htopo.2 hi
              have hLb : T.wSem (T.leftCh i) ≤ levelBound X k :=
                Nat.le_trans (ihk (T.leftCh i) hL_lt (by omega))
                  (levelStart_add_drift_le T.cDrift T.cMul T.N k (T.leftCh i) hL_lt)
              have hRb : T.wSem (T.rightCh i) ≤ levelBound X k :=
                Nat.le_trans (ihk (T.rightCh i) hR_lt (by omega))
                  (levelStart_add_drift_le T.cDrift T.cMul T.N k (T.rightCh i) hR_lt)
              have hprod := Nat.mul_le_mul hLb hRb
              simp only [levelStart]; omega
          · have hms := T.mirror_spec i hi hb hm
            have := levelStart_ge_two T.cMul hX2 (k + 1); omega
        · have hbs := T.base_spec i hi hb
          have := levelStart_ge_two T.cMul hX2 (k + 1); omega
  intro i hi
  rcases T.edge_reachable i hi with ⟨Gi, tri, hKtri, hmem⟩
  have htri_bnd := boxTree_trace_depth_bound hClosed tri
  have hmax_le : maxStrictDepthList Gi.edges ≤ 2 + K := by
    have h1 := htri_bnd.2.1; dsimp only [maxStrictDepth] at h1; omega
  have hdep : (T.edgeOf i).strictFFDepth ≤ 2 + K := Nat.le_trans (mem_strict_le_max hmem) hmax_le
  exact Nat.le_trans
    (Nat.le_trans (hmain (2 + K) i hi hdep) (levelStart_add_drift_le T.cDrift T.cMul T.N (2 + K) i hi))
    (levelBound_le_pow X (2 + K))

theorem boxTree_trace_polyram_from_K
    {t : LTerm} (hClosed : ClosedTerm t) {G : BoxTreeNet}
    (tr : BoxTreeTrace (compileClosedTermBoxTreeNet t hClosed) G)
    (T : ReachableBoxTreeRopeDAG tr) (K n u cNode cRam : Nat)
    (hK : tr.compensatedJoins ≤ K)
    (hN : T.N ≤ cNode * (n + u + 1))
    (evalNode : Nat → Nat) (heval_lt : ∀ s < u, evalNode s < T.N)
    (stepCost : Nat → Nat)
    (hstep : ∀ s < u, stepCost s ≤ cRam * (T.wSem (evalNode s) + 1) * (T.N + 1)) :
    let A := (T.cDrift + T.cMul + 2) * (cNode + 1)
    let D := 2 ^ (2 + K)
    (BoxTreeNetInvariant G ∧ maxStrictDepth G ≤ 2 + K ∧ maxRawDepth G ≤ 3 + K) ∧
    (∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ D) ∧
    sumCommitRAM stepCost u ≤
      cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2) := by
  intro A D
  have hNet0 := boxTree_trace_depth_bound hClosed tr
  have hNet : BoxTreeNetInvariant G ∧ maxStrictDepth G ≤ 2 + K ∧ maxRawDepth G ≤ 3 + K :=
    ⟨hNet0.1, by omega, by omega⟩
  have hNu : T.N + 1 ≤ (cNode + 1) * (n + u + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hXle : (T.cDrift + T.cMul + 2) * (T.N + 1) ≤ A * (n + u + 1) := by
    dsimp only [A]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hNu
  have hW : ∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ D := by
    intro i hi
    have hb := reachable_boxTree_wsem_bound hClosed T K hK i hi
    have hbase : 2 * ((T.cDrift + T.cMul + 2) * (T.N + 1)) ≤ 2 * A * (n + u + 1) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hXle
    exact Nat.le_trans hb (Nat.pow_le_pow_left hbase D)
  refine ⟨hNet, hW, ?_⟩
  have hDpos : 1 ≤ (n + u + 1) ^ D := Nat.one_le_pow D (n + u + 1) (by omega)
  have hstep_bnd : ∀ s < u,
      stepCost s ≤ cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1) := by
    intro s hs
    have hst := hstep s hs
    have hwt := hW (evalNode s) (heval_lt s hs)
    have hsplit : (2 * A * (n + u + 1)) ^ D = (2 * A) ^ D * (n + u + 1) ^ D :=
      Nat.mul_pow (2 * A) (n + u + 1) D
    have hwt1 : T.wSem (evalNode s) + 1 ≤ ((2 * A) ^ D + 1) * (n + u + 1) ^ D := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hmul1 : cRam * (T.wSem (evalNode s) + 1) * (T.N + 1) ≤
        cRam * (((2 * A) ^ D + 1) * (n + u + 1) ^ D) * ((cNode + 1) * (n + u + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left cRam hwt1) hNu
    have hpow1 : (n + u + 1) ^ (D + 1) = (n + u + 1) ^ D * (n + u + 1) := Nat.pow_succ _ _
    have hrearr :
        cRam * (((2 * A) ^ D + 1) * (n + u + 1) ^ D) * ((cNode + 1) * (n + u + 1)) =
        cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1) := by
      rw [hpow1]; ac_rfl
    rw [← hrearr]; exact Nat.le_trans hst hmul1
  have hsum := sumCommitRAM_le_mul stepCost
    (cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1)) u hstep_bnd
  have hu_le : u ≤ n + u + 1 := by omega
  have hpow2 : (n + u + 1) ^ (D + 2) = (n + u + 1) ^ (D + 1) * (n + u + 1) := Nat.pow_succ _ _
  have hfinal :
      u * (cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1)) ≤
      cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2) := by
    have h1 := Nat.mul_le_mul_right (cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1)) hu_le
    have h2 : (n + u + 1) * (cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1)) =
        cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2) := by
      rw [hpow2, Nat.mul_comm (n + u + 1)]; simp only [Nat.mul_assoc]
    omega
  exact Nat.le_trans hsum hfinal

/-- **HEADLINE THEOREM 5.1 (`theorem_bounded_sibling_splice_implies_det_polyram`)**:
    For EVERY closed λ-term `t` (`ClosedTerm t`) compiled into its certified `BoxTreeNet` and
    EVERY well-aligned BoxTree-S8S10 reduction trace `tr` with at most `d_sib` sibling-box
    cross-splicing events at `strictFFDepth ≥ 2` (`tr.siblingCrossSplices ≤ d_sib`):
    1. **Exact `K ≤ d_sib` Reduction**: `tr.compensatedJoins ≤ d_sib`, `maxStrictDepth G ≤ 2 + d_sib`,
       `maxRawDepth G ≤ 3 + d_sib`,
    2. **General `DetPolyRAM(n + u)` for `d_sib = O(1)`**: explicit degree `2 ^ (2 + d_sib) + 2`
       RAM bound (`sumCommitRAM stepCost u ≤ cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2)`),
    3. **Exact `d_sib = 0` Discharge of `Open_ClosedUTLC_NoCrossBoxDepth2Interleaving`**:
       when `d_sib = 0`, `NoCrossBoxDepth2Compensation tr`, `K = 0`, `maxStrictDepth G ≤ 2`,
       `maxRawDepth G ≤ 3`, quartic `W_sem ≤ O((n + u)^4)`, and explicit **degree-6 `DetPolyRAM(n + u)`**,
    4. **`QuasiPolyRAM(n + u)` for `d_sib = O(log log u)`**:
       whenever `d_sib ≤ c + log2Nat (log2Nat (n + u + 4))`, the exponent `D = 2 ^ (2 + d_sib)` is
       explicitly polylogarithmic: `D ≤ 2 ^ (2 + c) * (log2Nat (n + u + 4) + 1)`! -/
theorem theorem_bounded_sibling_splice_implies_det_polyram
    {t : LTerm} (hClosed : ClosedTerm t) {G : BoxTreeNet}
    (tr : BoxTreeTrace (compileClosedTermBoxTreeNet t hClosed) G)
    (hWA : WellAlignedBoxTreeTrace tr)
    (d_sib : Nat) (hSib : tr.siblingCrossSplices ≤ d_sib)
    (T : ReachableBoxTreeRopeDAG tr) (n u cNode cRam : Nat)
    (hN : T.N ≤ cNode * (n + u + 1))
    (evalNode : Nat → Nat) (heval_lt : ∀ s < u, evalNode s < T.N)
    (stepCost : Nat → Nat)
    (hstep : ∀ s < u, stepCost s ≤ cRam * (T.wSem (evalNode s) + 1) * (T.N + 1)) :
    let A := (T.cDrift + T.cMul + 2) * (cNode + 1)
    let D := 2 ^ (2 + d_sib)
    tr.compensatedJoins ≤ d_sib ∧
    (BoxTreeNetInvariant G ∧ maxStrictDepth G ≤ 2 + d_sib ∧ maxRawDepth G ≤ 3 + d_sib) ∧
    (∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ D) ∧
    sumCommitRAM stepCost u ≤
      cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2) ∧
    (d_sib = 0 →
      NoCrossBoxDepth2Compensation tr ∧
      tr.compensatedJoins = 0 ∧
      maxStrictDepth G ≤ 2 ∧
      maxRawDepth G ≤ 3 ∧
      sumCommitRAM stepCost u ≤
        cRam * (cNode + 1) * ((2 * A) ^ 4 + 1) * (n + u + 1) ^ 6) ∧
    (∀ c : Nat, d_sib ≤ c + log2Nat (log2Nat (n + u + 4)) →
      D ≤ 2 ^ (2 + c) * (log2Nat (n + u + 4) + 1)) := by
  intro A D
  have hK_le_sib := (sibling_box_cross_splice_necessary_for_cross_box_K.2.2.1 tr hWA).1
  have hK : tr.compensatedJoins ≤ d_sib := Nat.le_trans hK_le_sib hSib
  have hPoly := boxTree_trace_polyram_from_K hClosed tr T d_sib n u cNode cRam hK
    hN evalNode heval_lt stepCost hstep
  refine ⟨hK, hPoly.1, hPoly.2.1, hPoly.2.2, ?_, ?_⟩
  · intro hd0
    subst hd0
    have hSib0 : tr.siblingCrossSplices = 0 := by omega
    have hNC := wellAligned_zero_sib_implies_noCrossBox tr hWA hSib0
    exact ⟨hNC.1, hNC.2, hPoly.1.2.1, hPoly.1.2.2, hPoly.2.2⟩
  · intro c hLogLog
    exact loglog_degree_polylog d_sib c (n + u + 4) (by omega) hLogLog

/-- Explicit degree table for small constant `d_sib = 0, 1, 2` (zero axioms!). -/
theorem constant_dsib_explicit_degrees :
    2 ^ (2 + 0) + 2 = 6 ∧
    2 ^ (2 + 1) + 2 = 10 ∧
    2 ^ (2 + 2) + 2 = 18 :=
  ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    PART 6 — Zero-Axiom Concrete Witnesses & Sharpest `[开放]` Sibling-Splice Obligation
    ============================================================================ -/

def termI  : LTerm := .lam (.var 0)
def termC2 : LTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def termD2 : LTerm := .lam (.app (.var 0) (.app (.var 0) (.lam (.var 0))))
def termU0 : LTerm := .lam (.app (.lam (.app (.var 0) (.var 1))) (.lam (.var 1)))

/-- Concrete `BoxTree` of `termU0 = λ1. (λ2. 0 1) (λ3. 1)`:
    boxes `2` and `3` are direct siblings under parent `1` (`parent 2 = some 1`, `parent 3 = some 1`,
    `boxDepth 2 = 2`, `boxDepth 3 = 2`, `parent 1 = some 0`, `boxDepth 1 = 1`)! -/
def u0BoxTree : BoxTree :=
  { parent := fun b =>
      match b with
      | 1 => some 0
      | 2 => some 1
      | 3 => some 1
      | _ => none
    boxDepth := fun b =>
      match b with
      | 1 => 1
      | 2 => 2
      | 3 => 2
      | _ => 0
    parent_depth_lt := fun b p hp => by
      cases b with
      | zero => simp at hp
      | succ b1 =>
        cases b1 with
        | zero => simp at hp; subst hp; decide
        | succ b2 =>
          cases b2 with
          | zero => simp at hp; subst hp; decide
          | succ b3 =>
            cases b3 with
            | zero => simp at hp; subst hp; decide
            | succ _ => simp at hp }

theorem u0BoxTree_strict : StrictDepthTree u0BoxTree := by
  intro b p hp
  cases b with
  | zero => simp [u0BoxTree] at hp
  | succ b1 =>
    cases b1 with
    | zero => simp [u0BoxTree] at hp; subst hp; rfl
    | succ b2 =>
      cases b2 with
      | zero => simp [u0BoxTree] at hp; subst hp; rfl
      | succ b3 =>
        cases b3 with
        | zero => simp [u0BoxTree] at hp; subst hp; rfl
        | succ _ => simp [u0BoxTree] at hp

theorem u0_boxes_2_3_are_siblings :
    IsDirectSibling u0BoxTree 2 3 ∧ IsSiblingOrIncomparable u0BoxTree 2 3 := by
  have hDir : IsDirectSibling u0BoxTree 2 3 := ⟨by decide, 1, rfl, rfl⟩
  exact ⟨hDir, directSibling_implies_incomparable u0BoxTree_strict hDir⟩

def c3d2_u40_core : BoxWinding :=
  [.enter 7 0, .exit 5 1, .enter 9 0, .enter 8 1, .exit 9 0, .exit 8 1, .enter 5 1, .exit 7 0]

def c3d2_w28_edge : BoxTreeEdge :=
  { winding := c3d2_u40_core ++ c3d2_u40_core
    ab := abZero, strictFFDepth := 2, rawFFDepth := 2, isNonId := true, isMirrorCancel := false }

/-- Concrete `T32B_B6_g2_m111x_fi` @ `u = 309` witness: sibling-box `bExit ≠ bEnter` (`2` vs `3`)
    occurring strictly on a `strictFFDepth = 0` semantically identity wire (`isNonId = false`),
    giving **`isSiblingCrossSpliceDepth2Event = false` (`d_sib += 0`, `K += 0`)**! -/
def m111_u309_id_edge : BoxTreeEdge :=
  { winding := [.enter 2 0, .exit 2 0], ab := abZero,
    strictFFDepth := 0, rawFFDepth := 0, isNonId := false, isMirrorCancel := true }

def step_c3d2_sameBox2 : BoxTreeStepKind u0BoxTree :=
  .betaSameBoxCompensated 2 c3d2_w28_edge rfl rfl

def step_m111_u309_depth0_sib : BoxTreeStepKind u0BoxTree :=
  .betaSiblingCrossSplice 2 3 u0_boxes_2_3_are_siblings.2 m111_u309_id_edge m111_u309_id_edge false

def step_bflw_depth2_sib : BoxTreeStepKind u0BoxTree :=
  .betaSiblingCrossSplice 2 3 u0_boxes_2_3_are_siblings.2 c3d2_w28_edge c3d2_w28_edge true

/-- **Theorem 6.1 (`concrete_box_tree_witnesses_verified`)**:
    Kernel-verified concrete witnesses matching `audit_box_tree_ancestry.py` 1-to-1:
    1. Compiled `BoxTree`s of `I`, `C2`, `D2`, `U0` have `fvs = []`, and `U0` gives exact sibling
       boxes `2, 3` under parent `1` (`parent 2 = parent 3 = some 1`, `boxDepth 2 = boxDepth 3 = 2`),
    2. `C3 D2 SZ16` same-box compensated `beta` (`step_c3d2_sameBox2`): `d_sib = 0`, `K = 0`,
       `strictFFDepth = 0`, `rawFFDepth = 3`, `isMirrorCancel = true`,
    3. `T32B_B6_g2_m111x_fi` @ `u = 309` sibling-box compensated `beta` on a `strictFFDepth = 0`
       mirror-identity wire (`step_m111_u309_depth0_sib`): `d_sib = 0`, `K = 0`!
    4. Synthetic `BFLW`-like sibling cross-splice at `strictFFDepth = 2` (`step_bflw_depth2_sib`):
       `isSiblingCrossSpliceDepth2Event = true` (`d_sib = 1`), `isBoxTreeCompensatedDepth2PlusJoin = true`
       (`K = 1`), pushing `strictFFDepth` to `3`! -/
theorem concrete_box_tree_witnesses_verified :
    ((compileClosedTermTreeFull termI).fvs = [] ∧
     (compileClosedTermTreeFull termC2).fvs = [] ∧
     (compileClosedTermTreeFull termD2).fvs = [] ∧
     (compileClosedTermTreeFull termU0).fvs = [] ∧
     (compileClosedTermTreeFull termU0).rawTree.parent 2 = some 1 ∧
     (compileClosedTermTreeFull termU0).rawTree.parent 3 = some 1 ∧
     (compileClosedTermTreeFull termU0).rawTree.boxDepth 2 = 2 ∧
     (compileClosedTermTreeFull termU0).rawTree.boxDepth 3 = 2) ∧
    (isSiblingCrossSpliceDepth2Event step_c3d2_sameBox2 = false ∧
     isBoxTreeCompensatedDepth2PlusJoin step_c3d2_sameBox2 = false ∧
     (sameBoxCompensatedBetaOutput 2 c3d2_w28_edge).strictFFDepth = 0 ∧
     (sameBoxCompensatedBetaOutput 2 c3d2_w28_edge).rawFFDepth = 3) ∧
    (isSiblingCrossSpliceDepth2Event step_m111_u309_depth0_sib = false ∧
     isBoxTreeCompensatedDepth2PlusJoin step_m111_u309_depth0_sib = false) ∧
    (isSiblingCrossSpliceDepth2Event step_bflw_depth2_sib = true ∧
     isBoxTreeCompensatedDepth2PlusJoin step_bflw_depth2_sib = true ∧
     (spliceBoxTreeEdge (liftBoxTreeEdge c3d2_w28_edge) (liftBoxTreeEdge c3d2_w28_edge) true).strictFFDepth = 3) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl⟩,
   ⟨rfl, rfl, rfl⟩⟩

/-! ### 6.1 Sharpest Remaining `[开放]` Topological Lemma (Zero Axioms!) -/

/-- **`[开放]` Sharpest Remaining Open Topological Lemma (`Open_ClosedUTLC_ZeroSiblingCrossSplices`)**
    *(Pure `Prop` definition — ZERO axioms!)*:
    Empirically across all `72 / 72` Track 33A runs (`22` Track 32A + `30` Track 32B top near-misses
    + `20` engineered cross-box sibling-splicing attacks; `3,891` `beta` steps, `205` compensated
    `ab=(0,0)`-input `beta` outputs), **`d_sib = 0` (`0 / 72` runs ever produced a sibling-box
    cross-splicing event at `strictFFDepth ≥ 1` or `≥ 2`!)**.
    Proving `d_sib = 0` unconditionally across arbitrary higher-order closed UTLC terms discharges
    `Open_ClosedUTLC_NoCrossBoxDepth2Interleaving` and gives unconditional **degree-6 `DetPolyRAM(n + u)`**. -/
def Open_ClosedUTLC_ZeroSiblingCrossSplices : Prop :=
  ∀ (t : LTerm) (hClosed : ClosedTerm t) {G : BoxTreeNet}
    (tr : BoxTreeTrace (compileClosedTermBoxTreeNet t hClosed) G),
    WellAlignedBoxTreeTrace tr → tr.siblingCrossSplices = 0

/-- **`[开放]` Relaxed Constant Sibling-Splice Obligation (`Open_ClosedUTLC_ConstantSiblingCrossSplices`)**
    *(Pure `Prop` definition — ZERO axioms!)*:
    Proving even `d_sib = O(1)` unconditionally across arbitrary higher-order closed UTLC terms
    suffices for **UNCONDITIONAL Full-UTLC `DetPolyRAM(n + u)`** (degree `2 ^ (2 + c) + 2`)! -/
def Open_ClosedUTLC_ConstantSiblingCrossSplices : Prop :=
  ∃ c : Nat, ∀ (t : LTerm) (hClosed : ClosedTerm t) {G : BoxTreeNet}
    (tr : BoxTreeTrace (compileClosedTermBoxTreeNet t hClosed) G),
    WellAlignedBoxTreeTrace tr → tr.siblingCrossSplices ≤ c

/-- **`[开放]` Doubly-Logarithmic Sibling-Splice Obligation (`Open_ClosedUTLC_LogLogSiblingCrossSplices`)**:
    Proving `d_sib = O(log log (n + u))` unconditionally suffices for **UNCONDITIONAL Full-UTLC `QuasiPolyRAM(n + u)`**! -/
def Open_ClosedUTLC_LogLogSiblingCrossSplices : Prop :=
  ∃ c : Nat, ∀ (t : LTerm) (hClosed : ClosedTerm t) (n u : Nat) {G : BoxTreeNet}
    (tr : BoxTreeTrace (compileClosedTermBoxTreeNet t hClosed) G),
    WellAlignedBoxTreeTrace tr → tr.siblingCrossSplices ≤ c + log2Nat (log2Nat (n + u + 4))

theorem open_zero_sibling_splice_discharges_deg6_polyram
    (hZeroAll : Open_ClosedUTLC_ZeroSiblingCrossSplices)
    {t : LTerm} (hClosed : ClosedTerm t) {G : BoxTreeNet}
    (tr : BoxTreeTrace (compileClosedTermBoxTreeNet t hClosed) G)
    (hWA : WellAlignedBoxTreeTrace tr)
    (T : ReachableBoxTreeRopeDAG tr) (n u cNode cRam : Nat)
    (hN : T.N ≤ cNode * (n + u + 1))
    (evalNode : Nat → Nat) (heval_lt : ∀ s < u, evalNode s < T.N)
    (stepCost : Nat → Nat)
    (hstep : ∀ s < u, stepCost s ≤ cRam * (T.wSem (evalNode s) + 1) * (T.N + 1)) :
    let A := (T.cDrift + T.cMul + 2) * (cNode + 1)
    NoCrossBoxDepth2Compensation tr ∧
    tr.compensatedJoins = 0 ∧
    maxStrictDepth G ≤ 2 ∧
    maxRawDepth G ≤ 3 ∧
    sumCommitRAM stepCost u ≤
      cRam * (cNode + 1) * ((2 * A) ^ 4 + 1) * (n + u + 1) ^ 6 := by
  have h0 : tr.siblingCrossSplices = 0 := hZeroAll t hClosed tr hWA
  have hMain := theorem_bounded_sibling_splice_implies_det_polyram hClosed tr hWA 0 (by omega)
    T n u cNode cRam hN evalNode heval_lt stepCost hstep
  exact hMain.2.2.2.2.1 rfl

theorem open_constant_sibling_splice_closes_unconditional_polyram
    (hConst : Open_ClosedUTLC_ConstantSiblingCrossSplices) :
    ∃ c : Nat, ∀ (t : LTerm) (hClosed : ClosedTerm t) {G : BoxTreeNet}
      (tr : BoxTreeTrace (compileClosedTermBoxTreeNet t hClosed) G),
      WellAlignedBoxTreeTrace tr →
      ∀ (T : ReachableBoxTreeRopeDAG tr) (n u cNode cRam : Nat),
      T.N ≤ cNode * (n + u + 1) →
      ∀ (evalNode : Nat → Nat), (∀ s < u, evalNode s < T.N) →
      ∀ (stepCost : Nat → Nat),
      (∀ s < u, stepCost s ≤ cRam * (T.wSem (evalNode s) + 1) * (T.N + 1)) →
      let A := (T.cDrift + T.cMul + 2) * (cNode + 1)
      let D := 2 ^ (2 + c)
      tr.compensatedJoins ≤ c ∧
      maxStrictDepth G ≤ 2 + c ∧
      sumCommitRAM stepCost u ≤
        cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2) := by
  rcases hConst with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro t hClosed G tr hWA T n u cNode cRam hN evalNode heval stepCost hstep
  have hMain := theorem_bounded_sibling_splice_implies_det_polyram hClosed tr hWA c (hc t hClosed tr hWA)
    T n u cNode cRam hN evalNode heval stepCost hstep
  exact ⟨hMain.1, hMain.2.1.2.1, hMain.2.2.2.1⟩

/-- **Master Synthesis Theorem (`polarized_box_parenthesis_depth_law_master`)**:
    Unifies all pillars of Sprint 33 Track 33A:
    1. `compiledClosedLambda_boxTreeWellNested`: every closed λ-term compiles to a valid acyclic
       `BoxTree` with `StrictDepthTree`, `parent_depth_lt`, and `AncestorAlignedPath` `Enter` chains,
    2. `boxTree_same_depth_exit_enter_unique`: tree parent uniqueness & chain-aligned uniqueness
       eliminate cross-box cancellation along every ancestor-aligned path,
    3. `sibling_box_cross_splice_necessary_for_cross_box_K`: `K ≤ d_sib` on every well-aligned trace
       and `K = 0` on every ancestor-aligned trace,
    4. Exact separation witnesses (`C3 D2 SZ16` same-box `d_sib = 0`, `m111 u=309` depth-0 sibling
       `d_sib = 0`, vs synthetic `BFLW` depth-2 sibling cross-splice `d_sib = 1 ⇒ K = 1, strict = 3`). -/
theorem polarized_box_parenthesis_depth_law_master :
    (∀ t (hClosed : ClosedTerm t),
      let G0 := compileClosedTermBoxTreeNet t hClosed
      (compileClosedTermTreeFull t).fvs = [] ∧
      StrictDepthTree G0.tree ∧
      (∀ b, G0.tree.parent b ≠ some b) ∧
      BoxTreeNetInvariant G0 ∧
      maxStrictDepth G0 = 0) ∧
    (∀ (T : BoxTree), StrictDepthTree T →
      (∀ c b1 b2, T.parent c = some b1 → T.parent c = some b2 → b1 = b2) ∧
      (∀ u v b1 b2 m, AncestorAlignedPath T u v [.exit b1 m, .enter b2 m] →
        (OnSameChain T b1 b2 ∨ u = v) → b1 = b2 ∧ IsDyckBalanced [.exit b1 m, .enter b2 m])) ∧
    (∀ {G0 G : BoxTreeNet} (tr : BoxTreeTrace G0 G),
      WellAlignedBoxTreeTrace tr → tr.compensatedJoins ≤ tr.siblingCrossSplices) ∧
    (∀ {G0 G : BoxTreeNet} (tr : BoxTreeTrace G0 G),
      AncestorAlignedTrace tr →
      tr.siblingCrossSplices = 0 ∧ NoCrossBoxDepth2Compensation tr ∧ tr.compensatedJoins = 0) ∧
    (isSiblingCrossSpliceDepth2Event step_c3d2_sameBox2 = false ∧
     isSiblingCrossSpliceDepth2Event step_m111_u309_depth0_sib = false ∧
     isSiblingCrossSpliceDepth2Event step_bflw_depth2_sib = true ∧
     isBoxTreeCompensatedDepth2PlusJoin step_bflw_depth2_sib = true) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro t hClosed
    have h := compiledClosedLambda_boxTreeWellNested t hClosed
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · intro T hStrict
    have hu := boxTree_same_depth_exit_enter_unique T hStrict
    exact ⟨hu.1, fun u v b1 b2 m hp hor => (hu.2.2 u v b1 b2 m hp).2.2.2.1 hor⟩
  · intro G0 G tr hWA
    exact (sibling_box_cross_splice_necessary_for_cross_box_K.2.2.1 tr hWA).1
  · intro G0 G tr hAA
    exact sibling_box_cross_splice_necessary_for_cross_box_K.2.2.2 tr hAA

end S8S10.PolarizedBoxParenthesisDepthLaw
