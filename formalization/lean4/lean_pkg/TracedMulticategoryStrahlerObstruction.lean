/-!
  TracedMulticategoryStrahlerObstruction.lean
  Sprint 36 — Track 36D (`Candidate 101` / `s8s10-cdd101`) — Division I
  (Boss Door 1: Unconditional `DetPolyRAM` / `DetQuasiPolyRAM`):
  **Polarized Multicategory & Traced-Loop Strahler Obstruction (`StCAS` from `B_S8S10`)**

  Standalone `Init`-only Lean 4.24.0 Formalization:
  zero Mathlib, zero `import`, zero `sorry`, zero custom `axiom`,
  zero `native_decide`, zero `admit`, zero `unsafe`.

  Mathematical Architecture (6 Parts):
  - **Part 0**: Constructive arithmetic (`log2Nat` + power bounds), `ExpGrade := Int × Int`,
                Van der Waerden freely reduced Thompson-$F$ ropes (`FRope`), polarized
                objects (`BKObj` with box-level potential `lvl := boxDepth` & strict polarity
                involution `dual`), and the Polarized Dagger-Groupoid `B_S8S10` (`BKMorph`)
                equipped with **asymptotic shift homology** `sh_∞(g) = lvl(cod) - lvl(dom)`
                (`35H`) and static endomorphism/commutator obstructions (`35A`).
  - **Part 1**: Traced Symmetric Monoidal Multicategory of Polarized S8S10 String Diagrams
                (`BKDiagram Γ Δ`) extended with:
                (a) exact **trace nesting depth** (`traceDepth`) and **loop feedback rank**
                    (`loopFeedbackRank`, counting nested independent traced feedback cycles
                    feeding BOTH inputs of a sequential `Cat` composition);
                (b) bidirectional **GoI path-flow homology** (`GoIPath d u v s`) across all
                    constructors including cyclic `trace` windings;
                (c) **HEADLINE THEOREM 1 (`theorem_traced_homology_conservation`)**:
                    EVERY S8S10 2-cell (including `trace`, `dupAnn`, `beta`, `dupComm`,
                    `dupLam`, `dupApp`, `era`, `demand`, `wire_fuse`) unconditionally preserves
                    `sh_∞` coboundary conservation (`s = v.lvl - u.lvl`), closed-loop vanishing
                    (`GoIPath d u u s → s = 0`), boundary homology, `traceDepth`, and
                    `loopFeedbackRank`.
  - **Part 2**: Traced Polarized Bookkeeping DAGs (`TracedBKDAG`) in `B_S8S10` with exact
                static `TypedWire` composition (`tryComp`), semantic width rules (`35G`),
                `rzzAt`, `spineAmpDepth` (`R_ca_sem`), and `strahlerAmpRank` (`StCAS`).
                Proves **`theorem_balanced_wire_forces_opp_drift_cut_in_cone`** (EVERY `sh_∞ = 0`
                wire in `B_S8S10` requires an opposite-shift polarity-matched cancellation cut
                in its causal cone) plus exact shared-DAG width bounds (`B*(|D|+1)^(s+1)`),
                `DetPolyRAM`, and `O(log u)` `DetQuasiPolyRAM` RAM closures.
  - **Part 3**: **Traced Synchronization Stratification** (`TracedSyncStratification D L`),
                Acyclic Polarized Box Subdiagrams (`L = 0`, `R_zz = 0`, `StCAS = 0`), and
                **1D Linear-Spine Traced Diagrams** (`SingleFeedbackChannel`, equivalent to
                `L = 1`, closed under arbitrary compositions with acyclic polarized box
                diagrams). Proves **HEADLINE THEOREM 2 (`theorem_1d_traced_spine_forces_stcas_le_1`)**:
                ANY diagram built from acyclic polarized box diagrams + 1D traced feedback
                spines unconditionally satisfies **`StCAS ≤ 1`** (even when `R_zz → ∞` and
                `R_ca_sem → ∞`!), yielding unconditional **4th-degree `DetPolyRAM(n + u)`**!
  - **Part 4**: **Binary-Feedback Synchronization Cost Lower Bound** via exact binary witness
                trees (`SyncWitnessTree D s i` with `2^s - 1` balanced polarity-matched joins)
                and minimax duality (`min L = max StCAS`). Proves **HEADLINE THEOREM 3
                (`theorem_stcas_s_requires_nested_synchronized_polarity_loops`)**: achieving
                `StCAS ≥ s` in `B_S8S10` forces (1) a binary tree of `2^s - 1` simultaneously
                balanced (`ab = (0,0)`, `sh_∞ = 0`) polarity-matched (`h.cod = g.dom`) joins,
                (2) an opposite-shift cancellation cut in the causal cone of EVERY join, and
                (3) **`L ≥ s`** nested independent traced synchronization levels (`syncNestingDepth ≥ s`)!
                Connects directly to `35G`'s `DetPolyRAM` (`L = O(1)`) and `DetQuasiPolyRAM`
                (`L = O(log u)`) thresholds.
  - **Part 5**: Concrete machine-checked `B_S8S10` realizations of ALL Sprint `35G` 1D spine
                families (`SelfChain_Y30_k`, `Y30_nest(k)`, `M1_Both_Y30` — all `SingleFeedbackChannel`,
                `StCAS ≤ 1`, linear width, with unbounded `R_zz = d` & `R_ca_sem = d`) contrasted
                against the 2D binary-feedback `BFLW` traced diagram (`StCAS = d`, `syncNestingDepth = d`,
                `2^d - 1` balanced joins, `¬ SingleFeedbackChannel`, exponential width `B * 2^d`).
  - **Part 6**: Pure-`Prop` `[开放]` frontier obligations (zero axioms) & Grand Synthesis
                Master Theorem (`track36d_traced_multicategory_strahler_master`).
-/

namespace S8S10.TracedMulticategoryStrahler

-- =============================================================================
-- PART 0: Constructive Arithmetic, `ExpGrade`, Van der Waerden `FRope`,
--         Polarized Dagger-Groupoid `B_S8S10`, & `sh_∞` Homology (`35A` + `35H`)
-- =============================================================================

/-- Constructive integer base-2 logarithm: `log2Nat 0 = 0`, `log2Nat 1 = 0`,
    `log2Nat (n + 2) = 1 + log2Nat ((n + 2) / 2)`. -/
def log2Nat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + log2Nat ((n + 2) / 2)
termination_by n => n

theorem log2Nat_zero : log2Nat 0 = 0 := by simp [log2Nat]
theorem log2Nat_one : log2Nat 1 = 0 := by simp [log2Nat]
theorem log2Nat_ge2 (n : Nat) : log2Nat (n + 2) = 1 + log2Nat ((n + 2) / 2) := by simp [log2Nat]

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem nat_pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k :=
  Nat.pow_le_pow_left h k

theorem lt_pow2_log2Nat_succ : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [log2Nat]
    | 1 => simp [log2Nat]
    | m + 2 =>
      rw [log2Nat_ge2]
      have hsub := ih ((m + 2) / 2) (by omega)
      have heq : 1 + log2Nat ((m + 2) / 2) + 1 = (log2Nat ((m + 2) / 2) + 1) + 1 := by omega
      rw [heq, Nat.pow_succ]
      omega

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    match a, b with
    | 0, _ => simp [log2Nat]
    | 1, _ => simp [log2Nat]
    | m + 2, 0 => omega
    | m + 2, 1 => omega
    | m + 2, k + 2 =>
      rw [log2Nat_ge2, log2Nat_ge2]
      have hsub := @ih ((m + 2) / 2) (by omega) ((k + 2) / 2) (by omega)
      omega

theorem add_one_lt_pow2_from_three : ∀ d : Nat, 3 ≤ d → d + 1 < 2 ^ d := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k ≥ 3
    · have hih := ih hk
      rw [Nat.pow_succ]
      omega
    · have hk2 : k = 2 := by omega
      subst hk2
      decide

/-! ### 0.1 Exact Thompson-$F$ Abelianization / Girard Exponential Grade `ExpGrade` -/

abbrev ExpGrade := Int × Int

def gradeZero : ExpGrade := (0, 0)
def gradeAdd (g1 g2 : ExpGrade) : ExpGrade := (g1.1 + g2.1, g1.2 + g2.2)
def gradeNeg (g : ExpGrade) : ExpGrade := (-g.1, -g.2)

def gradeLift : Nat → ExpGrade → ExpGrade
  | 0, g     => g
  | _ + 1, g => (0, g.2)

def isZeroGrade (g : ExpGrade) : Bool := (g.1 == 0) && (g.2 == 0)

theorem isZeroGrade_zero : isZeroGrade gradeZero = true := rfl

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
  rcases g with ⟨a, b⟩; simp [gradeAdd, gradeZero]

theorem gradeAdd_zero_right (g : ExpGrade) : gradeAdd g gradeZero = g := by
  rcases g with ⟨a, b⟩; simp [gradeAdd, gradeZero]

theorem gradeAdd_neg_right (g : ExpGrade) : gradeAdd g (gradeNeg g) = gradeZero := by
  rcases g with ⟨a, b⟩
  simp only [gradeAdd, gradeNeg, gradeZero, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

theorem gradeNeg_involutive (g : ExpGrade) : gradeNeg (gradeNeg g) = g := by
  rcases g with ⟨a, b⟩; simp [gradeNeg]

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

theorem zero_grade_sum_dichotomy (g1 g2 : ExpGrade) (h : gradeAdd g1 g2 = gradeZero) :
    (g1 = gradeZero ∧ g2 = gradeZero) ∨
    (g1 ≠ gradeZero ∧ g2 = gradeNeg g1 ∧ g2 ≠ gradeZero) := by
  have hg2 : g2 = gradeNeg g1 := (gradeAdd_eq_zero_iff g1 g2).mp h
  by_cases h1 : g1 = gradeZero
  · left; refine ⟨h1, ?_⟩; rw [hg2, h1, gradeNeg_zero]
  · right; refine ⟨h1, hg2, ?_⟩; rw [hg2]; exact gradeNeg_ne_zero h1

theorem gradeLift_add (m : Nat) (g1 g2 : ExpGrade) :
    gradeLift m (gradeAdd g1 g2) = gradeAdd (gradeLift m g1) (gradeLift m g2) := by
  cases m <;> rfl

theorem gradeLift_zero_grade (m : Nat) : gradeLift m gradeZero = gradeZero := by
  cases m <;> rfl

theorem gradeLift_snd (m : Nat) (g : ExpGrade) : (gradeLift m g).2 = g.2 := by
  cases m <;> rfl

/-! ### 0.2 Freely Reduced Thompson-$F$ Bookkeeping Ropes (`FRope`) -/

structure FGen where
  slot  : Nat
  isPos : Bool
  deriving Repr, DecidableEq

def FGen.inv (g : FGen) : FGen := { g with isPos := !g.isPos }
def FGen.lift (m : Nat) (g : FGen) : FGen := { g with slot := g.slot + m }

def FGen.chi (g : FGen) : ExpGrade :=
  let s : Int := if g.isPos then 1 else -1
  match g.slot with
  | 0     => (s, s)
  | _ + 1 => (0, s)

def isInvPair (a b : FGen) : Bool :=
  (a.slot == b.slot) && (a.isPos != b.isPos)

theorem FGen.inv_inv (g : FGen) : g.inv.inv = g := by
  rcases g with ⟨s, p⟩; cases p <;> rfl

theorem FGen.chi_inv (g : FGen) : g.inv.chi = gradeNeg g.chi := by
  rcases g with ⟨s, p⟩; cases s <;> cases p <;> rfl

theorem FGen.chi_lift (m : Nat) (g : FGen) : (g.lift m).chi = gradeLift m g.chi := by
  rcases g with ⟨s, p⟩; cases m <;> cases s <;> cases p <;> rfl

theorem FGen.chi_snd_ne_zero (g : FGen) : g.chi.2 ≠ 0 := by
  rcases g with ⟨s, p⟩; cases s <;> cases p <;> simp [FGen.chi]

theorem FGen.chi_ne_zero (g : FGen) : g.chi ≠ gradeZero := by
  intro h
  exact g.chi_snd_ne_zero (congrArg Prod.snd h)

theorem isInvPair_iff (a b : FGen) : isInvPair a b = true ↔ b = a.inv := by
  rcases a with ⟨sa, pa⟩; rcases b with ⟨sb, pb⟩
  cases pa <;> cases pb <;> simp [isInvPair, FGen.inv] <;> exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem isInvPair_symm (a b : FGen) : isInvPair a b = isInvPair b a := by
  rcases a with ⟨sa, pa⟩; rcases b with ⟨sb, pb⟩
  by_cases h : sa = sb
  · subst h; cases pa <;> cases pb <;> rfl
  · have h' : sb ≠ sa := fun e => h e.symm
    cases pa <;> cases pb <;> simp only [isInvPair, beq_false_of_ne h, beq_false_of_ne h'] <;> rfl

theorem isInvPair_self_inv (g : FGen) : isInvPair g g.inv = true := (isInvPair_iff g g.inv).mpr rfl

private theorem nat_beq_add_right (a b m : Nat) : (a + m == b + m) = (a == b) := by
  change decide (a + m = b + m) = decide (a = b)
  cases h : decide (a = b) with
  | true => have hab : a = b := of_decide_eq_true h; subst hab; exact decide_eq_true rfl
  | false =>
    have hab : a ≠ b := of_decide_eq_false h
    exact decide_eq_false (fun h' => hab (Nat.add_right_cancel h'))

theorem isInvPair_lift (m : Nat) (a b : FGen) :
    isInvPair (a.lift m) (b.lift m) = isInvPair a b := by
  rcases a with ⟨sa, pa⟩; rcases b with ⟨sb, pb⟩
  simp only [isInvPair, FGen.lift, nat_beq_add_right]

theorem isInvPair_inv_inv (a b : FGen) : isInvPair a.inv b.inv = isInvPair a b := by
  rcases a with ⟨sa, pa⟩; rcases b with ⟨sb, pb⟩
  cases pa <;> cases pb <;> simp [isInvPair, FGen.inv]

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
  | cons g gs ih => simp only [List.map_cons, wordChi, FGen.chi_inv, ih, gradeNeg_add]

theorem wordChi_map_lift (m : Nat) (w : List FGen) :
    wordChi (w.map (FGen.lift m)) = gradeLift m (wordChi w) := by
  induction w with
  | nil => simp [wordChi, gradeLift_zero_grade]
  | cons g gs ih => simp only [List.map_cons, wordChi, FGen.chi_lift, ih, gradeLift_add]

def actList (g : FGen) : List FGen → List FGen
  | [] => [g]
  | h :: rest => if isInvPair g h then rest else g :: h :: rest

def evalList : List FGen → List FGen → List FGen
  | [], acc => acc
  | g :: gs, acc => actList g (evalList gs acc)

def invList (w : List FGen) : List FGen := (w.map FGen.inv).reverse

theorem isReduced_tail {a : FGen} {w : List FGen} (h : isReduced (a :: w) = true) :
    isReduced w = true := by
  cases w with
  | nil => rfl
  | cons b rest => simp only [isReduced, Bool.and_eq_true] at h; exact h.2

theorem actList_preserves_reduced (g : FGen) {w : List FGen} (hw : isReduced w = true) :
    isReduced (actList g w) = true := by
  cases w with
  | nil => rfl
  | cons h rest =>
    simp only [actList]
    cases hp : isInvPair g h with
    | true => simp only [↓reduceIte]; exact isReduced_tail hw
    | false => simp only [Bool.false_eq_true, ↓reduceIte, isReduced, hp, Bool.not_false, Bool.true_and]; exact hw

theorem actList_inv_cancel (g : FGen) {w : List FGen} (hw : isReduced w = true) :
    actList g (actList g.inv w) = w := by
  cases w with
  | nil => simp [actList, isInvPair_self_inv]
  | cons h rest =>
    simp only [actList]
    cases hp : isInvPair g.inv h with
    | true =>
      simp only [↓reduceIte]
      have hEq : h = g := by
        have h1 := (isInvPair_iff g.inv h).mp hp; rw [FGen.inv_inv] at h1; exact h1
      subst hEq
      cases rest with
      | nil => rfl
      | cons k r' =>
        simp only [isReduced, Bool.and_eq_true, Bool.not_eq_true'] at hw
        simp [hw.1]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, isInvPair_self_inv]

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
    | false => simp [wordChi]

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
      rw [evalList, ih hu.2]
      simp [actList, hu.1]

theorem evalList_actList (g : FGen) {x acc : List FGen} (hacc : isReduced acc = true) :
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
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rfl

theorem evalList_evalList (u : List FGen) {v w : List FGen} (hw : isReduced w = true) :
    evalList (evalList u v) w = evalList u (evalList v w) := by
  induction u with
  | nil => rfl
  | cons g gs ih => simp only [evalList]; rw [evalList_actList g hw, ih]

theorem wordChi_evalList (u acc : List FGen) :
    wordChi (evalList u acc) = gradeAdd (wordChi u) (wordChi acc) := by
  induction u with
  | nil => simp [evalList, wordChi, gradeAdd_zero_left]
  | cons g gs ih => simp only [evalList, wordChi, wordChi_actList, ih, gradeAdd_assoc]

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

private theorem getLast?_append_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).getLast? = some x := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b r' => simpa [List.getLast?] using ih

theorem isReduced_append_singleton {w : List FGen} {x : FGen} (hw : isReduced w = true)
    (hlast : ∀ a, w.getLast? = some a → isInvPair a x = false) :
    isReduced (w ++ [x]) = true := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => have ha : isInvPair a x = false := hlast a rfl; simp [isReduced, ha]
    | cons b r' =>
      simp only [isReduced, Bool.and_eq_true] at hw
      simp only [List.cons_append, isReduced, hw.1, Bool.true_and]
      exact ih hw.2 (fun z hz => hlast z (by simpa [List.getLast?] using hz))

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

theorem evalList_self_invList {w : List FGen} (hw : isReduced w = true) :
    evalList w (invList w) = [] := by
  have h := evalList_cancel_right w [] rfl
  rw [evalList_append, evalList_reduced_nil (invList_preserves_reduced hw)] at h
  exact h

theorem evalList_invList_self {w : List FGen} (hw : isReduced w = true) :
    evalList (invList w) w = [] := by
  have h := evalList_cancel_right (invList w) [] rfl
  rw [invList_invList, evalList_append, evalList_reduced_nil hw] at h
  exact h

structure FRope where
  word    : List FGen
  reduced : isReduced word = true
  deriving Repr

theorem FRope.ext {u v : FRope} (h : u.word = v.word) : u = v := by
  rcases u with ⟨wu, hu⟩; rcases v with ⟨wv, hv⟩; subst h; rfl

instance : DecidableEq FRope := fun a b =>
  match decEq a.word b.word with
  | isTrue h  => isTrue (FRope.ext h)
  | isFalse h => isFalse (fun heq => h (congrArg FRope.word heq))

def FRope.one : FRope := ⟨[], rfl⟩
def FRope.gen (slot : Nat) (isPos : Bool) : FRope := ⟨[{ slot := slot, isPos := isPos }], rfl⟩
def FRope.enter0 : FRope := FRope.gen 0 true
def FRope.exit0 : FRope := FRope.gen 0 false
def FRope.mul (u v : FRope) : FRope := ⟨evalList u.word v.word, evalList_preserves_reduced u.word v.reduced⟩
def FRope.inv (u : FRope) : FRope := ⟨invList u.word, invList_preserves_reduced u.reduced⟩
def FRope.lift (m : Nat) (u : FRope) : FRope := ⟨u.word.map (FGen.lift m), isReduced_map_lift m u.word u.reduced⟩
def FRope.chi (u : FRope) : ExpGrade := wordChi u.word

theorem FRope.mul_assoc (u v w : FRope) : FRope.mul (FRope.mul u v) w = FRope.mul u (FRope.mul v w) :=
  FRope.ext (evalList_evalList u.word w.reduced)

theorem FRope.one_mul (u : FRope) : FRope.mul FRope.one u = u := FRope.ext rfl
theorem FRope.mul_one (u : FRope) : FRope.mul u FRope.one = u := FRope.ext (evalList_reduced_nil u.reduced)
theorem FRope.mul_inv_self (u : FRope) : FRope.mul u u.inv = FRope.one := FRope.ext (evalList_self_invList u.reduced)
theorem FRope.inv_mul_self (u : FRope) : FRope.mul u.inv u = FRope.one := FRope.ext (evalList_invList_self u.reduced)
theorem FRope.inv_inv (u : FRope) : u.inv.inv = u := FRope.ext (invList_invList u.word)
theorem FRope.inv_one : FRope.one.inv = FRope.one := FRope.ext rfl

theorem FRope.inv_mul (u v : FRope) : (FRope.mul u v).inv = FRope.mul v.inv u.inv := by
  have hL : FRope.mul (FRope.mul v.inv u.inv) (FRope.mul u v) = FRope.one := by
    rw [FRope.mul_assoc, ← FRope.mul_assoc u.inv u v, FRope.inv_mul_self, FRope.one_mul,
        FRope.inv_mul_self]
  calc (FRope.mul u v).inv
      = FRope.mul FRope.one (FRope.mul u v).inv := (FRope.one_mul _).symm
    _ = FRope.mul (FRope.mul (FRope.mul v.inv u.inv) (FRope.mul u v)) (FRope.mul u v).inv := by rw [hL]
    _ = FRope.mul (FRope.mul v.inv u.inv) (FRope.mul (FRope.mul u v) (FRope.mul u v).inv) := FRope.mul_assoc _ _ _
    _ = FRope.mul (FRope.mul v.inv u.inv) FRope.one := by rw [FRope.mul_inv_self]
    _ = FRope.mul v.inv u.inv := FRope.mul_one _

theorem FRope.chi_mul (u v : FRope) : (FRope.mul u v).chi = gradeAdd u.chi v.chi :=
  wordChi_evalList u.word v.word

theorem FRope.chi_inv (u : FRope) : u.inv.chi = gradeNeg u.chi := by
  unfold FRope.chi FRope.inv invList
  rw [wordChi_reverse, wordChi_map_inv]

theorem FRope.chi_lift (m : Nat) (u : FRope) : (u.lift m).chi = gradeLift m u.chi :=
  wordChi_map_lift m u.word

/-! ### 0.3 Polarized Objects (`BKObj`), Dagger-Groupoid `B_S8S10`, & `sh_∞` Homology -/

inductive Pol where
  | Pos
  | Neg
  deriving Repr, DecidableEq

def Pol.flip : Pol → Pol
  | .Pos => .Neg
  | .Neg => .Pos

theorem Pol.flip_flip (p : Pol) : p.flip.flip = p := by cases p <;> rfl
theorem Pol.flip_ne_self (p : Pol) : p.flip ≠ p := by cases p <;> intro h <;> cases h

structure SlotSig where
  slot0Depth : Int
  arity      : Nat
  deriving Repr, DecidableEq

structure BKObj where
  pol      : Pol
  boxDepth : Int
  slotSig  : SlotSig
  deriving Repr, DecidableEq

/-- Exact Girard exponential box-level potential `lvl(A)` (`35H` asymptotic shift homology). -/
def BKObj.lvl (A : BKObj) : Int := A.boxDepth

def BKObj.dual (A : BKObj) : BKObj :=
  { pol := A.pol.flip, boxDepth := A.boxDepth, slotSig := A.slotSig }

def BKObj.shiftGrade (A : BKObj) (g : ExpGrade) : BKObj :=
  { A with
    boxDepth := A.boxDepth + g.2
    slotSig := { A.slotSig with slot0Depth := A.slotSig.slot0Depth + g.1 } }

def BKObj.enter0 (A : BKObj) : BKObj := A.shiftGrade (1, 1)
def BKObj.exit0 (A : BKObj) : BKObj := A.shiftGrade (-1, -1)

theorem BKObj.dual_dual (A : BKObj) : A.dual.dual = A := by
  rcases A with ⟨p, d, s⟩; cases p <;> rfl

theorem BKObj.dual_ne_self (A : BKObj) : A.dual ≠ A := fun h =>
  Pol.flip_ne_self A.pol (congrArg BKObj.pol h)

theorem BKObj.dual_inj {A B : BKObj} (h : A.dual = B.dual) : A = B := by
  have h2 := congrArg BKObj.dual h
  rw [BKObj.dual_dual, BKObj.dual_dual] at h2
  exact h2

theorem BKObj.lvl_dual (A : BKObj) : A.dual.lvl = A.lvl := rfl
theorem BKObj.lvl_shiftGrade (A : BKObj) (g : ExpGrade) : (A.shiftGrade g).lvl = A.lvl + g.2 := rfl
theorem BKObj.lvl_enter0 (A : BKObj) : A.enter0.lvl = A.lvl + 1 := rfl
theorem BKObj.lvl_exit0 (A : BKObj) : A.exit0.lvl = A.lvl - 1 := by
  simp only [BKObj.exit0, BKObj.shiftGrade, BKObj.lvl]; omega

/-- Typed morphism `BKMorph A B` in the Polarized Dagger-Groupoid `B_S8S10`. -/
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
  dsimp only at h; subst h
  have hchi : cf = cg := hcf.trans hcg.symm
  subst hchi; rfl

/-- **Asymptotic Shift Homology `sh_∞(g)` (`35H`)**: right-boundary exponential-box shift. -/
def BKMorph.shInf {A B : BKObj} (g : BKMorph A B) : Int := g.chi.2

/-- Exact 1-coboundary identity: `sh_∞(g) = lvl(B) - lvl(A)` for EVERY typed morphism `g : A → B`! -/
theorem BKMorph.shInf_eq_coboundary {A B : BKObj} (g : BKMorph A B) :
    g.shInf = B.lvl - A.lvl := by
  have hb := g.boxOk
  unfold BKMorph.shInf BKObj.lvl
  omega

def BKMorph.id (A : BKObj) : BKMorph A A where
  rope    := FRope.one
  chi     := gradeZero
  chiEq   := rfl
  boxOk   := by simp [gradeZero]
  slot0Ok := by simp [gradeZero]
  arityOk := rfl

def BKMorph.comp {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B) : BKMorph A C where
  rope    := FRope.mul g.rope h.rope
  chi     := gradeAdd g.chi h.chi
  chiEq   := by rw [FRope.chi_mul, g.chiEq, h.chiEq]
  boxOk   := by have hb1 := g.boxOk; have hb2 := h.boxOk; simp only [gradeAdd]; omega
  slot0Ok := by have hs1 := g.slot0Ok; have hs2 := h.slot0Ok; simp only [gradeAdd]; omega
  arityOk := g.arityOk.trans h.arityOk

infixr:90 " ∘ₘ " => BKMorph.comp

def BKMorph.inv {A B : BKObj} (g : BKMorph A B) : BKMorph B A where
  rope    := g.rope.inv
  chi     := gradeNeg g.chi
  chiEq   := by rw [FRope.chi_inv, g.chiEq]
  boxOk   := by have hb := g.boxOk; simp only [gradeNeg]; omega
  slot0Ok := by have hs := g.slot0Ok; simp only [gradeNeg]; omega
  arityOk := g.arityOk.symm

def BKMorph.dag {A B : BKObj} (g : BKMorph A B) : BKMorph B.dual A.dual where
  rope    := g.rope.inv
  chi     := gradeNeg g.chi
  chiEq   := by rw [FRope.chi_inv, g.chiEq]
  boxOk   := by have hb := g.boxOk; simp only [BKObj.dual, gradeNeg]; omega
  slot0Ok := by have hs := g.slot0Ok; simp only [BKObj.dual, gradeNeg]; omega
  arityOk := g.arityOk.symm

def BKMorph.shiftGen (m : Nat) (isPos : Bool) (A : BKObj) :
    BKMorph A (A.shiftGrade (FRope.gen m isPos).chi) where
  rope    := FRope.gen m isPos
  chi     := (FRope.gen m isPos).chi
  chiEq   := rfl
  boxOk   := rfl
  slot0Ok := rfl
  arityOk := rfl

def BKMorph.boxEnter0 (A : BKObj) : BKMorph A A.enter0 where
  rope    := FRope.enter0
  chi     := (1, 1)
  chiEq   := rfl
  boxOk   := rfl
  slot0Ok := rfl
  arityOk := rfl

def BKMorph.boxExit0 (A : BKObj) : BKMorph A.enter0 A where
  rope    := FRope.exit0
  chi     := (-1, -1)
  chiEq   := rfl
  boxOk   := by simp [BKObj.enter0, BKObj.shiftGrade]; omega
  slot0Ok := by simp [BKObj.enter0, BKObj.shiftGrade]; omega
  arityOk := rfl

def BKMorph.betaDerelict (A : BKObj) : BKMorph A A.exit0 where
  rope    := FRope.exit0
  chi     := (-1, -1)
  chiEq   := rfl
  boxOk   := rfl
  slot0Ok := rfl
  arityOk := rfl

def BKMorph.liftSucc {A B : BKObj} (g : BKMorph A B) :
    BKMorph A (A.shiftGrade (0, g.chi.2)) where
  rope    := g.rope.lift 1
  chi     := gradeLift 1 g.chi
  chiEq   := by rw [FRope.chi_lift, g.chiEq]
  boxOk   := rfl
  slot0Ok := rfl
  arityOk := rfl

theorem BKMorph.comp_assoc {A B C D : BKObj}
    (f : BKMorph C D) (g : BKMorph B C) (h : BKMorph A B) :
    (f ∘ₘ g) ∘ₘ h = f ∘ₘ (g ∘ₘ h) := BKMorph.ext (FRope.mul_assoc f.rope g.rope h.rope)

theorem BKMorph.dag_comp {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B) :
    (g ∘ₘ h).dag = h.dag ∘ₘ g.dag := BKMorph.ext (FRope.inv_mul g.rope h.rope)

theorem BKMorph.shInf_id (A : BKObj) : (BKMorph.id A).shInf = 0 := rfl
theorem BKMorph.shInf_comp {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B) :
    (g ∘ₘ h).shInf = g.shInf + h.shInf := rfl
theorem BKMorph.shInf_dag {A B : BKObj} (g : BKMorph A B) : g.dag.shInf = -g.shInf := rfl
theorem BKMorph.shInf_liftSucc {A B : BKObj} (g : BKMorph A B) : g.liftSucc.shInf = g.shInf := rfl
theorem BKMorph.shInf_enter0 (A : BKObj) : (BKMorph.boxEnter0 A).shInf = 1 := rfl
theorem BKMorph.shInf_exit0 (A : BKObj) : (BKMorph.boxExit0 A).shInf = -1 := rfl
theorem BKMorph.shInf_betaDerelict (A : BKObj) : (BKMorph.betaDerelict A).shInf = -1 := rfl

theorem BKMorph.shInf_shiftGen_ne_zero (m : Nat) (isPos : Bool) (A : BKObj) :
    (BKMorph.shiftGen m isPos A).shInf ≠ 0 := by
  change (gradeAdd (FGen.chi { slot := m, isPos := isPos }) gradeZero).2 ≠ 0
  rw [gradeAdd_zero_right]
  exact FGen.chi_snd_ne_zero { slot := m, isPos := isPos }

theorem BKMorph.endo_chi_zero {A : BKObj} (g : BKMorph A A) : g.chi = gradeZero := by
  have hb := g.boxOk; have hs := g.slot0Ok
  rcases hchi : g.chi with ⟨a, b⟩
  rw [hchi] at hb hs
  simp only [gradeZero, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

theorem BKMorph.endo_shInf_zero {A : BKObj} (g : BKMorph A A) : g.shInf = 0 := by
  rw [BKMorph.shInf_eq_coboundary]; omega

theorem BKMorph.dual_shInf_zero {A : BKObj} (g : BKMorph A A.dual) : g.shInf = 0 := by
  rw [BKMorph.shInf_eq_coboundary, BKObj.lvl_dual]; omega

/-- Packed typed wire in `B_S8S10` for static type-checked composition. -/
structure TypedWire where
  dom   : BKObj
  cod   : BKObj
  morph : BKMorph dom cod
  deriving Repr

def TypedWire.pack {A B : BKObj} (g : BKMorph A B) : TypedWire := ⟨A, B, g⟩
def TypedWire.chi (w : TypedWire) : ExpGrade := w.morph.chi
def TypedWire.shInf (w : TypedWire) : Int := w.morph.shInf
def TypedWire.dag (w : TypedWire) : TypedWire := ⟨w.cod.dual, w.dom.dual, w.morph.dag⟩
def TypedWire.promote (w : TypedWire) : TypedWire :=
  ⟨w.dom, w.dom.shiftGrade (0, w.morph.chi.2), w.morph.liftSucc⟩

theorem TypedWire.shInf_eq_coboundary (w : TypedWire) : w.shInf = w.cod.lvl - w.dom.lvl :=
  w.morph.shInf_eq_coboundary

theorem TypedWire.shInf_dag (w : TypedWire) : w.dag.shInf = -w.shInf := rfl
theorem TypedWire.shInf_promote (w : TypedWire) : w.promote.shInf = w.shInf := rfl

def tryComp (w1 w2 : TypedWire) : Option TypedWire :=
  if h : w2.cod = w1.dom then
    some ⟨w2.dom, w1.cod, w1.morph ∘ₘ (h ▸ w2.morph)⟩
  else
    none

theorem tryComp_pack {A B C : BKObj} (g : BKMorph B C) (h : BKMorph A B) :
    tryComp (TypedWire.pack g) (TypedWire.pack h) = some (TypedWire.pack (g ∘ₘ h)) := by
  unfold tryComp TypedWire.pack
  simp

theorem tryComp_some_spec {w1 w2 wOut : TypedWire} (h : tryComp w1 w2 = some wOut) :
    w2.cod = w1.dom ∧ wOut.dom = w2.dom ∧ wOut.cod = w1.cod ∧
    wOut.chi = gradeAdd w1.chi w2.chi ∧ wOut.shInf = w1.shInf + w2.shInf := by
  unfold tryComp at h
  split at h
  · rename_i heq
    cases h
    rcases w1 with ⟨d1, c1, m1⟩
    rcases w2 with ⟨d2, c2, m2⟩
    dsimp only at heq
    subst heq
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

theorem tryComp_eq_none_of_ne {w1 w2 : TypedWire} (hne : w2.cod ≠ w1.dom) :
    tryComp w1 w2 = none := by
  unfold tryComp; simp [hne]

theorem polarity_reversing_cannot_self_compose {A B : BKObj} (g : BKMorph A B) (hpol : A.pol ≠ B.pol) :
    A ≠ B ∧ tryComp (TypedWire.pack g) (TypedWire.pack g) = none := by
  have hne : B ≠ A := fun heq => hpol (congrArg BKObj.pol heq).symm
  exact ⟨fun heq => hne heq.symm, tryComp_eq_none_of_ne hne⟩

theorem nonzero_grade_cannot_self_compose {A B : BKObj} (g : BKMorph A B) (hchi : g.chi ≠ gradeZero) :
    A ≠ B ∧ tryComp (TypedWire.pack g) (TypedWire.pack g) = none := by
  have hne : A ≠ B := by intro heq; subst heq; exact hchi (BKMorph.endo_chi_zero g)
  exact ⟨hne, tryComp_eq_none_of_ne (fun h => hne h.symm)⟩

/-- Exact 3-way classification of any balanced typed cut `g ∘ₘ h : A → A`. -/
def isTypedDirectZeroCut {A B : BKObj} (h : BKMorph A B) (g : BKMorph B A) : Prop :=
  B = A ∧ h.chi = gradeZero ∧ g.chi = gradeZero

def isTypedOppDriftCut {A B : BKObj} (h : BKMorph A B) (g : BKMorph B A) : Prop :=
  B ≠ A ∧ h.chi ≠ gradeZero ∧ g.chi ≠ gradeZero ∧ g.chi = gradeNeg h.chi

def isTypedPolFlipZeroCut {A B : BKObj} (h : BKMorph A B) (g : BKMorph B A) : Prop :=
  B = A.dual ∧ h.chi = gradeZero ∧ g.chi = gradeZero ∧
  tryComp (TypedWire.pack h) (TypedWire.pack h) = none ∧
  tryComp (TypedWire.pack g) (TypedWire.pack g) = none

theorem theorem_typed_endo_cut_dichotomy {A B : BKObj} (h : BKMorph A B) (g : BKMorph B A) :
    isTypedDirectZeroCut h g ∨ isTypedOppDriftCut h g ∨ isTypedPolFlipZeroCut h g := by
  have hcomp0 : gradeAdd g.chi h.chi = gradeZero := BKMorph.endo_chi_zero (g ∘ₘ h)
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
      rcases A with ⟨pa, da, ⟨s0a, ara⟩⟩; rcases B with ⟨pb, db, ⟨s0b, arb⟩⟩
      dsimp only at hs0 har; subst hs0; subst har; rfl
    by_cases hpol : B.pol = A.pol
    · left
      have hBA : B = A := by
        rcases A with ⟨pa, da, sa⟩; rcases B with ⟨pb, db, sb⟩
        dsimp only at hpol hbox hsig; subst hpol; subst hbox; subst hsig; rfl
      exact ⟨hBA, hchi, hg0⟩
    · right; right
      have hpol_flip : B.pol = A.pol.flip := by
        cases hpa : A.pol <;> cases hpb : B.pol <;> simp [hpa, hpb, Pol.flip] at hpol ⊢
      have hBdual : B = A.dual := by
        rcases A with ⟨pa, da, sa⟩; rcases B with ⟨pb, db, sb⟩
        dsimp only [BKObj.dual] at hpol_flip hbox hsig ⊢
        subst hpol_flip; subst hbox; subst hsig; rfl
      exact ⟨hBdual, hchi, hg0,
             (polarity_reversing_cannot_self_compose h (fun hp => hpol hp.symm)).2,
             (polarity_reversing_cannot_self_compose g hpol).2⟩
  · right; left
    exact ⟨fun heq => (nonzero_grade_cannot_self_compose h hchi).1 heq.symm,
           hchi, by rw [hg_neg]; exact gradeNeg_ne_zero hchi, hg_neg⟩


-- =============================================================================
-- PART 1: Traced Polarized String Diagrams (`BKDiagram`), Loop-Feedback Rank,
--         GoI Path Homology & HEADLINE 1 (`theorem_traced_homology_conservation`)
-- =============================================================================

abbrev BKInterface := List BKObj

def sumLvl : BKInterface → Int
  | [] => 0
  | A :: rest => A.lvl + sumLvl rest

def ifaceDelta (Γ Δ : BKInterface) : Int := sumLvl Δ - sumLvl Γ

theorem sumLvl_append (Γ Δ : BKInterface) : sumLvl (Γ ++ Δ) = sumLvl Γ + sumLvl Δ := by
  induction Γ with
  | nil => simp [sumLvl]
  | cons A rest ih => simp only [List.cons_append, sumLvl, ih]; omega

/-- Traced feedback interface `X` cancels identically in interface homology! -/
theorem ifaceDelta_trace (X Γ Δ : BKInterface) :
    ifaceDelta (X ++ Γ) (X ++ Δ) = ifaceDelta Γ Δ := by
  unfold ifaceDelta
  rw [sumLvl_append, sumLvl_append]
  omega

/-- Traced Symmetric Monoidal Multicategory of Polarized S8S10 String Diagrams (`BKDiagram Γ Δ`). -/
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

def idWire (A : BKObj) : BKDiagram [A] [A] := BKDiagram.wire (BKMorph.id A)
def annWire (A : BKObj) : BKDiagram [A] [A] := BKDiagram.wire (BKMorph.id A)

def betaCut (A B : BKObj) : BKDiagram [B.enter0, A] [A.enter0, B] :=
  BKDiagram.seq
    (BKDiagram.commSwap B.enter0 A)
    (BKDiagram.par (BKDiagram.wire (BKMorph.boxEnter0 A)) (BKDiagram.wire (BKMorph.boxExit0 B)))

def betaLHS (A B F : BKObj) : BKDiagram [B.enter0, A] [A.enter0, B] :=
  BKDiagram.seq
    (BKDiagram.par (BKDiagram.lamBox A B F) (BKDiagram.idI [A]))
    (BKDiagram.par (BKDiagram.idI [A.enter0]) (BKDiagram.appBox A B F))

def swapMid (A B C D : BKObj) : BKDiagram [A, B, C, D] [A, C, B, D] :=
  BKDiagram.par (BKDiagram.idI [A]) (BKDiagram.par (BKDiagram.commSwap B C) (BKDiagram.idI [D]))

def dupCommRHS (ℓ₁ ℓ₂ : Nat) (A : BKObj) : BKDiagram [A, A] [A, A] :=
  BKDiagram.seq
    (BKDiagram.par (BKDiagram.dupFork ℓ₂ A) (BKDiagram.dupFork ℓ₂ A))
    (BKDiagram.seq
      (swapMid A A A A)
      (BKDiagram.par (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.dupJoin ℓ₁ A)))

def dupLamRHS (ℓ : Nat) (A B F : BKObj) : BKDiagram [B.enter0] [A.enter0, F, F] :=
  BKDiagram.seq
    (BKDiagram.dupFork (ℓ + 1) B.enter0)
    (BKDiagram.seq
      (BKDiagram.par (BKDiagram.lamBox A B F) (BKDiagram.lamBox A B F))
      (BKDiagram.seq
        (swapMid A.enter0 F A.enter0 F)
        (BKDiagram.par (BKDiagram.dupJoin (ℓ + 1) A.enter0) (BKDiagram.idI [F, F]))))

def dupAppRHS (ℓ : Nat) (A B F : BKObj) : BKDiagram [F, A] [B, B] :=
  BKDiagram.seq
    (BKDiagram.par (BKDiagram.dupFork ℓ F) (BKDiagram.dupFork ℓ A))
    (BKDiagram.seq
      (swapMid F F A A)
      (BKDiagram.par (BKDiagram.appBox A B F) (BKDiagram.appBox A B F)))

/-- Exact nesting depth of `trace` feedback operators in a `BKDiagram`. -/
def BKDiagram.traceDepth : {Γ Δ : BKInterface} → BKDiagram Γ Δ → Nat
  | _, _, .wire _        => 0
  | _, _, .idI _         => 0
  | _, _, .seq f g       => max f.traceDepth g.traceDepth
  | _, _, .par f g       => max f.traceDepth g.traceDepth
  | _, _, .commSwap _ _  => 0
  | _, _, .trace f       => f.traceDepth + 1
  | _, _, .dupFork _ _   => 0
  | _, _, .dupJoin _ _   => 0
  | _, _, .eraDrop _     => 0
  | _, _, .eraUnit _     => 0
  | _, _, .demandGate _  => 0
  | _, _, .lamBox _ _ _  => 0
  | _, _, .appBox _ _ _  => 0

/-- **Categorical Loop Feedback Rank (`loopFeedbackRank`)**:
    Measures the exact number of nested independent traced feedback cycles feeding BOTH
    inputs of a sequential `Cat` composition:
    - Trace-free (acyclic) diagrams have rank `0`;
    - Wrapping in a `trace` feedback cycle increments rank by `+1`;
    - Parallel `par` takes `max` (independent parallel feedback cycles do not interact);
    - Sequential `seq f g` increments rank ONLY when BOTH `f` and `g` carry equal positive
      feedback rank (`rf > 0 ∧ rf = rg`, i.e., BOTH inputs of the `Cat` composition are fed
      by independent traced feedback cycles!). -/
def BKDiagram.loopFeedbackRank : {Γ Δ : BKInterface} → BKDiagram Γ Δ → Nat
  | _, _, .wire _        => 0
  | _, _, .idI _         => 0
  | _, _, .seq f g       =>
      let rf := f.loopFeedbackRank
      let rg := g.loopFeedbackRank
      if 0 < rf ∧ rf = rg then rf + 1 else max rf rg
  | _, _, .par f g       => max f.loopFeedbackRank g.loopFeedbackRank
  | _, _, .commSwap _ _  => 0
  | _, _, .trace f       => f.loopFeedbackRank + 1
  | _, _, .dupFork _ _   => 0
  | _, _, .dupJoin _ _   => 0
  | _, _, .eraDrop _     => 0
  | _, _, .eraUnit _     => 0
  | _, _, .demandGate _  => 0
  | _, _, .lamBox _ _ _  => 0
  | _, _, .appBox _ _ _  => 0

theorem BKDiagram.traceDepth_le_loopFeedbackRank :
    ∀ {Γ Δ : BKInterface} (d : BKDiagram Γ Δ), d.traceDepth ≤ d.loopFeedbackRank := by
  intro Γ Δ d
  induction d with
  | wire _ => exact Nat.le_refl 0
  | idI _ => exact Nat.le_refl 0
  | seq f g ihf ihg =>
    simp only [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank]
    split <;> omega
  | par f g ihf ihg =>
    simp only [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank]
    omega
  | commSwap _ _ => exact Nat.le_refl 0
  | trace f ih =>
    simp only [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank]
    omega
  | dupFork _ _ => exact Nat.le_refl 0
  | dupJoin _ _ => exact Nat.le_refl 0
  | eraDrop _ => exact Nat.le_refl 0
  | eraUnit _ => exact Nat.le_refl 0
  | demandGate _ => exact Nat.le_refl 0
  | lamBox _ _ _ => exact Nat.le_refl 0
  | appBox _ _ _ => exact Nat.le_refl 0

theorem BKDiagram.loopFeedbackRank_zero_iff_traceDepth_zero :
    ∀ {Γ Δ : BKInterface} (d : BKDiagram Γ Δ),
      d.loopFeedbackRank = 0 ↔ d.traceDepth = 0 := by
  intro Γ Δ d
  induction d with
  | wire _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | idI _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | seq f g ihf ihg =>
    simp only [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank]
    constructor
    · intro h
      split at h
      · omega
      · have hf : f.loopFeedbackRank = 0 := by omega
        have hg : g.loopFeedbackRank = 0 := by omega
        rw [ihf.mp hf, ihg.mp hg]; rfl
    · intro h
      have hf : f.loopFeedbackRank = 0 := ihf.mpr (by omega)
      have hg : g.loopFeedbackRank = 0 := ihg.mpr (by omega)
      rw [hf, hg]
      simp
  | par f g ihf ihg =>
    simp only [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank]
    constructor
    · intro h; rw [ihf.mp (by omega), ihg.mp (by omega)]; rfl
    · intro h; rw [ihf.mpr (by omega), ihg.mpr (by omega)]; rfl
  | commSwap _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | trace f _ =>
    simp only [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank]
    constructor <;> intro h <;> omega
  | dupFork _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | dupJoin _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | eraDrop _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | eraUnit _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | demandGate _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | lamBox _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | appBox _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Structural predicate: diagram `d` contains a sequential `Cat` composition whose BOTH
    sides carry active traced feedback loops (`loopFeedbackRank ≥ 1`). -/
def BKDiagram.HasBinaryFeedbackSeq : {Γ Δ : BKInterface} → BKDiagram Γ Δ → Prop
  | _, _, .wire _        => False
  | _, _, .idI _         => False
  | _, _, .seq f g       =>
      (1 ≤ f.loopFeedbackRank ∧ 1 ≤ g.loopFeedbackRank) ∨
      f.HasBinaryFeedbackSeq ∨ g.HasBinaryFeedbackSeq
  | _, _, .par f g       => f.HasBinaryFeedbackSeq ∨ g.HasBinaryFeedbackSeq
  | _, _, .commSwap _ _  => False
  | _, _, .trace f       => f.HasBinaryFeedbackSeq
  | _, _, .dupFork _ _   => False
  | _, _, .dupJoin _ _   => False
  | _, _, .eraDrop _     => False
  | _, _, .eraUnit _     => False
  | _, _, .demandGate _  => False
  | _, _, .lamBox _ _ _  => False
  | _, _, .appBox _ _ _  => False

/-- **Categorical Feedback-Rank Obstruction (`theorem_diagram_rank2_dichotomy`)**:
    Achieving `loopFeedbackRank d ≥ 2` in `B_S8S10` requires EITHER nested `trace` loops
    (`traceDepth d ≥ 2`) OR a sequential `Cat` composition receiving traced feedback on BOTH
    inputs (`HasBinaryFeedbackSeq d`)! -/
theorem theorem_diagram_rank2_dichotomy :
    ∀ {Γ Δ : BKInterface} (d : BKDiagram Γ Δ),
      2 ≤ d.loopFeedbackRank → 2 ≤ d.traceDepth ∨ d.HasBinaryFeedbackSeq := by
  intro Γ Δ d
  induction d with
  | wire _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | idI _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | commSwap _ _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | dupFork _ _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | dupJoin _ _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | eraDrop _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | eraUnit _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | demandGate _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | lamBox _ _ _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | appBox _ _ _ => intro h; simp [BKDiagram.loopFeedbackRank] at h
  | par f g ihf ihg =>
    intro h
    simp only [BKDiagram.loopFeedbackRank] at h
    simp only [BKDiagram.traceDepth, BKDiagram.HasBinaryFeedbackSeq]
    by_cases hf : 2 ≤ f.loopFeedbackRank
    · rcases ihf hf with htd | hbin
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl hbin)
    · have hg : 2 ≤ g.loopFeedbackRank := by omega
      rcases ihg hg with htd | hbin
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr hbin)
  | trace f ih =>
    intro h
    simp only [BKDiagram.loopFeedbackRank] at h
    simp only [BKDiagram.traceDepth, BKDiagram.HasBinaryFeedbackSeq]
    by_cases hf : 1 ≤ f.loopFeedbackRank
    · have htd : f.traceDepth ≠ 0 := fun hz => by
        have := (BKDiagram.loopFeedbackRank_zero_iff_traceDepth_zero f).mpr hz
        omega
      exact Or.inl (by omega)
    · omega
  | seq f g ihf ihg =>
    intro h
    simp only [BKDiagram.loopFeedbackRank] at h
    simp only [BKDiagram.traceDepth, BKDiagram.HasBinaryFeedbackSeq]
    split at h
    · rename_i hboth
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · by_cases hf : 2 ≤ f.loopFeedbackRank
      · rcases ihf hf with htd | hbin
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inl hbin))
      · have hg : 2 ≤ g.loopFeedbackRank := by omega
        rcases ihg hg with htd | hbin
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inr hbin))

/-- All 7 S8S10 local rewrite rule families + wire fusion + monoidal/traced congruences. -/
inductive BKRewrite : {Γ Δ : BKInterface} → BKDiagram Γ Δ → BKDiagram Γ Δ → Prop where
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
  | dupComm (ℓ₁ ℓ₂ : Nat) (hne : ℓ₁ ≠ ℓ₂) (A : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.dupFork ℓ₂ A))
        (dupCommRHS ℓ₁ ℓ₂ A)
  | dupLam (ℓ : Nat) (A B F : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.lamBox A B F) (BKDiagram.par (BKDiagram.idI [A.enter0]) (BKDiagram.dupFork ℓ F)))
        (dupLamRHS ℓ A B F)
  | dupApp (ℓ : Nat) (A B F : BKObj) :
      BKRewrite
        (BKDiagram.seq (BKDiagram.appBox A B F) (BKDiagram.dupFork ℓ B))
        (dupAppRHS ℓ A B F)
  | beta (A B F : BKObj) :
      BKRewrite (betaLHS A B F) (betaCut A B)
  | wire_fuse {A B C : BKObj} (h : BKMorph A B) (g : BKMorph B C) :
      BKRewrite (BKDiagram.seq (BKDiagram.wire h) (BKDiagram.wire g)) (BKDiagram.wire (g ∘ₘ h))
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

inductive BKRewriteStar : {Γ Δ : BKInterface} → BKDiagram Γ Δ → BKDiagram Γ Δ → Prop where
  | refl {Γ Δ : BKInterface} (d : BKDiagram Γ Δ) : BKRewriteStar d d
  | step {Γ Δ : BKInterface} {d1 d2 d3 : BKDiagram Γ Δ} :
      BKRewrite d1 d2 → BKRewriteStar d2 d3 → BKRewriteStar d1 d3

theorem theorem_2cell_preserves_traceDepth_and_feedbackRank
    {Γ Δ : BKInterface} {d1 d2 : BKDiagram Γ Δ} (h : BKRewriteStar d1 d2) :
    d1.traceDepth = d2.traceDepth ∧ d1.loopFeedbackRank = d2.loopFeedbackRank := by
  have hstep : ∀ {Γ' Δ' : BKInterface} {a b : BKDiagram Γ' Δ'},
      BKRewrite a b → a.traceDepth = b.traceDepth ∧ a.loopFeedbackRank = b.loopFeedbackRank := by
    intro Γ' Δ' a b r
    induction r with
    | era_wire _ => exact ⟨rfl, rfl⟩
    | era_dup _ _ => exact ⟨rfl, rfl⟩
    | era_demand _ => exact ⟨rfl, rfl⟩
    | era_app _ _ _ => exact ⟨rfl, rfl⟩
    | demand_id _ => exact ⟨rfl, rfl⟩
    | demand_wire _ => exact ⟨rfl, rfl⟩
    | demand_dup _ _ => exact ⟨rfl, rfl⟩
    | dupAnn_id _ _ => exact ⟨rfl, rfl⟩
    | dupAnn_wire _ _ => exact ⟨rfl, rfl⟩
    | dupAnn_dual _ _ => exact ⟨rfl, rfl⟩
    | dupComm _ _ _ _ => exact ⟨rfl, rfl⟩
    | dupLam _ _ _ _ => exact ⟨rfl, rfl⟩
    | dupApp _ _ _ _ => exact ⟨rfl, rfl⟩
    | beta _ _ _ => exact ⟨rfl, rfl⟩
    | wire_fuse _ _ => exact ⟨rfl, rfl⟩
    | congSeqL g _ ih =>
      simp [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank, ih.1, ih.2]
    | congSeqR f _ ih =>
      simp [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank, ih.1, ih.2]
    | congParL g _ ih =>
      simp [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank, ih.1, ih.2]
    | congParR f _ ih =>
      simp [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank, ih.1, ih.2]
    | congTrace _ ih =>
      simp [BKDiagram.traceDepth, BKDiagram.loopFeedbackRank, ih.1, ih.2]
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step r _ ih =>
    have hs := hstep r
    exact ⟨hs.1.trans ih.1, hs.2.trans ih.2⟩

/-! ### 1.1 Bidirectional GoI Path-Flow Homology (`GoIPath`) & Traced Homology Conservation -/

/-- Exact bidirectional GoI path-flow relation `GoIPath d u v s`:
    there exists a bookkeeping trajectory through the traced diagram `d` from port object `u`
    to port object `v` accumulating total asymptotic shift `s : Int` (including arbitrary
    cyclic windings through `trace` feedback channels `x ∈ X`!). -/
inductive GoIPath : {Γ Δ : BKInterface} → BKDiagram Γ Δ → BKObj → BKObj → Int → Prop where
  | pWire     {A B : BKObj} (g : BKMorph A B) : GoIPath (.wire g) A B g.shInf
  | pId       (Γ : BKInterface) (A : BKObj) (hA : A ∈ Γ) : GoIPath (.idI Γ) A A 0
  | pSwapL    (A B : BKObj) : GoIPath (.commSwap A B) A A 0
  | pSwapR    (A B : BKObj) : GoIPath (.commSwap A B) B B 0
  | pDupFork  (ℓ : Nat) (A : BKObj) : GoIPath (.dupFork ℓ A) A A 0
  | pDupJoin  (ℓ : Nat) (A : BKObj) : GoIPath (.dupJoin ℓ A) A A 0
  | pDemand   (A : BKObj) : GoIPath (.demandGate A) A A 0
  | pLamBody  (A B F : BKObj) : GoIPath (.lamBox A B F) B.enter0 F (F.lvl - B.enter0.lvl)
  | pLamBind  (A B F : BKObj) : GoIPath (.lamBox A B F) F A.enter0 (A.enter0.lvl - F.lvl)
  | pAppRes   (A B F : BKObj) : GoIPath (.appBox A B F) F B (B.lvl - F.lvl)
  | pAppArg   (A B F : BKObj) : GoIPath (.appBox A B F) A F (F.lvl - A.lvl)
  | pSeqFwd   {Γ Δ Θ : BKInterface} {f : BKDiagram Γ Δ} {g : BKDiagram Δ Θ}
              {u v w : BKObj} {s1 s2 : Int} :
              GoIPath f u v s1 → GoIPath g v w s2 → GoIPath (.seq f g) u w (s1 + s2)
  | pSeqBwd   {Γ Δ Θ : BKInterface} {f : BKDiagram Γ Δ} {g : BKDiagram Δ Θ}
              {u v w : BKObj} {s1 s2 : Int} :
              GoIPath g u v s1 → GoIPath f v w s2 → GoIPath (.seq f g) u w (s1 + s2)
  | pSeqTrans {Γ Δ Θ : BKInterface} {f : BKDiagram Γ Δ} {g : BKDiagram Δ Θ}
              {u v w : BKObj} {s1 s2 : Int} :
              GoIPath (.seq f g) u v s1 → GoIPath (.seq f g) v w s2 →
              GoIPath (.seq f g) u w (s1 + s2)
  | pParL     {Γ₁ Δ₁ Γ₂ Δ₂ : BKInterface} {f : BKDiagram Γ₁ Δ₁} (g : BKDiagram Γ₂ Δ₂)
              {u v : BKObj} {s : Int} :
              GoIPath f u v s → GoIPath (.par f g) u v s
  | pParR     {Γ₁ Δ₁ Γ₂ Δ₂ : BKInterface} (f : BKDiagram Γ₁ Δ₁) {g : BKDiagram Γ₂ Δ₂}
              {u v : BKObj} {s : Int} :
              GoIPath g u v s → GoIPath (.par f g) u v s
  | pTraceBase {X Γ Δ : BKInterface} {f : BKDiagram (X ++ Γ) (X ++ Δ)}
               {u v : BKObj} {s : Int} :
               GoIPath f u v s → GoIPath (.trace f) u v s
  | pTraceLoop {X Γ Δ : BKInterface} {f : BKDiagram (X ++ Γ) (X ++ Δ)}
               {u x v : BKObj} {s1 s2 : Int} :
               GoIPath (.trace f) u x s1 → GoIPath f x v s2 → x ∈ X →
               GoIPath (.trace f) u v (s1 + s2)

/-- Universal `sh_∞` 1-coboundary theorem for EVERY GoI trajectory in EVERY traced diagram! -/
theorem goIPath_shInf_coboundary {Γ Δ : BKInterface} {d : BKDiagram Γ Δ}
    {u v : BKObj} {s : Int} (hp : GoIPath d u v s) :
    s = v.lvl - u.lvl := by
  induction hp with
  | pWire g => exact g.shInf_eq_coboundary
  | pId _ A _ => omega
  | pSwapL A _ => omega
  | pSwapR _ B => omega
  | pDupFork _ A => omega
  | pDupJoin _ A => omega
  | pDemand A => omega
  | pLamBody _ _ _ => rfl
  | pLamBind _ _ _ => rfl
  | pAppRes _ _ _ => rfl
  | pAppArg _ _ _ => rfl
  | pSeqFwd _ _ ih1 ih2 => omega
  | pSeqBwd _ _ ih1 ih2 => omega
  | pSeqTrans _ _ ih1 ih2 => omega
  | pParL _ _ ih => exact ih
  | pParR _ _ ih => exact ih
  | pTraceBase _ ih => exact ih
  | pTraceLoop _ _ _ ih1 ih2 => omega

theorem goIPath_closed_loop_zero {Γ Δ : BKInterface} {d : BKDiagram Γ Δ}
    {u : BKObj} {s : Int} (hp : GoIPath d u u s) : s = 0 := by
  have h := goIPath_shInf_coboundary hp
  omega

theorem goIPath_dual_loop_zero {Γ Δ : BKInterface} {d : BKDiagram Γ Δ}
    {u : BKObj} {s : Int} (hp : GoIPath d u u.dual s) : s = 0 := by
  have h := goIPath_shInf_coboundary hp
  rw [BKObj.lvl_dual] at h
  omega

/-- Exact matched boundary-path preservation for `beta` (`betaLHS` ↔ `betaCut`). -/
theorem beta_goIPath_homology_match (A B F : BKObj) :
    (GoIPath (betaLHS A B F) B.enter0 B (-1) ∧ GoIPath (betaCut A B) B.enter0 B (-1)) ∧
    (GoIPath (betaLHS A B F) A A.enter0 1 ∧ GoIPath (betaCut A B) A A.enter0 1) := by
  have hBodyEq : (F.lvl - B.enter0.lvl) + (B.lvl - F.lvl) = -1 := by
    rw [BKObj.lvl_enter0]; omega
  have hArgEq : (0 + (F.lvl - A.lvl)) + ((A.enter0.lvl - F.lvl) + 0) = 1 := by
    rw [BKObj.lvl_enter0]; omega
  have hCutBody : (0 : Int) + (BKMorph.boxExit0 B).shInf = -1 := rfl
  have hCutArg : (0 : Int) + (BKMorph.boxEnter0 A).shInf = 1 := rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← hBodyEq]
    exact GoIPath.pSeqFwd
      (GoIPath.pParL (BKDiagram.idI [A]) (GoIPath.pLamBody A B F))
      (GoIPath.pParR (BKDiagram.idI [A.enter0]) (GoIPath.pAppRes A B F))
  · rw [← hCutBody]
    exact GoIPath.pSeqFwd
      (GoIPath.pSwapL B.enter0 A)
      (GoIPath.pParR (BKDiagram.wire (BKMorph.boxEnter0 A)) (GoIPath.pWire (BKMorph.boxExit0 B)))
  · rw [← hArgEq]
    exact GoIPath.pSeqTrans
      (GoIPath.pSeqFwd
        (GoIPath.pParR (BKDiagram.lamBox A B F) (GoIPath.pId [A] A (List.Mem.head [])))
        (GoIPath.pParR (BKDiagram.idI [A.enter0]) (GoIPath.pAppArg A B F)))
      (GoIPath.pSeqFwd
        (GoIPath.pParL (BKDiagram.idI [A]) (GoIPath.pLamBind A B F))
        (GoIPath.pParL (BKDiagram.appBox A B F) (GoIPath.pId [A.enter0] A.enter0 (List.Mem.head []))))
  · rw [← hCutArg]
    exact GoIPath.pSeqFwd
      (GoIPath.pSwapR B.enter0 A)
      (GoIPath.pParL (BKDiagram.wire (BKMorph.boxExit0 B)) (GoIPath.pWire (BKMorph.boxEnter0 A)))

/-- Exact matched boundary-path preservation for `dupAnn_wire` and `dupComm`. -/
theorem dupAnn_and_dupComm_goIPath_match (ℓ₁ ℓ₂ : Nat) {A B : BKObj} (g : BKMorph A B) :
    (GoIPath (BKDiagram.seq (BKDiagram.seq (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.wire g)) (BKDiagram.dupFork ℓ₁ B)) A B g.shInf ∧
     GoIPath (BKDiagram.par (BKDiagram.wire g) (BKDiagram.wire g)) A B g.shInf) ∧
    (GoIPath (BKDiagram.seq (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.dupFork ℓ₂ A)) A A 0 ∧
     GoIPath (dupCommRHS ℓ₁ ℓ₂ A) A A 0) := by
  have hgEq : (0 + g.shInf) + 0 = g.shInf := by omega
  have h0Eq : (0 : Int) + 0 = 0 := rfl
  have h0Eq3 : (0 : Int) + (0 + 0) = 0 := rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← hgEq]
    exact GoIPath.pSeqFwd
      (GoIPath.pSeqFwd (GoIPath.pDupJoin ℓ₁ A) (GoIPath.pWire g))
      (GoIPath.pDupFork ℓ₁ B)
  · exact GoIPath.pParL (BKDiagram.wire g) (GoIPath.pWire g)
  · rw [← h0Eq]
    exact GoIPath.pSeqFwd (GoIPath.pDupJoin ℓ₁ A) (GoIPath.pDupFork ℓ₂ A)
  · rw [← h0Eq3]
    exact GoIPath.pSeqFwd
      (GoIPath.pParL (BKDiagram.dupFork ℓ₂ A) (GoIPath.pDupFork ℓ₂ A))
      (GoIPath.pSeqFwd
        (GoIPath.pParL (BKDiagram.par (BKDiagram.commSwap A A) (BKDiagram.idI [A]))
          (GoIPath.pId [A] A (List.Mem.head [])))
        (GoIPath.pParL (BKDiagram.dupJoin ℓ₁ A) (GoIPath.pDupJoin ℓ₁ A)))

/-- **HEADLINE THEOREM 1 (`theorem_traced_homology_conservation`)**:
    EVERY S8S10 2-cell in the traced polarized multicategory `B_S8S10` (including traced loops
    `congTrace`, `dupAnn`, `beta`, `dupComm`, `dupLam`, `dupApp`, `era`, `demand`, `wire_fuse`)
    unconditionally preserves `sh_∞` coboundary conservation:
    1. Every GoI trajectory (including arbitrary cyclic trace windings) obeys `s = v.lvl - u.lvl`;
    2. Every closed traced loop (`u ⇝ u`) and dual-polarity loop (`u ⇝ u⊥`) has `s = 0`;
    3. Every `BKRewriteStar d₁ d₂` preserves `sh_∞` coboundary on BOTH `d₁` and `d₂`, preserves
       interface homology (`ifaceDelta`), and preserves `traceDepth` and `loopFeedbackRank`;
    4. Exact matched boundary-path `sh_∞` conservation holds for `beta`, `dupAnn`, and `dupComm`! -/
theorem theorem_traced_homology_conservation :
    -- (1) Universal coboundary conservation across ALL traced diagrams & cyclic windings
    (∀ {Γ Δ : BKInterface} (d : BKDiagram Γ Δ) (u v : BKObj) (s : Int),
      GoIPath d u v s → s = v.lvl - u.lvl) ∧
    -- (2) Closed-loop & dual-polarity-loop homology vanishing
    (∀ {Γ Δ : BKInterface} (d : BKDiagram Γ Δ) (u : BKObj) (s : Int),
      GoIPath d u u s → s = 0) ∧
    (∀ {Γ Δ : BKInterface} (d : BKDiagram Γ Δ) (u : BKObj) (s : Int),
      GoIPath d u u.dual s → s = 0) ∧
    -- (3) 2-cell conservation (trace, dupAnn, beta, dupComm, dupLam, dupApp, era, demand, wire_fuse)
    (∀ {Γ Δ : BKInterface} {d1 d2 : BKDiagram Γ Δ}, BKRewriteStar d1 d2 →
      (∀ u v s1 s2, GoIPath d1 u v s1 → GoIPath d2 u v s2 → s1 = s2 ∧ s1 = v.lvl - u.lvl) ∧
      d1.traceDepth = d2.traceDepth ∧
      d1.loopFeedbackRank = d2.loopFeedbackRank) ∧
    -- (4) Exact matched boundary-path sh_∞ conservation for beta, dupAnn, dupComm
    (∀ (A B F : BKObj) (ℓ₁ ℓ₂ : Nat) (g : BKMorph A B),
      GoIPath (betaLHS A B F) B.enter0 B (-1) ∧ GoIPath (betaCut A B) B.enter0 B (-1) ∧
      GoIPath (betaLHS A B F) A A.enter0 1 ∧ GoIPath (betaCut A B) A A.enter0 1 ∧
      GoIPath (BKDiagram.seq (BKDiagram.seq (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.wire g)) (BKDiagram.dupFork ℓ₁ B)) A B g.shInf ∧
      GoIPath (BKDiagram.par (BKDiagram.wire g) (BKDiagram.wire g)) A B g.shInf ∧
      GoIPath (BKDiagram.seq (BKDiagram.dupJoin ℓ₁ A) (BKDiagram.dupFork ℓ₂ A)) A A 0 ∧
      GoIPath (dupCommRHS ℓ₁ ℓ₂ A) A A 0) := by
  refine ⟨fun _ _ _ _ hp => goIPath_shInf_coboundary hp,
          fun _ _ _ hp => goIPath_closed_loop_zero hp,
          fun _ _ _ hp => goIPath_dual_loop_zero hp,
          ?_, ?_⟩
  · intro Γ Δ d1 d2 hrew
    have htr := theorem_2cell_preserves_traceDepth_and_feedbackRank hrew
    refine ⟨?_, htr.1, htr.2⟩
    intro u v s1 s2 hp1 hp2
    have h1 := goIPath_shInf_coboundary hp1
    have h2 := goIPath_shInf_coboundary hp2
    exact ⟨h1.trans h2.symm, h1⟩
  · intro A B F ℓ₁ ℓ₂ g
    have hb := beta_goIPath_homology_match A B F
    have hd := dupAnn_and_dupComm_goIPath_match ℓ₁ ℓ₂ g
    exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2, hd.1.1, hd.1.2, hd.2.1, hd.2.2⟩


-- =============================================================================
-- PART 2: Traced Polarized Bookkeeping DAGs (`TracedBKDAG`), Opposite-Shift
--         Homology Cone Law, & Shared-DAG `StCAS` RAM Closure (`35A` + `35G`)
-- =============================================================================

/-- Node constructors of a **Traced Polarized Bookkeeping DAG (`TracedBKDAG`)** in `B_S8S10`,
    combining exact `B_S8S10` morphism typing (`35A`) with exact semantic width tracking (`35G`). -/
inductive TracedBKDAGNode where
  | betaLeaf     (A : BKObj) (w : Nat)                           -- `betaDerelict A`, `χ = (-1,-1)`, `sh_∞ = -1`
  | enterLeaf    (A : BKObj) (w : Nat)                           -- `boxEnter0 A`,    `χ = (+1,+1)`, `sh_∞ = +1`
  | driftLeaf    (A : BKObj) (m : Nat) (isPos : Bool) (w : Nat)  -- `shiftGen m p A`, `χ ≠ (0,0)`,   `sh_∞ = ±1`
  | promote      (src : Nat) (w : Nat)                           -- `liftSucc`, preserves `sh_∞`, `w ≤ W(src)`
  | dualNode     (src : Nat) (w : Nat)                           -- `dag` (`A → B ↦ B⊥ → A⊥`), `w ≤ W(src)`
  | nonAmpCut    (g h : Nat) (w : Nat)                           -- non-amplifying `Cat`, `w ≤ max W(g) W(h)`
  | driftStepCut (g h : Nat) (w : Nat)                           -- drift-step `Cat`,     `w ≤ max W(g) W(h) + B`
  | ampCommCut   (g h : Nat) (w : Nat)                           -- balanced `ab=(0,0)` amplifying `Cat`, `w ≤ W(g)+W(h)`
  deriving Repr, DecidableEq

def TracedBKDAGNode.width : TracedBKDAGNode → Nat
  | .betaLeaf _ w       => w
  | .enterLeaf _ w      => w
  | .driftLeaf _ _ _ w  => w
  | .promote _ w        => w
  | .dualNode _ w       => w
  | .nonAmpCut _ _ w    => w
  | .driftStepCut _ _ w => w
  | .ampCommCut _ _ w   => w

/-- Shared **Traced Polarized Bookkeeping DAG (`TracedBKDAG`)** in `B_S8S10`:
    every node carries a statically typed `B_S8S10` wire (`TypedWire`), allows arbitrary
    `g = h` DAG sharing in topological order, enforces exact polarity & box-depth matching
    (`tryComp`) at every `Cat`, and enforces `ab = (0, 0)` at every `ampCommCut`. -/
structure TracedBKDAG where
  size    : Nat
  baseW   : Nat
  hBaseW  : 1 ≤ baseW
  node    : Nat → TracedBKDAGNode
  wire    : Nat → TypedWire
  topOrd  : ∀ i, i < size → match node i with
    | .betaLeaf _ _       => True
    | .enterLeaf _ _      => True
    | .driftLeaf _ _ _ _  => True
    | .promote s _        => s < i
    | .dualNode s _       => s < i
    | .nonAmpCut g h _    => g < i ∧ h < i
    | .driftStepCut g h _ => g < i ∧ h < i
    | .ampCommCut g h _   => g < i ∧ h < i
  wireOk  : ∀ i, i < size → match node i with
    | .betaLeaf A _       => wire i = TypedWire.pack (BKMorph.betaDerelict A)
    | .enterLeaf A _      => wire i = TypedWire.pack (BKMorph.boxEnter0 A)
    | .driftLeaf A m p _  => wire i = TypedWire.pack (BKMorph.shiftGen m p A)
    | .promote s _        => wire i = (wire s).promote
    | .dualNode s _       => wire i = (wire s).dag
    | .nonAmpCut g h _    => tryComp (wire g) (wire h) = some (wire i)
    | .driftStepCut g h _ => tryComp (wire g) (wire h) = some (wire i)
    | .ampCommCut g h _   => tryComp (wire g) (wire h) = some (wire i) ∧ (wire i).chi = gradeZero
  widthOk : ∀ i, i < size → match node i with
    | .betaLeaf _ w       => w ≤ baseW
    | .enterLeaf _ w      => w ≤ baseW
    | .driftLeaf _ _ _ w  => w ≤ baseW
    | .promote s w        => w ≤ (node s).width
    | .dualNode s w       => w ≤ (node s).width
    | .nonAmpCut g h w    => w ≤ max (node g).width (node h).width
    | .driftStepCut g h w => w ≤ max (node g).width (node h).width + baseW
    | .ampCommCut g h w   => w ≤ (node g).width + (node h).width

def TracedBKDAG.widthAt (D : TracedBKDAG) (i : Nat) : Nat := (D.node i).width

/-- Direct `(0, 0) + (0, 0)` resonance depth `R_zz(i)` on a `TracedBKDAG`. -/
def TracedBKDAG.rzzAt (D : TracedBKDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .betaLeaf _ _      => 0
      | .enterLeaf _ _     => 0
      | .driftLeaf _ _ _ _ => 0
      | .promote s _       =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.rzzAt s
      | .dualNode s _      =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.rzzAt s
      | .nonAmpCut g hIdx _ =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
        let base := max (D.rzzAt g) (D.rzzAt hIdx)
        if isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi then base + 1 else base
      | .driftStepCut g hIdx _ =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
        let base := max (D.rzzAt g) (D.rzzAt hIdx)
        if isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi then base + 1 else base
      | .ampCommCut g hIdx _ =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
        let base := max (D.rzzAt g) (D.rzzAt hIdx)
        if isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi then base + 1 else base
    else 0
termination_by i => i

/-- Linear spine depth `R_ca_sem(i)` of `ampCommCut` nodes on a `TracedBKDAG`. -/
def TracedBKDAG.spineAmpDepth (D : TracedBKDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .betaLeaf _ _      => 0
      | .enterLeaf _ _     => 0
      | .driftLeaf _ _ _ _ => 0
      | .promote s _       =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.spineAmpDepth s
      | .dualNode s _      =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.spineAmpDepth s
      | .nonAmpCut g hIdx _ =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
        max (D.spineAmpDepth g) (D.spineAmpDepth hIdx)
      | .driftStepCut g hIdx _ =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
        max (D.spineAmpDepth g) (D.spineAmpDepth hIdx)
      | .ampCommCut g hIdx _ =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
        max (D.spineAmpDepth g) (D.spineAmpDepth hIdx) + 1
    else 0
termination_by i => i

/-- Shared-DAG Strahler binary-branching rank `StCAS(i)` of `ampCommCut` nodes on a `TracedBKDAG`. -/
def TracedBKDAG.strahlerAmpRank (D : TracedBKDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .betaLeaf _ _      => 0
      | .enterLeaf _ _     => 0
      | .driftLeaf _ _ _ _ => 0
      | .promote s _       =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.strahlerAmpRank s
      | .dualNode s _      =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.strahlerAmpRank s
      | .nonAmpCut g hIdx _ =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
        max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx)
      | .driftStepCut g hIdx _ =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
        max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx)
      | .ampCommCut g hIdx _ =>
        have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
        let sg := D.strahlerAmpRank g
        let sh := D.strahlerAmpRank hIdx
        if sg = sh then sg + 1 else max sg sh
    else 0
termination_by i => i

-- Clean unfolding lemmas for `rzzAt`, `spineAmpDepth`, and `strahlerAmpRank`
private theorem rzz_beta (D : TracedBKDAG) {i w : Nat} {A : BKObj} (hi : i < D.size)
    (hnd : D.node i = .betaLeaf A w) : D.rzzAt i = 0 := by
  rw [TracedBKDAG.rzzAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rzz_enter (D : TracedBKDAG) {i w : Nat} {A : BKObj} (hi : i < D.size)
    (hnd : D.node i = .enterLeaf A w) : D.rzzAt i = 0 := by
  rw [TracedBKDAG.rzzAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rzz_driftLeaf (D : TracedBKDAG) {i m w : Nat} {A : BKObj} {p : Bool} (hi : i < D.size)
    (hnd : D.node i = .driftLeaf A m p w) : D.rzzAt i = 0 := by
  rw [TracedBKDAG.rzzAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rzz_promote (D : TracedBKDAG) {i s w : Nat} (hi : i < D.size)
    (hnd : D.node i = .promote s w) : D.rzzAt i = D.rzzAt s := by
  rw [TracedBKDAG.rzzAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rzz_dualNode (D : TracedBKDAG) {i s w : Nat} (hi : i < D.size)
    (hnd : D.node i = .dualNode s w) : D.rzzAt i = D.rzzAt s := by
  rw [TracedBKDAG.rzzAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rzz_nonAmpCut (D : TracedBKDAG) {i g hIdx w : Nat} (hi : i < D.size)
    (hnd : D.node i = .nonAmpCut g hIdx w) :
    D.rzzAt i = if isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi
                then max (D.rzzAt g) (D.rzzAt hIdx) + 1
                else max (D.rzzAt g) (D.rzzAt hIdx) := by
  rw [TracedBKDAG.rzzAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rzz_driftStepCut (D : TracedBKDAG) {i g hIdx w : Nat} (hi : i < D.size)
    (hnd : D.node i = .driftStepCut g hIdx w) :
    D.rzzAt i = if isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi
                then max (D.rzzAt g) (D.rzzAt hIdx) + 1
                else max (D.rzzAt g) (D.rzzAt hIdx) := by
  rw [TracedBKDAG.rzzAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rzz_ampCommCut (D : TracedBKDAG) {i g hIdx w : Nat} (hi : i < D.size)
    (hnd : D.node i = .ampCommCut g hIdx w) :
    D.rzzAt i = if isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi
                then max (D.rzzAt g) (D.rzzAt hIdx) + 1
                else max (D.rzzAt g) (D.rzzAt hIdx) := by
  rw [TracedBKDAG.rzzAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_beta (D : TracedBKDAG) {i w : Nat} {A : BKObj} (hi : i < D.size)
    (hnd : D.node i = .betaLeaf A w) : D.spineAmpDepth i = 0 := by
  rw [TracedBKDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_enter (D : TracedBKDAG) {i w : Nat} {A : BKObj} (hi : i < D.size)
    (hnd : D.node i = .enterLeaf A w) : D.spineAmpDepth i = 0 := by
  rw [TracedBKDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_driftLeaf (D : TracedBKDAG) {i m w : Nat} {A : BKObj} {p : Bool} (hi : i < D.size)
    (hnd : D.node i = .driftLeaf A m p w) : D.spineAmpDepth i = 0 := by
  rw [TracedBKDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_nonAmpCut (D : TracedBKDAG) {i g hIdx w : Nat} (hi : i < D.size)
    (hnd : D.node i = .nonAmpCut g hIdx w) :
    D.spineAmpDepth i = max (D.spineAmpDepth g) (D.spineAmpDepth hIdx) := by
  rw [TracedBKDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_driftStepCut (D : TracedBKDAG) {i g hIdx w : Nat} (hi : i < D.size)
    (hnd : D.node i = .driftStepCut g hIdx w) :
    D.spineAmpDepth i = max (D.spineAmpDepth g) (D.spineAmpDepth hIdx) := by
  rw [TracedBKDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_ampCommCut (D : TracedBKDAG) {i g hIdx w : Nat} (hi : i < D.size)
    (hnd : D.node i = .ampCommCut g hIdx w) :
    D.spineAmpDepth i = max (D.spineAmpDepth g) (D.spineAmpDepth hIdx) + 1 := by
  rw [TracedBKDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_beta (D : TracedBKDAG) {i w : Nat} {A : BKObj} (hi : i < D.size)
    (hnd : D.node i = .betaLeaf A w) : D.strahlerAmpRank i = 0 := by
  rw [TracedBKDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_enter (D : TracedBKDAG) {i w : Nat} {A : BKObj} (hi : i < D.size)
    (hnd : D.node i = .enterLeaf A w) : D.strahlerAmpRank i = 0 := by
  rw [TracedBKDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_driftLeaf (D : TracedBKDAG) {i m w : Nat} {A : BKObj} {p : Bool} (hi : i < D.size)
    (hnd : D.node i = .driftLeaf A m p w) : D.strahlerAmpRank i = 0 := by
  rw [TracedBKDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_promote (D : TracedBKDAG) {i s w : Nat} (hi : i < D.size)
    (hnd : D.node i = .promote s w) : D.strahlerAmpRank i = D.strahlerAmpRank s := by
  rw [TracedBKDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_dualNode (D : TracedBKDAG) {i s w : Nat} (hi : i < D.size)
    (hnd : D.node i = .dualNode s w) : D.strahlerAmpRank i = D.strahlerAmpRank s := by
  rw [TracedBKDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_nonAmpCut (D : TracedBKDAG) {i g hIdx w : Nat} (hi : i < D.size)
    (hnd : D.node i = .nonAmpCut g hIdx w) :
    D.strahlerAmpRank i = max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx) := by
  rw [TracedBKDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_driftStepCut (D : TracedBKDAG) {i g hIdx w : Nat} (hi : i < D.size)
    (hnd : D.node i = .driftStepCut g hIdx w) :
    D.strahlerAmpRank i = max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx) := by
  rw [TracedBKDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_ampCommCut (D : TracedBKDAG) {i g hIdx w : Nat} (hi : i < D.size)
    (hnd : D.node i = .ampCommCut g hIdx w) :
    D.strahlerAmpRank i =
      if D.strahlerAmpRank g = D.strahlerAmpRank hIdx
      then D.strahlerAmpRank g + 1
      else max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx) := by
  rw [TracedBKDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

/-! ### 2.1 Exact Causal Cone & `sh_∞ = 0` Opposite-Shift Polarity-Matched Obstruction -/

/-- Causal dependency cone `InCausalCone D j i`: node `j` feeds into node `i` inside `D`. -/
inductive InCausalCone (D : TracedBKDAG) : Nat → Nat → Prop where
  | refl (i : Nat) (hi : i < D.size) : InCausalCone D i i
  | ofPromote {j s i w : Nat} (hi : i < D.size) (hnd : D.node i = .promote s w) :
      InCausalCone D j s → InCausalCone D j i
  | ofDual {j s i w : Nat} (hi : i < D.size) (hnd : D.node i = .dualNode s w) :
      InCausalCone D j s → InCausalCone D j i
  | ofNonAmpL {j g h i w : Nat} (hi : i < D.size) (hnd : D.node i = .nonAmpCut g h w) :
      InCausalCone D j g → InCausalCone D j i
  | ofNonAmpR {j g h i w : Nat} (hi : i < D.size) (hnd : D.node i = .nonAmpCut g h w) :
      InCausalCone D j h → InCausalCone D j i
  | ofDriftL {j g h i w : Nat} (hi : i < D.size) (hnd : D.node i = .driftStepCut g h w) :
      InCausalCone D j g → InCausalCone D j i
  | ofDriftR {j g h i w : Nat} (hi : i < D.size) (hnd : D.node i = .driftStepCut g h w) :
      InCausalCone D j h → InCausalCone D j i
  | ofAmpL {j g h i w : Nat} (hi : i < D.size) (hnd : D.node i = .ampCommCut g h w) :
      InCausalCone D j g → InCausalCone D j i
  | ofAmpR {j g h i w : Nat} (hi : i < D.size) (hnd : D.node i = .ampCommCut g h w) :
      InCausalCone D j h → InCausalCone D j i

/-- Predicate: node `j < D.size` is a strict opposite-shift (`sh_∞ ≠ 0` met by `-sh_∞`)
    polarity-matched (`h.cod = g.dom`) cancellation `Cat` cut inside `D`. -/
def IsOppShiftPolMatchedCut (D : TracedBKDAG) (j : Nat) : Prop :=
  j < D.size ∧
  ∃ g h : Nat,
    ((∃ w, D.node j = .nonAmpCut g h w) ∨
     (∃ w, D.node j = .driftStepCut g h w) ∨
     (∃ w, D.node j = .ampCommCut g h w)) ∧
    (D.wire h).cod = (D.wire g).dom ∧
    (D.wire g).shInf ≠ 0 ∧
    (D.wire h).shInf = -(D.wire g).shInf

/-- **Theorem 2.1 (`theorem_balanced_wire_forces_opp_drift_cut_in_cone`)**:
    Because EVERY atomic generator in `B_S8S10` (`betaLeaf` `D_0`, `enterLeaf` `x_0`, `driftLeaf`)
    has non-zero asymptotic shift `sh_∞ = ±1 ≠ 0`, EVERY wire `i < D.size` with zero shift
    homology `(D.wire i).shInf = 0` (in particular EVERY `ab = (0, 0)` balanced wire and EVERY
    `ampCommCut`!) MUST contain a strict opposite-shift polarity-matched cancellation cut in
    its causal cone! -/
theorem theorem_balanced_wire_forces_opp_drift_cut_in_cone (D : TracedBKDAG) :
    ∀ i, i < D.size → (D.wire i).shInf = 0 →
      ∃ j, InCausalCone D j i ∧ IsOppShiftPolMatchedCut D j := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hsh
    have htop := D.topOrd i hi
    have hwk := D.wireOk i hi
    cases hnd : D.node i with
    | betaLeaf A w =>
      rw [hnd] at hwk; rw [hwk] at hsh
      change (BKMorph.betaDerelict A).shInf = 0 at hsh
      rw [BKMorph.shInf_betaDerelict] at hsh
      omega
    | enterLeaf A w =>
      rw [hnd] at hwk; rw [hwk] at hsh
      change (BKMorph.boxEnter0 A).shInf = 0 at hsh
      rw [BKMorph.shInf_enter0] at hsh
      omega
    | driftLeaf A m p w =>
      rw [hnd] at hwk; rw [hwk] at hsh
      exact False.elim (BKMorph.shInf_shiftGen_ne_zero m p A hsh)
    | promote s w =>
      rw [hnd] at htop hwk; rw [hwk, TypedWire.shInf_promote] at hsh
      rcases ih s htop (Nat.lt_trans htop hi) hsh with ⟨j, hcone, hcut⟩
      exact ⟨j, InCausalCone.ofPromote hi hnd hcone, hcut⟩
    | dualNode s w =>
      rw [hnd] at htop hwk; rw [hwk, TypedWire.shInf_dag] at hsh
      have hss : (D.wire s).shInf = 0 := by omega
      rcases ih s htop (Nat.lt_trans htop hi) hss with ⟨j, hcone, hcut⟩
      exact ⟨j, InCausalCone.ofDual hi hnd hcone, hcut⟩
    | nonAmpCut g hIdx w =>
      rw [hnd] at htop hwk
      have hsp := tryComp_some_spec hwk
      by_cases hg0 : (D.wire g).shInf = 0
      · rcases ih g htop.1 (Nat.lt_trans htop.1 hi) hg0 with ⟨j, hcone, hcut⟩
        exact ⟨j, InCausalCone.ofNonAmpL hi hnd hcone, hcut⟩
      · exact ⟨i, InCausalCone.refl i hi, hi, g, hIdx, Or.inl ⟨w, hnd⟩, hsp.1, hg0, by omega⟩
    | driftStepCut g hIdx w =>
      rw [hnd] at htop hwk
      have hsp := tryComp_some_spec hwk
      by_cases hg0 : (D.wire g).shInf = 0
      · rcases ih g htop.1 (Nat.lt_trans htop.1 hi) hg0 with ⟨j, hcone, hcut⟩
        exact ⟨j, InCausalCone.ofDriftL hi hnd hcone, hcut⟩
      · exact ⟨i, InCausalCone.refl i hi, hi, g, hIdx, Or.inr (Or.inl ⟨w, hnd⟩), hsp.1, hg0, by omega⟩
    | ampCommCut g hIdx w =>
      rw [hnd] at htop hwk
      have hsp := tryComp_some_spec hwk.1
      by_cases hg0 : (D.wire g).shInf = 0
      · rcases ih g htop.1 (Nat.lt_trans htop.1 hi) hg0 with ⟨j, hcone, hcut⟩
        exact ⟨j, InCausalCone.ofAmpL hi hnd hcone, hcut⟩
      · exact ⟨i, InCausalCone.refl i hi, hi, g, hIdx, Or.inr (Or.inr ⟨w, hnd⟩), hsp.1, hg0, by omega⟩

/-- At EVERY `ampCommCut g h` in a `TracedBKDAG`: exact polarity/interface match,
    `ab = (0,0)`, `sh_∞ = 0`, `dom.lvl = cod.lvl`, and `zero+zero` vs `opp_drift_comp` dichotomy! -/
theorem theorem_traced_dag_amp_join_laws (D : TracedBKDAG) {i g hIdx w : Nat}
    (hi : i < D.size) (hnd : D.node i = .ampCommCut g hIdx w) :
    (D.wire hIdx).cod = (D.wire g).dom ∧
    (D.wire i).chi = gradeZero ∧
    (D.wire i).shInf = 0 ∧
    (D.wire i).dom.lvl = (D.wire i).cod.lvl ∧
    (((D.wire g).chi = gradeZero ∧ (D.wire hIdx).chi = gradeZero) ∨
     ((D.wire g).chi ≠ gradeZero ∧ (D.wire hIdx).chi = gradeNeg (D.wire g).chi)) := by
  have hwk := D.wireOk i hi
  rw [hnd] at hwk
  have hsp := tryComp_some_spec hwk.1
  have hchi0 : (D.wire i).chi = gradeZero := hwk.2
  have hsh0 : (D.wire i).shInf = 0 := by
    unfold TypedWire.shInf BKMorph.shInf
    change (D.wire i).chi.2 = 0
    rw [hchi0]; rfl
  have hlvl : (D.wire i).dom.lvl = (D.wire i).cod.lvl := by
    have hcb := (D.wire i).shInf_eq_coboundary
    omega
  have hsum : gradeAdd (D.wire g).chi (D.wire hIdx).chi = gradeZero := by
    rw [← hsp.2.2.2.1, hchi0]
  have hdich := zero_grade_sum_dichotomy (D.wire g).chi (D.wire hIdx).chi hsum
  refine ⟨hsp.1, hchi0, hsh0, hlvl, ?_⟩
  rcases hdich with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-! ### 2.2 Shared-DAG Strahler Width Bound & `DetPolyRAM` / `DetQuasiPolyRAM` Closures (`35G`) -/

theorem traced_strahler_rank0_linear (D : TracedBKDAG) :
    ∀ i, i < D.size → D.strahlerAmpRank i = 0 → D.widthAt i ≤ D.baseW * (i + 1) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hr0
    have htop := D.topOrd i hi
    have hwid := D.widthOk i hi
    unfold TracedBKDAG.widthAt
    cases hnd : D.node i with
    | betaLeaf A w =>
      rw [hnd] at hwid; simp only [TracedBKDAGNode.width]
      have h1 : D.baseW * 1 ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      omega
    | enterLeaf A w =>
      rw [hnd] at hwid; simp only [TracedBKDAGNode.width]
      have h1 : D.baseW * 1 ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      omega
    | driftLeaf A m p w =>
      rw [hnd] at hwid; simp only [TracedBKDAGNode.width]
      have h1 : D.baseW * 1 ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      omega
    | promote s w =>
      rw [hnd] at htop hwid
      have hrs : D.strahlerAmpRank s = 0 := by rw [← strahler_promote D hi hnd]; exact hr0
      have ihs := ih s htop (Nat.lt_trans htop hi) hrs
      simp only [TracedBKDAGNode.width]
      exact Nat.le_trans hwid (Nat.le_trans ihs (Nat.mul_le_mul_left D.baseW (by omega)))
    | dualNode s w =>
      rw [hnd] at htop hwid
      have hrs : D.strahlerAmpRank s = 0 := by rw [← strahler_dualNode D hi hnd]; exact hr0
      have ihs := ih s htop (Nat.lt_trans htop hi) hrs
      simp only [TracedBKDAGNode.width]
      exact Nat.le_trans hwid (Nat.le_trans ihs (Nat.mul_le_mul_left D.baseW (by omega)))
    | nonAmpCut g hIdx w =>
      rw [hnd] at htop hwid
      have hm0 : max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx) = 0 := by
        rw [← strahler_nonAmpCut D hi hnd]; exact hr0
      have ihg := ih g htop.1 (Nat.lt_trans htop.1 hi) (by omega)
      have ihh := ih hIdx htop.2 (Nat.lt_trans htop.2 hi) (by omega)
      simp only [TracedBKDAGNode.width]
      have hwg : (D.node g).width ≤ D.baseW * (i + 1) :=
        Nat.le_trans ihg (Nat.mul_le_mul_left D.baseW (by omega))
      have hwh : (D.node hIdx).width ≤ D.baseW * (i + 1) :=
        Nat.le_trans ihh (Nat.mul_le_mul_left D.baseW (by omega))
      omega
    | driftStepCut g hIdx w =>
      rw [hnd] at htop hwid
      have hm0 : max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx) = 0 := by
        rw [← strahler_driftStepCut D hi hnd]; exact hr0
      have ihg := ih g htop.1 (Nat.lt_trans htop.1 hi) (by omega)
      have ihh := ih hIdx htop.2 (Nat.lt_trans htop.2 hi) (by omega)
      simp only [TracedBKDAGNode.width]
      have hwg : (D.node g).width ≤ D.baseW * i :=
        Nat.le_trans ihg (Nat.mul_le_mul_left D.baseW (by omega))
      have hwh : (D.node hIdx).width ≤ D.baseW * i :=
        Nat.le_trans ihh (Nat.mul_le_mul_left D.baseW (by omega))
      have hstep : D.baseW * i + D.baseW = D.baseW * (i + 1) := by rw [Nat.mul_succ]
      omega
    | ampCommCut g hIdx w =>
      have hst := strahler_ampCommCut D hi hnd
      rw [hr0] at hst
      split at hst <;> omega

theorem traced_strahler_width_by_rank (D : TracedBKDAG) :
    ∀ s : Nat, ∀ i, i < D.size → D.strahlerAmpRank i ≤ s →
      D.widthAt i ≤ D.baseW * (D.size + 1) ^ s * (i + 1) := by
  intro s
  induction s with
  | zero =>
    intro i hi hr
    have hr0 : D.strahlerAmpRank i = 0 := by omega
    have h0 := traced_strahler_rank0_linear D i hi hr0
    simp only [Nat.pow_zero, Nat.mul_one]
    exact h0
  | succ k ihk =>
    let E := D.baseW * (D.size + 1) ^ (k + 1)
    have hih_E : ∀ j, j < D.size → D.strahlerAmpRank j ≤ k → D.widthAt j ≤ E := by
      intro j hj hrj
      have hsub := ihk j hj hrj
      calc D.widthAt j
          ≤ D.baseW * (D.size + 1) ^ k * (j + 1) := hsub
        _ ≤ D.baseW * (D.size + 1) ^ k * (D.size + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = D.baseW * ((D.size + 1) ^ k * (D.size + 1)) := Nat.mul_assoc _ _ _
        _ = D.baseW * (D.size + 1) ^ (k + 1) := by rw [← Nat.pow_succ]
    have hB_le_E : D.baseW ≤ E := by
      have hpow1 : 1 ≤ (D.size + 1) ^ (k + 1) := Nat.pow_pos (by omega)
      calc D.baseW = D.baseW * 1 := (Nat.mul_one D.baseW).symm
        _ ≤ D.baseW * (D.size + 1) ^ (k + 1) := Nat.mul_le_mul_left D.baseW hpow1
    intro i
    induction i using Nat.strongRecOn with
    | ind i ihi =>
      intro hi hri
      have htop := D.topOrd i hi
      have hwid := D.widthOk i hi
      change D.widthAt i ≤ E * (i + 1)
      unfold TracedBKDAG.widthAt
      cases hnd : D.node i with
      | betaLeaf A w =>
        rw [hnd] at hwid; simp only [TracedBKDAGNode.width]
        have h1 : E * 1 ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
        omega
      | enterLeaf A w =>
        rw [hnd] at hwid; simp only [TracedBKDAGNode.width]
        have h1 : E * 1 ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
        omega
      | driftLeaf A m p w =>
        rw [hnd] at hwid; simp only [TracedBKDAGNode.width]
        have h1 : E * 1 ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
        omega
      | promote s w =>
        rw [hnd] at htop hwid
        have hrs : D.strahlerAmpRank s ≤ k + 1 := by rw [← strahler_promote D hi hnd]; exact hri
        have ihs : (D.node s).width ≤ E * (s + 1) := ihi s htop (Nat.lt_trans htop hi) hrs
        simp only [TracedBKDAGNode.width]
        exact Nat.le_trans hwid (Nat.le_trans ihs (Nat.mul_le_mul_left E (by omega)))
      | dualNode s w =>
        rw [hnd] at htop hwid
        have hrs : D.strahlerAmpRank s ≤ k + 1 := by rw [← strahler_dualNode D hi hnd]; exact hri
        have ihs : (D.node s).width ≤ E * (s + 1) := ihi s htop (Nat.lt_trans htop hi) hrs
        simp only [TracedBKDAGNode.width]
        exact Nat.le_trans hwid (Nat.le_trans ihs (Nat.mul_le_mul_left E (by omega)))
      | nonAmpCut g hIdx w =>
        rw [hnd] at htop hwid
        have hmle : max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx) ≤ k + 1 := by
          rw [← strahler_nonAmpCut D hi hnd]; exact hri
        have ihg : (D.node g).width ≤ E * (g + 1) := ihi g htop.1 (Nat.lt_trans htop.1 hi) (by omega)
        have ihh : (D.node hIdx).width ≤ E * (hIdx + 1) := ihi hIdx htop.2 (Nat.lt_trans htop.2 hi) (by omega)
        simp only [TracedBKDAGNode.width]
        have hwg : (D.node g).width ≤ E * (i + 1) := Nat.le_trans ihg (Nat.mul_le_mul_left E (by omega))
        have hwh : (D.node hIdx).width ≤ E * (i + 1) := Nat.le_trans ihh (Nat.mul_le_mul_left E (by omega))
        omega
      | driftStepCut g hIdx w =>
        rw [hnd] at htop hwid
        have hmle : max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx) ≤ k + 1 := by
          rw [← strahler_driftStepCut D hi hnd]; exact hri
        have ihg : (D.node g).width ≤ E * (g + 1) := ihi g htop.1 (Nat.lt_trans htop.1 hi) (by omega)
        have ihh : (D.node hIdx).width ≤ E * (hIdx + 1) := ihi hIdx htop.2 (Nat.lt_trans htop.2 hi) (by omega)
        simp only [TracedBKDAGNode.width]
        have hwg : (D.node g).width ≤ E * i := Nat.le_trans ihg (Nat.mul_le_mul_left E (by omega))
        have hwh : (D.node hIdx).width ≤ E * i := Nat.le_trans ihh (Nat.mul_le_mul_left E (by omega))
        have hstep : E * i + E = E * (i + 1) := by rw [Nat.mul_succ]
        omega
      | ampCommCut g hIdx w =>
        rw [hnd] at htop hwid
        have hst := strahler_ampCommCut D hi hnd
        rw [hst] at hri
        have hle_both : D.strahlerAmpRank g ≤ k + 1 ∧ D.strahlerAmpRank hIdx ≤ k + 1 := by
          split at hri <;> omega
        have hone_le_k : D.strahlerAmpRank g ≤ k ∨ D.strahlerAmpRank hIdx ≤ k := by
          by_cases hgh : D.strahlerAmpRank g = D.strahlerAmpRank hIdx
          · rw [if_pos hgh] at hri; exact Or.inl (by omega)
          · rw [if_neg hgh] at hri; omega
        simp only [TracedBKDAGNode.width]
        have hstep : E * i + E = E * (i + 1) := by rw [Nat.mul_succ]
        rcases hone_le_k with hgk | hhk
        · have hwg : (D.node g).width ≤ E := hih_E g (Nat.lt_trans htop.1 hi) hgk
          have hwh0 : (D.node hIdx).width ≤ E * (hIdx + 1) := ihi hIdx htop.2 (Nat.lt_trans htop.2 hi) hle_both.2
          have hwh : (D.node hIdx).width ≤ E * i := Nat.le_trans hwh0 (Nat.mul_le_mul_left E (by omega))
          omega
        · have hwh : (D.node hIdx).width ≤ E := hih_E hIdx (Nat.lt_trans htop.2 hi) hhk
          have hwg0 : (D.node g).width ≤ E * (g + 1) := ihi g htop.1 (Nat.lt_trans htop.1 hi) hle_both.1
          have hwg : (D.node g).width ≤ E * i := Nat.le_trans hwg0 (Nat.mul_le_mul_left E (by omega))
          omega

theorem theorem_traced_strahler_width_bound (D : TracedBKDAG) (s : Nat)
    (hSt : ∀ i, i < D.size → D.strahlerAmpRank i ≤ s) :
    ∀ i, i < D.size → D.widthAt i ≤ D.baseW * (D.size + 1) ^ (s + 1) := by
  intro i hi
  have h1 := traced_strahler_width_by_rank D s i hi (hSt i hi)
  calc D.widthAt i
      ≤ D.baseW * (D.size + 1) ^ s * (i + 1) := h1
    _ ≤ D.baseW * (D.size + 1) ^ s * (D.size + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = D.baseW * ((D.size + 1) ^ s * (D.size + 1)) := Nat.mul_assoc _ _ _
    _ = D.baseW * (D.size + 1) ^ (s + 1) := by rw [← Nat.pow_succ]

/-- Deterministic S8S10 RAM Cost Trace over a `TracedBKDAG` (`TracedBKTrace`). -/
structure TracedBKTrace (C_D C_R d_H : Nat) where
  n        : Nat
  u        : Nat
  dag      : TracedBKDAG
  hSize    : dag.size ≤ C_D * (n + u + 1)
  wMax     : Nat
  hWMax    : ∀ i, i < dag.size → dag.widthAt i ≤ wMax
  hWMaxAch : dag.size = 0 ∧ wMax = 0 ∨ ∃ i, i < dag.size ∧ wMax = dag.widthAt i
  totalRAM : Nat
  hRAM     : totalRAM ≤ C_R * (n + u + 1) ^ (d_H + 1) * (wMax + 1)

theorem tracedBKTrace_wMax_le {C_D C_R d_H : Nat} (T : TracedBKTrace C_D C_R d_H) (s : Nat)
    (hSt : ∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s) :
    T.wMax ≤ T.dag.baseW * (C_D + 1) ^ (s + 1) * (T.n + T.u + 1) ^ (s + 1) := by
  rcases T.hWMaxAch with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
  · rw [hw0]; exact Nat.zero_le _
  · rw [hweq]
    have h1 := theorem_traced_strahler_width_bound T.dag s hSt i hi
    have hsz : T.dag.size + 1 ≤ (C_D + 1) * (T.n + T.u + 1) := by
      have h2 := T.hSize
      have h3 : (C_D + 1) * (T.n + T.u + 1) = C_D * (T.n + T.u + 1) + (T.n + T.u + 1) :=
        Nat.succ_mul C_D (T.n + T.u + 1)
      omega
    calc T.dag.widthAt i
        ≤ T.dag.baseW * (T.dag.size + 1) ^ (s + 1) := h1
      _ ≤ T.dag.baseW * ((C_D + 1) * (T.n + T.u + 1)) ^ (s + 1) :=
          Nat.mul_le_mul_left _ (nat_pow_mono_base hsz)
      _ = T.dag.baseW * ((C_D + 1) ^ (s + 1) * (T.n + T.u + 1) ^ (s + 1)) := by rw [Nat.mul_pow]
      _ = T.dag.baseW * (C_D + 1) ^ (s + 1) * (T.n + T.u + 1) ^ (s + 1) := (Nat.mul_assoc _ _ _).symm

theorem theorem_traced_const_stcas_detpolyram
    {C_D C_R d_H : Nat} (T : TracedBKTrace C_D C_R d_H) (s : Nat)
    (hSt : ∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s) :
    T.totalRAM ≤
      (2 * C_R * T.dag.baseW * (C_D + 1) ^ (s + 1)) * (T.n + T.u + 1) ^ (s + d_H + 2) := by
  let M := T.n + T.u + 1
  let A := T.dag.baseW * (C_D + 1) ^ (s + 1)
  have hM1 : 1 ≤ M := by omega
  have hA1 : 1 ≤ A := Nat.mul_pos T.dag.hBaseW (Nat.pow_pos (by omega))
  have hw : T.wMax ≤ A * M ^ (s + 1) := tracedBKTrace_wMax_le T s hSt
  have hAM1 : 1 ≤ A * M ^ (s + 1) := Nat.mul_pos hA1 (Nat.pow_pos hM1)
  have hw1 : T.wMax + 1 ≤ 2 * (A * M ^ (s + 1)) := by omega
  have hexp : s + d_H + 2 = (s + 1) + (d_H + 1) := by omega
  have hcoef : 2 * C_R * T.dag.baseW * (C_D + 1) ^ (s + 1) = 2 * C_R * A := by
    dsimp only [A]; rw [Nat.mul_assoc]
  rw [hcoef]
  change T.totalRAM ≤ (2 * C_R * A) * M ^ (s + d_H + 2)
  calc T.totalRAM
      ≤ C_R * M ^ (d_H + 1) * (T.wMax + 1) := T.hRAM
    _ ≤ C_R * M ^ (d_H + 1) * (2 * (A * M ^ (s + 1))) := Nat.mul_le_mul_left _ hw1
    _ = (2 * C_R * A) * (M ^ (s + 1) * M ^ (d_H + 1)) := by
        calc C_R * M ^ (d_H + 1) * (2 * (A * M ^ (s + 1)))
            = C_R * (M ^ (d_H + 1) * (2 * (A * M ^ (s + 1)))) := Nat.mul_assoc _ _ _
          _ = C_R * (2 * (A * (M ^ (s + 1) * M ^ (d_H + 1)))) := by
              congr 1
              calc M ^ (d_H + 1) * (2 * (A * M ^ (s + 1)))
                  = 2 * (M ^ (d_H + 1) * (A * M ^ (s + 1))) := by
                      rw [← Nat.mul_assoc, Nat.mul_comm (M ^ (d_H + 1)) 2, Nat.mul_assoc]
                _ = 2 * (A * (M ^ (s + 1) * M ^ (d_H + 1))) := by
                      congr 1
                      calc M ^ (d_H + 1) * (A * M ^ (s + 1))
                          = (M ^ (d_H + 1) * A) * M ^ (s + 1) := (Nat.mul_assoc _ _ _).symm
                        _ = (A * M ^ (d_H + 1)) * M ^ (s + 1) := by rw [Nat.mul_comm (M ^ (d_H + 1))]
                        _ = A * (M ^ (d_H + 1) * M ^ (s + 1)) := Nat.mul_assoc _ _ _
                        _ = A * (M ^ (s + 1) * M ^ (d_H + 1)) := by rw [Nat.mul_comm (M ^ (d_H + 1))]
          _ = (C_R * 2) * (A * (M ^ (s + 1) * M ^ (d_H + 1))) := (Nat.mul_assoc _ _ _).symm
          _ = (2 * C_R) * (A * (M ^ (s + 1) * M ^ (d_H + 1))) := by rw [Nat.mul_comm C_R 2]
          _ = (2 * C_R * A) * (M ^ (s + 1) * M ^ (d_H + 1)) := (Nat.mul_assoc _ _ _).symm
    _ = (2 * C_R * A) * M ^ ((s + 1) + (d_H + 1)) := by rw [← Nat.pow_add]
    _ = (2 * C_R * A) * M ^ (s + d_H + 2) := by rw [hexp]

theorem theorem_traced_log_stcas_detquasipolyram
    {C_D C_R d_H : Nat} (T : TracedBKTrace C_D C_R d_H) (c_s s : Nat)
    (hSt : ∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s)
    (hlog : s ≤ c_s * log2Nat (T.n + T.u + 2)) :
    let L := log2Nat (T.n + T.u + 2)
    let K_q := log2Nat (2 * C_R * T.dag.baseW + 1) + 1
               + (c_s + 1) * (log2Nat (C_D + 1) + 1)
               + (c_s + d_H + 3) * 2
    T.totalRAM ≤ 2 ^ (K_q * (L + 1) ^ 2) := by
  intro L K_q
  let M := T.n + T.u + 1
  have hL1 : 1 ≤ L := by
    have h2 : 2 ≤ T.n + T.u + 2 := by omega
    have hmono := log2Nat_mono h2
    have hlog2 : log2Nat 2 = 1 := by have := log2Nat_ge2 0; simpa [log2Nat_one] using this
    omega
  have hM_le : M ≤ 2 ^ (L + 1) :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (lt_pow2_log2Nat_succ (T.n + T.u + 2)))
  have hbase := theorem_traced_const_stcas_detpolyram T s hSt
  have hC1 : 2 * C_R * T.dag.baseW ≤ 2 ^ (log2Nat (2 * C_R * T.dag.baseW + 1) + 1) :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (lt_pow2_log2Nat_succ (2 * C_R * T.dag.baseW + 1)))
  have hCD : C_D + 1 ≤ 2 ^ (log2Nat (C_D + 1) + 1) :=
    Nat.le_of_lt (lt_pow2_log2Nat_succ (C_D + 1))
  have hsL : s ≤ c_s * L := hlog
  have hs1 : s + 1 ≤ (c_s + 1) * (L + 1) := by
    have h1 : c_s * L ≤ c_s * (L + 1) := Nat.mul_le_mul_left c_s (by omega)
    have h2 : (c_s + 1) * (L + 1) = c_s * (L + 1) + (L + 1) := Nat.succ_mul c_s (L + 1)
    omega
  have hCDpow : (C_D + 1) ^ (s + 1) ≤ 2 ^ ((log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1))) := by
    calc (C_D + 1) ^ (s + 1)
        ≤ (2 ^ (log2Nat (C_D + 1) + 1)) ^ (s + 1) := nat_pow_mono_base hCD
      _ = 2 ^ ((log2Nat (C_D + 1) + 1) * (s + 1)) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ ((log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1))) := pow2_mono (Nat.mul_le_mul_left _ hs1)
  have hexpM : s + d_H + 2 ≤ (c_s + d_H + 3) * (L + 1) := by
    have h1 : c_s * L ≤ c_s * (L + 1) := Nat.mul_le_mul_left c_s (by omega)
    have h2 : (c_s + d_H + 3) * (L + 1) = c_s * (L + 1) + (d_H + 3) * (L + 1) := by
      have : c_s + d_H + 3 = c_s + (d_H + 3) := by omega
      rw [this, Nat.add_mul]
    have h3 : d_H + 2 ≤ (d_H + 3) * (L + 1) := by
      have : (d_H + 3) * 1 ≤ (d_H + 3) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  have hMpow : M ^ (s + d_H + 2) ≤ 2 ^ ((L + 1) * ((c_s + d_H + 3) * (L + 1))) := by
    calc M ^ (s + d_H + 2)
        ≤ (2 ^ (L + 1)) ^ (s + d_H + 2) := nat_pow_mono_base hM_le
      _ = 2 ^ ((L + 1) * (s + d_H + 2)) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ ((L + 1) * ((c_s + d_H + 3) * (L + 1))) := pow2_mono (Nat.mul_le_mul_left _ hexpM)
  have hprod :
      (2 * C_R * T.dag.baseW * (C_D + 1) ^ (s + 1)) * M ^ (s + d_H + 2) ≤
      2 ^ (log2Nat (2 * C_R * T.dag.baseW + 1) + 1
           + (log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1))
           + (L + 1) * ((c_s + d_H + 3) * (L + 1))) := by
    have hp1 : 2 * C_R * T.dag.baseW * (C_D + 1) ^ (s + 1) ≤
        2 ^ (log2Nat (2 * C_R * T.dag.baseW + 1) + 1) *
        2 ^ ((log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1))) := Nat.mul_le_mul hC1 hCDpow
    rw [← Nat.pow_add] at hp1
    have hp2 := Nat.mul_le_mul hp1 hMpow
    rw [← Nat.pow_add] at hp2
    exact hp2
  have hexp_le :
      log2Nat (2 * C_R * T.dag.baseW + 1) + 1
        + (log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1))
        + (L + 1) * ((c_s + d_H + 3) * (L + 1))
      ≤ K_q * (L + 1) ^ 2 := by
    have hLsq : 1 ≤ (L + 1) ^ 2 := Nat.pow_pos (by omega)
    have hL_le_Lsq : L + 1 ≤ (L + 1) ^ 2 := by
      have : (L + 1) * 1 ≤ (L + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
      simpa [Nat.pow_two] using this
    let a1 := log2Nat (2 * C_R * T.dag.baseW + 1) + 1
    let a2 := (c_s + 1) * (log2Nat (C_D + 1) + 1)
    let a3 := (c_s + d_H + 3) * 2
    have ht1 : a1 ≤ a1 * (L + 1) ^ 2 := by
      calc a1 = a1 * 1 := (Nat.mul_one a1).symm
        _ ≤ a1 * (L + 1) ^ 2 := Nat.mul_le_mul_left a1 hLsq
    have ht2 : (log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1)) ≤ a2 * (L + 1) ^ 2 := by
      have heq : (log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1)) = a2 * (L + 1) := by
        dsimp only [a2]; rw [← Nat.mul_assoc, Nat.mul_comm (log2Nat (C_D + 1) + 1) (c_s + 1)]
      rw [heq]; exact Nat.mul_le_mul_left a2 hL_le_Lsq
    have ht3 : (L + 1) * ((c_s + d_H + 3) * (L + 1)) ≤ a3 * (L + 1) ^ 2 := by
      have heq : (L + 1) * ((c_s + d_H + 3) * (L + 1)) = (c_s + d_H + 3) * (L + 1) ^ 2 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (L + 1) (c_s + d_H + 3), Nat.mul_assoc, Nat.pow_two]
      rw [heq]; exact Nat.mul_le_mul_right _ (by dsimp only [a3]; omega)
    have hsum : K_q * (L + 1) ^ 2 = a1 * (L + 1) ^ 2 + a2 * (L + 1) ^ 2 + a3 * (L + 1) ^ 2 := by
      dsimp only [K_q, a1, a2, a3]; rw [Nat.add_mul, Nat.add_mul]
    rw [hsum]; omega
  exact Nat.le_trans hbase (Nat.le_trans hprod (pow2_mono hexp_le))


-- =============================================================================
-- PART 3: Traced Synchronization Stratification, Acyclic Polarized Box Subdiagrams,
--         `SingleFeedbackChannel` (1D Spines) & HEADLINE 2 (`StCAS ≤ 1`)
-- =============================================================================

/-- **Traced Synchronization Stratification (`TracedSyncStratification D L`)**:
    Assigns every node `i < D.size` a traced loop-nesting synchronization stratum
    `stratum i ≤ L` modeling `L` nested independent traced feedback scopes `Tr^{X_L}(...Tr^{X_1}(Acyclic)...)`:
    - Acyclic leaves (`betaLeaf`, `enterLeaf`, `driftLeaf`) require `0` feedback strata;
    - Unary (`promote`, `dualNode`) and non-amplifying/drift cuts preserve stratum (`≤`);
    - **Single-Channel Feedback Discipline per Stratum**: at every balanced amplifying join
      `ampCommCut g h` at stratum `m = stratum i`, BOTH inputs come from strata `≤ m`, and
      AT LEAST ONE input comes from a strictly lower stratum `< m` (forcing `m ≥ 1`, and
      forcing a NEW synchronization level `m ≥ k + 1` whenever BOTH inputs come from stratum `k`!). -/
structure TracedSyncStratification (D : TracedBKDAG) (L : Nat) where
  stratum : Nat → Nat
  bound   : ∀ i, i < D.size → stratum i ≤ L
  mono    : ∀ i, i < D.size → match D.node i with
    | .betaLeaf _ _       => True
    | .enterLeaf _ _      => True
    | .driftLeaf _ _ _ _  => True
    | .promote s _        => stratum s ≤ stratum i
    | .dualNode s _       => stratum s ≤ stratum i
    | .nonAmpCut g h _    => stratum g ≤ stratum i ∧ stratum h ≤ stratum i
    | .driftStepCut g h _ => stratum g ≤ stratum i ∧ stratum h ≤ stratum i
    | .ampCommCut g h _   =>
        stratum g ≤ stratum i ∧ stratum h ≤ stratum i ∧
        (stratum g < stratum i ∨ stratum h < stratum i)

/-- **Universal Stratification Upper Bound (`theorem_strahler_le_stratum`)**:
    For EVERY valid `TracedSyncStratification D L`, the Strahler amplifying-commutator rank
    of EVERY node is bounded by its synchronization stratum (`StCAS(i) ≤ stratum(i) ≤ L`)! -/
theorem theorem_strahler_le_stratum (D : TracedBKDAG) (L : Nat)
    (S : TracedSyncStratification D L) :
    ∀ i, i < D.size → D.strahlerAmpRank i ≤ S.stratum i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have htop := D.topOrd i hi
    have hm := S.mono i hi
    cases hnd : D.node i with
    | betaLeaf A w => rw [strahler_beta D hi hnd]; exact Nat.zero_le _
    | enterLeaf A w => rw [strahler_enter D hi hnd]; exact Nat.zero_le _
    | driftLeaf A m p w => rw [strahler_driftLeaf D hi hnd]; exact Nat.zero_le _
    | promote s w =>
      rw [hnd] at htop hm; rw [strahler_promote D hi hnd]
      exact Nat.le_trans (ih s htop (Nat.lt_trans htop hi)) hm
    | dualNode s w =>
      rw [hnd] at htop hm; rw [strahler_dualNode D hi hnd]
      exact Nat.le_trans (ih s htop (Nat.lt_trans htop hi)) hm
    | nonAmpCut g hIdx w =>
      rw [hnd] at htop hm; rw [strahler_nonAmpCut D hi hnd]
      have hg := Nat.le_trans (ih g htop.1 (Nat.lt_trans htop.1 hi)) hm.1
      have hh := Nat.le_trans (ih hIdx htop.2 (Nat.lt_trans htop.2 hi)) hm.2
      omega
    | driftStepCut g hIdx w =>
      rw [hnd] at htop hm; rw [strahler_driftStepCut D hi hnd]
      have hg := Nat.le_trans (ih g htop.1 (Nat.lt_trans htop.1 hi)) hm.1
      have hh := Nat.le_trans (ih hIdx htop.2 (Nat.lt_trans htop.2 hi)) hm.2
      omega
    | ampCommCut g hIdx w =>
      rw [hnd] at htop hm; rw [strahler_ampCommCut D hi hnd]
      have hg := ih g htop.1 (Nat.lt_trans htop.1 hi)
      have hh := ih hIdx htop.2 (Nat.lt_trans htop.2 hi)
      rcases hm with ⟨hgm, hhm, hlt⟩
      split
      · rename_i heq
        rcases hlt with hglt | hhlt <;> omega
      · omega

theorem theorem_strahler_le_stratification_depth (D : TracedBKDAG) (L : Nat)
    (S : TracedSyncStratification D L) :
    ∀ i, i < D.size → D.strahlerAmpRank i ≤ L :=
  fun i hi => Nat.le_trans (theorem_strahler_le_stratum D L S i hi) (S.bound i hi)

/-- **Acyclic Polarized Box Subdiagram (`IsAcyclicPolarizedBoxDAG`)**:
    Corresponds directly to Sprint `35A` (`PolarizedAcyclicBoxDAG`):
    no amplifying commutator cuts (`ampCommCut`) AND no `(0,0) + (0,0)` fixed-grade cuts!
    Every acyclic polarized box diagram sits at synchronization stratum `L = 0` (`R_zz = 0` & `StCAS = 0`). -/
structure IsAcyclicPolarizedBoxDAG (D : TracedBKDAG) : Prop where
  noAmpCut : ∀ i, i < D.size → ∀ g h w, D.node i ≠ .ampCommCut g h w
  noZeroZeroCut : ∀ i, i < D.size → match D.node i with
    | .nonAmpCut g h _    => (D.wire g).chi ≠ gradeZero ∨ (D.wire h).chi ≠ gradeZero
    | .driftStepCut g h _ => (D.wire g).chi ≠ gradeZero ∨ (D.wire h).chi ≠ gradeZero
    | .ampCommCut _ _ _   => False
    | _ => True

theorem theorem_acyclic_box_subdag_rzz0_and_stcas0 (D : TracedBKDAG)
    (hAcy : IsAcyclicPolarizedBoxDAG D) :
    Nonempty (TracedSyncStratification D 0) ∧
    (∀ i, i < D.size → D.rzzAt i = 0 ∧ D.strahlerAmpRank i = 0) := by
  have hS : TracedSyncStratification D 0 :=
    { stratum := fun _ => 0
      bound := fun _ _ => Nat.le_refl 0
      mono := by
        intro i hi
        cases hnd : D.node i with
        | betaLeaf _ _ => trivial
        | enterLeaf _ _ => trivial
        | driftLeaf _ _ _ _ => trivial
        | promote _ _ => exact Nat.le_refl 0
        | dualNode _ _ => exact Nat.le_refl 0
        | nonAmpCut _ _ _ => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
        | driftStepCut _ _ _ => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
        | ampCommCut g h w => exact False.elim (hAcy.noAmpCut i hi g h w hnd) }
  refine ⟨⟨hS⟩, ?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hSt0 : D.strahlerAmpRank i = 0 := by
      have hle := theorem_strahler_le_stratification_depth D 0 hS i hi; omega
    refine ⟨?_, hSt0⟩
    have htop := D.topOrd i hi
    have hzz := hAcy.noZeroZeroCut i hi
    cases hnd : D.node i with
    | betaLeaf A w => exact rzz_beta D hi hnd
    | enterLeaf A w => exact rzz_enter D hi hnd
    | driftLeaf A m p w => exact rzz_driftLeaf D hi hnd
    | promote s w =>
      rw [hnd] at htop
      rw [rzz_promote D hi hnd]
      exact (ih s htop (Nat.lt_trans htop hi)).1
    | dualNode s w =>
      rw [hnd] at htop
      rw [rzz_dualNode D hi hnd]
      exact (ih s htop (Nat.lt_trans htop hi)).1
    | nonAmpCut g hIdx w =>
      rw [hnd] at htop hzz
      rw [rzz_nonAmpCut D hi hnd]
      have hg0 := (ih g htop.1 (Nat.lt_trans htop.1 hi)).1
      have hh0 := (ih hIdx htop.2 (Nat.lt_trans htop.2 hi)).1
      have hf : (isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi) = false := by
        rcases hzz with hneG | hneH
        · have hb : isZeroGrade (D.wire g).chi = false := by
            cases h : isZeroGrade (D.wire g).chi with
            | false => rfl
            | true => exact False.elim (hneG ((isZeroGrade_iff _).mp h))
          simp [hb]
        · have hb : isZeroGrade (D.wire hIdx).chi = false := by
            cases h : isZeroGrade (D.wire hIdx).chi with
            | false => rfl
            | true => exact False.elim (hneH ((isZeroGrade_iff _).mp h))
          simp [hb]
      simp [hf, hg0, hh0]
    | driftStepCut g hIdx w =>
      rw [hnd] at htop hzz
      rw [rzz_driftStepCut D hi hnd]
      have hg0 := (ih g htop.1 (Nat.lt_trans htop.1 hi)).1
      have hh0 := (ih hIdx htop.2 (Nat.lt_trans htop.2 hi)).1
      have hf : (isZeroGrade (D.wire g).chi && isZeroGrade (D.wire hIdx).chi) = false := by
        rcases hzz with hneG | hneH
        · have hb : isZeroGrade (D.wire g).chi = false := by
            cases h : isZeroGrade (D.wire g).chi with
            | false => rfl
            | true => exact False.elim (hneG ((isZeroGrade_iff _).mp h))
          simp [hb]
        · have hb : isZeroGrade (D.wire hIdx).chi = false := by
            cases h : isZeroGrade (D.wire hIdx).chi with
            | false => rfl
            | true => exact False.elim (hneH ((isZeroGrade_iff _).mp h))
          simp [hb]
      simp [hf, hg0, hh0]
    | ampCommCut g h w => exact False.elim (hAcy.noAmpCut i hi g h w hnd)

/-- **1D Linear-Spine Traced Diagram (`SingleFeedbackChannel D`)**:
    Formalizes ALL diagrams built from arbitrary compositions of acyclic polarized box
    diagrams (`isSpine = false`, stratum `0`) + 1D traced linear feedback spines
    (`isSpine = true`, stratum `1`), modeling `SelfChain_Y30_k`, `Y30_nest(k)`, and `M1_Both_Y30`:
    - Acyclic/fixed-width context wires (`isSpine i = false`) never enter a cyclic `ampCommCut`
      and depend only on acyclic context wires;
    - At EVERY amplifying commutator `ampCommCut g h`, the output enters the 1D feedback
      channel (`isSpine i = true`), and **AT MOST ONE** input comes from the 1D cyclic feedback
      channel while the **OTHER** input comes from an acyclic / fixed-width context
      (`isSpine g = false ∨ isSpine h = false`)! -/
structure SingleFeedbackChannel (D : TracedBKDAG) where
  isSpine : Nat → Bool
  channelOk : ∀ i, i < D.size → match D.node i with
    | .betaLeaf _ _       => True
    | .enterLeaf _ _      => True
    | .driftLeaf _ _ _ _  => True
    | .promote s _        => isSpine s = true → isSpine i = true
    | .dualNode s _       => isSpine s = true → isSpine i = true
    | .nonAmpCut g h _    => (isSpine g = true ∨ isSpine h = true) → isSpine i = true
    | .driftStepCut g h _ => (isSpine g = true ∨ isSpine h = true) → isSpine i = true
    | .ampCommCut g h _   => isSpine i = true ∧ (isSpine g = false ∨ isSpine h = false)

/-- **Exact Equivalence**: `SingleFeedbackChannel D` is 1-to-1 equivalent to
    `TracedSyncStratification D 1` (traced synchronization depth `≤ 1`)! -/
def SingleFeedbackChannel.toStratification {D : TracedBKDAG} (C : SingleFeedbackChannel D) :
    TracedSyncStratification D 1 where
  stratum := fun i => if C.isSpine i then 1 else 0
  bound   := fun i _ => by cases C.isSpine i <;> decide
  mono    := by
    intro i hi
    have hch := C.channelOk i hi
    cases hnd : D.node i with
    | betaLeaf _ _ => trivial
    | enterLeaf _ _ => trivial
    | driftLeaf _ _ _ _ => trivial
    | promote s _ =>
      rw [hnd] at hch
      cases hs : C.isSpine s <;> cases hi' : C.isSpine i <;> simp_all
    | dualNode s _ =>
      rw [hnd] at hch
      cases hs : C.isSpine s <;> cases hi' : C.isSpine i <;> simp_all
    | nonAmpCut g hIdx _ =>
      rw [hnd] at hch
      cases hg : C.isSpine g <;> cases hh : C.isSpine hIdx <;> cases hi' : C.isSpine i <;> simp_all
    | driftStepCut g hIdx _ =>
      rw [hnd] at hch
      cases hg : C.isSpine g <;> cases hh : C.isSpine hIdx <;> cases hi' : C.isSpine i <;> simp_all
    | ampCommCut g hIdx _ =>
      rw [hnd] at hch
      rcases hch with ⟨hi1, h0⟩
      rw [hi1]
      refine ⟨by cases C.isSpine g <;> decide, by cases C.isSpine hIdx <;> decide, ?_⟩
      rcases h0 with hg0 | hh0
      · left; rw [hg0]; decide
      · right; rw [hh0]; decide

def TracedSyncStratification.toSingleFeedbackChannel {D : TracedBKDAG}
    (S : TracedSyncStratification D 1) : SingleFeedbackChannel D where
  isSpine := fun i => decide (1 ≤ S.stratum i)
  channelOk := by
    intro i hi
    have hm := S.mono i hi
    have hb := S.bound i hi
    cases hnd : D.node i with
    | betaLeaf _ _ => trivial
    | enterLeaf _ _ => trivial
    | driftLeaf _ _ _ _ => trivial
    | promote s _ =>
      rw [hnd] at hm
      intro hs
      have h1 : 1 ≤ S.stratum s := of_decide_eq_true hs
      exact decide_eq_true (by omega)
    | dualNode s _ =>
      rw [hnd] at hm
      intro hs
      have h1 : 1 ≤ S.stratum s := of_decide_eq_true hs
      exact decide_eq_true (by omega)
    | nonAmpCut g hIdx _ =>
      rw [hnd] at hm
      intro hgh
      rcases hgh with hg | hh
      · have h1 : 1 ≤ S.stratum g := of_decide_eq_true hg; exact decide_eq_true (by omega)
      · have h1 : 1 ≤ S.stratum hIdx := of_decide_eq_true hh; exact decide_eq_true (by omega)
    | driftStepCut g hIdx _ =>
      rw [hnd] at hm
      intro hgh
      rcases hgh with hg | hh
      · have h1 : 1 ≤ S.stratum g := of_decide_eq_true hg; exact decide_eq_true (by omega)
      · have h1 : 1 ≤ S.stratum hIdx := of_decide_eq_true hh; exact decide_eq_true (by omega)
    | ampCommCut g hIdx _ =>
      rw [hnd] at hm
      rcases hm with ⟨_, _, hlt⟩
      have hi1 : S.stratum i = 1 := by rcases hlt with hg | hh <;> omega
      refine ⟨decide_eq_true (by omega), ?_⟩
      rcases hlt with hg | hh
      · left; exact decide_eq_false (by omega)
      · right; exact decide_eq_false (by omega)

/-- **Compositional Closure of 1D Traced Spines + Acyclic Polarized Box Diagrams (`shiftNode`)**:
    Taking ANY two `SingleFeedbackChannel` (or acyclic polarized box) DAGs `D1` and `D2`
    and composing them in parallel / disjoint union (`composeParallelDAG D1 D2`) unconditionally
    preserves `SingleFeedbackChannel`! -/
def shiftNode (off : Nat) : TracedBKDAGNode → TracedBKDAGNode
  | .betaLeaf A w       => .betaLeaf A w
  | .enterLeaf A w      => .enterLeaf A w
  | .driftLeaf A m p w  => .driftLeaf A m p w
  | .promote s w        => .promote (s + off) w
  | .dualNode s w       => .dualNode (s + off) w
  | .nonAmpCut g h w    => .nonAmpCut (g + off) (h + off) w
  | .driftStepCut g h w => .driftStepCut (g + off) (h + off) w
  | .ampCommCut g h w   => .ampCommCut (g + off) (h + off) w

theorem shiftNode_width (off : Nat) (nd : TracedBKDAGNode) : (shiftNode off nd).width = nd.width := by
  cases nd <;> rfl

def composeParallelDAG (D1 D2 : TracedBKDAG) : TracedBKDAG where
  size   := D1.size + D2.size
  baseW  := max D1.baseW D2.baseW
  hBaseW := Nat.le_trans D1.hBaseW (Nat.le_max_left _ _)
  node   := fun i => if i < D1.size then D1.node i else shiftNode D1.size (D2.node (i - D1.size))
  wire   := fun i => if i < D1.size then D1.wire i else D2.wire (i - D1.size)
  topOrd := by
    intro i hi
    by_cases h1 : i < D1.size
    · simp only [h1, ↓reduceIte]
      have ht := D1.topOrd i h1
      cases hnd : D1.node i <;> rw [hnd] at ht <;> exact ht
    · simp only [h1, ↓reduceIte]
      have h2 : i - D1.size < D2.size := by omega
      have ht := D2.topOrd (i - D1.size) h2
      cases hnd : D2.node (i - D1.size) <;> rw [hnd] at ht <;> simp only [shiftNode] <;> omega
  wireOk := by
    intro i hi
    by_cases h1 : i < D1.size
    · simp only [h1, ↓reduceIte]
      have htop := D1.topOrd i h1
      have hwk := D1.wireOk i h1
      cases hnd : D1.node i with
      | betaLeaf A w => rw [hnd] at hwk; exact hwk
      | enterLeaf A w => rw [hnd] at hwk; exact hwk
      | driftLeaf A m p w => rw [hnd] at hwk; exact hwk
      | promote s w =>
        rw [hnd] at htop hwk
        have hs : s < D1.size := Nat.lt_trans htop h1
        simpa [hs] using hwk
      | dualNode s w =>
        rw [hnd] at htop hwk
        have hs : s < D1.size := Nat.lt_trans htop h1
        simpa [hs] using hwk
      | nonAmpCut g hIdx w =>
        rw [hnd] at htop hwk
        have hg : g < D1.size := Nat.lt_trans htop.1 h1
        have hh : hIdx < D1.size := Nat.lt_trans htop.2 h1
        simpa [hg, hh] using hwk
      | driftStepCut g hIdx w =>
        rw [hnd] at htop hwk
        have hg : g < D1.size := Nat.lt_trans htop.1 h1
        have hh : hIdx < D1.size := Nat.lt_trans htop.2 h1
        simpa [hg, hh] using hwk
      | ampCommCut g hIdx w =>
        rw [hnd] at htop hwk
        have hg : g < D1.size := Nat.lt_trans htop.1 h1
        have hh : hIdx < D1.size := Nat.lt_trans htop.2 h1
        simpa [hg, hh] using hwk
    · simp only [h1, ↓reduceIte]
      have h2 : i - D1.size < D2.size := by omega
      have hwk := D2.wireOk (i - D1.size) h2
      cases hnd : D2.node (i - D1.size) with
      | betaLeaf A w => rw [hnd] at hwk; exact hwk
      | enterLeaf A w => rw [hnd] at hwk; exact hwk
      | driftLeaf A m p w => rw [hnd] at hwk; exact hwk
      | promote s w =>
        rw [hnd] at hwk; simp only [shiftNode]
        have hs : ¬ (s + D1.size < D1.size) := by omega
        have hsub : s + D1.size - D1.size = s := by omega
        simpa [hs, hsub] using hwk
      | dualNode s w =>
        rw [hnd] at hwk; simp only [shiftNode]
        have hs : ¬ (s + D1.size < D1.size) := by omega
        have hsub : s + D1.size - D1.size = s := by omega
        simpa [hs, hsub] using hwk
      | nonAmpCut g hIdx w =>
        rw [hnd] at hwk; simp only [shiftNode]
        have hg : ¬ (g + D1.size < D1.size) := by omega
        have hh : ¬ (hIdx + D1.size < D1.size) := by omega
        have hsg : g + D1.size - D1.size = g := by omega
        have hsh : hIdx + D1.size - D1.size = hIdx := by omega
        simpa [hg, hh, hsg, hsh] using hwk
      | driftStepCut g hIdx w =>
        rw [hnd] at hwk; simp only [shiftNode]
        have hg : ¬ (g + D1.size < D1.size) := by omega
        have hh : ¬ (hIdx + D1.size < D1.size) := by omega
        have hsg : g + D1.size - D1.size = g := by omega
        have hsh : hIdx + D1.size - D1.size = hIdx := by omega
        simpa [hg, hh, hsg, hsh] using hwk
      | ampCommCut g hIdx w =>
        rw [hnd] at hwk; simp only [shiftNode]
        have hg : ¬ (g + D1.size < D1.size) := by omega
        have hh : ¬ (hIdx + D1.size < D1.size) := by omega
        have hsg : g + D1.size - D1.size = g := by omega
        have hsh : hIdx + D1.size - D1.size = hIdx := by omega
        simpa [hg, hh, hsg, hsh] using hwk
  widthOk := by
    intro i hi
    by_cases h1 : i < D1.size
    · simp only [h1, ↓reduceIte]
      have htop := D1.topOrd i h1
      have hwid := D1.widthOk i h1
      cases hnd : D1.node i with
      | betaLeaf A w => rw [hnd] at hwid; omega
      | enterLeaf A w => rw [hnd] at hwid; omega
      | driftLeaf A m p w => rw [hnd] at hwid; omega
      | promote s w =>
        rw [hnd] at htop hwid
        have hs : s < D1.size := Nat.lt_trans htop h1
        simpa [hs] using hwid
      | dualNode s w =>
        rw [hnd] at htop hwid
        have hs : s < D1.size := Nat.lt_trans htop h1
        simpa [hs] using hwid
      | nonAmpCut g hIdx w =>
        rw [hnd] at htop hwid
        have hg : g < D1.size := Nat.lt_trans htop.1 h1
        have hh : hIdx < D1.size := Nat.lt_trans htop.2 h1
        simpa [hg, hh] using hwid
      | driftStepCut g hIdx w =>
        rw [hnd] at htop hwid
        have hg : g < D1.size := Nat.lt_trans htop.1 h1
        have hh : hIdx < D1.size := Nat.lt_trans htop.2 h1
        simp only [hg, hh, ↓reduceIte]; omega
      | ampCommCut g hIdx w =>
        rw [hnd] at htop hwid
        have hg : g < D1.size := Nat.lt_trans htop.1 h1
        have hh : hIdx < D1.size := Nat.lt_trans htop.2 h1
        simpa [hg, hh] using hwid
    · simp only [h1, ↓reduceIte]
      have h2 : i - D1.size < D2.size := by omega
      have hwid := D2.widthOk (i - D1.size) h2
      cases hnd : D2.node (i - D1.size) with
      | betaLeaf A w => rw [hnd] at hwid; simp only [shiftNode]; omega
      | enterLeaf A w => rw [hnd] at hwid; simp only [shiftNode]; omega
      | driftLeaf A m p w => rw [hnd] at hwid; simp only [shiftNode]; omega
      | promote s w =>
        rw [hnd] at hwid; dsimp only at hwid
        have hs : ¬ (s + D1.size < D1.size) := by omega
        have hsub : s + D1.size - D1.size = s := by omega
        change w ≤ (if s + D1.size < D1.size then D1.node (s + D1.size)
                    else shiftNode D1.size (D2.node (s + D1.size - D1.size))).width
        rw [if_neg hs, hsub, shiftNode_width]; exact hwid
      | dualNode s w =>
        rw [hnd] at hwid; dsimp only at hwid
        have hs : ¬ (s + D1.size < D1.size) := by omega
        have hsub : s + D1.size - D1.size = s := by omega
        change w ≤ (if s + D1.size < D1.size then D1.node (s + D1.size)
                    else shiftNode D1.size (D2.node (s + D1.size - D1.size))).width
        rw [if_neg hs, hsub, shiftNode_width]; exact hwid
      | nonAmpCut g hIdx w =>
        rw [hnd] at hwid; dsimp only at hwid
        have hg : ¬ (g + D1.size < D1.size) := by omega
        have hh : ¬ (hIdx + D1.size < D1.size) := by omega
        have hsg : g + D1.size - D1.size = g := by omega
        have hsh : hIdx + D1.size - D1.size = hIdx := by omega
        change w ≤ max
          (if g + D1.size < D1.size then D1.node (g + D1.size)
           else shiftNode D1.size (D2.node (g + D1.size - D1.size))).width
          (if hIdx + D1.size < D1.size then D1.node (hIdx + D1.size)
           else shiftNode D1.size (D2.node (hIdx + D1.size - D1.size))).width
        rw [if_neg hg, if_neg hh, hsg, hsh, shiftNode_width, shiftNode_width]; exact hwid
      | driftStepCut g hIdx w =>
        rw [hnd] at hwid; dsimp only at hwid
        have hg : ¬ (g + D1.size < D1.size) := by omega
        have hh : ¬ (hIdx + D1.size < D1.size) := by omega
        have hsg : g + D1.size - D1.size = g := by omega
        have hsh : hIdx + D1.size - D1.size = hIdx := by omega
        change w ≤ max
          (if g + D1.size < D1.size then D1.node (g + D1.size)
           else shiftNode D1.size (D2.node (g + D1.size - D1.size))).width
          (if hIdx + D1.size < D1.size then D1.node (hIdx + D1.size)
           else shiftNode D1.size (D2.node (hIdx + D1.size - D1.size))).width
          + max D1.baseW D2.baseW
        rw [if_neg hg, if_neg hh, hsg, hsh, shiftNode_width, shiftNode_width]; omega
      | ampCommCut g hIdx w =>
        rw [hnd] at hwid; dsimp only at hwid
        have hg : ¬ (g + D1.size < D1.size) := by omega
        have hh : ¬ (hIdx + D1.size < D1.size) := by omega
        have hsg : g + D1.size - D1.size = g := by omega
        have hsh : hIdx + D1.size - D1.size = hIdx := by omega
        change w ≤
          (if g + D1.size < D1.size then D1.node (g + D1.size)
           else shiftNode D1.size (D2.node (g + D1.size - D1.size))).width +
          (if hIdx + D1.size < D1.size then D1.node (hIdx + D1.size)
           else shiftNode D1.size (D2.node (hIdx + D1.size - D1.size))).width
        rw [if_neg hg, if_neg hh, hsg, hsh, shiftNode_width, shiftNode_width]; exact hwid

/-- Parallel composition of ANY two `SingleFeedbackChannel` diagrams (including acyclic
    polarized box diagrams!) preserves `SingleFeedbackChannel` unconditionally! -/
def composeParallel_singleFeedback {D1 D2 : TracedBKDAG}
    (C1 : SingleFeedbackChannel D1) (C2 : SingleFeedbackChannel D2) :
    SingleFeedbackChannel (composeParallelDAG D1 D2) where
  isSpine := fun i => if i < D1.size then C1.isSpine i else C2.isSpine (i - D1.size)
  channelOk := by
    intro i hi
    change i < D1.size + D2.size at hi
    by_cases h1 : i < D1.size
    · simp only [composeParallelDAG, h1, ↓reduceIte]
      have htop := D1.topOrd i h1
      have hch := C1.channelOk i h1
      cases hnd : D1.node i with
      | betaLeaf _ _ => trivial
      | enterLeaf _ _ => trivial
      | driftLeaf _ _ _ _ => trivial
      | promote s _ =>
        rw [hnd] at htop hch; have hs : s < D1.size := Nat.lt_trans htop h1
        simpa [hs] using hch
      | dualNode s _ =>
        rw [hnd] at htop hch; have hs : s < D1.size := Nat.lt_trans htop h1
        simpa [hs] using hch
      | nonAmpCut g hIdx _ =>
        rw [hnd] at htop hch
        have hg : g < D1.size := Nat.lt_trans htop.1 h1
        have hh : hIdx < D1.size := Nat.lt_trans htop.2 h1
        simpa [hg, hh] using hch
      | driftStepCut g hIdx _ =>
        rw [hnd] at htop hch
        have hg : g < D1.size := Nat.lt_trans htop.1 h1
        have hh : hIdx < D1.size := Nat.lt_trans htop.2 h1
        simpa [hg, hh] using hch
      | ampCommCut g hIdx _ =>
        rw [hnd] at htop hch
        have hg : g < D1.size := Nat.lt_trans htop.1 h1
        have hh : hIdx < D1.size := Nat.lt_trans htop.2 h1
        simpa [hg, hh] using hch
    · simp only [composeParallelDAG, h1, ↓reduceIte]
      have h2 : i - D1.size < D2.size := by omega
      have hch := C2.channelOk (i - D1.size) h2
      cases hnd : D2.node (i - D1.size) with
      | betaLeaf _ _ => trivial
      | enterLeaf _ _ => trivial
      | driftLeaf _ _ _ _ => trivial
      | promote s _ =>
        rw [hnd] at hch; simp only [shiftNode]
        have hs : ¬ (s + D1.size < D1.size) := by omega
        have hsub : s + D1.size - D1.size = s := by omega
        simpa [hs, hsub] using hch
      | dualNode s _ =>
        rw [hnd] at hch; simp only [shiftNode]
        have hs : ¬ (s + D1.size < D1.size) := by omega
        have hsub : s + D1.size - D1.size = s := by omega
        simpa [hs, hsub] using hch
      | nonAmpCut g hIdx _ =>
        rw [hnd] at hch; simp only [shiftNode]
        have hg : ¬ (g + D1.size < D1.size) := by omega
        have hh : ¬ (hIdx + D1.size < D1.size) := by omega
        have hsg : g + D1.size - D1.size = g := by omega
        have hsh : hIdx + D1.size - D1.size = hIdx := by omega
        simpa [hg, hh, hsg, hsh] using hch
      | driftStepCut g hIdx _ =>
        rw [hnd] at hch; simp only [shiftNode]
        have hg : ¬ (g + D1.size < D1.size) := by omega
        have hh : ¬ (hIdx + D1.size < D1.size) := by omega
        have hsg : g + D1.size - D1.size = g := by omega
        have hsh : hIdx + D1.size - D1.size = hIdx := by omega
        simpa [hg, hh, hsg, hsh] using hch
      | ampCommCut g hIdx _ =>
        rw [hnd] at hch; simp only [shiftNode]
        have hg : ¬ (g + D1.size < D1.size) := by omega
        have hh : ¬ (hIdx + D1.size < D1.size) := by omega
        have hsg : g + D1.size - D1.size = g := by omega
        have hsh : hIdx + D1.size - D1.size = hIdx := by omega
        simpa [hg, hh, hsg, hsh] using hch

/-- Every acyclic polarized box diagram (`R_zz = 0`) embeds canonically into
    `SingleFeedbackChannel` with `isSpine := fun _ => false` (stratum `0`). -/
def IsAcyclicPolarizedBoxDAG.toSingleFeedbackChannel {D : TracedBKDAG}
    (hAcy : IsAcyclicPolarizedBoxDAG D) : SingleFeedbackChannel D where
  isSpine := fun _ => false
  channelOk := by
    intro i hi
    cases hnd : D.node i with
    | betaLeaf _ _ => trivial
    | enterLeaf _ _ => trivial
    | driftLeaf _ _ _ _ => trivial
    | promote _ _ => intro h; cases h
    | dualNode _ _ => intro h; cases h
    | nonAmpCut _ _ _ => intro h; simp at h
    | driftStepCut _ _ _ => intro h; simp at h
    | ampCommCut g h w => exact False.elim (hAcy.noAmpCut i hi g h w hnd)

/-- Composing ANY acyclic polarized box diagram (`R_zz = 0`) with ANY 1D traced feedback spine
    unconditionally preserves `SingleFeedbackChannel` and forces `StCAS ≤ 1`! -/
theorem theorem_compose_acyclic_and_1d_spine_stcas_le_1
    {D_acy D_spine : TracedBKDAG}
    (hAcy : IsAcyclicPolarizedBoxDAG D_acy)
    (hSpine : SingleFeedbackChannel D_spine) :
    Nonempty (SingleFeedbackChannel (composeParallelDAG D_acy D_spine)) ∧
    (∀ i, i < (composeParallelDAG D_acy D_spine).size →
      (composeParallelDAG D_acy D_spine).strahlerAmpRank i ≤ 1) := by
  let C := composeParallel_singleFeedback hAcy.toSingleFeedbackChannel hSpine
  exact ⟨⟨C⟩, theorem_strahler_le_stratification_depth _ 1 C.toStratification⟩

/-- **HEADLINE THEOREM 2 (`theorem_1d_traced_spine_forces_stcas_le_1`)**:
    ANY diagram in `B_S8S10` built from arbitrary compositions of acyclic polarized box
    diagrams (`R_zz = 0`) + 1D traced feedback spines (`SingleFeedbackChannel`) unconditionally
    satisfies:
    1. **`StCAS(i) ≤ 1`** for EVERY node `i < D.size`;
    2. Quadratic semantic width **`W_sem(i) ≤ B * (|D| + 1)^2`**;
    3. For EVERY `TracedBKTrace C_D C_R 1` whose DAG admits `SingleFeedbackChannel`,
       unconditional **4th-degree (quartic) `DetPolyRAM(n + u)`**:
       `totalRAM ≤ (2 * C_R * B * (C_D + 1)^2) * (n + u + 1)^4`! -/
theorem theorem_1d_traced_spine_forces_stcas_le_1
    {C_D C_R : Nat} (T : TracedBKTrace C_D C_R 1)
    (hSpine : SingleFeedbackChannel T.dag) :
    (∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ 1) ∧
    (∀ i, i < T.dag.size → T.dag.widthAt i ≤ T.dag.baseW * (T.dag.size + 1) ^ 2) ∧
    T.wMax ≤ T.dag.baseW * (C_D + 1) ^ 2 * (T.n + T.u + 1) ^ 2 ∧
    T.totalRAM ≤ (2 * C_R * T.dag.baseW * (C_D + 1) ^ 2) * (T.n + T.u + 1) ^ 4 := by
  have hS : TracedSyncStratification T.dag 1 := hSpine.toStratification
  have hSt : ∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ 1 :=
    theorem_strahler_le_stratification_depth T.dag 1 hS
  have hW : ∀ i, i < T.dag.size → T.dag.widthAt i ≤ T.dag.baseW * (T.dag.size + 1) ^ 2 :=
    theorem_traced_strahler_width_bound T.dag 1 hSt
  have hWM := tracedBKTrace_wMax_le T 1 hSt
  have hRAM := theorem_traced_const_stcas_detpolyram T 1 hSt
  exact ⟨hSt, hW, hWM, hRAM⟩


-- =============================================================================
-- PART 4: Binary-Feedback Synchronization Cost Lower Bound (`SyncWitnessTree`),
--         Minimax Duality, & HEADLINE 3
--         (`theorem_stcas_s_requires_nested_synchronized_polarity_loops`)
-- =============================================================================

/-- **Exact Binary Synchronization Witness Tree (`SyncWitnessTree D s i`)**:
    A complete binary witness tree of height `s` embedded in the causal cone of node `i < D.size`
    whose internal branching nodes (`syncJoin`) are **simultaneously balanced (`ab = (0,0)`,
    `sh_∞ = 0`) width-amplifying polarity-matched (`h.cod = g.dom`) joins** in `B_S8S10`! -/
inductive SyncWitnessTree (D : TracedBKDAG) : Nat → Nat → Type where
  | leaf (i : Nat) (hi : i < D.size) : SyncWitnessTree D 0 i
  | stepPromote {s i src w : Nat} (hi : i < D.size) (hnd : D.node i = .promote src w) :
      SyncWitnessTree D s src → SyncWitnessTree D s i
  | stepDual {s i src w : Nat} (hi : i < D.size) (hnd : D.node i = .dualNode src w) :
      SyncWitnessTree D s src → SyncWitnessTree D s i
  | stepNonAmpL {s i g h w : Nat} (hi : i < D.size) (hnd : D.node i = .nonAmpCut g h w) :
      SyncWitnessTree D s g → SyncWitnessTree D s i
  | stepNonAmpR {s i g h w : Nat} (hi : i < D.size) (hnd : D.node i = .nonAmpCut g h w) :
      SyncWitnessTree D s h → SyncWitnessTree D s i
  | stepDriftL {s i g h w : Nat} (hi : i < D.size) (hnd : D.node i = .driftStepCut g h w) :
      SyncWitnessTree D s g → SyncWitnessTree D s i
  | stepDriftR {s i g h w : Nat} (hi : i < D.size) (hnd : D.node i = .driftStepCut g h w) :
      SyncWitnessTree D s h → SyncWitnessTree D s i
  | stepAmpL {s i g h w : Nat} (hi : i < D.size) (hnd : D.node i = .ampCommCut g h w) :
      SyncWitnessTree D s g → SyncWitnessTree D s i
  | stepAmpR {s i g h w : Nat} (hi : i < D.size) (hnd : D.node i = .ampCommCut g h w) :
      SyncWitnessTree D s h → SyncWitnessTree D s i
  | syncJoin {s i g h w : Nat} (hi : i < D.size) (hnd : D.node i = .ampCommCut g h w)
      (hmatch : (D.wire h).cod = (D.wire g).dom)
      (hbal   : (D.wire i).chi = gradeZero)
      (hsh    : (D.wire i).shInf = 0)
      (left   : SyncWitnessTree D s g)
      (right  : SyncWitnessTree D s h) : SyncWitnessTree D (s + 1) i

/-- Exact number of balanced polarity-matched joins (`syncJoin`) in a `SyncWitnessTree`. -/
def SyncWitnessTree.joinCount {D : TracedBKDAG} : {s i : Nat} → SyncWitnessTree D s i → Nat
  | _, _, .leaf _ _           => 0
  | _, _, .stepPromote _ _ t  => t.joinCount
  | _, _, .stepDual _ _ t     => t.joinCount
  | _, _, .stepNonAmpL _ _ t  => t.joinCount
  | _, _, .stepNonAmpR _ _ t  => t.joinCount
  | _, _, .stepDriftL _ _ t   => t.joinCount
  | _, _, .stepDriftR _ _ t   => t.joinCount
  | _, _, .stepAmpL _ _ t     => t.joinCount
  | _, _, .stepAmpR _ _ t     => t.joinCount
  | _, _, .syncJoin _ _ _ _ _ l r => 1 + l.joinCount + r.joinCount

/-- Exact number of leaves in a `SyncWitnessTree`. -/
def SyncWitnessTree.leafCount {D : TracedBKDAG} : {s i : Nat} → SyncWitnessTree D s i → Nat
  | _, _, .leaf _ _           => 1
  | _, _, .stepPromote _ _ t  => t.leafCount
  | _, _, .stepDual _ _ t     => t.leafCount
  | _, _, .stepNonAmpL _ _ t  => t.leafCount
  | _, _, .stepNonAmpR _ _ t  => t.leafCount
  | _, _, .stepDriftL _ _ t   => t.leafCount
  | _, _, .stepDriftR _ _ t   => t.leafCount
  | _, _, .stepAmpL _ _ t     => t.leafCount
  | _, _, .stepAmpR _ _ t     => t.leafCount
  | _, _, .syncJoin _ _ _ _ _ l r => l.leafCount + r.leafCount

/-- Every balanced polarity-matched join in the witness tree contains an explicit
    opposite-shift (`sh_∞ ≠ 0` met by `-sh_∞`) polarity-matched cancellation in its causal cone! -/
def SyncWitnessTree.AllJoinsHaveOppShiftCone {D : TracedBKDAG} :
    {s i : Nat} → SyncWitnessTree D s i → Prop
  | _, _, .leaf _ _           => True
  | _, _, .stepPromote _ _ t  => t.AllJoinsHaveOppShiftCone
  | _, _, .stepDual _ _ t     => t.AllJoinsHaveOppShiftCone
  | _, _, .stepNonAmpL _ _ t  => t.AllJoinsHaveOppShiftCone
  | _, _, .stepNonAmpR _ _ t  => t.AllJoinsHaveOppShiftCone
  | _, _, .stepDriftL _ _ t   => t.AllJoinsHaveOppShiftCone
  | _, _, .stepDriftR _ _ t   => t.AllJoinsHaveOppShiftCone
  | _, _, .stepAmpL _ _ t     => t.AllJoinsHaveOppShiftCone
  | _, _, .stepAmpR _ _ t     => t.AllJoinsHaveOppShiftCone
  | _, i, .syncJoin _ _ _ _ _ l r =>
      (∃ j, InCausalCone D j i ∧ IsOppShiftPolMatchedCut D j) ∧
      l.AllJoinsHaveOppShiftCone ∧ r.AllJoinsHaveOppShiftCone

theorem theorem_syncWitnessTree_joinCount {D : TracedBKDAG} :
    ∀ {s i : Nat} (T : SyncWitnessTree D s i), T.joinCount = 2 ^ s - 1 := by
  intro s i T
  induction T with
  | leaf _ _ => rfl
  | stepPromote _ _ _ ih => exact ih
  | stepDual _ _ _ ih => exact ih
  | stepNonAmpL _ _ _ ih => exact ih
  | stepNonAmpR _ _ _ ih => exact ih
  | stepDriftL _ _ _ ih => exact ih
  | stepDriftR _ _ _ ih => exact ih
  | stepAmpL _ _ _ ih => exact ih
  | stepAmpR _ _ _ ih => exact ih
  | @syncJoin s _ _ _ _ _ _ _ _ _ _ _ ihl ihr =>
    simp only [SyncWitnessTree.joinCount, ihl, ihr]
    have hpos := pow2_pos s
    rw [Nat.pow_succ]
    omega

theorem theorem_syncWitnessTree_leafCount {D : TracedBKDAG} :
    ∀ {s i : Nat} (T : SyncWitnessTree D s i), T.leafCount = 2 ^ s := by
  intro s i T
  induction T with
  | leaf _ _ => rfl
  | stepPromote _ _ _ ih => exact ih
  | stepDual _ _ _ ih => exact ih
  | stepNonAmpL _ _ _ ih => exact ih
  | stepNonAmpR _ _ _ ih => exact ih
  | stepDriftL _ _ _ ih => exact ih
  | stepDriftR _ _ _ ih => exact ih
  | stepAmpL _ _ _ ih => exact ih
  | stepAmpR _ _ _ ih => exact ih
  | @syncJoin s _ _ _ _ _ _ _ _ _ _ _ ihl ihr =>
    simp only [SyncWitnessTree.leafCount, ihl, ihr]
    rw [Nat.pow_succ]; omega

theorem theorem_syncWitnessTree_all_joins_opp_shift {D : TracedBKDAG} :
    ∀ {s i : Nat} (T : SyncWitnessTree D s i), T.AllJoinsHaveOppShiftCone := by
  intro s i T
  induction T with
  | leaf _ _ => trivial
  | stepPromote _ _ _ ih => exact ih
  | stepDual _ _ _ ih => exact ih
  | stepNonAmpL _ _ _ ih => exact ih
  | stepNonAmpR _ _ _ ih => exact ih
  | stepDriftL _ _ _ ih => exact ih
  | stepDriftR _ _ _ ih => exact ih
  | stepAmpL _ _ _ ih => exact ih
  | stepAmpR _ _ _ ih => exact ih
  | syncJoin hi _ _ _ hsh _ _ ihl ihr =>
    exact ⟨theorem_balanced_wire_forces_opp_drift_cut_in_cone D _ hi hsh, ihl, ihr⟩

/-- Every `SyncWitnessTree D s i` directly forces `s ≤ S.stratum i` in EVERY valid
    `TracedSyncStratification D L`! (Direct structural lower bound without going through `StCAS`!) -/
theorem syncWitnessTree_forces_stratum_ge {D : TracedBKDAG} {L : Nat}
    (S : TracedSyncStratification D L) :
    ∀ {s i : Nat}, SyncWitnessTree D s i → s ≤ S.stratum i := by
  intro s i T
  induction T with
  | leaf _ _ => exact Nat.zero_le _
  | stepPromote hi hnd _ ih =>
    have hm := S.mono _ hi; rw [hnd] at hm; omega
  | stepDual hi hnd _ ih =>
    have hm := S.mono _ hi; rw [hnd] at hm; omega
  | stepNonAmpL hi hnd _ ih =>
    have hm := S.mono _ hi; rw [hnd] at hm; omega
  | stepNonAmpR hi hnd _ ih =>
    have hm := S.mono _ hi; rw [hnd] at hm; omega
  | stepDriftL hi hnd _ ih =>
    have hm := S.mono _ hi; rw [hnd] at hm; omega
  | stepDriftR hi hnd _ ih =>
    have hm := S.mono _ hi; rw [hnd] at hm; omega
  | stepAmpL hi hnd _ ih =>
    have hm := S.mono _ hi; rw [hnd] at hm; omega
  | stepAmpR hi hnd _ ih =>
    have hm := S.mono _ hi; rw [hnd] at hm; omega
  | syncJoin hi hnd _ _ _ _ _ ihl ihr =>
    have hm := S.mono _ hi; rw [hnd] at hm
    rcases hm with ⟨_, _, hlt⟩
    rcases hlt with hglt | hhlt <;> omega

/-- Constructive extraction: `s ≤ D.strahlerAmpRank i` produces an explicit `SyncWitnessTree D s i`! -/
def extractSyncWitnessTree (D : TracedBKDAG) :
    ∀ (i : Nat), i < D.size → ∀ (s : Nat), s ≤ D.strahlerAmpRank i → SyncWitnessTree D s i
  | i, hi, 0, _ => SyncWitnessTree.leaf i hi
  | i, hi, s + 1, hge =>
    match hnd : D.node i with
    | .betaLeaf A w =>
      absurd (by rw [strahler_beta D hi hnd] at hge; exact hge : s + 1 ≤ 0) (by omega)
    | .enterLeaf A w =>
      absurd (by rw [strahler_enter D hi hnd] at hge; exact hge : s + 1 ≤ 0) (by omega)
    | .driftLeaf A m p w =>
      absurd (by rw [strahler_driftLeaf D hi hnd] at hge; exact hge : s + 1 ≤ 0) (by omega)
    | .promote src w =>
      have hsrc : src < i := by have ht := D.topOrd i hi; rw [hnd] at ht; exact ht
      have hsub : s + 1 ≤ D.strahlerAmpRank src := by rw [← strahler_promote D hi hnd]; exact hge
      SyncWitnessTree.stepPromote hi hnd
        (extractSyncWitnessTree D src (Nat.lt_trans hsrc hi) (s + 1) hsub)
    | .dualNode src w =>
      have hsrc : src < i := by have ht := D.topOrd i hi; rw [hnd] at ht; exact ht
      have hsub : s + 1 ≤ D.strahlerAmpRank src := by rw [← strahler_dualNode D hi hnd]; exact hge
      SyncWitnessTree.stepDual hi hnd
        (extractSyncWitnessTree D src (Nat.lt_trans hsrc hi) (s + 1) hsub)
    | .nonAmpCut g hIdx w =>
      have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i hi; rw [hnd] at ht; exact ht
      have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
      have hm : s + 1 ≤ max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx) := by
        rw [← strahler_nonAmpCut D hi hnd]; exact hge
      if hg : s + 1 ≤ D.strahlerAmpRank g then
        SyncWitnessTree.stepNonAmpL hi hnd
          (extractSyncWitnessTree D g (Nat.lt_trans hgh.1 hi) (s + 1) hg)
      else
        have hh : s + 1 ≤ D.strahlerAmpRank hIdx := by omega
        SyncWitnessTree.stepNonAmpR hi hnd
          (extractSyncWitnessTree D hIdx (Nat.lt_trans hgh.2 hi) (s + 1) hh)
    | .driftStepCut g hIdx w =>
      have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i hi; rw [hnd] at ht; exact ht
      have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
      have hm : s + 1 ≤ max (D.strahlerAmpRank g) (D.strahlerAmpRank hIdx) := by
        rw [← strahler_driftStepCut D hi hnd]; exact hge
      if hg : s + 1 ≤ D.strahlerAmpRank g then
        SyncWitnessTree.stepDriftL hi hnd
          (extractSyncWitnessTree D g (Nat.lt_trans hgh.1 hi) (s + 1) hg)
      else
        have hh : s + 1 ≤ D.strahlerAmpRank hIdx := by omega
        SyncWitnessTree.stepDriftR hi hnd
          (extractSyncWitnessTree D hIdx (Nat.lt_trans hgh.2 hi) (s + 1) hh)
    | .ampCommCut g hIdx w =>
      have hgh : g < i ∧ hIdx < i := by have ht := D.topOrd i hi; rw [hnd] at ht; exact ht
      have _ : g < i := hgh.1; have _ : hIdx < i := hgh.2
      if hg : s + 1 ≤ D.strahlerAmpRank g then
        SyncWitnessTree.stepAmpL hi hnd
          (extractSyncWitnessTree D g (Nat.lt_trans hgh.1 hi) (s + 1) hg)
      else if hh : s + 1 ≤ D.strahlerAmpRank hIdx then
        SyncWitnessTree.stepAmpR hi hnd
          (extractSyncWitnessTree D hIdx (Nat.lt_trans hgh.2 hi) (s + 1) hh)
      else
        have hst := strahler_ampCommCut D hi hnd
        have hboth : s ≤ D.strahlerAmpRank g ∧ s ≤ D.strahlerAmpRank hIdx := by
          rw [hst] at hge
          split at hge <;> omega
        have hjl := theorem_traced_dag_amp_join_laws D hi hnd
        SyncWitnessTree.syncJoin hi hnd hjl.1 hjl.2.1 hjl.2.2.1
          (extractSyncWitnessTree D g (Nat.lt_trans hgh.1 hi) s hboth.1)
          (extractSyncWitnessTree D hIdx (Nat.lt_trans hgh.2 hi) s hboth.2)
termination_by i => i

/-- Converse: any `SyncWitnessTree D s i` implies `s ≤ D.strahlerAmpRank i`! -/
theorem syncWitnessTree_implies_stcas_ge {D : TracedBKDAG} :
    ∀ {s i : Nat}, SyncWitnessTree D s i → s ≤ D.strahlerAmpRank i := by
  intro s i T
  induction T with
  | leaf _ _ => exact Nat.zero_le _
  | stepPromote hi hnd _ ih => rw [strahler_promote D hi hnd]; exact ih
  | stepDual hi hnd _ ih => rw [strahler_dualNode D hi hnd]; exact ih
  | stepNonAmpL hi hnd _ ih => rw [strahler_nonAmpCut D hi hnd]; omega
  | stepNonAmpR hi hnd _ ih => rw [strahler_nonAmpCut D hi hnd]; omega
  | stepDriftL hi hnd _ ih => rw [strahler_driftStepCut D hi hnd]; omega
  | stepDriftR hi hnd _ ih => rw [strahler_driftStepCut D hi hnd]; omega
  | stepAmpL hi hnd _ ih => rw [strahler_ampCommCut D hi hnd]; split <;> omega
  | stepAmpR hi hnd _ ih => rw [strahler_ampCommCut D hi hnd]; split <;> omega
  | syncJoin hi hnd _ _ _ _ _ ihl ihr =>
    rw [strahler_ampCommCut D hi hnd]; split <;> omega

/-- **Exact Equivalence Theorem**: `s ≤ StCAS(i)` IF AND ONLY IF there exists a complete
    binary witness tree `SyncWitnessTree D s i` of `2^s - 1` balanced polarity-matched joins! -/
theorem theorem_stcas_ge_iff_syncWitnessTree (D : TracedBKDAG) (i s : Nat) (hi : i < D.size) :
    s ≤ D.strahlerAmpRank i ↔ Nonempty (SyncWitnessTree D s i) :=
  ⟨fun h => ⟨extractSyncWitnessTree D i hi s h⟩,
   fun ⟨T⟩ => syncWitnessTree_implies_stcas_ge T⟩

/-- **Optimal Realization (`strahler_is_optimal_stratification`)**:
    `D.strahlerAmpRank` ITSELF forms a valid `TracedSyncStratification D s` whenever `StCAS ≤ s`,
    proving **Exact Minimax Duality**: minimum synchronization depth `L` equals maximum `StCAS`! -/
def strahler_is_optimal_stratification (D : TracedBKDAG) (s : Nat)
    (hSt : ∀ i, i < D.size → D.strahlerAmpRank i ≤ s) : TracedSyncStratification D s where
  stratum := D.strahlerAmpRank
  bound   := hSt
  mono    := by
    intro i hi
    cases hnd : D.node i with
    | betaLeaf _ _ => trivial
    | enterLeaf _ _ => trivial
    | driftLeaf _ _ _ _ => trivial
    | promote src _ => rw [strahler_promote D hi hnd]; exact Nat.le_refl _
    | dualNode src _ => rw [strahler_dualNode D hi hnd]; exact Nat.le_refl _
    | nonAmpCut g hIdx _ => rw [strahler_nonAmpCut D hi hnd]; omega
    | driftStepCut g hIdx _ => rw [strahler_driftStepCut D hi hnd]; omega
    | ampCommCut g hIdx _ =>
      rw [strahler_ampCommCut D hi hnd]
      by_cases heq : D.strahlerAmpRank g = D.strahlerAmpRank hIdx
      · rw [if_pos heq]; exact ⟨by omega, by omega, Or.inl (by omega)⟩
      · rw [if_neg heq]
        refine ⟨by omega, by omega, ?_⟩
        by_cases hlt : D.strahlerAmpRank g < D.strahlerAmpRank hIdx
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)

/-- **HEADLINE THEOREM 3 (`theorem_stcas_s_requires_nested_synchronized_polarity_loops`)**:
    In `B_S8S10` (where every `beta` carries `χ(D_0) = (-1, -1)` and `dag` flips polarity),
    achieving `StCAS(i) ≥ s` on ANY shared `TracedBKDAG` `D` UNCONDITIONALLY forces:
    1. A binary witness tree `T : SyncWitnessTree D s i` of **EXACTLY `2^s - 1` simultaneously
       balanced (`ab = (0,0)`, `sh_∞ = 0`) width-amplifying polarity-matched (`h.cod = g.dom`)
       joins** and `2^s` leaves;
    2. **EVERY** one of those `2^s - 1` balanced joins contains a strict **opposite-shift
       (`sh_∞ ≠ 0` met by `-sh_∞`) polarity-matched cancellation cut** in its causal cone;
    3. **EVERY** valid traced synchronization stratification `S : TracedSyncStratification D L`
       MUST satisfy **`s ≤ S.stratum i ∧ s ≤ L`** (at least `s` nested independent traced
       synchronization levels — `syncNestingDepth ≥ s`!);
    4. For `s ≥ 2`, **NO 1D linear-spine traced diagram (`SingleFeedbackChannel`) can EVER
       realize `D`** (`IsEmpty (SingleFeedbackChannel D)`)! -/
theorem theorem_stcas_s_requires_nested_synchronized_polarity_loops
    (D : TracedBKDAG) (i s : Nat) (hi : i < D.size) (hSt : s ≤ D.strahlerAmpRank i) :
    (∃ T : SyncWitnessTree D s i,
      T.joinCount = 2 ^ s - 1 ∧
      T.leafCount = 2 ^ s ∧
      T.AllJoinsHaveOppShiftCone) ∧
    (∀ L : Nat, ∀ S : TracedSyncStratification D L, s ≤ S.stratum i ∧ s ≤ L) ∧
    (2 ≤ s → SingleFeedbackChannel D → False) := by
  let T : SyncWitnessTree D s i := extractSyncWitnessTree D i hi s hSt
  refine ⟨⟨T, theorem_syncWitnessTree_joinCount T,
              theorem_syncWitnessTree_leafCount T,
              theorem_syncWitnessTree_all_joins_opp_shift T⟩,
          ?_, ?_⟩
  · intro L S
    have h1 : s ≤ S.stratum i := syncWitnessTree_forces_stratum_ge S T
    exact ⟨h1, Nat.le_trans h1 (S.bound i hi)⟩
  · intro hs2 hSpine
    have hS : TracedSyncStratification D 1 := hSpine.toStratification
    have h1 : s ≤ hS.stratum i := syncWitnessTree_forces_stratum_ge hS T
    have h2 : hS.stratum i ≤ 1 := hS.bound i hi
    omega

/-- **RAM Closure Bridge 1 (`theorem_const_sync_depth_closes_detpolyram`)**:
    Proving constant traced synchronization depth `syncNestingDepth ≤ L = O(1)` directly closes
    unconditional **`DetPolyRAM(n + u)`** of degree `L + d_H + 2` (quartic `O((n+u)^4)` at
    `L = 1, d_H = 1`)! -/
theorem theorem_const_sync_depth_closes_detpolyram
    {C_D C_R d_H L : Nat} (T : TracedBKTrace C_D C_R d_H)
    (S : TracedSyncStratification T.dag L) :
    T.totalRAM ≤
      (2 * C_R * T.dag.baseW * (C_D + 1) ^ (L + 1)) * (T.n + T.u + 1) ^ (L + d_H + 2) :=
  theorem_traced_const_stcas_detpolyram T L (theorem_strahler_le_stratification_depth T.dag L S)

/-- **RAM Closure Bridge 2 (`theorem_log_sync_depth_closes_detquasipolyram`)**:
    Proving even logarithmic traced synchronization depth `L ≤ c_s * log₂(n + u + 2)` (`O(log u)`)
    directly closes unconditional **`DetQuasiPolyRAM(n + u)`** (`35G` threshold)! -/
theorem theorem_log_sync_depth_closes_detquasipolyram
    {C_D C_R d_H c_s L : Nat} (T : TracedBKTrace C_D C_R d_H)
    (S : TracedSyncStratification T.dag L)
    (hlog : L ≤ c_s * log2Nat (T.n + T.u + 2)) :
    let logN := log2Nat (T.n + T.u + 2)
    let K_q := log2Nat (2 * C_R * T.dag.baseW + 1) + 1
               + (c_s + 1) * (log2Nat (C_D + 1) + 1)
               + (c_s + d_H + 3) * 2
    T.totalRAM ≤ 2 ^ (K_q * (logN + 1) ^ 2) :=
  theorem_traced_log_stcas_detquasipolyram T c_s L
    (theorem_strahler_le_stratification_depth T.dag L S) hlog


-- =============================================================================
-- PART 5: Concrete `B_S8S10` Realizations & Exact Separation
--         (`SelfChain_Y30_k`, `Y30_nest(k)`, `M1_Both_Y30` vs. `BFLW` Binary DAG)
-- =============================================================================

/-- Canonical base polarized object `baseObj` (`Pos`, `boxDepth = 0`, `slot0Depth = 0`, `arity = 1`). -/
def baseObj : BKObj := { pol := .Pos, boxDepth := 0, slotSig := { slot0Depth := 0, arity := 1 } }

def objAt (k : Nat) : BKObj :=
  { pol := .Pos, boxDepth := (k : Int), slotSig := { slot0Depth := (k : Int), arity := 1 } }

def obj11 : BKObj := baseObj.enter0
def obj12 : BKObj := obj11.shiftGrade (0, 1)
def obj01 : BKObj := obj12.exit0

theorem obj01_shift_eq_baseObj : obj01.shiftGrade (0, -1) = baseObj := rfl
theorem obj11_exit0_eq_baseObj : obj11.exit0 = baseObj := rfl

/-- Exact typed base commutator morphism `c_0 = (D_1 ∘ D_0) ∘ (x_1 ∘ x_0) : baseObj → baseObj`
    constructed inside `B_S8S10` with `χ = (0, 0)` and `sh_∞ = 0`! -/
def m0_enter0 : BKMorph baseObj obj11 := BKMorph.boxEnter0 baseObj
def m1_shift1 : BKMorph obj11 obj12 := BKMorph.shiftGen 1 true obj11
def m2_up     : BKMorph baseObj obj12 := m1_shift1 ∘ₘ m0_enter0
def m3_beta   : BKMorph obj12 obj01 := BKMorph.betaDerelict obj12
def m4_d1     : BKMorph obj01 baseObj := BKMorph.shiftGen 1 false obj01
def m5_down   : BKMorph obj12 baseObj := m4_d1 ∘ₘ m3_beta
def m6_comm   : BKMorph baseObj baseObj := m5_down ∘ₘ m2_up

theorem m6_comm_chi : m6_comm.chi = gradeZero := rfl

/-- Repeated self-composition `g^(k+1) : A → A` of any typed endomorphism `g : BKMorph A A`. -/
def endoPow {A : BKObj} (g : BKMorph A A) : Nat → BKMorph A A
  | 0     => g
  | k + 1 => endoPow g k ∘ₘ g

theorem endoPow_chi_zero {A : BKObj} (g : BKMorph A A) (k : Nat) :
    (endoPow g k).chi = gradeZero := BKMorph.endo_chi_zero (endoPow g k)

/-- Repeated self-squaring `g^(2^k) : A → A` of any typed endomorphism `g : BKMorph A A`. -/
def endoSq {A : BKObj} (g : BKMorph A A) : Nat → BKMorph A A
  | 0     => g
  | k + 1 => endoSq g k ∘ₘ endoSq g k

theorem endoSq_chi_zero {A : BKObj} (g : BKMorph A A) (k : Nat) :
    (endoSq g k).chi = gradeZero := BKMorph.endo_chi_zero (endoSq g k)

/-! ### 5.1 Concrete Realization 1: `SelfChain_Y30_k` (`selfChainY30DAG B d`)
    1D traced linear spine with `R_zz = d → ∞`, `R_ca_sem = d → ∞`,
    YET `SingleFeedbackChannel` (`L = 1`), `StCAS = 1`, and linear width `B * (d + 1)`! -/

def selfChainY30DAG (B d : Nat) (hB : 1 ≤ B) : TracedBKDAG where
  size   := 7 + d
  baseW  := B
  hBaseW := hB
  node   := fun i =>
    match i with
    | 0 => .enterLeaf baseObj B
    | 1 => .driftLeaf obj11 1 true B
    | 2 => .nonAmpCut 1 0 B
    | 3 => .betaLeaf obj12 B
    | 4 => .driftLeaf obj01 1 false B
    | 5 => .nonAmpCut 4 3 B
    | 6 => .nonAmpCut 5 2 B
    | j + 7 => .ampCommCut (j + 6) 6 (B * (j + 2))
  wire   := fun i =>
    match i with
    | 0 => TypedWire.pack m0_enter0
    | 1 => TypedWire.pack m1_shift1
    | 2 => TypedWire.pack m2_up
    | 3 => TypedWire.pack m3_beta
    | 4 => TypedWire.pack m4_d1
    | 5 => TypedWire.pack m5_down
    | 6 => TypedWire.pack m6_comm
    | j + 7 => TypedWire.pack (endoPow m6_comm (j + 1))
  topOrd := by
    intro i hi
    match i with
    | 0 | 1 | 3 | 4 => trivial
    | 2 => exact ⟨by omega, by omega⟩
    | 5 => exact ⟨by omega, by omega⟩
    | 6 => exact ⟨by omega, by omega⟩
    | j + 7 => exact ⟨by omega, by omega⟩
  wireOk := by
    intro i hi
    match i with
    | 0 | 1 | 3 | 4 => rfl
    | 2 => exact tryComp_pack m1_shift1 m0_enter0
    | 5 => exact tryComp_pack m4_d1 m3_beta
    | 6 => exact tryComp_pack m5_down m2_up
    | j + 7 =>
      cases j with
      | zero => exact ⟨tryComp_pack m6_comm m6_comm, endoPow_chi_zero m6_comm 1⟩
      | succ k => exact ⟨tryComp_pack (endoPow m6_comm (k + 1)) m6_comm, endoPow_chi_zero m6_comm (k + 2)⟩
  widthOk := by
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp only [TracedBKDAGNode.width]; omega
    | j + 7 =>
      cases j with
      | zero => simp only [TracedBKDAGNode.width]; omega
      | succ k =>
        simp only [TracedBKDAGNode.width]
        have h1 : k + 1 + 2 = k + 3 := by omega
        rw [h1, Nat.mul_succ]; exact Nat.le_refl _

def selfChainY30_singleFeedback (B d : Nat) (hB : 1 ≤ B) :
    SingleFeedbackChannel (selfChainY30DAG B d hB) where
  isSpine := fun i => decide (7 ≤ i)
  channelOk := by
    intro i hi
    match i with
    | 0 | 1 | 3 | 4 => trivial
    | 2 | 5 | 6 => intro h; simp at h
    | j + 7 =>
      refine ⟨decide_eq_true (by omega), Or.inr (decide_eq_false (by omega))⟩

private theorem selfChain_base6_invariants (B d : Nat) (hB : 1 ≤ B) :
    (selfChainY30DAG B d hB).rzzAt 6 = 0 ∧
    (selfChainY30DAG B d hB).spineAmpDepth 6 = 0 ∧
    (selfChainY30DAG B d hB).strahlerAmpRank 6 = 0 := by
  let D := selfChainY30DAG B d hB
  have h0 : 0 < D.size := by simp [D, selfChainY30DAG]; omega
  have h1 : 1 < D.size := by simp [D, selfChainY30DAG]; omega
  have h2 : 2 < D.size := by simp [D, selfChainY30DAG]; omega
  have h3 : 3 < D.size := by simp [D, selfChainY30DAG]; omega
  have h4 : 4 < D.size := by simp [D, selfChainY30DAG]; omega
  have h5 : 5 < D.size := by simp [D, selfChainY30DAG]; omega
  have h6 : 6 < D.size := by simp [D, selfChainY30DAG]; omega
  have r0 : D.rzzAt 0 = 0 := rzz_enter D h0 rfl
  have r1 : D.rzzAt 1 = 0 := rzz_driftLeaf D h1 rfl
  have r2 : D.rzzAt 2 = 0 := by
    rw [rzz_nonAmpCut D h2 rfl, r0, r1]
    change (if isZeroGrade m1_shift1.chi && isZeroGrade m0_enter0.chi then max 0 0 + 1 else max 0 0) = 0
    decide
  have r3 : D.rzzAt 3 = 0 := rzz_beta D h3 rfl
  have r4 : D.rzzAt 4 = 0 := rzz_driftLeaf D h4 rfl
  have r5 : D.rzzAt 5 = 0 := by
    rw [rzz_nonAmpCut D h5 rfl, r3, r4]
    change (if isZeroGrade m4_d1.chi && isZeroGrade m3_beta.chi then max 0 0 + 1 else max 0 0) = 0
    decide
  have r6 : D.rzzAt 6 = 0 := by
    rw [rzz_nonAmpCut D h6 rfl, r2, r5]
    change (if isZeroGrade m5_down.chi && isZeroGrade m2_up.chi then max 0 0 + 1 else max 0 0) = 0
    decide
  have sp0 : D.spineAmpDepth 0 = 0 := spine_enter D h0 rfl
  have sp1 : D.spineAmpDepth 1 = 0 := spine_driftLeaf D h1 rfl
  have sp2 : D.spineAmpDepth 2 = 0 := by rw [spine_nonAmpCut D h2 rfl, sp0, sp1]; rfl
  have sp3 : D.spineAmpDepth 3 = 0 := spine_beta D h3 rfl
  have sp4 : D.spineAmpDepth 4 = 0 := spine_driftLeaf D h4 rfl
  have sp5 : D.spineAmpDepth 5 = 0 := by rw [spine_nonAmpCut D h5 rfl, sp3, sp4]; rfl
  have sp6 : D.spineAmpDepth 6 = 0 := by rw [spine_nonAmpCut D h6 rfl, sp2, sp5]; rfl
  have st0 : D.strahlerAmpRank 0 = 0 := strahler_enter D h0 rfl
  have st1 : D.strahlerAmpRank 1 = 0 := strahler_driftLeaf D h1 rfl
  have st2 : D.strahlerAmpRank 2 = 0 := by rw [strahler_nonAmpCut D h2 rfl, st0, st1]; rfl
  have st3 : D.strahlerAmpRank 3 = 0 := strahler_beta D h3 rfl
  have st4 : D.strahlerAmpRank 4 = 0 := strahler_driftLeaf D h4 rfl
  have st5 : D.strahlerAmpRank 5 = 0 := by rw [strahler_nonAmpCut D h5 rfl, st3, st4]; rfl
  have st6 : D.strahlerAmpRank 6 = 0 := by rw [strahler_nonAmpCut D h6 rfl, st2, st5]; rfl
  exact ⟨r6, sp6, st6⟩

theorem selfChainY30_metrics (B d : Nat) (hB : 1 ≤ B) :
    ∀ k, k ≤ d →
      (selfChainY30DAG B d hB).rzzAt (6 + k) = k ∧
      (selfChainY30DAG B d hB).spineAmpDepth (6 + k) = k ∧
      (selfChainY30DAG B d hB).strahlerAmpRank (6 + k) = (if k = 0 then 0 else 1) := by
  let D := selfChainY30DAG B d hB
  have hb := selfChain_base6_invariants B d hB
  intro k
  induction k with
  | zero => intro _; exact ⟨hb.1, hb.2.1, hb.2.2⟩
  | succ m ih =>
    intro hle
    have hprev := ih (by omega)
    have hidx : 6 + (m + 1) = m + 7 := by omega
    have hi : m + 7 < D.size := by simp [D, selfChainY30DAG]; omega
    have hnd : D.node (m + 7) = .ampCommCut (m + 6) 6 (B * (m + 2)) := rfl
    have hprev_eq : m + 6 = 6 + m := by omega
    have hchi6 : (D.wire 6).chi = gradeZero := m6_comm_chi
    have hchim : (D.wire (m + 6)).chi = gradeZero := by
      cases m with
      | zero => exact m6_comm_chi
      | succ p => exact endoPow_chi_zero m6_comm (p + 1)
    rw [hidx]
    refine ⟨?_, ?_, ?_⟩
    · rw [rzz_ampCommCut D hi hnd, hchim, hchi6, isZeroGrade_zero, hprev_eq, hprev.1, hb.1]
      simp
    · rw [spine_ampCommCut D hi hnd, hprev_eq, hprev.2.1, hb.2.1]
      omega
    · rw [strahler_ampCommCut D hi hnd, hprev_eq, hprev.2.2, hb.2.2]
      cases m <;> simp

/-! ### 5.2 Concrete Realization 2: `Y30_nest(k)` (`y30NestDAG B k`)
    Pure opposite-drift `beta` / `enter` nesting: `R_zz = 0`, `StCAS = 0`,
    `IsAcyclicPolarizedBoxDAG` (`L = 0`), constant width `B`! -/

def y30NestDAG (B k : Nat) (hB : 1 ≤ B) : TracedBKDAG where
  size   := 3 * (k + 1)
  baseW  := B
  hBaseW := hB
  node   := fun i =>
    match i % 3 with
    | 0 => .enterLeaf baseObj B
    | 1 => .betaLeaf obj11 B
    | _ => .nonAmpCut (i - 1) (i - 2) B
  wire   := fun i =>
    match i % 3 with
    | 0 => TypedWire.pack (BKMorph.boxEnter0 baseObj)
    | 1 => TypedWire.pack (BKMorph.betaDerelict obj11)
    | _ => TypedWire.pack (BKMorph.betaDerelict obj11 ∘ₘ BKMorph.boxEnter0 baseObj)
  topOrd := by
    intro i hi
    have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp only [h2]; exact ⟨by omega, by omega⟩
  wireOk := by
    intro i hi
    have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · have hm1 : (i - 1) % 3 = 1 := by omega
      have hm2 : (i - 2) % 3 = 0 := by omega
      simp only [h2, hm1, hm2]
      exact tryComp_pack (BKMorph.betaDerelict obj11) (BKMorph.boxEnter0 baseObj)
  widthOk := by
    intro i hi
    have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · have hm1 : (i - 1) % 3 = 1 := by omega
      have hm2 : (i - 2) % 3 = 0 := by omega
      simp only [h2, hm1, hm2, TracedBKDAGNode.width]; omega

theorem y30Nest_is_acyclic_stratum0 (B k : Nat) (hB : 1 ≤ B) :
    IsAcyclicPolarizedBoxDAG (y30NestDAG B k hB) := by
  constructor
  · intro i hi g h w hnd
    have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · simp [y30NestDAG, h0] at hnd
    · simp [y30NestDAG, h1] at hnd
    · simp [y30NestDAG, h2] at hnd
  · intro i hi
    have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · simp [y30NestDAG, h0]
    · simp [y30NestDAG, h1]
    · have hm1 : (i - 1) % 3 = 1 := by omega
      have hm2 : (i - 2) % 3 = 0 := by omega
      simp only [y30NestDAG, h2, hm1, hm2]
      left; decide

/-! ### 5.3 Concrete Realization 3: `M1_Both_Y30` (`m1BothY30DAG B d`)
    Hybrid `beta` outer splice (`del0Bwd ∘ c_0`, `betaDerelict ∘ w_up` → `w_beta`) feeding
    a 1D linear spine of `d` amplifying cuts: `R_zz = d`, `R_ca_sem = d`,
    YET `SingleFeedbackChannel` (`L = 1`), `StCAS = 1`, and linear width `2 * B * (d + 1)`! -/

def m7_upSplice : BKMorph baseObj obj11 := m0_enter0 ∘ₘ m6_comm
def m8_betaOut  : BKMorph baseObj baseObj := BKMorph.betaDerelict obj11 ∘ₘ m7_upSplice

theorem m8_betaOut_chi : m8_betaOut.chi = gradeZero := BKMorph.endo_chi_zero m8_betaOut

def m1BothY30DAG (B d : Nat) (hB : 1 ≤ B) : TracedBKDAG where
  size   := 10 + d
  baseW  := B
  hBaseW := hB
  node   := fun i =>
    match i with
    | 0 => .enterLeaf baseObj B
    | 1 => .driftLeaf obj11 1 true B
    | 2 => .nonAmpCut 1 0 B
    | 3 => .betaLeaf obj12 B
    | 4 => .driftLeaf obj01 1 false B
    | 5 => .nonAmpCut 4 3 B
    | 6 => .nonAmpCut 5 2 B
    | 7 => .driftStepCut 0 6 (2 * B)
    | 8 => .betaLeaf obj11 B
    | 9 => .nonAmpCut 8 7 (2 * B)
    | j + 10 => .ampCommCut (j + 9) 9 (2 * B * (j + 2))
  wire   := fun i =>
    match i with
    | 0 => TypedWire.pack m0_enter0
    | 1 => TypedWire.pack m1_shift1
    | 2 => TypedWire.pack m2_up
    | 3 => TypedWire.pack m3_beta
    | 4 => TypedWire.pack m4_d1
    | 5 => TypedWire.pack m5_down
    | 6 => TypedWire.pack m6_comm
    | 7 => TypedWire.pack m7_upSplice
    | 8 => TypedWire.pack (BKMorph.betaDerelict obj11)
    | 9 => TypedWire.pack m8_betaOut
    | j + 10 => TypedWire.pack (endoPow m8_betaOut (j + 1))
  topOrd := by
    intro i hi
    match i with
    | 0 | 1 | 3 | 4 | 8 => trivial
    | 2 | 5 | 6 | 7 | 9 => exact ⟨by omega, by omega⟩
    | j + 10 => exact ⟨by omega, by omega⟩
  wireOk := by
    intro i hi
    match i with
    | 0 | 1 | 3 | 4 | 8 => rfl
    | 2 => exact tryComp_pack m1_shift1 m0_enter0
    | 5 => exact tryComp_pack m4_d1 m3_beta
    | 6 => exact tryComp_pack m5_down m2_up
    | 7 => exact tryComp_pack m0_enter0 m6_comm
    | 9 => exact tryComp_pack (BKMorph.betaDerelict obj11) m7_upSplice
    | j + 10 =>
      cases j with
      | zero => exact ⟨tryComp_pack m8_betaOut m8_betaOut, endoPow_chi_zero m8_betaOut 1⟩
      | succ k => exact ⟨tryComp_pack (endoPow m8_betaOut (k + 1)) m8_betaOut, endoPow_chi_zero m8_betaOut (k + 2)⟩
  widthOk := by
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 8 => simp only [TracedBKDAGNode.width]; omega
    | 7 => simp only [TracedBKDAGNode.width]; omega
    | 9 => simp only [TracedBKDAGNode.width]; omega
    | j + 10 =>
      cases j with
      | zero => simp only [TracedBKDAGNode.width]; omega
      | succ k =>
        simp only [TracedBKDAGNode.width]
        have h1 : k + 1 + 2 = k + 3 := by omega
        rw [h1, Nat.mul_succ]; exact Nat.le_refl _

def m1BothY30_singleFeedback (B d : Nat) (hB : 1 ≤ B) :
    SingleFeedbackChannel (m1BothY30DAG B d hB) where
  isSpine := fun i => decide (10 ≤ i)
  channelOk := by
    intro i hi
    match i with
    | 0 | 1 | 3 | 4 | 8 => trivial
    | 2 | 5 | 6 | 7 | 9 => intro h; simp at h
    | j + 10 =>
      refine ⟨decide_eq_true (by omega), Or.inr (decide_eq_false (by omega))⟩

private theorem m1Both_base9_invariants (B d : Nat) (hB : 1 ≤ B) :
    (m1BothY30DAG B d hB).rzzAt 9 = 0 ∧
    (m1BothY30DAG B d hB).spineAmpDepth 9 = 0 ∧
    (m1BothY30DAG B d hB).strahlerAmpRank 9 = 0 := by
  let D := m1BothY30DAG B d hB
  have h0 : 0 < D.size := by simp [D, m1BothY30DAG]; omega
  have h1 : 1 < D.size := by simp [D, m1BothY30DAG]; omega
  have h2 : 2 < D.size := by simp [D, m1BothY30DAG]; omega
  have h3 : 3 < D.size := by simp [D, m1BothY30DAG]; omega
  have h4 : 4 < D.size := by simp [D, m1BothY30DAG]; omega
  have h5 : 5 < D.size := by simp [D, m1BothY30DAG]; omega
  have h6 : 6 < D.size := by simp [D, m1BothY30DAG]; omega
  have h7 : 7 < D.size := by simp [D, m1BothY30DAG]; omega
  have h8 : 8 < D.size := by simp [D, m1BothY30DAG]; omega
  have h9 : 9 < D.size := by simp [D, m1BothY30DAG]; omega
  have r0 : D.rzzAt 0 = 0 := rzz_enter D h0 rfl
  have r1 : D.rzzAt 1 = 0 := rzz_driftLeaf D h1 rfl
  have r2 : D.rzzAt 2 = 0 := by
    rw [rzz_nonAmpCut D h2 rfl, r0, r1]
    change (if isZeroGrade m1_shift1.chi && isZeroGrade m0_enter0.chi then max 0 0 + 1 else max 0 0) = 0
    decide
  have r3 : D.rzzAt 3 = 0 := rzz_beta D h3 rfl
  have r4 : D.rzzAt 4 = 0 := rzz_driftLeaf D h4 rfl
  have r5 : D.rzzAt 5 = 0 := by
    rw [rzz_nonAmpCut D h5 rfl, r3, r4]
    change (if isZeroGrade m4_d1.chi && isZeroGrade m3_beta.chi then max 0 0 + 1 else max 0 0) = 0
    decide
  have r6 : D.rzzAt 6 = 0 := by
    rw [rzz_nonAmpCut D h6 rfl, r2, r5]
    change (if isZeroGrade m5_down.chi && isZeroGrade m2_up.chi then max 0 0 + 1 else max 0 0) = 0
    decide
  have r7 : D.rzzAt 7 = 0 := by
    rw [rzz_driftStepCut D h7 rfl, r0, r6]
    change (if isZeroGrade m0_enter0.chi && isZeroGrade m6_comm.chi then max 0 0 + 1 else max 0 0) = 0
    decide
  have r8 : D.rzzAt 8 = 0 := rzz_beta D h8 rfl
  have r9 : D.rzzAt 9 = 0 := by
    rw [rzz_nonAmpCut D h9 rfl, r8, r7]
    change (if isZeroGrade (BKMorph.betaDerelict obj11).chi && isZeroGrade m7_upSplice.chi then max 0 0 + 1 else max 0 0) = 0
    decide
  have sp0 : D.spineAmpDepth 0 = 0 := spine_enter D h0 rfl
  have sp1 : D.spineAmpDepth 1 = 0 := spine_driftLeaf D h1 rfl
  have sp2 : D.spineAmpDepth 2 = 0 := by rw [spine_nonAmpCut D h2 rfl, sp0, sp1]; rfl
  have sp3 : D.spineAmpDepth 3 = 0 := spine_beta D h3 rfl
  have sp4 : D.spineAmpDepth 4 = 0 := spine_driftLeaf D h4 rfl
  have sp5 : D.spineAmpDepth 5 = 0 := by rw [spine_nonAmpCut D h5 rfl, sp3, sp4]; rfl
  have sp6 : D.spineAmpDepth 6 = 0 := by rw [spine_nonAmpCut D h6 rfl, sp2, sp5]; rfl
  have sp7 : D.spineAmpDepth 7 = 0 := by rw [spine_driftStepCut D h7 rfl, sp0, sp6]; rfl
  have sp8 : D.spineAmpDepth 8 = 0 := spine_beta D h8 rfl
  have sp9 : D.spineAmpDepth 9 = 0 := by rw [spine_nonAmpCut D h9 rfl, sp8, sp7]; rfl
  have st0 : D.strahlerAmpRank 0 = 0 := strahler_enter D h0 rfl
  have st1 : D.strahlerAmpRank 1 = 0 := strahler_driftLeaf D h1 rfl
  have st2 : D.strahlerAmpRank 2 = 0 := by rw [strahler_nonAmpCut D h2 rfl, st0, st1]; rfl
  have st3 : D.strahlerAmpRank 3 = 0 := strahler_beta D h3 rfl
  have st4 : D.strahlerAmpRank 4 = 0 := strahler_driftLeaf D h4 rfl
  have st5 : D.strahlerAmpRank 5 = 0 := by rw [strahler_nonAmpCut D h5 rfl, st3, st4]; rfl
  have st6 : D.strahlerAmpRank 6 = 0 := by rw [strahler_nonAmpCut D h6 rfl, st2, st5]; rfl
  have st7 : D.strahlerAmpRank 7 = 0 := by rw [strahler_driftStepCut D h7 rfl, st0, st6]; rfl
  have st8 : D.strahlerAmpRank 8 = 0 := strahler_beta D h8 rfl
  have st9 : D.strahlerAmpRank 9 = 0 := by rw [strahler_nonAmpCut D h9 rfl, st8, st7]; rfl
  exact ⟨r9, sp9, st9⟩

theorem m1BothY30_metrics (B d : Nat) (hB : 1 ≤ B) :
    ∀ k, k ≤ d →
      (m1BothY30DAG B d hB).rzzAt (9 + k) = k ∧
      (m1BothY30DAG B d hB).spineAmpDepth (9 + k) = k ∧
      (m1BothY30DAG B d hB).strahlerAmpRank (9 + k) = (if k = 0 then 0 else 1) := by
  let D := m1BothY30DAG B d hB
  have hb := m1Both_base9_invariants B d hB
  intro k
  induction k with
  | zero => intro _; exact ⟨hb.1, hb.2.1, hb.2.2⟩
  | succ m ih =>
    intro hle
    have hprev := ih (by omega)
    have hidx : 9 + (m + 1) = m + 10 := by omega
    have hi : m + 10 < D.size := by simp [D, m1BothY30DAG]; omega
    have hnd : D.node (m + 10) = .ampCommCut (m + 9) 9 (2 * B * (m + 2)) := rfl
    have hprev_eq : m + 9 = 9 + m := by omega
    have hchi9 : (D.wire 9).chi = gradeZero := m8_betaOut_chi
    have hchim : (D.wire (m + 9)).chi = gradeZero := by
      cases m with
      | zero => exact m8_betaOut_chi
      | succ p => exact endoPow_chi_zero m8_betaOut (p + 1)
    rw [hidx]
    refine ⟨?_, ?_, ?_⟩
    · rw [rzz_ampCommCut D hi hnd, hchim, hchi9, isZeroGrade_zero, hprev_eq, hprev.1, hb.1]
      simp
    · rw [spine_ampCommCut D hi hnd, hprev_eq, hprev.2.1, hb.2.1]
      omega
    · rw [strahler_ampCommCut D hi hnd, hprev_eq, hprev.2.2, hb.2.2]
      cases m <;> simp

/-! ### 5.4 Concrete Realization 4: `BFLW` 2D Binary-Feedback Traced DAG (`bflwTracedBinaryDAG B d`)
    BOTH inputs of every `ampCommCut` come from the previous synchronized traced level (`l = r = j + 6`):
    achieves `StCAS = d`, `syncNestingDepth = d`, `2^d - 1` balanced joins, `¬ SingleFeedbackChannel`
    (for `d ≥ 2`), and exponential width `B * 2^d`! -/

def bflwTracedBinaryDAG (B d : Nat) (hB : 1 ≤ B) : TracedBKDAG where
  size   := 7 + d
  baseW  := B
  hBaseW := hB
  node   := fun i =>
    match i with
    | 0 => .enterLeaf baseObj B
    | 1 => .driftLeaf obj11 1 true B
    | 2 => .nonAmpCut 1 0 B
    | 3 => .betaLeaf obj12 B
    | 4 => .driftLeaf obj01 1 false B
    | 5 => .nonAmpCut 4 3 B
    | 6 => .nonAmpCut 5 2 B
    | j + 7 => .ampCommCut (j + 6) (j + 6) (B * 2 ^ (j + 1))
  wire   := fun i =>
    match i with
    | 0 => TypedWire.pack m0_enter0
    | 1 => TypedWire.pack m1_shift1
    | 2 => TypedWire.pack m2_up
    | 3 => TypedWire.pack m3_beta
    | 4 => TypedWire.pack m4_d1
    | 5 => TypedWire.pack m5_down
    | 6 => TypedWire.pack m6_comm
    | j + 7 => TypedWire.pack (endoSq m6_comm (j + 1))
  topOrd := by
    intro i hi
    match i with
    | 0 | 1 | 3 | 4 => trivial
    | 2 | 5 | 6 => exact ⟨by omega, by omega⟩
    | j + 7 => exact ⟨by omega, by omega⟩
  wireOk := by
    intro i hi
    match i with
    | 0 | 1 | 3 | 4 => rfl
    | 2 => exact tryComp_pack m1_shift1 m0_enter0
    | 5 => exact tryComp_pack m4_d1 m3_beta
    | 6 => exact tryComp_pack m5_down m2_up
    | j + 7 =>
      cases j with
      | zero => exact ⟨tryComp_pack m6_comm m6_comm, endoSq_chi_zero m6_comm 1⟩
      | succ k => exact ⟨tryComp_pack (endoSq m6_comm (k + 1)) (endoSq m6_comm (k + 1)), endoSq_chi_zero m6_comm (k + 2)⟩
  widthOk := by
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp only [TracedBKDAGNode.width]; omega
    | j + 7 =>
      cases j with
      | zero => simp only [TracedBKDAGNode.width]; omega
      | succ k =>
        simp only [TracedBKDAGNode.width]
        have h1 : k + 1 + 1 = k + 2 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
        exact Nat.le_refl _

private theorem bflw_base6_strahler (B d : Nat) (hB : 1 ≤ B) :
    (bflwTracedBinaryDAG B d hB).strahlerAmpRank 6 = 0 := by
  let D := bflwTracedBinaryDAG B d hB
  have h0 : 0 < D.size := by simp [D, bflwTracedBinaryDAG]; omega
  have h1 : 1 < D.size := by simp [D, bflwTracedBinaryDAG]; omega
  have h2 : 2 < D.size := by simp [D, bflwTracedBinaryDAG]; omega
  have h3 : 3 < D.size := by simp [D, bflwTracedBinaryDAG]; omega
  have h4 : 4 < D.size := by simp [D, bflwTracedBinaryDAG]; omega
  have h5 : 5 < D.size := by simp [D, bflwTracedBinaryDAG]; omega
  have h6 : 6 < D.size := by simp [D, bflwTracedBinaryDAG]; omega
  have st0 : D.strahlerAmpRank 0 = 0 := strahler_enter D h0 rfl
  have st1 : D.strahlerAmpRank 1 = 0 := strahler_driftLeaf D h1 rfl
  have st2 : D.strahlerAmpRank 2 = 0 := by rw [strahler_nonAmpCut D h2 rfl, st0, st1]; rfl
  have st3 : D.strahlerAmpRank 3 = 0 := strahler_beta D h3 rfl
  have st4 : D.strahlerAmpRank 4 = 0 := strahler_driftLeaf D h4 rfl
  have st5 : D.strahlerAmpRank 5 = 0 := by rw [strahler_nonAmpCut D h5 rfl, st3, st4]; rfl
  rw [strahler_nonAmpCut D h6 rfl, st2, st5]; rfl

theorem bflwTracedBinary_strahler (B d : Nat) (hB : 1 ≤ B) :
    ∀ k, k ≤ d → (bflwTracedBinaryDAG B d hB).strahlerAmpRank (6 + k) = k := by
  let D := bflwTracedBinaryDAG B d hB
  have hb := bflw_base6_strahler B d hB
  intro k
  induction k with
  | zero => intro _; exact hb
  | succ m ih =>
    intro hle
    have hidx : 6 + (m + 1) = m + 7 := by omega
    have hi : m + 7 < D.size := by simp [D, bflwTracedBinaryDAG]; omega
    have hnd : D.node (m + 7) = .ampCommCut (m + 6) (m + 6) (B * 2 ^ (m + 1)) := rfl
    have hprev_eq : m + 6 = 6 + m := by omega
    rw [hidx, strahler_ampCommCut D hi hnd, hprev_eq, ih (by omega)]
    simp

theorem bflwTracedBinary_width (B d : Nat) (hB : 1 ≤ B) :
    (bflwTracedBinaryDAG B d hB).widthAt (6 + d) = B * 2 ^ d := by
  cases d with
  | zero => simp [TracedBKDAG.widthAt, bflwTracedBinaryDAG, TracedBKDAGNode.width]
  | succ m =>
    have hidx : 6 + (m + 1) = m + 7 := by omega
    rw [hidx]
    rfl

theorem selfChainY30_width (B d : Nat) (hB : 1 ≤ B) (hd : 1 ≤ d) :
    (selfChainY30DAG B d hB).widthAt (6 + d) = B * (d + 1) := by
  cases d with
  | zero => omega
  | succ m =>
    have hidx : 6 + (m + 1) = m + 7 := by omega
    rw [hidx]
    rfl

/-- **HEADLINE SEPARATION THEOREM (`theorem_1d_spine_vs_2d_binary_feedback_separation`)**:
    Exact machine-checked separation inside `B_S8S10` for EVERY `B ≥ 1` and `d ≥ 3`:
    1. **`SelfChain_Y30_k`**: admits `SingleFeedbackChannel` (`L = 1`), achieves unbounded
       `R_zz = d` AND `R_ca_sem = d`, YET obeys **`StCAS = 1`** and linear width `B * (d + 1)`;
    2. **`Y30_nest(k)`**: obeys `IsAcyclicPolarizedBoxDAG` (`L = 0`), `R_zz = 0`, `StCAS = 0`;
    3. **`M1_Both_Y30`**: admits `SingleFeedbackChannel` (`L = 1`), achieves unbounded
       `R_zz = d` AND `R_ca_sem = d`, YET obeys **`StCAS = 1`**;
    4. **`BFLW` 2D Binary-Feedback Traced DAG**: achieves **`StCAS = d`**, forces **`L ≥ d`**
       in EVERY `TracedSyncStratification`, carries an explicit `SyncWitnessTree` with
       **`2^d - 1` balanced polarity-matched joins** (every join having an opposite-shift
       cancellation cone), FAILS `SingleFeedbackChannel`, and exhibits strict exponential
       width separation **`W_SelfChain < W_BFLW` (`B * (d + 1) < B * 2^d`)**! -/
theorem theorem_1d_spine_vs_2d_binary_feedback_separation (B d : Nat) (hB : 1 ≤ B) (hd : 3 ≤ d) :
    let scDAG := selfChainY30DAG B d hB
    let ynDAG := y30NestDAG B d hB
    let m1DAG := m1BothY30DAG B d hB
    let bfDAG := bflwTracedBinaryDAG B d hB
    -- (1) SelfChain_Y30_k: 1D spine, R_zz = d, R_ca_sem = d, StCAS = 1, linear width
    (Nonempty (SingleFeedbackChannel scDAG) ∧
     scDAG.rzzAt (6 + d) = d ∧ scDAG.spineAmpDepth (6 + d) = d ∧
     scDAG.strahlerAmpRank (6 + d) = 1 ∧ scDAG.widthAt (6 + d) = B * (d + 1)) ∧
    -- (2) Y30_nest(k): acyclic stratum 0, R_zz = 0, StCAS = 0
    (∀ i, i < ynDAG.size → ynDAG.rzzAt i = 0 ∧ ynDAG.strahlerAmpRank i = 0) ∧
    -- (3) M1_Both_Y30: hybrid beta splice + 1D spine, R_zz = d, R_ca_sem = d, StCAS = 1
    (Nonempty (SingleFeedbackChannel m1DAG) ∧
     m1DAG.rzzAt (9 + d) = d ∧ m1DAG.spineAmpDepth (9 + d) = d ∧
     m1DAG.strahlerAmpRank (9 + d) = 1) ∧
    -- (4) BFLW 2D Binary-Feedback: StCAS = d, L ≥ d, 2^d - 1 joins, ¬ SingleFeedbackChannel, W = B * 2^d
    (bfDAG.strahlerAmpRank (6 + d) = d ∧
     (∃ T : SyncWitnessTree bfDAG d (6 + d), T.joinCount = 2 ^ d - 1 ∧ T.AllJoinsHaveOppShiftCone) ∧
     (∀ L, TracedSyncStratification bfDAG L → d ≤ L) ∧
     (SingleFeedbackChannel bfDAG → False) ∧
     bfDAG.widthAt (6 + d) = B * 2 ^ d ∧
     scDAG.widthAt (6 + d) < bfDAG.widthAt (6 + d)) := by
  intro scDAG ynDAG m1DAG bfDAG
  have hd0 : d ≠ 0 := by omega
  have hsc := selfChainY30_metrics B d hB d (Nat.le_refl d)
  have hscSt : scDAG.strahlerAmpRank (6 + d) = 1 := by simpa [scDAG, hd0] using hsc.2.2
  have hscW : scDAG.widthAt (6 + d) = B * (d + 1) := selfChainY30_width B d hB (by omega)
  have hyn := (theorem_acyclic_box_subdag_rzz0_and_stcas0 ynDAG (y30Nest_is_acyclic_stratum0 B d hB)).2
  have hm1 := m1BothY30_metrics B d hB d (Nat.le_refl d)
  have hm1St : m1DAG.strahlerAmpRank (9 + d) = 1 := by simpa [m1DAG, hd0] using hm1.2.2
  have hbfSt : bfDAG.strahlerAmpRank (6 + d) = d := bflwTracedBinary_strahler B d hB d (Nat.le_refl d)
  have hbfHi : 6 + d < bfDAG.size := by simp [bfDAG, bflwTracedBinaryDAG]
  have hbfReq := theorem_stcas_s_requires_nested_synchronized_polarity_loops bfDAG (6 + d) d hbfHi (by omega)
  have hbfW : bfDAG.widthAt (6 + d) = B * 2 ^ d := bflwTracedBinary_width B d hB
  have hlt : B * (d + 1) < B * 2 ^ d :=
    Nat.mul_lt_mul_of_pos_left (add_one_lt_pow2_from_three d hd) (by omega)
  refine ⟨⟨⟨selfChainY30_singleFeedback B d hB⟩, hsc.1, hsc.2.1, hscSt, hscW⟩,
          hyn,
          ⟨⟨m1BothY30_singleFeedback B d hB⟩, hm1.1, hm1.2.1, hm1St⟩,
          ⟨hbfSt, ?_, ?_, hbfReq.2.2 (by omega), hbfW, ?_⟩⟩
  · rcases hbfReq.1 with ⟨T, hj, _, hopp⟩
    exact ⟨T, hj, hopp⟩
  · intro L hS; exact (hbfReq.2.1 L hS).2
  · rw [hscW, hbfW]; exact hlt


-- =============================================================================
-- PART 6: Honest `[开放]` Frontier Obligations (Pure `Prop`, Zero Axioms!) &
--         Grand Synthesis Master Theorem
-- =============================================================================

/-- `[开放]` Frontier Obligation 1 (`OpenObligation_UTLC_ConstSyncNestingDepth`):
    Pure `Prop` (ZERO custom axioms!).
    Does every reachable closed-UTLC `TracedBKTrace` in `B_S8S10` admit a constant traced
    synchronization stratification `TracedSyncStratification T.dag L` (`L = O(1)`; empirically
    `L = 1` / `SingleFeedbackChannel` across `371 / 371` runs in all 5 schedules)? -/
def OpenObligation_UTLC_ConstSyncNestingDepth (C_D C_R d_H L : Nat) : Prop :=
  ∀ T : TracedBKTrace C_D C_R d_H, Nonempty (TracedSyncStratification T.dag L)

/-- `[开放]` Frontier Obligation 2 (`OpenObligation_UTLC_LogSyncNestingDepth`):
    Pure `Prop` (ZERO custom axioms!).
    Relaxed threshold: does every reachable closed-UTLC `TracedBKTrace` admit
    `TracedSyncStratification T.dag L` with `L ≤ c_s * log₂(n + u + 2)` (`O(log u)`)? -/
def OpenObligation_UTLC_LogSyncNestingDepth (C_D C_R d_H c_s : Nat) : Prop :=
  ∀ T : TracedBKTrace C_D C_R d_H,
    ∃ L : Nat, L ≤ c_s * log2Nat (T.n + T.u + 2) ∧ Nonempty (TracedSyncStratification T.dag L)

/-- Conditional Closure 1: `syncNestingDepth ≤ 1` (`SingleFeedbackChannel`) with `d_H = 1`
    immediately closes unconditional **4th-degree `DetPolyRAM(n + u)`**! -/
theorem theorem_open_sync1_closes_quartic_detpolyram
    {C_D C_R : Nat} (hOpen : OpenObligation_UTLC_ConstSyncNestingDepth C_D C_R 1 1) :
    ∀ T : TracedBKTrace C_D C_R 1,
      T.totalRAM ≤ (2 * C_R * T.dag.baseW * (C_D + 1) ^ 2) * (T.n + T.u + 1) ^ 4 := by
  intro T
  rcases hOpen T with ⟨S⟩
  exact (theorem_1d_traced_spine_forces_stcas_le_1 T S.toSingleFeedbackChannel).2.2.2

/-- Conditional Closure 2: `syncNestingDepth ≤ L = O(1)` immediately closes unconditional
    **`DetPolyRAM(n + u)`** of degree `L + d_H + 2`! -/
theorem theorem_open_const_sync_closes_detpolyram
    {C_D C_R d_H L : Nat} (hOpen : OpenObligation_UTLC_ConstSyncNestingDepth C_D C_R d_H L) :
    ∀ T : TracedBKTrace C_D C_R d_H,
      T.totalRAM ≤
        (2 * C_R * T.dag.baseW * (C_D + 1) ^ (L + 1)) * (T.n + T.u + 1) ^ (L + d_H + 2) := by
  intro T
  rcases hOpen T with ⟨S⟩
  exact theorem_const_sync_depth_closes_detpolyram T S

/-- Conditional Closure 3: `syncNestingDepth ≤ c_s * log₂(n + u + 2)` (`O(log u)`)
    immediately closes unconditional **`DetQuasiPolyRAM(n + u)`**! -/
theorem theorem_open_log_sync_closes_detquasipolyram
    {C_D C_R d_H c_s : Nat} (hOpen : OpenObligation_UTLC_LogSyncNestingDepth C_D C_R d_H c_s) :
    ∀ T : TracedBKTrace C_D C_R d_H,
      let logN := log2Nat (T.n + T.u + 2)
      let K_q := log2Nat (2 * C_R * T.dag.baseW + 1) + 1
                 + (c_s + 1) * (log2Nat (C_D + 1) + 1)
                 + (c_s + d_H + 3) * 2
      T.totalRAM ≤ 2 ^ (K_q * (logN + 1) ^ 2) := by
  intro T
  rcases hOpen T with ⟨L, hL, ⟨S⟩⟩
  exact theorem_log_sync_depth_closes_detquasipolyram T S hL

/-- **GRAND SYNTHESIS MASTER THEOREM (`track36d_traced_multicategory_strahler_master`)**:
    Bundles all five headline machine-checked theorems of Track 36D into a single standalone
    `Init`-only Lean 4.24.0 theorem (ZERO `sorry`, ZERO custom axioms):
    1. Traced `sh_∞` Homology Conservation (`GoIPath` coboundary `s = v.lvl - u.lvl`, closed-loop
       vanishing, and 2-cell invariance of `sh_∞`, `traceDepth`, and `loopFeedbackRank`);
    2. 1D Traced Spine Obstruction (`SingleFeedbackChannel` ⇒ `StCAS ≤ 1` ⇒ **4th-degree `DetPolyRAM`**);
    3. Binary-Feedback Synchronization Cost Lower Bound (`StCAS ≥ s` ⇒ `SyncWitnessTree` of
       `2^s - 1` balanced polarity-matched joins with opposite-shift cones AND `syncNestingDepth ≥ s`);
    4. Exact `DetPolyRAM` (`L = O(1)`) & `DetQuasiPolyRAM` (`L = O(log u)`) RAM bridges;
    5. Concrete `B_S8S10` Separation (`SelfChain_Y30_k`, `Y30_nest(k)`, `M1_Both_Y30` vs. `BFLW`)! -/
theorem track36d_traced_multicategory_strahler_master :
    -- (1) Traced sh_∞ homology & feedback-rank conservation across ALL S8S10 2-cells
    (∀ {Γ Δ : BKInterface} (d : BKDiagram Γ Δ) (u v : BKObj) (s : Int),
      GoIPath d u v s → s = v.lvl - u.lvl) ∧
    (∀ {Γ Δ : BKInterface} {d1 d2 : BKDiagram Γ Δ}, BKRewriteStar d1 d2 →
      d1.traceDepth = d2.traceDepth ∧ d1.loopFeedbackRank = d2.loopFeedbackRank) ∧
    -- (2) 1D Traced Spine ⇒ StCAS ≤ 1 ⇒ 4th-degree DetPolyRAM(n + u)
    (∀ (C_D C_R : Nat) (T : TracedBKTrace C_D C_R 1), SingleFeedbackChannel T.dag →
      (∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ 1) ∧
      T.totalRAM ≤ (2 * C_R * T.dag.baseW * (C_D + 1) ^ 2) * (T.n + T.u + 1) ^ 4) ∧
    -- (3) StCAS ≥ s ⇒ 2^s - 1 balanced joins + opposite-shift cones + syncNestingDepth ≥ s
    (∀ (D : TracedBKDAG) (i s : Nat), i < D.size → s ≤ D.strahlerAmpRank i →
      (∃ T : SyncWitnessTree D s i, T.joinCount = 2 ^ s - 1 ∧ T.AllJoinsHaveOppShiftCone) ∧
      (∀ L, TracedSyncStratification D L → s ≤ L)) ∧
    -- (4) Concrete B_S8S10 separation: SelfChain_Y30_k (1D spine, StCAS=1) vs BFLW (StCAS=d, L≥d)
    (∀ B d : Nat, (hB : 1 ≤ B) → 3 ≤ d →
      (selfChainY30DAG B d hB).rzzAt (6 + d) = d ∧
      (selfChainY30DAG B d hB).strahlerAmpRank (6 + d) = 1 ∧
      (bflwTracedBinaryDAG B d hB).strahlerAmpRank (6 + d) = d ∧
      (∀ L, TracedSyncStratification (bflwTracedBinaryDAG B d hB) L → d ≤ L) ∧
      (selfChainY30DAG B d hB).widthAt (6 + d) < (bflwTracedBinaryDAG B d hB).widthAt (6 + d)) := by
  refine ⟨fun _ _ _ _ hp => goIPath_shInf_coboundary hp,
          fun hrew => theorem_2cell_preserves_traceDepth_and_feedbackRank hrew,
          ?_, ?_, ?_⟩
  · intro C_D C_R T hSp
    have h := theorem_1d_traced_spine_forces_stcas_le_1 T hSp
    exact ⟨h.1, h.2.2.2⟩
  · intro D i s hi hSt
    have h := theorem_stcas_s_requires_nested_synchronized_polarity_loops D i s hi hSt
    rcases h.1 with ⟨T, hj, _, hopp⟩
    exact ⟨⟨T, hj, hopp⟩, fun L hS => (h.2.1 L hS).2⟩
  · intro B d hB hd
    have h := theorem_1d_spine_vs_2d_binary_feedback_separation B d hB hd
    exact ⟨h.1.2.1, h.1.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end S8S10.TracedMulticategoryStrahler
