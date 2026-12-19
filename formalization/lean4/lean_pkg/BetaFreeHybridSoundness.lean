/-
  Track 45B — Machine-Checked Lean 4.24.0 Proof (`Init`-only, 0 imports):
  Beta-Free Hybrid BK Soundness, Timestamp Generator Order Monotonicity,
  and Run-Bounded Cut Automaton Polynomial Table Bound.

  Proves:
    1. `theorem_hybrid_4tier_exact_soundness`:
       Exactness of the 4-tier hybrid decision architecture
       (L1A Reflection Keys + L1B Safe Cut Oracle + L1C Run-Bounded Cut Oracle + L1D Exact Fallback).
    2. `theorem_timestamp_order_monotonicity`:
       Constructive bijection, strict order preservation, and generator monotonicity
       `X_1 ≥ X_2 ≥ … ≥ X_d` and `X_1⁻¹ ≤ X_2⁻¹ ≤ … ≤ X_d⁻¹` on concrete valid stacks.
    3. `theorem_bounded_run_count_poly_table`:
       100% resolution of all `(b, L)`-bounded COMM trajectories by the deterministic
       run-bounded cut automaton, with constructive injective table encoding into
       `Fin ((b + 1) * ((d + 1) * (L + 1)) ^ b)`.
-/

namespace BetaFreeHybridSoundness

/-! ============================================================================
    SECTION 1: 4-Tier Hybrid Decision Architecture & Exact Soundness
    ============================================================================ -/

inductive Sign where
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

inductive Rule where
  | ann
  | comm (posHigh : Bool)
  deriving DecidableEq, Repr

def Sign.toRule : Sign → Rule
  | .zero => .ann
  | .pos  => .comm true
  | .neg  => .comm false

/-- Abstract ordered word-action semantics (e.g., timestamped stack automorphisms). -/
structure OrderedWordSemantics (Word Point : Type) where
  inv : Word → Word
  eval : Word → Point → Point
  base : Point
  lt : Point → Point → Prop
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ x y z, lt x y → lt y z → lt x z
  trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x
  eval_inv_left : ∀ w x, eval (inv w) (eval w x) = x
  eval_inv_right : ∀ w x, eval w (eval (inv w) x) = x
  eval_mono : ∀ w x y, lt x y → lt (eval w x) (eval w y)

namespace OrderedWordSemantics

variable {Word Point : Type} (sem : OrderedWordSemantics Word Point)

def le (x y : Point) : Prop := sem.lt x y ∨ x = y

theorem lt_asymm {x y : Point} (hxy : sem.lt x y) (hyx : sem.lt y x) : False :=
  sem.lt_irrefl x (sem.lt_trans x y x hxy hyx)

theorem lt_ne {x y : Point} (h : sem.lt x y) : x ≠ y := by
  intro heq
  subst heq
  exact sem.lt_irrefl x h

theorem eval_eq_base_iff_inv (w : Word) :
    sem.eval w sem.base = sem.base ↔ sem.eval (sem.inv w) sem.base = sem.base := by
  constructor
  · intro h
    have h1 := congrArg (sem.eval (sem.inv w)) h
    rw [sem.eval_inv_left] at h1
    exact h1.symm
  · intro h
    have h1 := congrArg (sem.eval w) h
    rw [sem.eval_inv_right] at h1
    exact h1.symm

theorem eval_gt_base_iff_inv_lt (w : Word) :
    sem.lt sem.base (sem.eval w sem.base) ↔ sem.lt (sem.eval (sem.inv w) sem.base) sem.base := by
  constructor
  · intro h
    have h1 := sem.eval_mono (sem.inv w) sem.base (sem.eval w sem.base) h
    rw [sem.eval_inv_left] at h1
    exact h1
  · intro h
    have h1 := sem.eval_mono w (sem.eval (sem.inv w) sem.base) sem.base h
    rw [sem.eval_inv_right] at h1
    exact h1

theorem eval_lt_base_iff_inv_gt (w : Word) :
    sem.lt (sem.eval w sem.base) sem.base ↔ sem.lt sem.base (sem.eval (sem.inv w) sem.base) := by
  constructor
  · intro h
    have h1 := sem.eval_mono (sem.inv w) (sem.eval w sem.base) sem.base h
    rw [sem.eval_inv_left] at h1
    exact h1
  · intro h
    have h1 := sem.eval_mono w sem.base (sem.eval (sem.inv w) sem.base) h
    rw [sem.eval_inv_right] at h1
    exact h1

/-- Propositional specification of the true S8S10 interaction rule for comparison word `z`. -/
def TrueRule (z : Word) : Rule → Prop
  | .ann        => sem.eval z sem.base = sem.base
  | .comm true  => sem.lt sem.base (sem.eval z sem.base)
  | .comm false => sem.lt (sem.eval z sem.base) sem.base

/-- L1A specification: reflection-key equality decides ANN vs COMM with 0 coordinate work. -/
def ReflSeparates {Key : Type} (reflEq : Key → Key → Bool) (kP kN : Key) (z : Word) : Prop :=
  reflEq kP kN = true ↔ sem.eval z sem.base = sem.base

/-- One-sided safety specification for any blind/cut oracle (L1B or L1C). -/
def OneSidedSafe (accepts : Word → Bool) : Prop :=
  ∀ w, accepts w = true → sem.le sem.base (sem.eval w sem.base)

/-- Exact fallback specification (L1D). -/
def ExactFallbackSpec (exactEval : Word → Sign) : Prop :=
  ∀ w,
    (exactEval w = .pos  ↔ sem.lt sem.base (sem.eval w sem.base)) ∧
    (exactEval w = .zero ↔ sem.eval w sem.base = sem.base) ∧
    (exactEval w = .neg  ↔ sem.lt (sem.eval w sem.base) sem.base)

/-- Mutual exclusion: on a COMM query (`z(base) ≠ base`), no one-sided safe oracle
    can certify both `z` and `z⁻¹` as `≥ base`. -/
theorem safe_oracle_mutual_exclusion
    {accepts : Word → Bool} (hsafe : sem.OneSidedSafe accepts)
    {z : Word} (hcomm : sem.eval z sem.base ≠ sem.base)
    (hfwd : accepts z = true) (hbwd : accepts (sem.inv z) = true) : False := by
  have h1 := hsafe z hfwd
  have h2 := hsafe (sem.inv z) hbwd
  rcases h1 with hlt1 | heq1
  · rcases h2 with hlt2 | heq2
    · have hlt1' := (sem.eval_gt_base_iff_inv_lt z).mp hlt1
      exact sem.lt_asymm hlt2 hlt1'
    · exact hcomm ((sem.eval_eq_base_iff_inv z).mpr heq2.symm)
  · exact hcomm heq1.symm

end OrderedWordSemantics

/-- The 4-tier beta-free hybrid decision function:
    L1A (ReflKey) -> L1B (SafeCutOracle) -> L1C (RunBoundedOracle b L) -> L1D (ExactFallback). -/
def hybrid4TierDecision {Word Point Key : Type}
    (sem : OrderedWordSemantics Word Point)
    (reflEq : Key → Key → Bool)
    (l1b : Word → Bool)
    (l1c : Nat → Nat → Word → Bool)
    (b L : Nat)
    (l1d : Word → Sign)
    (kP kN : Key) (z : Word) : Rule :=
  if reflEq kP kN then
    .ann
  else if l1b z then
    .comm true
  else if l1b (sem.inv z) then
    .comm false
  else if l1c b L z then
    .comm true
  else if l1c b L (sem.inv z) then
    .comm false
  else
    (l1d z).toRule

/-- **Theorem 1 (`theorem_hybrid_4tier_exact_soundness`)**:
    If L1A (`reflEq`) separates ANN from COMM, L1B (`l1b`) and L1C (`l1c b L`) are
    one-sided safe (`accepts u → u(o) ≥ o`), and L1D (`l1d`) is exact, then the
    4-tier hybrid machine ALWAYS outputs the exact true ANN/COMM rule and COMM direction. -/
theorem theorem_hybrid_4tier_exact_soundness {Word Point Key : Type}
    (sem : OrderedWordSemantics Word Point)
    (reflEq : Key → Key → Bool)
    (l1b : Word → Bool)
    (l1c : Nat → Nat → Word → Bool)
    (b L : Nat)
    (l1d : Word → Sign)
    (kP kN : Key) (z : Word)
    (hRefl : sem.ReflSeparates reflEq kP kN z)
    (hL1B : sem.OneSidedSafe l1b)
    (hL1C : sem.OneSidedSafe (l1c b L))
    (hL1D : sem.ExactFallbackSpec l1d) :
    sem.TrueRule z (hybrid4TierDecision sem reflEq l1b l1c b L l1d kP kN z) := by
  unfold hybrid4TierDecision
  cases hR : reflEq kP kN
  · have hcomm : sem.eval z sem.base ≠ sem.base := by
      intro heq
      have ht := hRefl.mpr heq
      rw [hR] at ht
      cases ht
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hB1 : l1b z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hB2 : l1b (sem.inv z)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hC1 : l1c b L z
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hC2 : l1c b L (sem.inv z)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hspec := hL1D z
            cases hD : l1d z
            · exact hspec.2.2.mp hD
            · exact hspec.2.1.mp hD
            · exact hspec.1.mp hD
          · simp only [↓reduceIte]
            rcases hL1C (sem.inv z) hC2 with hlt | heq
            · exact (sem.eval_lt_base_iff_inv_gt z).mpr hlt
            · exact False.elim (hcomm ((sem.eval_eq_base_iff_inv z).mpr heq.symm))
        · simp only [↓reduceIte]
          rcases hL1C z hC1 with hlt | heq
          · exact hlt
          · exact False.elim (hcomm heq.symm)
      · simp only [↓reduceIte]
        rcases hL1B (sem.inv z) hB2 with hlt | heq
        · exact (sem.eval_lt_base_iff_inv_gt z).mpr hlt
        · exact False.elim (hcomm ((sem.eval_eq_base_iff_inv z).mpr heq.symm))
    · simp only [↓reduceIte]
      rcases hL1B z hB1 with hlt | heq
      · exact hlt
      · exact False.elim (hcomm heq.symm)
  · simp only [↓reduceIte]
    exact hRefl.mp hR


/-! ============================================================================
    SECTION 2: Concrete Timestamped Stacks & Generator Order Monotonicity
    ============================================================================ -/

/-- Valid concrete stacks (top of stack at head of list):
    non-empty, ending with `0`, and adjacent positive symbols are non-increasing. -/
inductive ValidStack : List Nat → Prop where
  | zero_end : ValidStack [0]
  | cons_zero {s : List Nat} : ValidStack s → ValidStack (0 :: s)
  | cons_pos_zero {h : Nat} {s : List Nat} :
      ValidStack (0 :: s) → ValidStack ((h + 1) :: 0 :: s)
  | cons_pos_pos {h k : Nat} {s : List Nat} :
      k ≤ h → ValidStack ((k + 1) :: s) → ValidStack ((h + 1) :: (k + 1) :: s)

/-- Concrete stack strict order (OrderCuts/Automata.md §4):
    first differing position determines order; smaller symbol = LARGER stack;
    end-of-stack sentinel ∞ is the largest symbol (so a longer prefix is LARGER). -/
inductive StackLt : List Nat → List Nat → Prop where
  | nil_cons (a : Nat) (t : List Nat) : StackLt [] (a :: t)
  | head_gt {a b : Nat} {s t : List Nat} : b < a → StackLt (a :: s) (b :: t)
  | head_eq {a : Nat} {s t : List Nat} : StackLt s t → StackLt (a :: s) (a :: t)

def StackLe (s t : List Nat) : Prop := StackLt s t ∨ s = t

theorem StackLt.irrefl : ∀ s, ¬ StackLt s s
  | [], h => nomatch h
  | _ :: _, .head_gt hlt => Nat.lt_irrefl _ hlt
  | _ :: s, .head_eq hlt => StackLt.irrefl s hlt

theorem StackLt.trans : ∀ {x y z}, StackLt x y → StackLt y z → StackLt x z
  | [], _ :: _, _ :: _, .nil_cons _ _, _ => .nil_cons _ _
  | _ :: _, _ :: _, _ :: _, .head_gt h1, .head_gt h2 => .head_gt (Nat.lt_trans h2 h1)
  | _ :: _, _ :: _, _ :: _, .head_gt h1, .head_eq _ => .head_gt h1
  | _ :: _, _ :: _, _ :: _, .head_eq _, .head_gt h2 => .head_gt h2
  | _ :: _, _ :: _, _ :: _, .head_eq h1, .head_eq h2 => .head_eq (StackLt.trans h1 h2)

theorem StackLt.trichotomy : ∀ s t, StackLt s t ∨ s = t ∨ StackLt t s
  | [], [] => Or.inr (Or.inl rfl)
  | [], b :: t => Or.inl (.nil_cons b t)
  | a :: s, [] => Or.inr (Or.inr (.nil_cons a s))
  | a :: s, b :: t => by
      by_cases hab : b < a
      · exact Or.inl (.head_gt hab)
      · by_cases hba : a < b
        · exact Or.inr (Or.inr (.head_gt hba))
        · have heq : a = b := by omega
          subst heq
          rcases StackLt.trichotomy s t with h1 | h2 | h3
          · exact Or.inl (.head_eq h1)
          · subst h2; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (.head_eq h3))

theorem StackLt.asymm {s t : List Nat} (h1 : StackLt s t) (h2 : StackLt t s) : False :=
  StackLt.irrefl s (StackLt.trans h1 h2)

theorem StackLe.refl (s : List Nat) : StackLe s s := Or.inr rfl

theorem StackLe.trans {x y z : List Nat} (h1 : StackLe x y) (h2 : StackLe y z) : StackLe x z := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (StackLt.trans h1 h2)
    · exact Or.inl h1
  · exact h2

/-- Prepending `0` strictly increases any stack. -/
theorem stackLt_cons_zero : ∀ s : List Nat, StackLt s (0 :: s)
  | [] => .nil_cons 0 []
  | 0 :: t => .head_eq (stackLt_cons_zero t)
  | (k + 1) :: _ => .head_gt (Nat.zero_lt_succ k)

/-- On any valid stack with positive top `h + 1`, duplicating `h + 1` on top strictly decreases it. -/
theorem valid_pos_dup_lt : ∀ {h : Nat} {t : List Nat},
    ValidStack ((h + 1) :: t) → StackLt ((h + 1) :: (h + 1) :: t) ((h + 1) :: t)
  | h, 0 :: _, .cons_pos_zero _ => .head_eq (.head_gt (Nat.zero_lt_succ h))
  | h, (k + 1) :: s, .cons_pos_pos hkh hvs => by
      by_cases hlt : k < h
      · exact .head_eq (.head_gt (Nat.succ_lt_succ hlt))
      · have heq : k = h := by omega
        subst heq
        exact .head_eq (valid_pos_dup_lt hvs)

/-- Exact action of positive timestamp generator `X_i` (`i ≥ 1`) on concrete stacks. -/
def actPos (i : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: [] => i :: [0]
  | 0 :: c :: rest =>
      if c < i then c :: rest
      else if c = i then i :: 0 :: rest
      else i :: 0 :: c :: rest
  | (h + 1) :: rest =>
      if i < h + 1 then (h + 1) :: rest
      else i :: (h + 1) :: rest

/-- Exact action of inverse timestamp generator `X_i⁻¹` (`i ≥ 1`) on concrete stacks. -/
def actNeg (i : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: rest => 0 :: 0 :: rest
  | (h + 1) :: rest =>
      if i < h + 1 then (h + 1) :: rest
      else if h + 1 < i then 0 :: (h + 1) :: rest
      else
        match rest with
        | [] => []
        | 0 :: [] => [0]
        | 0 :: c :: rest2 =>
            if i < c then 0 :: c :: rest2
            else 0 :: i :: c :: rest2
        | (c + 1) :: rest2 => (c + 1) :: rest2

theorem actPos_valid {i : Nat} (hi : 0 < i) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actPos i s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  cases hv with
  | zero_end =>
      exact .cons_pos_zero .zero_end
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end =>
          simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]
          exact .zero_end
      | @cons_zero u hvu =>
          simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]
          exact .cons_zero hvu
      | @cons_pos_zero c u hvu =>
          simp only [actPos]
          split
          · exact .cons_pos_zero hvu
          · split
            · exact .cons_pos_zero (.cons_zero hvu)
            · exact .cons_pos_zero (.cons_zero (.cons_pos_zero hvu))
      | @cons_pos_pos c k u hkc hvu =>
          simp only [actPos]
          split
          · exact .cons_pos_pos hkc hvu
          · split
            · exact .cons_pos_zero (.cons_zero hvu)
            · exact .cons_pos_zero (.cons_zero (.cons_pos_pos hkc hvu))
  | @cons_pos_zero h u hvu =>
      simp only [actPos]
      split
      · exact .cons_pos_zero hvu
      · exact .cons_pos_pos (by omega) (.cons_pos_zero hvu)
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actPos]
      split
      · exact .cons_pos_pos hkh hvu
      · exact .cons_pos_pos (by omega) (.cons_pos_pos hkh hvu)

theorem actNeg_valid {i : Nat} (hi : 0 < i) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actNeg i s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  cases hv with
  | zero_end => exact .cons_zero .zero_end
  | @cons_zero t hvt => exact .cons_zero (.cons_zero hvt)
  | @cons_pos_zero h u hvu =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte]; exact .cons_pos_zero hvu
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte]; exact .cons_zero (.cons_pos_zero hvu)
        · simp only [hih, hhi, ↓reduceIte]
          cases hvu with
          | zero_end => exact .zero_end
          | @cons_zero v hvv =>
              cases hvv with
              | zero_end =>
                  have h0 : ¬ m + 1 < 0 := by omega
                  simp only [h0, ↓reduceIte]
                  exact .cons_zero (.cons_pos_zero .zero_end)
              | @cons_zero w hvw =>
                  have h0 : ¬ m + 1 < 0 := by omega
                  simp only [h0, ↓reduceIte]
                  exact .cons_zero (.cons_pos_zero (.cons_zero hvw))
              | @cons_pos_zero c w hvw =>
                  by_cases hmc : m + 1 < c + 1
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_zero hvw)
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_zero hvw))
              | @cons_pos_pos c k w hkc hvw =>
                  by_cases hmc : m + 1 < c + 1
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos hkc hvw)
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_pos hkc hvw))
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actNeg]
      split
      · exact .cons_pos_pos hkh hvu
      · split
        · exact .cons_zero (.cons_pos_pos hkh hvu)
        · exact hvu

theorem actNeg_actPos {i : Nat} (hi : 0 < i) {s : List Nat} (hv : ValidStack s) :
    actNeg i (actPos i s) = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
  have h0 : ¬ m + 1 < 0 := by omega
  cases hv with
  | zero_end =>
      simp only [actPos, actNeg, hnm, ↓reduceIte]
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end => simp only [actPos, actNeg, Nat.zero_lt_succ, ↓reduceIte]
      | cons_zero _ => simp only [actPos, actNeg, Nat.zero_lt_succ, ↓reduceIte]
      | @cons_pos_zero c u hvu =>
          simp only [actPos]
          by_cases hci : c + 1 < m + 1
          · have hnot : ¬ m + 1 < c + 1 := by omega
            simp only [hci, ↓reduceIte, actNeg, hnot]
          · by_cases hce : c + 1 = m + 1
            · have hc : c = m := by omega
              subst hc
              simp only [hci, ↓reduceIte, actNeg]
              cases hvu with
              | zero_end => simp only [h0, ↓reduceIte]
              | cons_zero _ => simp only [h0, ↓reduceIte]
            · have hic : m + 1 < c + 1 := by omega
              simp only [hci, hce, ↓reduceIte, actNeg, hnm, hic]
      | @cons_pos_pos c k u hkc hvu =>
          simp only [actPos]
          by_cases hci : c + 1 < m + 1
          · have hnot : ¬ m + 1 < c + 1 := by omega
            simp only [hci, ↓reduceIte, actNeg, hnot]
          · by_cases hce : c + 1 = m + 1
            · have hc : c = m := by omega
              subst hc
              have hnk : ¬ c + 1 < k + 1 := by omega
              simp only [hci, ↓reduceIte, actNeg, hnk]
            · have hic : m + 1 < c + 1 := by omega
              simp only [hci, hce, ↓reduceIte, actNeg, hnm, hic]
  | @cons_pos_zero h u hvu =>
      simp only [actPos]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actNeg]
      · simp only [hih, ↓reduceIte, actNeg, hnm]
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actPos]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actNeg]
      · simp only [hih, ↓reduceIte, actNeg, hnm]

theorem actPos_actNeg {i : Nat} (hi : 0 < i) {s : List Nat} (hv : ValidStack s) :
    actPos i (actNeg i s) = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
  have h0 : ¬ m + 1 < 0 := by omega
  cases hv with
  | zero_end => simp only [actNeg, actPos, Nat.zero_lt_succ, ↓reduceIte]
  | cons_zero _ => simp only [actNeg, actPos, Nat.zero_lt_succ, ↓reduceIte]
  | @cons_pos_zero h u hvu =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actPos]
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte, actPos]
        · have heq : h = m := by omega
          subst heq
          simp only [hih, ↓reduceIte]
          cases hvu with
          | zero_end => simp only [actPos]
          | @cons_zero v hvv =>
              cases hvv with
              | zero_end => simp only [h0, ↓reduceIte, actPos, hnm]
              | cons_zero _ => simp only [h0, ↓reduceIte, actPos, hnm]
              | @cons_pos_zero c w hvw =>
                  by_cases hhc : h + 1 < c + 1
                  · have hnc : ¬ c + 1 < h + 1 := by omega
                    have hne : c + 1 ≠ h + 1 := by omega
                    simp only [hhc, ↓reduceIte, actPos, hnc, hne]
                  · simp only [hhc, ↓reduceIte, actPos, hnm]
              | @cons_pos_pos c k w hkc hvw =>
                  by_cases hhc : h + 1 < c + 1
                  · have hnc : ¬ c + 1 < h + 1 := by omega
                    have hne : c + 1 ≠ h + 1 := by omega
                    simp only [hhc, ↓reduceIte, actPos, hnc, hne]
                  · simp only [hhc, ↓reduceIte, actPos, hnm]
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actPos]
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte, actPos]
        · have heq : h = m := by omega
          subst heq
          have hnk : ¬ h + 1 < k + 1 := by omega
          simp only [hih, ↓reduceIte, actPos, hnk]

/-- Helper for `actPos` when comparing a positive-head stack `s = (h+1) :: u` against `t = 0 :: v`. -/
private theorem actPos_pos_lt_zero {i h : Nat} (hi : 0 < i) {u v : List Nat}
    (hvv : ValidStack v) :
    StackLt (actPos i ((h + 1) :: u)) (actPos i (0 :: v)) := by
  have hni : ¬ i < i := Nat.lt_irrefl i
  simp only [actPos]
  by_cases hih : i < h + 1
  · simp only [hih, ↓reduceIte]
    cases hvv with
    | zero_end => simp only [hi, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ h)
    | cons_zero _ => simp only [hi, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ h)
    | @cons_pos_zero c w _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt (by omega)
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_gt hih
          · simp only [hc, hce, ↓reduceIte]; exact .head_gt hih
    | @cons_pos_pos c k w _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt (by omega)
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_gt hih
          · simp only [hc, hce, ↓reduceIte]; exact .head_gt hih
  · simp only [hih, ↓reduceIte]
    cases hvv with
    | zero_end => simp only [hi, ↓reduceIte]; exact .head_gt hi
    | cons_zero _ => simp only [hi, ↓reduceIte]; exact .head_gt hi
    | @cons_pos_zero c w _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt hc
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
          · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
    | @cons_pos_pos c k w _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt hc
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
          · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))

/-- Helper for `actPos` comparing two positive-head stacks `(h1+1) :: u1 < (h2+1) :: u2`. -/
private theorem actPos_pos_lt_pos {i h1 h2 : Nat} {u1 u2 : List Nat}
    (hlt : StackLt ((h1 + 1) :: u1) ((h2 + 1) :: u2)) :
    StackLt (actPos i ((h1 + 1) :: u1)) (actPos i ((h2 + 1) :: u2)) := by
  simp only [actPos]
  by_cases h1i : i < h1 + 1
  · by_cases h2i : i < h2 + 1
    · simp only [h1i, h2i, ↓reduceIte]; exact hlt
    · simp only [h1i, h2i, ↓reduceIte]; exact .head_gt h1i
  · have h2i : ¬ i < h2 + 1 := by
      cases hlt with | head_gt hlt2 => omega | head_eq _ => exact h1i
    simp only [h1i, h2i, ↓reduceIte]
    exact .head_eq hlt

/-- Helper for `actPos` comparing `0 :: (c1+1) :: u1` and `0 :: (c2+1) :: u2` when `(c1+1) :: u1 < (c2+1) :: u2`. -/
private theorem actPos_zero_pos_lt_zero_pos {i c1 c2 : Nat} {u1 u2 : List Nat}
    (_hvu1 : ValidStack ((c1 + 1) :: u1)) (hvu2 : ValidStack ((c2 + 1) :: u2))
    (huv : StackLt ((c1 + 1) :: u1) ((c2 + 1) :: u2)) :
    StackLt (actPos i (0 :: (c1 + 1) :: u1)) (actPos i (0 :: (c2 + 1) :: u2)) := by
  have hni : ¬ i < i := Nat.lt_irrefl i
  simp only [actPos]
  by_cases h1 : c1 + 1 < i
  · have h2 : c2 + 1 < i := by
      cases huv with | head_gt hltc => omega | head_eq _ => exact h1
    simp only [h1, h2, ↓reduceIte]
    exact huv
  · by_cases h1e : c1 + 1 = i
    · by_cases h2 : c2 + 1 < i
      · simp only [h1e, hni, h2, ↓reduceIte]; exact .head_gt h2
      · have h2e : c2 + 1 = i := by
          cases huv with | head_gt hltc => omega | head_eq _ => exact h1e
        simp only [h1e, h2e, hni, ↓reduceIte]
        cases huv with
        | head_gt hltc => omega
        | head_eq hsub => exact .head_eq (.head_eq hsub)
    · by_cases h2 : c2 + 1 < i
      · simp only [h1, h1e, h2, ↓reduceIte]; exact .head_gt h2
      · by_cases h2e : c2 + 1 = i
        · simp only [h1, h1e, h2e, hni, ↓reduceIte]
          cases hvu2 with
          | cons_pos_zero _ => exact .head_eq (.head_eq (.head_gt (Nat.zero_lt_succ c1)))
          | @cons_pos_pos _ k2 _ hkc2 _ =>
              have hklt : k2 + 1 < c1 + 1 := by omega
              exact .head_eq (.head_eq (.head_gt hklt))
        · simp only [h1, h1e, h2, h2e, ↓reduceIte]
          exact .head_eq (.head_eq huv)

/-- Strict monotonicity of `actPos i` on valid stacks (`s < t → X_i(s) < X_i(t)`). -/
theorem actPos_strict_mono {i : Nat} (hi : 0 < i) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actPos i s) (actPos i t) := by
  cases hvs with
  | zero_end =>
      have hni : ¬ i < i := Nat.lt_irrefl i
      cases hvt with
      | zero_end => exact False.elim (StackLt.irrefl [0] hlt)
      | @cons_zero u hvu =>
          cases hvu with
          | zero_end => simp only [actPos, hi, ↓reduceIte]; exact .head_gt hi
          | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact .head_gt hi
          | @cons_pos_zero c v _ =>
              simp only [actPos]
              by_cases hc : c + 1 < i
              · simp only [hc, ↓reduceIte]; exact .head_gt hc
              · by_cases hce : c + 1 = i
                · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons 0 _))
                · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons (c + 1) _))
          | @cons_pos_pos c k v _ _ =>
              simp only [actPos]
              by_cases hc : c + 1 < i
              · simp only [hc, ↓reduceIte]; exact .head_gt hc
              · by_cases hce : c + 1 = i
                · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons (k + 1) _))
                · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons (c + 1) _))
      | cons_pos_zero _ => cases hlt with | head_gt h0 => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt h0 => omega
  | @cons_zero u hvu =>
      have hni : ¬ i < i := Nat.lt_irrefl i
      cases hvt with
      | zero_end =>
          cases hlt with
          | head_gt h0 => omega
          | head_eq hsub => cases hvu <;> exact nomatch hsub
      | @cons_zero v hvv =>
          have huv : StackLt u v := by
            cases hlt with
            | head_gt h0 => omega
            | head_eq hsub => exact hsub
          cases hvu with
          | zero_end =>
              cases hvv with
              | zero_end => exact False.elim (StackLt.irrefl [0] huv)
              | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact huv
              | cons_pos_zero _ => cases huv with | head_gt h0 => omega
              | cons_pos_pos _ _ => cases huv with | head_gt h0 => omega
          | @cons_zero u2 hvu2 =>
              cases hvv with
              | zero_end =>
                  cases huv with
                  | head_gt h0 => omega
                  | head_eq hsub => cases hvu2 <;> exact nomatch hsub
              | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact huv
              | cons_pos_zero _ => cases huv with | head_gt h0 => omega
              | cons_pos_pos _ _ => cases huv with | head_gt h0 => omega
          | @cons_pos_zero c1 u2 hvu2 =>
              cases hvv with
              | zero_end =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases h1 : c1 + 1 < i
                  · simp only [h1, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases h1e : c1 + 1 = i
                    · simp only [h1e, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [h1, h1e, ↓reduceIte]; exact .head_gt hi
              | cons_zero _ =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases h1 : c1 + 1 < i
                  · simp only [h1, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases h1e : c1 + 1 = i
                    · simp only [h1e, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [h1, h1e, ↓reduceIte]; exact .head_gt hi
              | @cons_pos_zero c2 v2 hvv2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_zero hvu2) (.cons_pos_zero hvv2) huv
              | @cons_pos_pos c2 k2 v2 hk2c hvv2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_zero hvu2) (.cons_pos_pos hk2c hvv2) huv
          | @cons_pos_pos c1 k1 u2 hk1c hvu2 =>
              cases hvv with
              | zero_end =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases h1 : c1 + 1 < i
                  · simp only [h1, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases h1e : c1 + 1 = i
                    · simp only [h1e, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [h1, h1e, ↓reduceIte]; exact .head_gt hi
              | cons_zero _ =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases h1 : c1 + 1 < i
                  · simp only [h1, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases h1e : c1 + 1 = i
                    · simp only [h1e, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [h1, h1e, ↓reduceIte]; exact .head_gt hi
              | @cons_pos_zero c2 v2 hvv2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_pos hk1c hvu2) (.cons_pos_zero hvv2) huv
              | @cons_pos_pos c2 k2 v2 hk2c hvv2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_pos hk1c hvu2) (.cons_pos_pos hk2c hvv2) huv
      | cons_pos_zero _ => cases hlt with | head_gt h0 => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt h0 => omega
  | @cons_pos_zero h1 u1 _ =>
      cases hvt with
      | zero_end =>
          simp only [actPos]
          by_cases hih : i < h1 + 1
          · simp only [hih, ↓reduceIte]; exact .head_gt hih
          · simp only [hih, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h1))
      | @cons_zero v hvv => exact actPos_pos_lt_zero hi hvv
      | cons_pos_zero _ => exact actPos_pos_lt_pos hlt
      | cons_pos_pos _ _ => exact actPos_pos_lt_pos hlt
  | @cons_pos_pos h1 k1 u1 _ _ =>
      cases hvt with
      | zero_end =>
          simp only [actPos]
          by_cases hih : i < h1 + 1
          · simp only [hih, ↓reduceIte]; exact .head_gt hih
          · simp only [hih, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h1))
      | @cons_zero v hvv => exact actPos_pos_lt_zero hi hvv
      | cons_pos_zero _ => exact actPos_pos_lt_pos hlt
      | cons_pos_pos _ _ => exact actPos_pos_lt_pos hlt

theorem actNeg_strict_mono {i : Nat} (hi : 0 < i) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actNeg i s) (actNeg i t) := by
  have hns := actNeg_valid hi hvs
  have hnt := actNeg_valid hi hvt
  rcases StackLt.trichotomy (actNeg i s) (actNeg i t) with h | heq | hrev
  · exact h
  · have h1 := congrArg (actPos i) heq
    rw [actPos_actNeg hi hvs, actPos_actNeg hi hvt] at h1
    subst h1
    exact False.elim (StackLt.irrefl s hlt)
  · have h1 := actPos_strict_mono hi hnt hns hrev
    rw [actPos_actNeg hi hvt, actPos_actNeg hi hvs] at h1
    exact False.elim (StackLt.asymm hlt h1)

/-- Positive generator monotonicity: for `1 ≤ i ≤ j`, `X_j(s) ≤ X_i(s)` on all valid stacks. -/
theorem actPos_gen_mono {i j : Nat} (hi : 0 < i) (hij : i ≤ j) {s : List Nat} (hv : ValidStack s) :
    StackLe (actPos j s) (actPos i s) := by
  by_cases heq : i = j
  · subst heq; exact StackLe.refl _
  · have hlt : i < j := by omega
    have hj : 0 < j := by omega
    cases hv with
    | zero_end =>
        simp only [actPos]
        exact Or.inl (.head_gt hlt)
    | @cons_zero u hvu =>
        cases hvu with
        | zero_end => simp only [actPos, hi, hj, ↓reduceIte]; exact StackLe.refl _
        | cons_zero _ => simp only [actPos, hi, hj, ↓reduceIte]; exact StackLe.refl _
        | @cons_pos_zero c w _ =>
            simp only [actPos]
            by_cases hci : c + 1 < i
            · have hcj : c + 1 < j := by omega
              simp only [hci, hcj, ↓reduceIte]; exact StackLe.refl _
            · by_cases hce : c + 1 = i
              · have hni : ¬ i < i := Nat.lt_irrefl i
                have hlt' : i < j := hlt
                simp only [hce, hni, hlt', ↓reduceIte]
                exact Or.inl (.head_eq (stackLt_cons_zero (0 :: w)))
              · by_cases hcj : c + 1 < j
                · simp only [hci, hce, hcj, ↓reduceIte]; exact Or.inl (.head_gt (by omega))
                · by_cases hcje : c + 1 = j
                  · have hnj : ¬ j < j := Nat.lt_irrefl j
                    have hji : ¬ j < i := by omega
                    have hneji : j ≠ i := by omega
                    simp only [hcje, hnj, hji, hneji, ↓reduceIte]
                    exact Or.inl (.head_gt hlt)
                  · simp only [hci, hce, hcj, hcje, ↓reduceIte]; exact Or.inl (.head_gt hlt)
        | @cons_pos_pos c k w _ _ =>
            simp only [actPos]
            by_cases hci : c + 1 < i
            · have hcj : c + 1 < j := by omega
              simp only [hci, hcj, ↓reduceIte]; exact StackLe.refl _
            · by_cases hce : c + 1 = i
              · have hni : ¬ i < i := Nat.lt_irrefl i
                have hlt' : i < j := hlt
                simp only [hce, hni, hlt', ↓reduceIte]
                exact Or.inl (.head_eq (stackLt_cons_zero ((k + 1) :: w)))
              · by_cases hcj : c + 1 < j
                · simp only [hci, hce, hcj, ↓reduceIte]; exact Or.inl (.head_gt (by omega))
                · by_cases hcje : c + 1 = j
                  · have hnj : ¬ j < j := Nat.lt_irrefl j
                    have hji : ¬ j < i := by omega
                    have hneji : j ≠ i := by omega
                    simp only [hcje, hnj, hji, hneji, ↓reduceIte]
                    exact Or.inl (.head_gt hlt)
                  · simp only [hci, hce, hcj, hcje, ↓reduceIte]; exact Or.inl (.head_gt hlt)
    | @cons_pos_zero h w hvw =>
        simp only [actPos]
        by_cases hjh : j < h + 1
        · have hih : i < h + 1 := by omega
          simp only [hjh, hih, ↓reduceIte]; exact StackLe.refl _
        · by_cases hih : i < h + 1
          · simp only [hjh, hih, ↓reduceIte]
            by_cases hhj : h + 1 < j
            · exact Or.inl (.head_gt hhj)
            · have heqh : j = h + 1 := by omega
              rw [heqh]
              exact Or.inl (valid_pos_dup_lt (.cons_pos_zero hvw))
          · simp only [hjh, hih, ↓reduceIte]; exact Or.inl (.head_gt hlt)
    | @cons_pos_pos h k w hkh hvw =>
        simp only [actPos]
        by_cases hjh : j < h + 1
        · have hih : i < h + 1 := by omega
          simp only [hjh, hih, ↓reduceIte]; exact StackLe.refl _
        · by_cases hih : i < h + 1
          · simp only [hjh, hih, ↓reduceIte]
            by_cases hhj : h + 1 < j
            · exact Or.inl (.head_gt hhj)
            · have heqh : j = h + 1 := by omega
              rw [heqh]
              exact Or.inl (valid_pos_dup_lt (.cons_pos_pos hkh hvw))
          · simp only [hjh, hih, ↓reduceIte]; exact Or.inl (.head_gt hlt)

/-- Inverse generator monotonicity: for `1 ≤ i ≤ j`, `X_i⁻¹(s) ≤ X_j⁻¹(s)` on all valid stacks. -/
theorem actNeg_gen_mono {i j : Nat} (hi : 0 < i) (hij : i ≤ j) {s : List Nat} (hv : ValidStack s) :
    StackLe (actNeg i s) (actNeg j s) := by
  have hj : 0 < j := by omega
  have hni := actNeg_valid hi hv
  have hnj := actNeg_valid hj hv
  rcases StackLt.trichotomy (actNeg i s) (actNeg j s) with hlt | heq | hrev
  · exact Or.inl hlt
  · exact Or.inr heq
  · have h1 : StackLt (actPos j (actNeg j s)) (actPos j (actNeg i s)) :=
      actPos_strict_mono hj hnj hni hrev
    rw [actPos_actNeg hj hv] at h1
    have h2 : StackLe (actPos j (actNeg i s)) (actPos i (actNeg i s)) :=
      actPos_gen_mono hi hij hni
    rw [actPos_actNeg hi hv] at h2
    rcases h2 with h2lt | h2eq
    · exact False.elim (StackLt.asymm h1 h2lt)
    · rw [h2eq] at h1
      exact False.elim (StackLt.irrefl s h1)

/-- **Theorem 2 (`theorem_timestamp_order_monotonicity`)**:
    For every valid stack `s` and all timestamps `1 ≤ i ≤ j`:
      `X_i(s) ≥ X_j(s)`  AND  `X_i⁻¹(s) ≤ X_j⁻¹(s)`. -/
theorem theorem_timestamp_order_monotonicity {i j : Nat} (hi : 0 < i) (hij : i ≤ j)
    {s : List Nat} (hv : ValidStack s) :
    StackLe (actPos j s) (actPos i s) ∧ StackLe (actNeg i s) (actNeg j s) :=
  ⟨actPos_gen_mono hi hij hv, actNeg_gen_mono hi hij hv⟩


/-! ============================================================================
    SECTION 3: Run-Bounded Cut Automaton & Polynomial Table Size Bound
    ============================================================================ -/

/-- Run-length encoding of a concrete symbol list. -/
def rleEncode : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest =>
      match rleEncode rest with
      | (b, n) :: tail => if a = b then (b, n + 1) :: tail else (a, 1) :: (b, n) :: tail
      | [] => [(a, 1)]

def rleDecode : List (Nat × Nat) → List Nat
  | [] => []
  | (a, n) :: tail => List.replicate n a ++ rleDecode tail

theorem rleDecode_rleEncode : ∀ s : List Nat, rleDecode (rleEncode s) = s
  | [] => rfl
  | a :: rest => by
      have ih := rleDecode_rleEncode rest
      simp only [rleEncode]
      cases h : rleEncode rest with
      | nil =>
          rw [h] at ih
          simp only [rleDecode, List.replicate, List.append_nil] at ih ⊢
          subst ih; rfl
      | cons hd tl =>
          rcases hd with ⟨b, n⟩
          rw [h] at ih
          simp only [rleDecode] at ih
          by_cases hab : a = b
          · subst hab
            simp only [↓reduceIte, rleDecode, List.replicate_succ, List.cons_append]
            exact congrArg (a :: ·) ih
          · simp only [hab, ↓reduceIte, rleDecode, List.replicate_one, List.singleton_append]
            exact congrArg (a :: ·) ih

def runCount (s : List Nat) : Nat := (rleEncode s).length

def maxRunLenRle : List (Nat × Nat) → Nat
  | [] => 0
  | (_, n) :: tl => Nat.max n (maxRunLenRle tl)

def maxRunLen (s : List Nat) : Nat := maxRunLenRle (rleEncode s)

def AllSymsLe (d : Nat) (s : List Nat) : Prop :=
  ∀ a ∈ s, a ≤ d

def BoundedStack (d b L : Nat) (s : List Nat) : Prop :=
  AllSymsLe d s ∧ runCount s ≤ b ∧ maxRunLen s ≤ L

/-- Signed timestamp alphabet `{±1, ..., ±d}`. -/
inductive Letter where
  | pos (i : Nat)
  | neg (i : Nat)
  deriving DecidableEq, Repr

def actLetter : Letter → List Nat → List Nat
  | .pos i, s => actPos i s
  | .neg i, s => actNeg i s

def evalWord : List Letter → List Nat → List Nat
  | [], s => s
  | a :: w, s => evalWord w (actLetter a s)

/-- A word `w` has a `(d, b, L)`-bounded trajectory from `s` if every intermediate stack
    along `w` (including start and end) satisfies `BoundedStack d b L`. -/
def TrajBounded (d b L : Nat) : List Letter → List Nat → Prop
  | [], s => BoundedStack d b L s
  | a :: w, s => BoundedStack d b L s ∧ TrajBounded d b L w (actLetter a s)

/-- State space of the deterministic `(d, b, L)` run-bounded cut automaton:
    a list of `r ≤ b` runs `(sym, cnt)` with `sym ≤ d` and `cnt ≤ L`
    (where `r = 0` represents `bot`, and `cnt = 0` on the final run represents `sym^ω`). -/
structure RunCutState (d b L : Nat) where
  runs : List (Fin (d + 1) × Fin (L + 1))
  len_le : runs.length ≤ b

def RunCutState.bot (d b L : Nat) : RunCutState d b L :=
  ⟨[], Nat.zero_le b⟩

def toFinRuns (d L : Nat) : List (Nat × Nat) → Option (List (Fin (d + 1) × Fin (L + 1)))
  | [] => some []
  | (sym, cnt) :: tl =>
      if hs : sym ≤ d then
        if hc : cnt ≤ L then
          match toFinRuns d L tl with
          | some rest => some ((⟨sym, Nat.lt_succ_of_le hs⟩, ⟨cnt, Nat.lt_succ_of_le hc⟩) :: rest)
          | none => none
        else none
      else none

def fromFinRuns {d L : Nat} (xs : List (Fin (d + 1) × Fin (L + 1))) : List (Nat × Nat) :=
  xs.map fun p => (p.1.val, p.2.val)

theorem toFinRuns_length {d L : Nat} : ∀ {rs : List (Nat × Nat)} {xs},
    toFinRuns d L rs = some xs → xs.length = rs.length
  | [], xs, h => by simp [toFinRuns] at h; subst h; rfl
  | (sym, cnt) :: tl, xs, h => by
      simp only [toFinRuns] at h
      split at h
      · split at h
        · cases htl : toFinRuns d L tl with
          | none => rw [htl] at h; cases h
          | some rest =>
              rw [htl] at h; cases h
              simp only [List.length_cons]
              exact congrArg Nat.succ (toFinRuns_length htl)
        · cases h
      · cases h

theorem fromFinRuns_toFinRuns {d L : Nat} : ∀ {rs : List (Nat × Nat)} {xs},
    toFinRuns d L rs = some xs → fromFinRuns xs = rs
  | [], xs, h => by simp [toFinRuns] at h; subst h; rfl
  | (sym, cnt) :: tl, xs, h => by
      simp only [toFinRuns] at h
      split at h
      · split at h
        · cases htl : toFinRuns d L tl with
          | none => rw [htl] at h; cases h
          | some rest =>
              rw [htl] at h; cases h
              simp only [fromFinRuns, List.map_cons]
              exact congrArg ((sym, cnt) :: ·) (fromFinRuns_toFinRuns htl)
        · cases h
      · cases h

theorem mem_rleEncode_mem_list : ∀ {s : List Nat} {a n}, (a, n) ∈ rleEncode s → a ∈ s
  | [], _, _, h => by simp [rleEncode] at h
  | x :: rest, a, n, h => by
      simp only [rleEncode] at h
      cases hre : rleEncode rest with
      | nil =>
          rw [hre] at h
          simp only [List.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact List.mem_cons_self
      | cons hd tl =>
          rcases hd with ⟨b, m⟩
          rw [hre] at h
          by_cases hxb : x = b
          · subst hxb
            simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩ | htl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (mem_rleEncode_mem_list (hre ▸ List.mem_cons_of_mem _ htl))
          · simp only [hxb, ↓reduceIte, List.mem_cons] at h
            rcases h with hhead | hrest
            · cases hhead; exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (mem_rleEncode_mem_list (hre.symm ▸ List.mem_cons.mpr hrest))

theorem rleEncode_count_pos : ∀ {s : List Nat} {a n}, (a, n) ∈ rleEncode s → 0 < n
  | [], _, _, h => by simp [rleEncode] at h
  | x :: rest, a, n, h => by
      simp only [rleEncode] at h
      cases hre : rleEncode rest with
      | nil =>
          rw [hre] at h
          simp only [List.mem_singleton, Prod.mk.injEq] at h
          omega
      | cons hd tl =>
          rcases hd with ⟨b, m⟩
          rw [hre] at h
          by_cases hxb : x = b
          · subst hxb
            simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩ | htl
            · omega
            · exact rleEncode_count_pos (hre.symm ▸ List.mem_cons_of_mem _ htl)
          · simp only [hxb, ↓reduceIte, List.mem_cons] at h
            rcases h with hhead | hrest
            · cases hhead; omega
            · exact rleEncode_count_pos (hre.symm ▸ List.mem_cons.mpr hrest)

theorem toFinRuns_exists {d L : Nat} : ∀ (rs : List (Nat × Nat)),
    (∀ a n, (a, n) ∈ rs → a ≤ d) →
    maxRunLenRle rs ≤ L →
    ∃ xs, toFinRuns d L rs = some xs
  | [], _, _ => ⟨[], rfl⟩
  | (sym, cnt) :: tl, hsym, hlen => by
      have hs : sym ≤ d := hsym sym cnt List.mem_cons_self
      have hc : cnt ≤ L := Nat.le_trans (Nat.le_max_left cnt (maxRunLenRle tl)) hlen
      have htl_len : maxRunLenRle tl ≤ L := Nat.le_trans (Nat.le_max_right cnt (maxRunLenRle tl)) hlen
      have htl_sym : ∀ a n, (a, n) ∈ tl → a ≤ d := fun a n hm => hsym a n (List.mem_cons_of_mem _ hm)
      rcases toFinRuns_exists tl htl_sym htl_len with ⟨rest, hrest⟩
      refine ⟨(⟨sym, Nat.lt_succ_of_le hs⟩, ⟨cnt, Nat.lt_succ_of_le hc⟩) :: rest, ?_⟩
      simp only [toFinRuns, hs, hc, hrest, ↓reduceDIte]

/-- Embed a bounded concrete stack into `RunCutState d b L` (or `bot` if out of bounds). -/
def embedBounded (d b L : Nat) (s : List Nat) : RunCutState d b L :=
  match toFinRuns d L (rleEncode s) with
  | some xs =>
      if hlen : xs.length ≤ b then ⟨xs, hlen⟩
      else RunCutState.bot d b L
  | none => RunCutState.bot d b L

/-- Deterministic transition of the run-bounded cut automaton (exact within `(d, b, L)`,
    rounding down to `bot` when exceeding the `(d, b, L)` budget). -/
def runBoundedStep (d b L : Nat) (st : RunCutState d b L) (a : Letter) : RunCutState d b L :=
  match st.runs with
  | [] => RunCutState.bot d b L
  | _ => embedBounded d b L (actLetter a (rleDecode (fromFinRuns st.runs)))

def runBoundedEval (d b L : Nat) : List Letter → RunCutState d b L → RunCutState d b L
  | [], st => st
  | a :: w, st => runBoundedEval d b L w (runBoundedStep d b L st a)

/-- Acceptance condition (`≥ 1`): non-bottom and top symbol is `0`. -/
def runBoundedAccepts {d b L : Nat} (st : RunCutState d b L) : Bool :=
  match st.runs with
  | (sym, _) :: _ => sym.val == 0
  | [] => false

theorem embedBounded_roundtrip {d b L : Nat} {s : List Nat} (hb : BoundedStack d b L s) :
    rleDecode (fromFinRuns (embedBounded d b L s).runs) = s := by
  rcases hb with ⟨hsyms, hrc, hml⟩
  have hsym_rle : ∀ a n, (a, n) ∈ rleEncode s → a ≤ d := fun a n hm => hsyms a (mem_rleEncode_mem_list hm)
  rcases toFinRuns_exists (rleEncode s) hsym_rle hml with ⟨xs, hxs⟩
  have hlen : xs.length ≤ b := by
    rw [toFinRuns_length hxs]
    exact hrc
  simp only [embedBounded, hxs, hlen, ↓reduceDIte]
  rw [fromFinRuns_toFinRuns hxs, rleDecode_rleEncode]

theorem embedBounded_nonempty {d b L : Nat} {s : List Nat}
    (hs : s ≠ []) (hb : BoundedStack d b L s) :
    (embedBounded d b L s).runs ≠ [] := by
  intro hemp
  have hrt := embedBounded_roundtrip hb
  rw [hemp] at hrt
  simp only [fromFinRuns, List.map_nil, rleDecode] at hrt
  exact hs hrt.symm

theorem embedBounded_counts_pos {d b L : Nat} (s : List Nat) :
    ∀ q ∈ (embedBounded d b L s).runs, 0 < q.2.val := by
  intro q hq
  unfold embedBounded at hq
  cases hto : toFinRuns d L (rleEncode s) with
  | none => rw [hto] at hq; simp [RunCutState.bot] at hq
  | some xs =>
      rw [hto] at hq
      by_cases hl : xs.length ≤ b
      · simp only [hl, ↓reduceDIte] at hq
        have hfr := fromFinRuns_toFinRuns hto
        have hmem : (q.1.val, q.2.val) ∈ rleEncode s := by
          rw [← hfr]
          exact List.mem_map_of_mem (f := fun z : Fin (d + 1) × Fin (L + 1) => (z.1.val, z.2.val)) hq
        exact rleEncode_count_pos hmem
      · simp only [hl, ↓reduceDIte] at hq
        simp [RunCutState.bot] at hq

theorem rleEncode_head_eq (a : Nat) (tl : List Nat) :
    ∃ n rest, rleEncode (a :: tl) = (a, n) :: rest := by
  simp only [rleEncode]
  cases rleEncode tl with
  | nil => exact ⟨1, [], rfl⟩
  | cons hd rest =>
      rcases hd with ⟨b, m⟩
      by_cases hab : a = b
      · subst hab; exact ⟨m + 1, rest, by simp⟩
      · exact ⟨1, (b, m) :: rest, by simp [hab]⟩

theorem embedBounded_accepts_iff {d b L : Nat} {s : List Nat}
    (hv : ValidStack s) (hb : BoundedStack d b L s) :
    runBoundedAccepts (embedBounded d b L s) = true ↔ StackLe [0] s := by
  rcases hb with ⟨hsyms, hrc, hml⟩
  have hsym_rle : ∀ a n, (a, n) ∈ rleEncode s → a ≤ d := fun a n hm => hsyms a (mem_rleEncode_mem_list hm)
  rcases toFinRuns_exists (rleEncode s) hsym_rle hml with ⟨xs, hxs⟩
  have hlen : xs.length ≤ b := by rw [toFinRuns_length hxs]; exact hrc
  have hrun_eq : (embedBounded d b L s).runs = xs := by
    unfold embedBounded
    rw [hxs]
    simp only [hlen, ↓reduceDIte]
  have hfr : fromFinRuns xs = rleEncode s := fromFinRuns_toFinRuns hxs
  unfold runBoundedAccepts
  rw [hrun_eq]
  cases hv with
  | zero_end =>
      rcases rleEncode_head_eq 0 [] with ⟨n, rest, hr⟩
      cases xs with
      | nil => simp [fromFinRuns, hr] at hfr
      | cons p xtl =>
          simp only [fromFinRuns, List.map_cons, hr, List.cons.injEq, Prod.mk.injEq] at hfr
          simp [hfr.1.1, StackLe]
  | @cons_zero u hvu =>
      rcases rleEncode_head_eq 0 u with ⟨n, rest, hr⟩
      cases xs with
      | nil => simp [fromFinRuns, hr] at hfr
      | cons p xtl =>
          simp only [fromFinRuns, List.map_cons, hr, List.cons.injEq, Prod.mk.injEq] at hfr
          have hge : StackLe [0] (0 :: u) := by
            cases hvu with
            | zero_end => exact Or.inl (.head_eq (.nil_cons 0 []))
            | cons_zero _ => exact Or.inl (.head_eq (.nil_cons 0 _))
            | cons_pos_zero _ => exact Or.inl (.head_eq (.nil_cons _ _))
            | cons_pos_pos _ _ => exact Or.inl (.head_eq (.nil_cons _ _))
          simp [hfr.1.1, hge]
  | @cons_pos_zero h u hvu =>
      rcases rleEncode_head_eq (h + 1) (0 :: u) with ⟨n, rest, hr⟩
      cases xs with
      | nil => simp [fromFinRuns, hr] at hfr
      | cons p xtl =>
          simp only [fromFinRuns, List.map_cons, hr, List.cons.injEq, Prod.mk.injEq] at hfr
          have hne0 : p.1.val ≠ 0 := by omega
          have hnotge : ¬ StackLe [0] ((h + 1) :: 0 :: u) := by
            rintro (hlt | heq)
            · cases hlt with | head_gt h0 => omega
            · cases heq
          simp [hne0, hnotge]
  | @cons_pos_pos h k u hkh hvu =>
      rcases rleEncode_head_eq (h + 1) ((k + 1) :: u) with ⟨n, rest, hr⟩
      cases xs with
      | nil => simp [fromFinRuns, hr] at hfr
      | cons p xtl =>
          simp only [fromFinRuns, List.map_cons, hr, List.cons.injEq, Prod.mk.injEq] at hfr
          have hne0 : p.1.val ≠ 0 := by omega
          have hnotge : ¬ StackLe [0] ((h + 1) :: (k + 1) :: u) := by
            rintro (hlt | heq)
            · cases hlt with | head_gt h0 => omega
            · cases heq
          simp [hne0, hnotge]

theorem ValidStack.ne_nil {s : List Nat} (hv : ValidStack s) : s ≠ [] := by
  cases hv <;> simp

def ValidWord : List Letter → Prop
  | [] => True
  | .pos i :: w => 0 < i ∧ ValidWord w
  | .neg i :: w => 0 < i ∧ ValidWord w

theorem actLetter_valid {a : Letter} {s : List Nat} (ha : ValidWord [a]) (hv : ValidStack s) :
    ValidStack (actLetter a s) := by
  cases a with
  | pos i => exact actPos_valid ha.1 hv
  | neg i => exact actNeg_valid ha.1 hv

theorem evalWord_valid : ∀ {w : List Letter} {s : List Nat},
    ValidWord w → ValidStack s → ValidStack (evalWord w s)
  | [], _, _, hv => hv
  | a :: w, s, hw, hv => by
      have ha : ValidWord [a] := by cases a <;> exact ⟨hw.1, trivial⟩
      have hw' : ValidWord w := by cases a <;> exact hw.2
      simp only [evalWord]
      exact evalWord_valid hw' (actLetter_valid ha hv)

/-- Exact trajectory fidelity: if `w` stays `(d, b, L)`-bounded from valid stack `s`,
    the deterministic run-bounded automaton tracks `evalWord w s` with ZERO rounding loss. -/
theorem runBoundedEval_exact_on_bounded {d b L : Nat} :
    ∀ {w : List Letter} {s : List Nat},
      ValidWord w → ValidStack s → TrajBounded d b L w s →
      runBoundedEval d b L w (embedBounded d b L s) = embedBounded d b L (evalWord w s)
  | [], _, _, _, _ => rfl
  | a :: w, s, hw, hv, ⟨hbs, htb⟩ => by
      have ha : ValidWord [a] := by cases a <;> exact ⟨hw.1, trivial⟩
      have hw' : ValidWord w := by cases a <;> exact hw.2
      have hne : (embedBounded d b L s).runs ≠ [] := embedBounded_nonempty hv.ne_nil hbs
      have hstep : runBoundedStep d b L (embedBounded d b L s) a = embedBounded d b L (actLetter a s) := by
        unfold runBoundedStep
        cases hruns : (embedBounded d b L s).runs with
        | nil => exact False.elim (hne hruns)
        | cons hd tl =>
            have hrt := embedBounded_roundtrip hbs
            rw [hruns] at hrt
            rw [hrt]
      simp only [runBoundedEval, evalWord, hstep]
      exact runBoundedEval_exact_on_bounded hw' (actLetter_valid ha hv) htb

theorem embedBounded_nonempty_roundtrip {d b L : Nat} {t : List Nat}
    (hne : (embedBounded d b L t).runs ≠ []) :
    rleDecode (fromFinRuns (embedBounded d b L t).runs) = t := by
  unfold embedBounded at hne ⊢
  cases hto : toFinRuns d L (rleEncode t) with
  | none =>
      rw [hto] at hne
      exact False.elim (hne rfl)
  | some xs =>
      rw [hto] at hne
      by_cases hlen : xs.length ≤ b
      · simp only [hlen, ↓reduceDIte]
        rw [fromFinRuns_toFinRuns hto, rleDecode_rleEncode]
      · simp only [hlen, ↓reduceDIte] at hne
        exact False.elim (hne rfl)

/-- Soundness of the run-bounded automaton on arbitrary words (one-sided safe!):
    whenever `runBoundedStep` ends in a non-bottom state, it represents the exact next stack. -/
theorem runBoundedStep_sound {d b L : Nat} (st : RunCutState d b L) (a : Letter) :
    (runBoundedStep d b L st a).runs ≠ [] →
    st.runs ≠ [] ∧
    rleDecode (fromFinRuns (runBoundedStep d b L st a).runs) =
      actLetter a (rleDecode (fromFinRuns st.runs)) := by
  intro hne
  unfold runBoundedStep at hne ⊢
  cases hst : st.runs with
  | nil =>
      rw [hst] at hne
      exact False.elim (hne rfl)
  | cons hd tl =>
      rw [hst] at hne
      exact ⟨by simp, embedBounded_nonempty_roundtrip hne⟩

theorem runBoundedEval_sound {d b L : Nat} :
    ∀ {w : List Letter} {st : RunCutState d b L},
      (runBoundedEval d b L w st).runs ≠ [] →
      st.runs ≠ [] ∧
      rleDecode (fromFinRuns (runBoundedEval d b L w st).runs) =
        evalWord w (rleDecode (fromFinRuns st.runs))
  | [], st, hne => ⟨hne, rfl⟩
  | a :: w, st, hne => by
      simp only [runBoundedEval] at hne ⊢
      have ih := runBoundedEval_sound hne
      have hs := runBoundedStep_sound st a ih.1
      refine ⟨hs.1, ?_⟩
      rw [ih.2, hs.2]
      rfl

theorem runBoundedEval_counts_pos {d b L : Nat} :
    ∀ {w : List Letter} {st : RunCutState d b L},
      (∀ q ∈ st.runs, 0 < q.2.val) →
      ∀ q ∈ (runBoundedEval d b L w st).runs, 0 < q.2.val
  | [], _, hst => hst
  | a :: w, st, _ => by
      simp only [runBoundedEval]
      apply runBoundedEval_counts_pos
      intro q hq
      unfold runBoundedStep at hq
      cases hst0 : st.runs with
      | nil => rw [hst0] at hq; simp [RunCutState.bot] at hq
      | cons hd tl =>
          simp only [hst0] at hq
          exact embedBounded_counts_pos _ q hq

private theorem stackLe_zero_of_valid_cons_zero {rest : List Nat} (hv : ValidStack (0 :: rest)) :
    StackLe [0] (0 :: rest) := by
  cases hv with
  | zero_end => exact Or.inr rfl
  | cons_zero hv_tail =>
      cases hv_tail with
      | zero_end => exact Or.inl (.head_eq (.nil_cons 0 []))
      | cons_zero _ => exact Or.inl (.head_eq (.nil_cons 0 _))
      | cons_pos_zero _ => exact Or.inl (.head_eq (.nil_cons _ _))
      | cons_pos_pos _ _ => exact Or.inl (.head_eq (.nil_cons _ _))

theorem runBoundedAccepts_sound_from_base {d b L : Nat} {w : List Letter}
    (hb : 1 ≤ b) (hL : 1 ≤ L) (hw : ValidWord w)
    (hacc : runBoundedAccepts (runBoundedEval d b L w (embedBounded d b L [0])) = true) :
    StackLe [0] (evalWord w [0]) := by
  have hbase_bnd : BoundedStack d b L [0] := by
    refine ⟨?_, ?_, ?_⟩
    · intro a hm; simp at hm; subst hm; exact Nat.zero_le d
    · simp [runCount, rleEncode]; exact hb
    · simp [maxRunLen, rleEncode, maxRunLenRle]; exact hL
  have hne : (runBoundedEval d b L w (embedBounded d b L [0])).runs ≠ [] := by
    intro hemp
    rw [runBoundedAccepts, hemp] at hacc
    cases hacc
  have hsnd := runBoundedEval_sound hne
  rw [embedBounded_roundtrip hbase_bnd] at hsnd
  have hv_end : ValidStack (evalWord w [0]) := evalWord_valid hw .zero_end
  have hpos_end := runBoundedEval_counts_pos (w := w) (embedBounded_counts_pos (d := d) (b := b) (L := L) [0])
  cases hruns : (runBoundedEval d b L w (embedBounded d b L [0])).runs with
  | nil => exact False.elim (hne hruns)
  | cons p tl =>
      rw [runBoundedAccepts, hruns] at hacc
      have hp0 : p.1.val = 0 := by simpa using hacc
      have hppos : 0 < p.2.val := hpos_end p (hruns ▸ List.mem_cons_self)
      have hdec := hsnd.2
      rw [hruns] at hdec
      simp only [fromFinRuns, List.map_cons, rleDecode, hp0] at hdec
      cases hp2 : p.2.val with
      | zero => omega
      | succ m =>
          rw [hp2, List.replicate_succ, List.cons_append] at hdec
          rw [← hdec] at hv_end ⊢
          exact stackLe_zero_of_valid_cons_zero hv_end

/-! ============================================================================
    SECTION 3B: Constructive Polynomial Table Size Bound
    ============================================================================ -/

def runBase (d L : Nat) : Nat := (d + 1) * (L + 1)

theorem runBase_pos (d L : Nat) : 0 < runBase d L := by
  unfold runBase
  exact Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos L)

theorem runBase_pow_pos (d L k : Nat) : 0 < (runBase d L) ^ k :=
  Nat.pow_pos (runBase_pos d L)

/-- Pack a single run `(sym, cnt) : Fin (d+1) × Fin (L+1)` into `Nat < runBase d L`. -/
def packRun {d L : Nat} (p : Fin (d + 1) × Fin (L + 1)) : Nat :=
  p.1.val * (L + 1) + p.2.val

theorem packRun_lt {d L : Nat} (p : Fin (d + 1) × Fin (L + 1)) :
    packRun p < runBase d L := by
  unfold packRun runBase
  have h1 : p.1.val + 1 ≤ d + 1 := p.1.isLt
  have h2 : p.2.val < L + 1 := p.2.isLt
  have h3 : (p.1.val + 1) * (L + 1) ≤ (d + 1) * (L + 1) := Nat.mul_le_mul_right (L + 1) h1
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

theorem packRun_inj {d L : Nat} {p q : Fin (d + 1) × Fin (L + 1)}
    (h : packRun p = packRun q) : p = q := by
  unfold packRun at h
  have hp2 : p.2.val < L + 1 := p.2.isLt
  have hq2 : q.2.val < L + 1 := q.2.isLt
  have hdiv : p.1.val = q.1.val := by
    have h1 : (p.1.val * (L + 1) + p.2.val) / (L + 1) = (q.1.val * (L + 1) + q.2.val) / (L + 1) :=
      congrArg (· / (L + 1)) h
    rw [Nat.mul_comm p.1.val (L + 1), Nat.mul_comm q.1.val (L + 1)] at h1
    rw [Nat.mul_add_div (Nat.succ_pos L), Nat.mul_add_div (Nat.succ_pos L)] at h1
    rw [Nat.div_eq_of_lt hp2, Nat.div_eq_of_lt hq2] at h1
    omega
  have hmod : p.2.val = q.2.val := by
    rw [hdiv] at h
    omega
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

/-- Pack a list of `r` runs in base `runBase d L` to a natural `< (runBase d L)^r`. -/
def packRuns {d L : Nat} : List (Fin (d + 1) × Fin (L + 1)) → Nat
  | [] => 0
  | p :: tl => packRun p + runBase d L * packRuns tl

theorem packRuns_lt {d L : Nat} : ∀ (xs : List (Fin (d + 1) × Fin (L + 1))),
    packRuns xs < (runBase d L) ^ xs.length
  | [] => by simp [packRuns]
  | p :: tl => by
      simp only [packRuns, List.length_cons, Nat.pow_succ]
      have hp := packRun_lt p
      have htl := packRuns_lt tl
      have hmul : runBase d L * (packRuns tl + 1) ≤ runBase d L * (runBase d L) ^ tl.length :=
        Nat.mul_le_mul_left (runBase d L) htl
      rw [Nat.mul_add, Nat.mul_one] at hmul
      rw [Nat.mul_comm ((runBase d L) ^ tl.length) (runBase d L)]
      omega

theorem packRuns_inj {d L : Nat} :
    ∀ {xs ys : List (Fin (d + 1) × Fin (L + 1))},
      xs.length = ys.length → packRuns xs = packRuns ys → xs = ys
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | p :: xs, q :: ys, hlen, hpack => by
      simp only [packRuns] at hpack
      have hp := packRun_lt p
      have hq := packRun_lt q
      have hB := runBase_pos d L
      have hmod : packRun p = packRun q := by
        have hm : (packRun p + runBase d L * packRuns xs) % runBase d L =
                  (packRun q + runBase d L * packRuns ys) % runBase d L :=
          congrArg (· % runBase d L) hpack
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hm
        rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at hm
        exact hm
      have hdiv : packRuns xs = packRuns ys := by
        rw [hmod] at hpack
        have hmul : runBase d L * packRuns xs = runBase d L * packRuns ys := by omega
        exact Nat.eq_of_mul_eq_mul_left hB hmul
      have hpq : p = q := packRun_inj hmod
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      rw [hpq, packRuns_inj hlen' hdiv]

theorem pow_mono_right {base m n : Nat} (hb : 0 < base) (hmn : m ≤ n) :
    base ^ m ≤ base ^ n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
      rw [Nat.pow_succ]
      have h1 : base ^ k * 1 ≤ base ^ k * base := Nat.mul_le_mul_left (base ^ k) hb
      rw [Nat.mul_one] at h1
      exact Nat.le_trans ih h1

/-- Explicit injective state-table encoding of `RunCutState d b L` into
    `Fin ((b + 1) * ((d + 1) * (L + 1)) ^ b)`. -/
def encodeRunCut {d b L : Nat} (st : RunCutState d b L) :
    Fin ((b + 1) * ((d + 1) * (L + 1)) ^ b) :=
  let P := ((d + 1) * (L + 1)) ^ b
  have hpack_lt : packRuns st.runs < P :=
    Nat.lt_of_lt_of_le (packRuns_lt st.runs) (pow_mono_right (runBase_pos d L) st.len_le)
  have hlen_lt : st.runs.length + 1 ≤ b + 1 := Nat.succ_le_succ st.len_le
  have hbound : st.runs.length * P + packRuns st.runs < (b + 1) * P := by
    have hmul : (st.runs.length + 1) * P ≤ (b + 1) * P := Nat.mul_le_mul_right P hlen_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  ⟨st.runs.length * P + packRuns st.runs, hbound⟩

theorem encodeRunCut_injective {d b L : Nat} :
    ∀ {s1 s2 : RunCutState d b L}, encodeRunCut s1 = encodeRunCut s2 → s1 = s2 := by
  intro s1 s2 heq
  have hval : (encodeRunCut s1).val = (encodeRunCut s2).val := congrArg Fin.val heq
  simp only [encodeRunCut] at hval
  have hP : 0 < ((d + 1) * (L + 1)) ^ b := runBase_pow_pos d L b
  have hp1 : packRuns s1.runs < ((d + 1) * (L + 1)) ^ b :=
    Nat.lt_of_lt_of_le (packRuns_lt s1.runs) (pow_mono_right (runBase_pos d L) s1.len_le)
  have hp2 : packRuns s2.runs < ((d + 1) * (L + 1)) ^ b :=
    Nat.lt_of_lt_of_le (packRuns_lt s2.runs) (pow_mono_right (runBase_pos d L) s2.len_le)
  have hlen : s1.runs.length = s2.runs.length := by
    have hd : (s1.runs.length * ((d + 1) * (L + 1)) ^ b + packRuns s1.runs) / (((d + 1) * (L + 1)) ^ b) =
              (s2.runs.length * ((d + 1) * (L + 1)) ^ b + packRuns s2.runs) / (((d + 1) * (L + 1)) ^ b) :=
      congrArg (· / (((d + 1) * (L + 1)) ^ b)) hval
    rw [Nat.mul_comm s1.runs.length _, Nat.mul_comm s2.runs.length _] at hd
    rw [Nat.mul_add_div hP, Nat.mul_add_div hP, Nat.div_eq_of_lt hp1, Nat.div_eq_of_lt hp2] at hd
    omega
  have hpack : packRuns s1.runs = packRuns s2.runs := by
    rw [hlen] at hval
    omega
  have hruns : s1.runs = s2.runs := packRuns_inj hlen hpack
  cases s1; cases s2
  simp only at hruns
  subst hruns
  rfl

/-- **Theorem 3 (`theorem_bounded_run_count_poly_table`)**:
    For any timestamp alphabet size `d`, run-count bound `b ≥ 1`, and run-length bound `L ≥ 1`:
    1. (Polynomial Table Bound) The entire state space `RunCutState d b L` of the deterministic
       run-bounded cut automaton injects constructively into `Fin ((b + 1) * ((d + 1) * (L + 1)) ^ b)`.
    2. (One-Sided Safety) Acceptance on any valid word `w` from `[0]` implies `evalWord w [0] ≥ [0]`.
    3. (100% Resolution on `(b, L)`-Bounded Trajectories) For every valid word `w` whose trajectory
       from `[0]` stays within `b` runs of length `≤ L` (over symbols `≤ d`), the deterministic
       run-bounded cut automaton accepts `w` if and only if `evalWord w [0] ≥ [0]`. -/
theorem theorem_bounded_run_count_poly_table (d b L : Nat) (hb : 1 ≤ b) (hL : 1 ≤ L) :
    (∀ s1 s2 : RunCutState d b L, encodeRunCut s1 = encodeRunCut s2 → s1 = s2) ∧
    (∀ w : List Letter, ValidWord w →
      runBoundedAccepts (runBoundedEval d b L w (embedBounded d b L [0])) = true →
      StackLe [0] (evalWord w [0])) ∧
    (∀ w : List Letter, ValidWord w → TrajBounded d b L w [0] →
      (runBoundedAccepts (runBoundedEval d b L w (embedBounded d b L [0])) = true ↔
        StackLe [0] (evalWord w [0]))) := by
  refine ⟨fun s1 s2 h => encodeRunCut_injective h, ?_, ?_⟩
  · intro w hw hacc
    exact runBoundedAccepts_sound_from_base hb hL hw hacc
  · intro w hw htb
    rw [runBoundedEval_exact_on_bounded hw .zero_end htb]
    have hv_end : ValidStack (evalWord w [0]) := evalWord_valid hw .zero_end
    have htb_end : BoundedStack d b L (evalWord w [0]) := by
      have aux : ∀ (u : List Letter) (s : List Nat),
          TrajBounded d b L u s → BoundedStack d b L (evalWord u s) := by
        intro u
        induction u with
        | nil => intro s h; exact h
        | cons a u ih => intro s h; exact ih (actLetter a s) h.2
      exact aux w [0] htb
    exact embedBounded_accepts_iff hv_end htb_end

end BetaFreeHybridSoundness
