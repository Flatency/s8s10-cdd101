/-
  Track 47C — Standalone `Init`-Only Lean 4.24.0 Machine-Checked Proof (zero extra deps):
  `PrefixAlt/Rank.md` Local Online Alphabet Reuse Soundness, Tightness Counterexamples,
  High-Ray S8S10 Bisimulation (`onlineRankReuse_preserves_all_PN_trichotomies`),
  and Hierarchical DAG-SLP `GramCut_NT` + `CRTMacro` Soundness & Compression.

  Structure:
    SECTION 1: Concrete Valid Stacks, Strict Order `StackLt`, Automorphisms `actPos`/`actNeg`,
               High-Ray `[1, ∞)` & Shift `σ(s) = 0 :: s` (`sigma_sandwich`, `shiftWord`).
    SECTION 2: `PrefixAlt/Rank.md` Visibility Bound Automaton `F_{a,b}(h)`, Dominance by
               Conservative `maxIdx + 1`, and Exact High-Ray Theorems for `LA` & `LN`.
    SECTION 3: Adversarial Tightness & Counterexamples (`e = 1`, non-canceling `e = F(0)`,
               tightness for every `k ≥ 1`, and legal `e < maxIdx` low-region flip witness).
    SECTION 4: Abstract `HighRayModel`, Concrete Positive Rational `[w]X` Model (`PosRat`),
               Gauge & Distribution-Fan Dominance, Concrete S8S10 Expression Evaluators
               (`evalRank`, `evalMaxTs`, `evalFresh`, `evalBetaFreeRat`), and Bisimulation
               (`onlineRankReuse_preserves_all_PN_trichotomies` & `trace_bisimulation`).
    SECTION 5: Hierarchical DAG-SLP `GramCut_NT` Store (`DagRule`, `DagWF`, `expandDagAt`),
               Bidirectional `OrderCut` Trichotomy Soundness (`lt`/`eq`/`gt` + mutual
               exclusivity), Exponential DAG Compression (`2^n`), and `CRTMacro` Periodic
               Product Soundness & `O(p + q)` Additive Space/Time Theorem.
-/

namespace S8S10.LocalRankAndGramCut

/-! ============================================================================
    SECTION 1: Concrete Valid Stacks, Strict Order, Automorphisms & High Ray
    ============================================================================ -/

/-- Valid concrete timestamp stacks (top of stack at head of list):
    non-empty, ending with `0`, and adjacent positive symbols are non-increasing. -/
inductive ValidStack : List Nat → Prop where
  | zero_end : ValidStack [0]
  | cons_zero {s : List Nat} : ValidStack s → ValidStack (0 :: s)
  | cons_pos_zero {h : Nat} {s : List Nat} :
      ValidStack (0 :: s) → ValidStack ((h + 1) :: 0 :: s)
  | cons_pos_pos {h k : Nat} {s : List Nat} :
      k ≤ h → ValidStack ((k + 1) :: s) → ValidStack ((h + 1) :: (k + 1) :: s)

/-- Strict stack order (smaller symbol = larger point; empty sentinel `∞` is smallest). -/
inductive StackLt : List Nat → List Nat → Prop where
  | nil_cons (a : Nat) (t : List Nat) : StackLt [] (a :: t)
  | head_gt {a b : Nat} {s t : List Nat} : b < a → StackLt (a :: s) (b :: t)
  | head_eq {a : Nat} {s t : List Nat} : StackLt s t → StackLt (a :: s) (a :: t)

def StackLe (s t : List Nat) : Prop := StackLt s t ∨ s = t

/-- Three-way trichotomy outcome for `PN` queries (`<`, `=`, `>`). -/
inductive TriSign where
  | lt
  | eq
  | gt
  deriving DecidableEq, Repr

/-- Exact computable three-way comparator on concrete stacks. -/
def cmpStack : List Nat → List Nat → TriSign
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: s, b :: t =>
      if b < a then .lt
      else if a < b then .gt
      else cmpStack s t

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

theorem StackLt.asymm {s t : List Nat} (h1 : StackLt s t) (h2 : StackLt t s) : False :=
  StackLt.irrefl s (StackLt.trans h1 h2)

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

theorem StackLe.refl (s : List Nat) : StackLe s s := Or.inr rfl

theorem StackLe.trans {x y z : List Nat} (h1 : StackLe x y) (h2 : StackLe y z) : StackLe x z := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (StackLt.trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem StackLe.antisymm {x y : List Nat} (h1 : StackLe x y) (h2 : StackLe y x) : x = y := by
  rcases h1 with hlt1 | rfl
  · rcases h2 with hlt2 | heq
    · exact False.elim (StackLt.asymm hlt1 hlt2)
    · exact heq.symm
  · rfl

theorem stackLe_append_right : ∀ (p t : List Nat), StackLe p (p ++ t)
  | [], [] => Or.inr rfl
  | [], a :: t => Or.inl (.nil_cons a t)
  | a :: p, t => by
      rcases stackLe_append_right p t with hlt | heq
      · exact Or.inl (.head_eq hlt)
      · exact Or.inr (congrArg (a :: ·) heq)

theorem cmpStack_spec : ∀ s t,
    (cmpStack s t = .lt ↔ StackLt s t) ∧
    (cmpStack s t = .eq ↔ s = t) ∧
    (cmpStack s t = .gt ↔ StackLt t s)
  | [], [] =>
      ⟨Iff.intro (fun h => by cases h) (fun h => nomatch h),
       Iff.intro (fun _ => rfl) (fun _ => rfl),
       Iff.intro (fun h => by cases h) (fun h => nomatch h)⟩
  | [], b :: t =>
      ⟨Iff.intro (fun _ => .nil_cons b t) (fun _ => rfl),
       Iff.intro (fun h => by cases h) (fun h => by cases h),
       Iff.intro (fun h => by cases h) (fun h => nomatch h)⟩
  | a :: s, [] =>
      ⟨Iff.intro (fun h => by cases h) (fun h => nomatch h),
       Iff.intro (fun h => by cases h) (fun h => by cases h),
       Iff.intro (fun _ => .nil_cons a s) (fun _ => rfl)⟩
  | a :: s, b :: t => by
      simp only [cmpStack]
      by_cases hba : b < a
      · simp only [hba, ↓reduceIte]
        refine ⟨Iff.intro (fun _ => .head_gt hba) (fun _ => trivial),
                Iff.intro (fun h => by cases h) (fun h => by injection h with h1; omega),
                Iff.intro (fun h => by cases h) (fun h => by cases h with | head_gt h2 => omega | head_eq _ => omega)⟩
      · by_cases hab : a < b
        · simp only [hba, hab, ↓reduceIte]
          refine ⟨Iff.intro (fun h => by cases h) (fun h => by cases h with | head_gt h2 => omega | head_eq _ => omega),
                  Iff.intro (fun h => by cases h) (fun h => by injection h with h1; omega),
                  Iff.intro (fun _ => .head_gt hab) (fun _ => trivial)⟩
        · have heq : a = b := by omega
          subst heq
          simp only [hba, ↓reduceIte]
          have ih := cmpStack_spec s t
          refine ⟨Iff.intro (fun h => .head_eq (ih.1.mp h)) (fun h => by
                    cases h with
                    | head_gt h2 => omega
                    | head_eq h2 => exact ih.1.mpr h2),
                  Iff.intro (fun h => congrArg (a :: ·) (ih.2.1.mp h)) (fun h => by
                    injection h with _ h2; exact ih.2.1.mpr h2),
                  Iff.intro (fun h => .head_eq (ih.2.2.mp h)) (fun h => by
                    cases h with
                    | head_gt h2 => omega
                    | head_eq h2 => exact ih.2.2.mpr h2)⟩

/-- Exact action of positive generator `X_e` (`e ≥ 1`). -/
def actPos (e : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: [] => e :: [0]
  | 0 :: c :: rest =>
      if c < e then c :: rest
      else if c = e then e :: 0 :: rest
      else e :: 0 :: c :: rest
  | (h + 1) :: rest =>
      if e < h + 1 then (h + 1) :: rest
      else e :: (h + 1) :: rest

/-- Exact action of inverse generator `X_e⁻¹` (`e ≥ 1`). -/
def actNeg (e : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: rest => 0 :: 0 :: rest
  | (h + 1) :: rest =>
      if e < h + 1 then (h + 1) :: rest
      else if h + 1 < e then 0 :: (h + 1) :: rest
      else
        match rest with
        | [] => []
        | 0 :: [] => [0]
        | 0 :: c :: rest2 =>
            if e < c then 0 :: c :: rest2
            else 0 :: e :: c :: rest2
        | (c + 1) :: rest2 => (c + 1) :: rest2

theorem actPos_valid {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actPos e s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  cases hv with
  | zero_end => exact .cons_pos_zero .zero_end
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end => simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]; exact .zero_end
      | @cons_zero u hvu => simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]; exact .cons_zero hvu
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
      simp only [actPos]; split
      · exact .cons_pos_zero hvu
      · exact .cons_pos_pos (by omega) (.cons_pos_zero hvu)
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actPos]; split
      · exact .cons_pos_pos hkh hvu
      · exact .cons_pos_pos (by omega) (.cons_pos_pos hkh hvu)

theorem actNeg_valid {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actNeg e s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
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
                  simp only [h0, ↓reduceIte]; exact .cons_zero (.cons_pos_zero .zero_end)
              | @cons_zero w hvw =>
                  have h0 : ¬ m + 1 < 0 := by omega
                  simp only [h0, ↓reduceIte]; exact .cons_zero (.cons_pos_zero (.cons_zero hvw))
              | @cons_pos_zero c w hvw =>
                  by_cases hmc : m + 1 < c + 1
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_zero hvw)
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_zero hvw))
              | @cons_pos_pos c k w hkc hvw =>
                  by_cases hmc : m + 1 < c + 1
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos hkc hvw)
                  · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_pos hkc hvw))
  | @cons_pos_pos h k u hkh hvu =>
      simp only [actNeg]; split
      · exact .cons_pos_pos hkh hvu
      · split
        · exact .cons_zero (.cons_pos_pos hkh hvu)
        · exact hvu

theorem actNeg_actPos {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    actNeg e (actPos e s) = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
  have h0 : ¬ m + 1 < 0 := by omega
  cases hv with
  | zero_end => simp only [actPos, actNeg, hnm, ↓reduceIte]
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
      | @cons_pos_pos c k u hkc _ =>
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
  | @cons_pos_zero h u _ =>
      simp only [actPos]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actNeg]
      · simp only [hih, ↓reduceIte, actNeg, hnm]
  | @cons_pos_pos h k u _ _ =>
      simp only [actPos]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actNeg]
      · simp only [hih, ↓reduceIte, actNeg, hnm]

theorem actPos_actNeg {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    actPos e (actNeg e s) = s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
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
              | @cons_pos_zero c w _ =>
                  by_cases hhc : h + 1 < c + 1
                  · have hnc : ¬ c + 1 < h + 1 := by omega
                    have hne : c + 1 ≠ h + 1 := by omega
                    simp only [hhc, ↓reduceIte, actPos, hnc, hne]
                  · simp only [hhc, ↓reduceIte, actPos, hnm]
              | @cons_pos_pos c k w _ _ =>
                  by_cases hhc : h + 1 < c + 1
                  · have hnc : ¬ c + 1 < h + 1 := by omega
                    have hne : c + 1 ≠ h + 1 := by omega
                    simp only [hhc, ↓reduceIte, actPos, hnc, hne]
                  · simp only [hhc, ↓reduceIte, actPos, hnm]
  | @cons_pos_pos h k u hkh _ =>
      simp only [actNeg]
      by_cases hih : m + 1 < h + 1
      · simp only [hih, ↓reduceIte, actPos]
      · by_cases hhi : h + 1 < m + 1
        · simp only [hih, hhi, ↓reduceIte, actPos]
        · have heq : h = m := by omega
          subst heq
          have hnk : ¬ h + 1 < k + 1 := by omega
          simp only [hih, ↓reduceIte, actPos, hnk]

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
    | @cons_pos_zero c _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt (by omega)
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_gt hih
          · simp only [hc, hce, ↓reduceIte]; exact .head_gt hih
    | @cons_pos_pos c _ _ _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt (by omega)
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_gt hih
          · simp only [hc, hce, ↓reduceIte]; exact .head_gt hih
  · simp only [hih, ↓reduceIte]
    cases hvv with
    | zero_end => simp only [hi, ↓reduceIte]; exact .head_gt hi
    | cons_zero _ => simp only [hi, ↓reduceIte]; exact .head_gt hi
    | @cons_pos_zero c _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt hc
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
          · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
    | @cons_pos_pos c _ _ _ _ =>
        by_cases hc : c + 1 < i
        · simp only [hc, ↓reduceIte]; exact .head_gt hc
        · by_cases hce : c + 1 = i
          · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
          · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))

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

private theorem actPos_zero_pos_lt_zero_pos {i c1 c2 : Nat} {u1 u2 : List Nat}
    (hvu2 : ValidStack ((c2 + 1) :: u2))
    (huv : StackLt ((c1 + 1) :: u1) ((c2 + 1) :: u2)) :
    StackLt (actPos i (0 :: (c1 + 1) :: u1)) (actPos i (0 :: (c2 + 1) :: u2)) := by
  have hni : ¬ i < i := Nat.lt_irrefl i
  simp only [actPos]
  by_cases h1 : c1 + 1 < i
  · have h2 : c2 + 1 < i := by
      cases huv with | head_gt hltc => omega | head_eq _ => exact h1
    simp only [h1, h2, ↓reduceIte]; exact huv
  · by_cases h1e : c1 + 1 = i
    · by_cases h2 : c2 + 1 < i
      · simp only [h1e, hni, h2, ↓reduceIte]; exact .head_gt h2
      · have h2e : c2 + 1 = i := by
          cases huv with | head_gt hltc => omega | head_eq _ => omega
        have hu12 : StackLt u1 u2 := by
          cases huv with | head_gt hltc => omega | head_eq hsub => exact hsub
        simp only [h1e, h2e, hni, ↓reduceIte]
        exact .head_eq (.head_eq hu12)
    · have hic1 : i < c1 + 1 := by omega
      by_cases h2 : c2 + 1 < i
      · simp only [h1, h1e, h2, ↓reduceIte]; exact .head_gt h2
      · by_cases h2e : c2 + 1 = i
        · simp only [h1, h1e, h2e, hni, ↓reduceIte]
          apply StackLt.head_eq; apply StackLt.head_eq
          cases hvu2 with
          | cons_pos_zero _ => exact .head_gt (Nat.zero_lt_succ c1)
          | @cons_pos_pos _ k _ hkc _ => exact .head_gt (by omega)
        · simp only [h1, h1e, h2, h2e, ↓reduceIte]
          exact .head_eq (.head_eq huv)

theorem actPos_strict_mono {i : Nat} (hi : 0 < i) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actPos i s) (actPos i t) := by
  have hni : ¬ i < i := Nat.lt_irrefl i
  cases hvs with
  | zero_end =>
      cases hvt with
      | zero_end => exact False.elim (StackLt.irrefl _ hlt)
      | @cons_zero v hvv =>
          cases hvv with
          | zero_end => simp only [actPos, hi, ↓reduceIte]; exact .head_gt hi
          | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact .head_gt hi
          | @cons_pos_zero c w _ =>
              simp only [actPos]
              by_cases hc : c + 1 < i
              · simp only [hc, ↓reduceIte]; exact .head_gt hc
              · by_cases hce : c + 1 = i
                · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons _ _))
                · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons _ _))
          | @cons_pos_pos c k w _ _ =>
              simp only [actPos]
              by_cases hc : c + 1 < i
              · simp only [hc, ↓reduceIte]; exact .head_gt hc
              · by_cases hce : c + 1 = i
                · simp only [hce, hni, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons _ _))
                · simp only [hc, hce, ↓reduceIte]; exact .head_eq (.head_eq (.nil_cons _ _))
      | cons_pos_zero _ => cases hlt with | head_gt h2 => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt h2 => omega
  | @cons_zero u hvu =>
      cases hvt with
      | zero_end =>
          cases hlt with | head_gt h2 => omega | head_eq hsub => exact nomatch hsub
      | @cons_zero v hvv =>
          have huv : StackLt u v := by cases hlt with | head_gt h2 => omega | head_eq h2 => exact h2
          cases hvu with
          | zero_end =>
              cases hvv with
              | zero_end => exact False.elim (StackLt.irrefl _ huv)
              | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact huv
              | cons_pos_zero _ => cases huv with | head_gt h2 => omega
              | cons_pos_pos _ _ => cases huv with | head_gt h2 => omega
          | cons_zero _ =>
              cases hvv with
              | zero_end => cases huv with | head_gt h2 => omega | head_eq h2 => exact nomatch h2
              | cons_zero _ => simp only [actPos, hi, ↓reduceIte]; exact huv
              | cons_pos_zero _ => cases huv with | head_gt h2 => omega
              | cons_pos_pos _ _ => cases huv with | head_gt h2 => omega
          | @cons_pos_zero c1 w1 _ =>
              cases hvv with
              | zero_end =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases hc : c1 + 1 < i
                  · simp only [hc, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases hce : c1 + 1 = i
                    · simp only [hce, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [hc, hce, ↓reduceIte]; exact .head_gt hi
              | cons_zero _ =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases hc : c1 + 1 < i
                  · simp only [hc, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases hce : c1 + 1 = i
                    · simp only [hce, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [hc, hce, ↓reduceIte]; exact .head_gt hi
              | @cons_pos_zero c2 w2 hw2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_zero hw2) huv
              | @cons_pos_pos c2 k2 w2 hkc2 hw2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_pos hkc2 hw2) huv
          | @cons_pos_pos c1 k1 w1 _ _ =>
              cases hvv with
              | zero_end =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases hc : c1 + 1 < i
                  · simp only [hc, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases hce : c1 + 1 = i
                    · simp only [hce, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [hc, hce, ↓reduceIte]; exact .head_gt hi
              | cons_zero _ =>
                  simp only [actPos, hi, ↓reduceIte]
                  by_cases hc : c1 + 1 < i
                  · simp only [hc, ↓reduceIte]; exact .head_gt (Nat.zero_lt_succ c1)
                  · by_cases hce : c1 + 1 = i
                    · simp only [hce, hni, ↓reduceIte]; exact .head_gt hi
                    · simp only [hc, hce, ↓reduceIte]; exact .head_gt hi
              | @cons_pos_zero c2 w2 hw2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_zero hw2) huv
              | @cons_pos_pos c2 k2 w2 hkc2 hw2 =>
                  exact actPos_zero_pos_lt_zero_pos (.cons_pos_pos hkc2 hw2) huv
      | cons_pos_zero _ => cases hlt with | head_gt h2 => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt h2 => omega
  | @cons_pos_zero h u _ =>
      cases hvt with
      | zero_end =>
          simp only [actPos]
          by_cases hih : i < h + 1
          · simp only [hih, ↓reduceIte]; exact .head_gt hih
          · simp only [hih, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
      | @cons_zero v hvv => exact actPos_pos_lt_zero hi hvv
      | cons_pos_zero _ => exact actPos_pos_lt_pos hlt
      | cons_pos_pos _ _ => exact actPos_pos_lt_pos hlt
  | @cons_pos_pos h k u _ _ =>
      cases hvt with
      | zero_end =>
          simp only [actPos]
          by_cases hih : i < h + 1
          · simp only [hih, ↓reduceIte]; exact .head_gt hih
          · simp only [hih, ↓reduceIte]; exact .head_eq (.head_gt (Nat.zero_lt_succ h))
      | @cons_zero v hvv => exact actPos_pos_lt_zero hi hvv
      | cons_pos_zero _ => exact actPos_pos_lt_pos hlt
      | cons_pos_pos _ _ => exact actPos_pos_lt_pos hlt

theorem actNeg_strict_mono {i : Nat} (hi : 0 < i) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actNeg i s) (actNeg i t) := by
  have hvns : ValidStack (actNeg i s) := actNeg_valid hi hvs
  have hvnt : ValidStack (actNeg i t) := actNeg_valid hi hvt
  rcases StackLt.trichotomy (actNeg i s) (actNeg i t) with h1 | heq | h2
  · exact h1
  · have hs : s = t := by
      rw [← actPos_actNeg hi hvs, ← actPos_actNeg hi hvt, heq]
    subst hs; exact False.elim (StackLt.irrefl _ hlt)
  · have hback : StackLt t s := by
      have hp := actPos_strict_mono hi hvnt hvns h2
      rw [actPos_actNeg hi hvt, actPos_actNeg hi hvs] at hp
      exact hp
    exact False.elim (StackLt.asymm hlt hback)

/-- Signed letters and words. -/
inductive Letter where
  | pos (e : Nat)
  | neg (e : Nat)
  deriving DecidableEq, Repr

def Letter.idx : Letter → Nat
  | .pos e => e
  | .neg e => e

def Letter.isValid (a : Letter) : Prop := 0 < a.idx

def invLetter : Letter → Letter
  | .pos e => .neg e
  | .neg e => .pos e

def actLetter : Letter → List Nat → List Nat
  | .pos e, s => actPos e s
  | .neg e, s => actNeg e s

def ValidWord (w : List Letter) : Prop := ∀ a ∈ w, a.isValid

def evalWord : List Letter → List Nat → List Nat
  | [], s => s
  | a :: ws, s => evalWord ws (actLetter a s)

def invWord (w : List Letter) : List Letter :=
  (w.map invLetter).reverse

def shiftWord (k : Nat) : List Letter :=
  List.replicate k (.neg 1)

theorem actLetter_valid {a : Letter} (ha : a.isValid) {s : List Nat} (hv : ValidStack s) :
    ValidStack (actLetter a s) := by
  cases a with
  | pos e => exact actPos_valid ha hv
  | neg e => exact actNeg_valid ha hv

theorem actLetter_strict_mono {a : Letter} (ha : a.isValid) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (actLetter a s) (actLetter a t) := by
  cases a with
  | pos e => exact actPos_strict_mono ha hvs hvt hlt
  | neg e => exact actNeg_strict_mono ha hvs hvt hlt

theorem actLetter_inv_left {a : Letter} (ha : a.isValid) {s : List Nat} (hv : ValidStack s) :
    actLetter (invLetter a) (actLetter a s) = s := by
  cases a with
  | pos e => exact actNeg_actPos ha hv
  | neg e => exact actPos_actNeg ha hv

theorem actLetter_inv_right {a : Letter} (ha : a.isValid) {s : List Nat} (hv : ValidStack s) :
    actLetter a (actLetter (invLetter a) s) = s := by
  cases a with
  | pos e => exact actPos_actNeg ha hv
  | neg e => exact actNeg_actPos ha hv

theorem evalWord_append (u v : List Letter) (s : List Nat) :
    evalWord (u ++ v) s = evalWord v (evalWord u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a us ih => exact ih (actLetter a s)

theorem validWord_append {u v : List Letter} (hu : ValidWord u) (hv : ValidWord v) :
    ValidWord (u ++ v) := by
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact hu a h1
  · exact hv a h2

theorem invWord_valid {w : List Letter} (hw : ValidWord w) : ValidWord (invWord w) := by
  intro a ha
  unfold invWord at ha
  rw [List.mem_reverse, List.mem_map] at ha
  rcases ha with ⟨b, hb, rfl⟩
  have hbv := hw b hb
  cases b <;> exact hbv

theorem invWord_append (u v : List Letter) :
    invWord (u ++ v) = invWord v ++ invWord u := by
  unfold invWord
  rw [List.map_append, List.reverse_append]

theorem invWord_invWord (w : List Letter) : invWord (invWord w) = w := by
  unfold invWord
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hid : invLetter ∘ invLetter = id := by
    funext a; cases a <;> rfl
  rw [hid, List.map_id]

theorem shiftWord_valid (k : Nat) : ValidWord (shiftWord k) := by
  intro a ha
  unfold shiftWord at ha
  have heq := List.eq_of_mem_replicate ha
  subst heq
  exact Nat.zero_lt_one

theorem evalWord_valid {w : List Letter} (hw : ValidWord w) {s : List Nat} (hv : ValidStack s) :
    ValidStack (evalWord w s) := by
  induction w generalizing s with
  | nil => exact hv
  | cons a ws ih =>
      exact ih (fun b hb => hw b (by simp [hb])) (actLetter_valid (hw a (by simp)) hv)

theorem evalWord_inv_left {w : List Letter} (hw : ValidWord w) {s : List Nat} (hv : ValidStack s) :
    evalWord (invWord w) (evalWord w s) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons a ws ih =>
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have hinv : invWord (a :: ws) = invWord ws ++ [invLetter a] := by
        simp only [invWord, List.map_cons, List.reverse_cons]
      rw [hinv, evalWord_append]
      simp only [evalWord]
      rw [ih hws (actLetter_valid ha hv), actLetter_inv_left ha hv]

theorem evalWord_inv_right {w : List Letter} (hw : ValidWord w) {s : List Nat} (hv : ValidStack s) :
    evalWord w (evalWord (invWord w) s) = s := by
  have h1 := evalWord_inv_left (invWord_valid hw) hv
  rw [invWord_invWord] at h1
  exact h1

theorem evalWord_strict_mono {w : List Letter} (hw : ValidWord w) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    StackLt (evalWord w s) (evalWord w t) := by
  induction w generalizing s t with
  | nil => exact hlt
  | cons a ws ih =>
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      exact ih hws (actLetter_valid ha hvs) (actLetter_valid ha hvt)
        (actLetter_strict_mono ha hvs hvt hlt)

theorem evalWord_lt_iff {w : List Letter} (hw : ValidWord w) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) :
    StackLt (evalWord w s) (evalWord w t) ↔ StackLt s t := by
  constructor
  · intro hlt
    have hback := evalWord_strict_mono (invWord_valid hw) (evalWord_valid hw hvs)
      (evalWord_valid hw hvt) hlt
    rw [evalWord_inv_left hw hvs, evalWord_inv_left hw hvt] at hback
    exact hback
  · exact evalWord_strict_mono hw hvs hvt

theorem evalWord_le_iff {w : List Letter} (hw : ValidWord w) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) :
    StackLe (evalWord w s) (evalWord w t) ↔ StackLe s t := by
  constructor
  · rintro (hlt | heq)
    · exact Or.inl ((evalWord_lt_iff hw hvs hvt).mp hlt)
    · have h := congrArg (evalWord (invWord w)) heq
      rw [evalWord_inv_left hw hvs, evalWord_inv_left hw hvt] at h
      exact Or.inr h
  · rintro (hlt | rfl)
    · exact Or.inl (evalWord_strict_mono hw hvs hvt hlt)
    · exact Or.inr rfl

theorem evalWord_cmpStack_eq {w : List Letter} (hw : ValidWord w) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) :
    cmpStack (evalWord w s) (evalWord w t) = cmpStack s t := by
  rcases StackLt.trichotomy s t with hlt | rfl | hgt
  · rw [(cmpStack_spec s t).1.mpr hlt]
    exact (cmpStack_spec _ _).1.mpr (evalWord_strict_mono hw hvs hvt hlt)
  · rw [(cmpStack_spec s s).2.1.mpr rfl, (cmpStack_spec _ _).2.1.mpr rfl]
  · rw [(cmpStack_spec s t).2.2.mpr hgt]
    exact (cmpStack_spec _ _).2.2.mpr (evalWord_strict_mono hw hvt hvs hgt)

-- High-Ray & Shift `σ(s) := 0 :: s`

def tau (s : List Nat) : Nat := s.headD 0

def HighRay (s : List Nat) : Prop := StackLe [0] s

def iterSigma : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => 0 :: iterSigma k s

theorem iterSigma_valid (k : Nat) {s : List Nat} (hv : ValidStack s) :
    ValidStack (iterSigma k s) := by
  induction k with
  | zero => exact hv
  | succ m ih => exact .cons_zero ih

theorem sigma_strict_mono {s t : List Nat} (hlt : StackLt s t) :
    StackLt (0 :: s) (0 :: t) := .head_eq hlt

theorem iterSigma_strict_mono (k : Nat) {s t : List Nat} (hlt : StackLt s t) :
    StackLt (iterSigma k s) (iterSigma k t) := by
  induction k with
  | zero => exact hlt
  | succ m ih => exact .head_eq ih

theorem lt_sigma : ∀ {s : List Nat}, ValidStack s → StackLt s (0 :: s)
  | [0], .zero_end => .head_eq (.nil_cons 0 [])
  | 0 :: _, .cons_zero hvt => .head_eq (lt_sigma hvt)
  | (h + 1) :: _, .cons_pos_zero _ => .head_gt (Nat.zero_lt_succ h)
  | (h + 1) :: _, .cons_pos_pos _ _ => .head_gt (Nat.zero_lt_succ h)

theorem zero_lt_sigma {s : List Nat} (hv : ValidStack s) : StackLt [0] (0 :: s) := by
  cases hv with
  | zero_end => exact .head_eq (.nil_cons 0 [])
  | cons_zero _ => exact .head_eq (.nil_cons 0 _)
  | cons_pos_zero _ => exact .head_eq (.nil_cons _ _)
  | cons_pos_pos _ _ => exact .head_eq (.nil_cons _ _)

theorem highRay_iff_tau_zero {s : List Nat} (hv : ValidStack s) :
    HighRay s ↔ tau s = 0 := by
  cases hv with
  | zero_end => exact ⟨fun _ => rfl, fun _ => Or.inr rfl⟩
  | cons_zero hvt =>
      refine ⟨fun _ => rfl, fun _ => Or.inl (zero_lt_sigma hvt)⟩
  | @cons_pos_zero h u _ =>
      refine ⟨fun hhr => ?_, fun ht => by simp [tau] at ht⟩
      rcases hhr with hlt | heq
      · cases hlt with | head_gt h2 => omega
      · cases heq
  | @cons_pos_pos h k u _ _ =>
      refine ⟨fun hhr => ?_, fun ht => by simp [tau] at ht⟩
      rcases hhr with hlt | heq
      · cases hlt with | head_gt h2 => omega
      · cases heq

theorem iterSigma_cons_zero (k : Nat) (s : List Nat) :
    iterSigma k (0 :: s) = 0 :: iterSigma k s := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iterSigma, ih]

/-- **Distribution-Fan Sandwich Lemma**: for ANY low-region point `x < [0]`,
    `σ^{k+1}(x)` lies strictly between `σ^k([0])` and `σ^{k+1}([0])` for all `k`. -/
theorem sigma_sandwich {x : List Nat} (hvx : ValidStack x) (hlow : StackLt x [0]) (k : Nat) :
    StackLt (iterSigma k [0]) (iterSigma (k + 1) x) ∧
    StackLt (iterSigma (k + 1) x) (iterSigma (k + 1) [0]) := by
  have h1 : StackLt [0] (0 :: x) := zero_lt_sigma hvx
  have h2 : StackLt (0 :: x) (0 :: [0]) := sigma_strict_mono hlow
  refine ⟨?_, ?_⟩
  · change StackLt (iterSigma k [0]) (0 :: iterSigma k x)
    rw [← iterSigma_cons_zero k x]
    exact iterSigma_strict_mono k h1
  · change StackLt (0 :: iterSigma k x) (0 :: iterSigma k [0])
    rw [← iterSigma_cons_zero k x, ← iterSigma_cons_zero k [0]]
    exact iterSigma_strict_mono k h2

theorem shiftWord_high_ray_exact (k : Nat) {y : List Nat}
    (hvy : ValidStack y) (hhr : HighRay y) :
    evalWord (shiftWord k) y = iterSigma k y := by
  induction k generalizing y with
  | zero => rfl
  | succ m ih =>
      have htau : tau y = 0 := (highRay_iff_tau_zero hvy).mp hhr
      unfold shiftWord at ih ⊢
      rw [List.replicate_succ]
      simp only [evalWord, actLetter]
      have hact : actNeg 1 y = 0 :: y := by
        cases hvy with
        | zero_end => rfl
        | cons_zero _ => rfl
        | cons_pos_zero _ => simp [tau] at htau
        | cons_pos_pos _ _ => simp [tau] at htau
      rw [hact]
      have hvy' : ValidStack (0 :: y) := .cons_zero hvy
      have hhr' : HighRay (0 :: y) := Or.inl (zero_lt_sigma hvy)
      have hsub := ih hvy' hhr'
      have hcomm : ∀ n s, iterSigma n (0 :: s) = 0 :: iterSigma n s := by
        intro n s
        induction n with
        | zero => rfl
        | succ r ihr => simp [iterSigma, ihr]
      rw [hsub, hcomm]
      rfl


/-! ============================================================================
    SECTION 2: `PrefixAlt/Rank.md` Online Visibility Bound Automaton & High Ray
    ============================================================================ -/

/-- Two-integer visibility bound function `[a, b]` (`PrefixAlt/Rank.md`). -/
abbrev BoundFn := Nat × Nat

def evalBound (f : BoundFn) (h : Nat) : Nat :=
  if h < f.2 then f.1 else max f.1 h

def compBound (f g : BoundFn) : BoundFn :=
  (evalBound g f.1, max f.2 g.2)

def idBound : BoundFn := (0, 0)

def letterBound : Letter → BoundFn
  | .pos e => (e, 0)
  | .neg e => (0, e)

def wordBound : List Letter → BoundFn
  | [] => idBound
  | a :: ws => compBound (letterBound a) (wordBound ws)

def maxIdx : List Letter → Nat
  | [] => 0
  | a :: ws => max a.idx (maxIdx ws)

/-- Exact `PrefixAlt/Rank.md` online rank allocators (`e = F(0) + 1`). -/
def allocBetaRank (w : List Letter) : Nat := (wordBound (invWord w)).1 + 1
def allocLNRank (u : List Letter) : Nat := (wordBound u).1 + 1

/-- Conservative `46C` online allocator (`e = maxIdx + 1`). -/
def allocMaxTs (w : List Letter) : Nat := maxIdx w + 1

theorem F_mono (f : BoundFn) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    evalBound f h₁ ≤ evalBound f h₂ := by
  simp only [evalBound]; split <;> split <;> omega

theorem F_comp_exact (f g : BoundFn) (h : Nat) :
    evalBound (compBound f g) h = evalBound g (evalBound f h) := by
  rcases f with ⟨a, b⟩; rcases g with ⟨c, d⟩
  simp only [compBound, evalBound]
  by_cases h1 : h < b <;> by_cases h3 : a < d <;> by_cases h4 : max a h < d <;>
    by_cases h5 : h < max b d <;> simp only [h1, h3, h4, h5, ↓reduceIte] <;> omega

theorem evalBound_zero (f : BoundFn) : evalBound f 0 = f.1 := by
  simp only [evalBound]; split <;> omega

theorem evalBound_id (h : Nat) : evalBound idBound h = h := by
  simp only [idBound, evalBound, Nat.not_lt_zero, ↓reduceIte]; omega

theorem actNeg_eq_cons_zero_of_tau_lt {e : Nat} {s : List Nat}
    (hv : ValidStack s) (hlt : tau s < e) :
    actNeg e s = 0 :: s := by
  cases hv with
  | zero_end => rfl
  | cons_zero _ => rfl
  | @cons_pos_zero h u _ =>
      simp only [tau, List.headD_cons] at hlt
      have hnot : ¬ e < h + 1 := by omega
      simp only [actNeg, hnot, hlt, ↓reduceIte]
  | @cons_pos_pos h k u _ _ =>
      simp only [tau, List.headD_cons] at hlt
      have hnot : ¬ e < h + 1 := by omega
      simp only [actNeg, hnot, hlt, ↓reduceIte]

theorem actPos_tau_bound {e : Nat} {s : List Nat} {h : Nat}
    (hv : ValidStack s) (hle : tau s ≤ h) :
    tau (actPos e s) ≤ evalBound (e, 0) h := by
  simp only [evalBound, Nat.not_lt_zero, ↓reduceIte]
  cases hv with
  | zero_end => simp only [actPos, tau, List.headD_cons]; omega
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end =>
          simp only [actPos]; split
          · simp only [tau, List.headD_cons]; omega
          · split <;> simp only [tau, List.headD_cons] <;> omega
      | cons_zero _ =>
          simp only [actPos]; split
          · simp only [tau, List.headD_cons]; omega
          · split <;> simp only [tau, List.headD_cons] <;> omega
      | cons_pos_zero _ =>
          simp only [actPos]; split
          · simp only [tau, List.headD_cons]; omega
          · split <;> simp only [tau, List.headD_cons] <;> omega
      | cons_pos_pos _ _ =>
          simp only [actPos]; split
          · simp only [tau, List.headD_cons]; omega
          · split <;> simp only [tau, List.headD_cons] <;> omega
  | @cons_pos_zero a u _ =>
      simp only [tau, List.headD_cons] at hle
      simp only [actPos]; split <;> simp only [tau, List.headD_cons] <;> omega
  | @cons_pos_pos a k u _ _ =>
      simp only [tau, List.headD_cons] at hle
      simp only [actPos]; split <;> simp only [tau, List.headD_cons] <;> omega

theorem actNeg_tau_bound {e : Nat} {s : List Nat} {h : Nat}
    (hv : ValidStack s) (hle : tau s ≤ h) :
    tau (actNeg e s) ≤ evalBound (0, e) h := by
  simp only [evalBound]
  cases hv with
  | zero_end => simp only [actNeg, tau, List.headD_cons]; split <;> omega
  | cons_zero _ => simp only [actNeg, tau, List.headD_cons]; split <;> omega
  | @cons_pos_zero a u hvu =>
      simp only [tau, List.headD_cons] at hle
      simp only [actNeg]
      by_cases h1 : e < a + 1
      · simp only [h1, ↓reduceIte, tau, List.headD_cons]; split <;> omega
      · by_cases h2 : a + 1 < e
        · simp only [h1, h2, ↓reduceIte, tau, List.headD_cons]; split <;> omega
        · simp only [h1, h2, ↓reduceIte]
          cases hvu with
          | zero_end => simp only [tau, List.headD_cons]; split <;> omega
          | @cons_zero v hvv =>
              cases hvv with
              | zero_end =>
                  have h0 : ¬ e < 0 := by omega
                  simp only [h0, ↓reduceIte, tau, List.headD_cons]; split <;> omega
              | cons_zero _ =>
                  have h0 : ¬ e < 0 := by omega
                  simp only [h0, ↓reduceIte, tau, List.headD_cons]; split <;> omega
              | @cons_pos_zero c _ _ =>
                  by_cases hc : e < c + 1
                  · simp only [hc, ↓reduceIte, tau, List.headD_cons]; split <;> omega
                  · simp only [hc, ↓reduceIte, tau, List.headD_cons]; split <;> omega
              | @cons_pos_pos c _ _ _ _ =>
                  by_cases hc : e < c + 1
                  · simp only [hc, ↓reduceIte, tau, List.headD_cons]; split <;> omega
                  · simp only [hc, ↓reduceIte, tau, List.headD_cons]; split <;> omega
  | @cons_pos_pos a k u hka _ =>
      simp only [tau, List.headD_cons] at hle
      simp only [actNeg]
      by_cases h1 : e < a + 1
      · simp only [h1, ↓reduceIte, tau, List.headD_cons]; split <;> omega
      · by_cases h2 : a + 1 < e
        · simp only [h1, h2, ↓reduceIte, tau, List.headD_cons]; split <;> omega
        · simp only [h1, h2, ↓reduceIte, tau, List.headD_cons]; split <;> omega

theorem wordBound_sound {w : List Letter} (hw : ValidWord w)
    {s : List Nat} (hv : ValidStack s) {h : Nat} (hle : tau s ≤ h) :
    tau (evalWord w s) ≤ evalBound (wordBound w) h := by
  induction w generalizing s h with
  | nil => simp only [evalWord, wordBound, evalBound_id]; exact hle
  | cons a ws ih =>
      simp only [evalWord, wordBound, F_comp_exact]
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have hv1 : ValidStack (actLetter a s) := actLetter_valid ha hv
      have hle1 : tau (actLetter a s) ≤ evalBound (letterBound a) h := by
        cases a with
        | pos e => exact actPos_tau_bound hv hle
        | neg e => exact actNeg_tau_bound hv hle
      exact ih hws hv1 hle1

/-- Dominance of conservative `maxIdx` over `PrefixAlt/Rank.md`'s visibility bound `F_w(0)`. -/
theorem wordBound_fst_le_maxIdx (w : List Letter) :
    (wordBound w).1 ≤ maxIdx w := by
  induction w with
  | nil => simp [wordBound, idBound, maxIdx]
  | cons a ws ih =>
      simp only [wordBound, compBound, evalBound, maxIdx]
      cases a with
      | pos e =>
          simp only [letterBound, Letter.idx]
          split <;> omega
      | neg e =>
          simp only [letterBound, Letter.idx]
          split <;> omega

theorem maxIdx_append (u v : List Letter) : maxIdx (u ++ v) = max (maxIdx u) (maxIdx v) := by
  induction u with
  | nil => simp [maxIdx]
  | cons a us ih => simp [maxIdx, ih, Nat.max_assoc]

theorem maxIdx_invWord (w : List Letter) : maxIdx (invWord w) = maxIdx w := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
      have hinv : invWord (a :: ws) = invWord ws ++ [invLetter a] := by
        simp only [invWord, List.map_cons, List.reverse_cons]
      rw [hinv, maxIdx_append, ih]
      have hidx : (invLetter a).idx = a.idx := by cases a <;> rfl
      simp only [maxIdx, hidx, Nat.max_zero]
      exact Nat.max_comm _ _

/-- **Main High-Ray Beta Theorem (`PrefixAlt/Rank.md`)**:
    For EVERY `ValidWord w`, ANY `e > F_{w⁻¹}(0)` (in particular `allocBetaRank w`),
    and EVERY high-ray valid stack `y ≥ [0]`, `(X_e · w)⁻¹(y) = 0 :: w⁻¹(y)`. -/
theorem theorem_rank_beta_high_ray_exact
    (w : List Letter) (hw : ValidWord w) (e : Nat)
    (hguard : (wordBound (invWord w)).1 < e)
    (y : List Nat) (hvy : ValidStack y) (hhr : HighRay y) :
    evalWord (invWord (.pos e :: w)) y = 0 :: evalWord (invWord w) y := by
  have htau0 : tau y = 0 := (highRay_iff_tau_zero hvy).mp hhr
  have hinv_eq : invWord (.pos e :: w) = invWord w ++ [.neg e] := by
    simp only [invWord, List.map_cons, invLetter, List.reverse_cons]
  rw [hinv_eq, evalWord_append]
  have hvw : ValidWord (invWord w) := invWord_valid hw
  have hv_mid : ValidStack (evalWord (invWord w) y) := evalWord_valid hvw hvy
  have htau_mid : tau (evalWord (invWord w) y) ≤ (wordBound (invWord w)).1 := by
    have h1 := wordBound_sound hvw hvy (h := 0) (by omega)
    rwa [evalBound_zero] at h1
  exact actNeg_eq_cons_zero_of_tau_lt hv_mid (Nat.lt_of_le_of_lt htau_mid hguard)

/-- **Main High-Ray LN Theorem (`PrefixAlt/Rank.md`)**:
    For EVERY `ValidWord u`, ANY `e > F_u(0)` (in particular `allocLNRank u`),
    and EVERY high-ray valid stack `y ≥ [0]`, `(u · X_e⁻¹)(y) = 0 :: u(y)`. -/
theorem theorem_rank_ln_high_ray_exact
    (u : List Letter) (hu : ValidWord u) (e : Nat)
    (hguard : (wordBound u).1 < e)
    (y : List Nat) (hvy : ValidStack y) (hhr : HighRay y) :
    evalWord (u ++ [.neg e]) y = 0 :: evalWord u y := by
  have htau0 : tau y = 0 := (highRay_iff_tau_zero hvy).mp hhr
  rw [evalWord_append]
  have hv_mid : ValidStack (evalWord u y) := evalWord_valid hu hvy
  have htau_mid : tau (evalWord u y) ≤ (wordBound u).1 := by
    have h1 := wordBound_sound hu hvy (h := 0) (by omega)
    rwa [evalBound_zero] at h1
  exact actNeg_eq_cons_zero_of_tau_lt hv_mid (Nat.lt_of_le_of_lt htau_mid hguard)

/-- Conservative `46C` `maxIdx + 1` allocator automatically satisfies `Rank.md`'s guard! -/
theorem theorem_maxTs_beta_high_ray_exact
    (w : List Letter) (hw : ValidWord w) (y : List Nat) (hvy : ValidStack y) (hhr : HighRay y) :
    evalWord (invWord (.pos (allocMaxTs w) :: w)) y = 0 :: evalWord (invWord w) y := by
  apply theorem_rank_beta_high_ray_exact w hw (allocMaxTs w) _ y hvy hhr
  have h1 := wordBound_fst_le_maxIdx (invWord w)
  rw [maxIdx_invWord] at h1
  unfold allocMaxTs; omega

theorem theorem_maxTs_ln_high_ray_exact
    (u : List Letter) (hu : ValidWord u) (y : List Nat) (hvy : ValidStack y) (hhr : HighRay y) :
    evalWord (u ++ [.neg (allocMaxTs u)]) y = 0 :: evalWord u y := by
  apply theorem_rank_ln_high_ray_exact u hu (allocMaxTs u) _ y hvy hhr
  have h1 := wordBound_fst_le_maxIdx u
  unfold allocMaxTs; omega


/-! ============================================================================
    SECTION 3: Adversarial Tightness & Counterexamples (Naive Reuse Fails!)
    ============================================================================ -/

/-- **Adversarial Counterexample Theorem (`[机证]` + `[证伪]`):**
    Violating `PrefixAlt/Rank.md`'s strict inequality `F(0) < e` even by `1`
    (`e = F(0)`) destroys the high-ray invariant AND falsely aliases a strict
    `COMM` (`TriSign.gt`) into `ANN` (`TriSign.eq`)!
      1. Adjacent collapse (`w = [X_1⁻¹]`, `F = 1`, naive `e = 1`): `B_bad⁻¹([0]) = [0]` (`eq`)
         vs exact `allocBetaRank w = 2` giving `[0, 1, 0]` (`gt`).
      2. Non-canceling off-by-one (`w = [X_1⁻¹, X_2⁻¹]`, `F = 2`, off-by-one `e = 2`,
         NO adjacent inverse pair in `B_bad = [X_2, X_1⁻¹, X_2⁻¹]`!): STILL collapses
         `B_bad⁻¹([0]) = [0]` (`eq`, false `ANN`!), vs `allocBetaRank w = 3` giving `[0, 2, 0]` (`gt`)! -/
theorem theorem_naive_rank_reuse_unsound_counterexample :
    let w1 : List Letter := [.neg 1]
    let w2 : List Letter := [.neg 1, .neg 2]
    (wordBound (invWord w1)).1 = 1 ∧
    allocBetaRank w1 = 2 ∧
    cmpStack (evalWord (invWord (.pos 1 :: w1)) [0]) [0] = .eq ∧
    cmpStack (evalWord (invWord (.pos 2 :: w1)) [0]) [0] = .gt ∧
    (wordBound (invWord w2)).1 = 2 ∧
    allocBetaRank w2 = 3 ∧
    cmpStack (evalWord (invWord (.pos 2 :: w2)) [0]) [0] = .eq ∧
    cmpStack (evalWord (invWord (.pos 3 :: w2)) [0]) [0] = .gt := by
  decide

/-- **Parametric Sharpness Theorem**: for EVERY `k ≥ 1`, taking `w_k = [X_k⁻¹]` gives
    `F_{w_k⁻¹}(0) = k`, choosing `e = k` breaks the high-ray equation (`B⁻¹([0]) = [0] ≠ [0, k, 0]`),
    while `e = k + 1` restores exact high-ray equality for every valid `y ≥ [0]`. -/
theorem theorem_rank_guard_tight_for_all_k (k : Nat) (hk : 0 < k) :
    let wk : List Letter := [.neg k]
    (wordBound (invWord wk)).1 = k ∧
    evalWord (invWord (.pos k :: wk)) [0] = [0] ∧
    evalWord (invWord (.pos k :: wk)) [0] ≠ 0 :: evalWord (invWord wk) [0] ∧
    (∀ y, ValidStack y → HighRay y →
      evalWord (invWord (.pos (k + 1) :: wk)) y = 0 :: evalWord (invWord wk) y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [invWord, invLetter, wordBound, letterBound, compBound, idBound, evalBound]
  · simp [invWord, invLetter, evalWord, actLetter, actPos, actNeg, hnm]
  · simp [invWord, invLetter, evalWord, actLetter, actPos, actNeg, hnm]
  · intro y hvy hhr
    apply theorem_rank_beta_high_ray_exact [.neg (m + 1)] (by intro a ha; simp at ha; subst ha; exact hk) (m + 1 + 1)
    · simp [invWord, invLetter, wordBound, letterBound, compBound, idBound, evalBound]
    · exact hvy
    · exact hhr

/-- **Strict Separation (`Rank.md` vs `maxIdx + 1`) & Low-Region Flip Witness**:
    On `w = [X_2]`, `maxIdx w = 2` yet `allocBetaRank w = 1 < 2`. Reusing `e = 1 < 2`
    strictly flips a low-region comparison against `X_2²([0])` (`>` vs `<`), while still
    preserving 100% of high-ray laws (`∀ y ≥ [0]`). -/
theorem theorem_rank_below_maxIdx_low_region_flip :
    let w : List Letter := [.pos 2]
    maxIdx w = 2 ∧
    allocBetaRank w = 1 ∧
    allocBetaRank w < maxIdx w ∧
    cmpStack (evalWord (.pos 1 :: w) [0]) (evalWord [.pos 2, .pos 2] [0]) = .gt ∧
    cmpStack (evalWord (.pos 3 :: w) [0]) (evalWord [.pos 2, .pos 2] [0]) = .lt ∧
    (∀ y, ValidStack y → HighRay y →
      evalWord (invWord (.pos 1 :: w)) y = 0 :: evalWord (invWord w) y) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro y hvy hhr
  exact theorem_rank_beta_high_ray_exact [.pos 2]
    (by intro a ha; simp at ha; subst ha; exact Nat.zero_lt_succ 1)
    1 (by decide) y hvy hhr


/-! ============================================================================
    SECTION 4: `HighRayModel`, Concrete `[w]X` Rational Model (`PosRat`),
               Gauge & Distribution Dominance, & Global S8S10 Bisimulation
    ============================================================================ -/

/-- Order-preserving bijection on `(M, lt)`. -/
structure OrdBij (M : Type) (lt : M → M → Prop) where
  fwd : M → M
  bwd : M → M
  bwd_fwd : ∀ x, bwd (fwd x) = x
  fwd_bwd : ∀ y, fwd (bwd y) = y
  fwd_lt_iff : ∀ x y, lt (fwd x) (fwd y) ↔ lt x y

def OrdBij.idBij {M : Type} {lt : M → M → Prop} : OrdBij M lt where
  fwd := id
  bwd := id
  bwd_fwd _ := rfl
  fwd_bwd _ := rfl
  fwd_lt_iff _ _ := Iff.rfl

/-- Left-to-right composition `(f · g)(x) = g(f(x))` matching S8S10 wire conventions. -/
def OrdBij.comp {M : Type} {lt : M → M → Prop} (f g : OrdBij M lt) : OrdBij M lt where
  fwd x := g.fwd (f.fwd x)
  bwd y := f.bwd (g.bwd y)
  bwd_fwd x := by rw [g.bwd_fwd, f.bwd_fwd]
  fwd_bwd y := by rw [f.fwd_bwd, g.fwd_bwd]
  fwd_lt_iff x y := (g.fwd_lt_iff (f.fwd x) (f.fwd y)).trans (f.fwd_lt_iff x y)

def OrdBij.inv {M : Type} {lt : M → M → Prop} (f : OrdBij M lt) : OrdBij M lt where
  fwd := f.bwd
  bwd := f.fwd
  bwd_fwd := f.fwd_bwd
  fwd_bwd := f.bwd_fwd
  fwd_lt_iff x y := by
    have h := f.fwd_lt_iff (f.bwd x) (f.bwd y)
    rw [f.fwd_bwd, f.fwd_bwd] at h
    exact h.symm

theorem OrdBij.fwd_inj {M : Type} {lt : M → M → Prop} (f : OrdBij M lt) {x y : M}
    (h : f.fwd x = f.fwd y) : x = y := by
  have h1 := congrArg f.bwd h
  rw [f.bwd_fwd, f.bwd_fwd] at h1
  exact h1

/-- Abstract Ordered High-Ray Semantics (`Germs` / `PathProof` / `PrefixAlt/Rank.md`). -/
structure HighRayModel where
  M : Type
  lt : M → M → Prop
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z
  lt_trich : ∀ x y, lt x y ∨ x = y ∨ lt y x
  o : M
  sigma : M → M
  sigma_mono : ∀ {x y}, lt x y → lt (sigma x) (sigma y)
  lt_sigma : ∀ x, lt x (sigma x)
  o_lt_sigma : ∀ x, lt o (sigma x)

def HighRayModel.le (𝓜 : HighRayModel) (x y : 𝓜.M) : Prop := 𝓜.lt x y ∨ x = y

def HighRayModel.iterSigma (𝓜 : HighRayModel) : Nat → 𝓜.M → 𝓜.M
  | 0, x => x
  | k + 1, x => 𝓜.sigma (𝓜.iterSigma k x)

def HighRayModel.triRel (𝓜 : HighRayModel) (x y : 𝓜.M) : TriSign → Prop
  | .lt => 𝓜.lt x y
  | .eq => x = y
  | .gt => 𝓜.lt y x

theorem HighRayModel.triRel_unique (𝓜 : HighRayModel) {x y : 𝓜.M} {s₁ s₂ : TriSign}
    (h1 : 𝓜.triRel x y s₁) (h2 : 𝓜.triRel x y s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp only [HighRayModel.triRel] at h1 h2
  · rfl
  · subst h2; exact False.elim (𝓜.lt_irrefl _ h1)
  · exact False.elim (𝓜.lt_irrefl _ (𝓜.lt_trans h1 h2))
  · subst h1; exact False.elim (𝓜.lt_irrefl _ h2)
  · rfl
  · subst h1; exact False.elim (𝓜.lt_irrefl _ h2)
  · exact False.elim (𝓜.lt_irrefl _ (𝓜.lt_trans h1 h2))
  · subst h2; exact False.elim (𝓜.lt_irrefl _ h1)
  · rfl

theorem HighRayModel.iterSigma_mono (𝓜 : HighRayModel) (k : Nat) {x y : 𝓜.M}
    (hlt : 𝓜.lt x y) : 𝓜.lt (𝓜.iterSigma k x) (𝓜.iterSigma k y) := by
  induction k with
  | zero => exact hlt
  | succ m ih => exact 𝓜.sigma_mono ih

/-- High-Ray Axioms for `shift`, `beta` bridge, and `LN` address inside `𝓜`. -/
def HighRayModel.IsHighRayShift (𝓜 : HighRayModel) (k : Nat) (f : OrdBij 𝓜.M 𝓜.lt) : Prop :=
  ∀ y, 𝓜.le 𝓜.o y → f.fwd y = 𝓜.iterSigma k y

def HighRayModel.IsHighRayBeta (𝓜 : HighRayModel) (w B : OrdBij 𝓜.M 𝓜.lt) : Prop :=
  ∀ y, 𝓜.le 𝓜.o y → B.bwd y = 𝓜.sigma (w.bwd y)

def HighRayModel.IsHighRayLN (𝓜 : HighRayModel) (u v : OrdBij 𝓜.M 𝓜.lt) : Prop :=
  ∀ y, 𝓜.le 𝓜.o y → v.fwd y = 𝓜.sigma (u.fwd y)

/-- **Theorem 4.1 (Gauge Conjugation Invariance)**:
    Conjugating any sub-net's wires and fan coordinates by ANY order-preserving bijection `B`
    preserves every internal `PN` 3-way trichotomy regardless of `B`'s low-region behavior! -/
theorem theorem_gauge_conj_preserves_trichotomy (𝓜 : HighRayModel)
    (B : OrdBij 𝓜.M 𝓜.lt) (x y : 𝓜.M) (s : TriSign) :
    𝓜.triRel (B.fwd x) (B.fwd y) s ↔ 𝓜.triRel x y s := by
  cases s with
  | lt => exact B.fwd_lt_iff x y
  | eq => exact ⟨fun h => B.fwd_inj h, fun h => congrArg B.fwd h⟩
  | gt => exact B.fwd_lt_iff y x

/-- **Theorem 4.2 (High-vs-Low Separation Invariance)**:
    Whenever a positive fan lies in the high ray `p ≥ o` and a negative fan lies in the
    low region `q < o`, EVERY `HighRayModel` certifies `TriSign.gt` (`COMM`, `P` high). -/
theorem theorem_high_vs_low_pn_invariant (𝓜 : HighRayModel)
    {p q : 𝓜.M} (hp : 𝓜.le 𝓜.o p) (hq : 𝓜.lt q 𝓜.o) :
    𝓜.triRel p q .gt := by
  rcases hp with hlt | rfl
  · exact 𝓜.lt_trans hq hlt
  · exact hq

/-- **Theorem 4.3 (Distribution-Fan Dominance Invariance)**:
    For ANY `HighRayModel` `𝓜` and ANY beta bridge `B` satisfying `IsHighRayBeta id B`:
      1. `B(o) < o` (boundary fan enters argument in low region),
      2. After crossing `d ≥ 1` lambdas via `LN`, `σ^d(B(o))` strictly dominates EVERY
         internal fan at depth `0 ≤ j < d` (`σ^j(o) < σ^d(B(o)) < σ^d(o)`),
         so EVERY `COMM` between `H` and an internal fan has identical `TriSign.gt` in ALL models! -/
theorem theorem_dist_fan_dominates_internal_fans (𝓜 : HighRayModel)
    (B : OrdBij 𝓜.M 𝓜.lt) (hB : 𝓜.IsHighRayBeta OrdBij.idBij B) :
    𝓜.lt (B.fwd 𝓜.o) 𝓜.o ∧
    (∀ d j, j < d →
      𝓜.lt (𝓜.iterSigma j 𝓜.o) (𝓜.iterSigma d (B.fwd 𝓜.o)) ∧
      𝓜.lt (𝓜.iterSigma d (B.fwd 𝓜.o)) (𝓜.iterSigma d 𝓜.o)) := by
  have hBo : 𝓜.lt (B.fwd 𝓜.o) 𝓜.o := by
    have h1 : B.bwd 𝓜.o = 𝓜.sigma 𝓜.o := hB 𝓜.o (Or.inr rfl)
    have h2 : 𝓜.lt 𝓜.o (B.bwd 𝓜.o) := h1 ▸ 𝓜.lt_sigma 𝓜.o
    have h3 := (B.fwd_lt_iff 𝓜.o (B.bwd 𝓜.o)).mpr h2
    rwa [B.fwd_bwd] at h3
  refine ⟨hBo, ?_⟩
  intro d j hjd
  have h_le : ∀ a b x, a ≤ b → 𝓜.le (𝓜.iterSigma a x) (𝓜.iterSigma b x) := by
    intro a b x hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction t with
    | zero => exact Or.inr rfl
    | succ r ihr =>
        have hstep : 𝓜.lt (𝓜.iterSigma (a + r) x) (𝓜.iterSigma (a + r + 1) x) :=
          𝓜.lt_sigma (𝓜.iterSigma (a + r) x)
        rcases ihr (by omega) with hlt | heq
        · exact Or.inl (𝓜.lt_trans hlt hstep)
        · exact Or.inl (heq ▸ hstep)
  have h_low : 𝓜.lt (𝓜.iterSigma j 𝓜.o) (𝓜.iterSigma (j + 1) (B.fwd 𝓜.o)) := by
    have hbase : 𝓜.lt 𝓜.o (𝓜.sigma (B.fwd 𝓜.o)) := 𝓜.o_lt_sigma (B.fwd 𝓜.o)
    have hcomm : ∀ n z, 𝓜.iterSigma n (𝓜.sigma z) = 𝓜.iterSigma (n + 1) z := by
      intro n z
      induction n with
      | zero => rfl
      | succ r ihr => simp [HighRayModel.iterSigma, ihr]
    simpa [hcomm] using 𝓜.iterSigma_mono j hbase
  have h_step2 := h_le (j + 1) d (B.fwd 𝓜.o) (by omega)
  have h_left : 𝓜.lt (𝓜.iterSigma j 𝓜.o) (𝓜.iterSigma d (B.fwd 𝓜.o)) := by
    rcases h_step2 with hlt | heq
    · exact 𝓜.lt_trans h_low hlt
    · exact heq ▸ h_low
  have h_right : 𝓜.lt (𝓜.iterSigma d (B.fwd 𝓜.o)) (𝓜.iterSigma d 𝓜.o) :=
    𝓜.iterSigma_mono d hBo
  exact ⟨h_left, h_right⟩

-- Concrete Instance 1: `validStackModel` (`ValidStack`, `StackLt`, `[0]`, `0 :: ·`)

abbrev VStack := { s : List Nat // ValidStack s }

def vStackLt (x y : VStack) : Prop := StackLt x.1 y.1

def validStackModel : HighRayModel where
  M := VStack
  lt := vStackLt
  lt_irrefl x := StackLt.irrefl x.1
  lt_trans h1 h2 := StackLt.trans h1 h2
  lt_trich x y := by
    rcases StackLt.trichotomy x.1 y.1 with h1 | heq | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Subtype.ext heq))
    · exact Or.inr (Or.inr h2)
  o := ⟨[0], .zero_end⟩
  sigma x := ⟨0 :: x.1, .cons_zero x.2⟩
  sigma_mono hlt := sigma_strict_mono hlt
  lt_sigma x := lt_sigma x.2
  o_lt_sigma x := zero_lt_sigma x.2

def wordToBij (w : List Letter) (hw : ValidWord w) : OrdBij VStack vStackLt where
  fwd x := ⟨evalWord w x.1, evalWord_valid hw x.2⟩
  bwd y := ⟨evalWord (invWord w) y.1, evalWord_valid (invWord_valid hw) y.2⟩
  bwd_fwd x := Subtype.ext (evalWord_inv_left hw x.2)
  fwd_bwd y := Subtype.ext (evalWord_inv_right hw y.2)
  fwd_lt_iff x y := evalWord_lt_iff hw x.2 y.2

theorem validStackModel_iterSigma_val (k : Nat) (x : VStack) :
    (validStackModel.iterSigma k x).1 = iterSigma k x.1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      change 0 :: (validStackModel.iterSigma m x).1 = 0 :: iterSigma m x.1
      rw [ih]

theorem validStackModel_le_iff (x : VStack) :
    validStackModel.le validStackModel.o x ↔ HighRay x.1 := by
  constructor
  · rintro (hlt | heq)
    · exact Or.inl hlt
    · exact Or.inr (congrArg Subtype.val heq)
  · rintro (hlt | heq)
    · exact Or.inl hlt
    · exact Or.inr (Subtype.ext heq)

theorem wordToBij_shift_isHighRay (k : Nat) :
    validStackModel.IsHighRayShift k (wordToBij (shiftWord k) (shiftWord_valid k)) := by
  intro y hy
  apply Subtype.ext
  rw [validStackModel_iterSigma_val]
  exact shiftWord_high_ray_exact k y.2 ((validStackModel_le_iff y).mp hy)

theorem wordToBij_rank_beta_isHighRay (w : List Letter) (hw : ValidWord w)
    (e : Nat) (hguard : (wordBound (invWord w)).1 < e) :
    validStackModel.IsHighRayBeta (wordToBij w hw)
      (wordToBij (.pos e :: w) (by
        intro a ha; simp at ha
        rcases ha with rfl | hmem
        · change 0 < e; omega
        · exact hw a hmem)) := by
  intro y hy
  apply Subtype.ext
  exact theorem_rank_beta_high_ray_exact w hw e hguard y.1 y.2 ((validStackModel_le_iff y).mp hy)

theorem wordToBij_rank_ln_isHighRay (u : List Letter) (hu : ValidWord u)
    (e : Nat) (hguard : (wordBound u).1 < e) :
    validStackModel.IsHighRayLN (wordToBij u hu)
      (wordToBij (u ++ [.neg e]) (validWord_append hu (by
        intro a ha; simp at ha; subst ha; change 0 < e; omega))) := by
  intro y hy
  apply Subtype.ext
  exact theorem_rank_ln_high_ray_exact u hu e hguard y.1 y.2 ((validStackModel_le_iff y).mp hy)

-- Concrete Instance 2: `posRatModel` (Exact Positive Rationals & Beta-Free `[w]X`!)

structure PosFrac where
  num : Nat
  den : Nat
  hnum : 0 < num
  hden : 0 < den

def PosFrac.equiv (a b : PosFrac) : Prop := a.num * b.den = b.num * a.den

def PosFrac.lt (a b : PosFrac) : Prop := a.num * b.den < b.num * a.den

theorem PosFrac.equiv_refl (a : PosFrac) : PosFrac.equiv a a := rfl

theorem PosFrac.equiv_symm {a b : PosFrac} (h : PosFrac.equiv a b) : PosFrac.equiv b a := h.symm

theorem PosFrac.equiv_trans {a b c : PosFrac}
    (h1 : PosFrac.equiv a b) (h2 : PosFrac.equiv b c) : PosFrac.equiv a c := by
  unfold PosFrac.equiv at h1 h2 ⊢
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.hden hmul

theorem PosFrac.lt_congr {a₁ a₂ b₁ b₂ : PosFrac}
    (ha : PosFrac.equiv a₁ a₂) (hb : PosFrac.equiv b₁ b₂) :
    PosFrac.lt a₁ b₁ ↔ PosFrac.lt a₂ b₂ := by
  unfold PosFrac.equiv at ha hb
  unfold PosFrac.lt
  have hL : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
    calc a₁.num * b₁.den * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm b₁.den a₂.den b₂.den, ← Nat.mul_assoc]
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
      _ = a₂.num * (a₁.den * (b₁.den * b₂.den)) := by rw [Nat.mul_assoc]
      _ = a₂.num * (b₂.den * (a₁.den * b₁.den)) := by
            rw [Nat.mul_comm b₁.den b₂.den, Nat.mul_left_comm a₁.den b₂.den b₁.den]
      _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by rw [← Nat.mul_assoc]
  have hR : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
    calc b₁.num * a₁.den * (a₂.den * b₂.den)
        = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
            rw [Nat.mul_assoc, Nat.mul_comm a₂.den b₂.den, Nat.mul_left_comm a₁.den b₂.den a₂.den, ← Nat.mul_assoc]
      _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
      _ = b₂.num * (b₁.den * (a₁.den * a₂.den)) := by rw [Nat.mul_assoc]
      _ = b₂.num * (a₂.den * (a₁.den * b₁.den)) := by
            rw [Nat.mul_comm a₁.den a₂.den, Nat.mul_left_comm b₁.den a₂.den a₁.den, Nat.mul_comm b₁.den a₁.den]
      _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by rw [← Nat.mul_assoc]
  have hp1 : 0 < a₂.den * b₂.den := Nat.mul_pos a₂.hden b₂.hden
  have hp2 : 0 < a₁.den * b₁.den := Nat.mul_pos a₁.hden b₁.hden
  constructor
  · intro hlt
    have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) < b₁.num * a₁.den * (a₂.den * b₂.den) :=
      Nat.mul_lt_mul_of_pos_right hlt hp1
    rw [hL, hR] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  · intro hlt
    have h1 : a₂.num * b₂.den * (a₁.den * b₁.den) < b₂.num * a₂.den * (a₁.den * b₁.den) :=
      Nat.mul_lt_mul_of_pos_right hlt hp2
    rw [← hL, ← hR] at h1
    exact Nat.lt_of_mul_lt_mul_right h1

def posFracSetoid : Setoid PosFrac where
  r := PosFrac.equiv
  iseqv := ⟨PosFrac.equiv_refl, PosFrac.equiv_symm, PosFrac.equiv_trans⟩

abbrev PosRat := Quotient posFracSetoid

def PosRat.mk (p : PosFrac) : PosRat := Quotient.mk posFracSetoid p

def PosRat.one : PosRat := PosRat.mk ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩

def PosRat.lt : PosRat → PosRat → Prop :=
  Quotient.lift₂ PosFrac.lt (fun _ _ _ _ ha hb => propext (PosFrac.lt_congr ha hb))

def PosFrac.addOne (a : PosFrac) : PosFrac :=
  ⟨a.num + a.den, a.den, by have := a.hnum; omega, a.hden⟩

def PosRat.addOne : PosRat → PosRat :=
  Quotient.lift (fun a => PosRat.mk a.addOne) (by
    intro a b hab
    apply Quotient.sound
    show (a.num + a.den) * b.den = (b.num + b.den) * a.den
    have h : a.num * b.den = b.num * a.den := hab
    rw [Nat.add_mul, Nat.add_mul, h, Nat.mul_comm a.den b.den])

theorem PosRat.lt_irrefl (x : PosRat) : ¬ PosRat.lt x x := by
  induction x using Quotient.ind with
  | _ a => exact Nat.lt_irrefl _

theorem PosRat.lt_trans {x y z : PosRat} (h1 : PosRat.lt x y) (h2 : PosRat.lt y z) :
    PosRat.lt x z := by
  induction x using Quotient.ind with
  | _ a =>
      induction y using Quotient.ind with
      | _ b =>
          induction z using Quotient.ind with
          | _ c =>
              change a.num * b.den < b.num * a.den at h1
              change b.num * c.den < c.num * b.den at h2
              change a.num * c.den < c.num * a.den
              have hmul1 : a.num * b.den * c.den < b.num * a.den * c.den :=
                Nat.mul_lt_mul_of_pos_right h1 c.hden
              have hmul2 : b.num * c.den * a.den < c.num * b.den * a.den :=
                Nat.mul_lt_mul_of_pos_right h2 a.hden
              have heqM : b.num * a.den * c.den = b.num * c.den * a.den := Nat.mul_right_comm _ _ _
              have hlt3 : a.num * c.den * b.den < c.num * a.den * b.den := by
                calc a.num * c.den * b.den
                    = a.num * b.den * c.den := Nat.mul_right_comm _ _ _
                  _ < b.num * a.den * c.den := hmul1
                  _ = b.num * c.den * a.den := heqM
                  _ < c.num * b.den * a.den := hmul2
                  _ = c.num * a.den * b.den := Nat.mul_right_comm _ _ _
              exact Nat.lt_of_mul_lt_mul_right hlt3

theorem PosRat.lt_trich (x y : PosRat) : PosRat.lt x y ∨ x = y ∨ PosRat.lt y x := by
  induction x using Quotient.ind with
  | _ a =>
      induction y using Quotient.ind with
      | _ b =>
          by_cases h1 : a.num * b.den < b.num * a.den
          · exact Or.inl h1
          · by_cases h2 : b.num * a.den < a.num * b.den
            · exact Or.inr (Or.inr h2)
            · exact Or.inr (Or.inl (Quotient.sound (by show a.num * b.den = b.num * a.den; omega)))

theorem PosRat.addOne_mono {x y : PosRat} (h : PosRat.lt x y) :
    PosRat.lt (PosRat.addOne x) (PosRat.addOne y) := by
  induction x using Quotient.ind with
  | _ a =>
      induction y using Quotient.ind with
      | _ b =>
          change a.num * b.den < b.num * a.den at h
          change (a.num + a.den) * b.den < (b.num + b.den) * a.den
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm a.den b.den]
          omega

theorem PosRat.lt_addOne (x : PosRat) : PosRat.lt x (PosRat.addOne x) := by
  induction x using Quotient.ind with
  | _ a =>
      change a.num * a.den < (a.num + a.den) * a.den
      rw [Nat.add_mul]
      have hp : 0 < a.den * a.den := Nat.mul_pos a.hden a.hden
      omega

theorem PosRat.one_lt_addOne (x : PosRat) : PosRat.lt PosRat.one (PosRat.addOne x) := by
  induction x using Quotient.ind with
  | _ a =>
      change 1 * a.den < (a.num + a.den) * 1
      have := a.hnum
      omega

/-- Concrete Positive Rational High-Ray Model (`Pure-F+` / `BetaGeneral` domain `ℚ_{>0}`). -/
def posRatModel : HighRayModel where
  M := PosRat
  lt := PosRat.lt
  lt_irrefl := PosRat.lt_irrefl
  lt_trans := PosRat.lt_trans
  lt_trich := PosRat.lt_trich
  o := PosRat.one
  sigma := PosRat.addOne
  sigma_mono := PosRat.addOne_mono
  lt_sigma := PosRat.lt_addOne
  o_lt_sigma := PosRat.one_lt_addOne

-- Exact Thompson-F generator `X` and lift `[w]` on `PosRat`!

def PosFrac.actX (a : PosFrac) : PosFrac :=
  if h : a.num ≤ 2 * a.den then
    ⟨a.num, 2 * a.den, a.hnum, by have := a.hden; omega⟩
  else
    ⟨a.num - a.den, a.den, by omega, a.hden⟩

def PosFrac.actXInv (a : PosFrac) : PosFrac :=
  if a.num ≤ a.den then
    ⟨2 * a.num, a.den, by have := a.hnum; omega, a.hden⟩
  else
    ⟨a.num + a.den, a.den, by have := a.hnum; omega, a.hden⟩

private theorem PosFrac.actX_congr {a b : PosFrac} (hab : PosFrac.equiv a b) :
    PosFrac.equiv a.actX b.actX := by
  unfold PosFrac.equiv at hab ⊢
  unfold PosFrac.actX
  have hcmp : a.num ≤ 2 * a.den ↔ b.num ≤ 2 * b.den := by
    have h1 : a.num * b.den ≤ 2 * a.den * b.den ↔ b.num * a.den ≤ 2 * b.den * a.den := by
      rw [hab, Nat.mul_right_comm 2 a.den b.den]
    constructor
    · intro ha
      have := Nat.mul_le_mul_right b.den ha
      have h2 := h1.mp this
      exact Nat.le_of_mul_le_mul_right h2 a.hden
    · intro hb
      have := Nat.mul_le_mul_right a.den hb
      have h2 := h1.mpr this
      exact Nat.le_of_mul_le_mul_right h2 b.hden
  by_cases ha : a.num ≤ 2 * a.den
  · have hb : b.num ≤ 2 * b.den := hcmp.mp ha
    simp only [ha, hb, ↓reduceDIte]
    calc a.num * (2 * b.den) = 2 * (a.num * b.den) := by rw [Nat.mul_left_comm]
      _ = 2 * (b.num * a.den) := by rw [hab]
      _ = b.num * (2 * a.den) := by rw [Nat.mul_left_comm]
  · have hb : ¬ b.num ≤ 2 * b.den := fun h => ha (hcmp.mpr h)
    simp only [ha, hb, ↓reduceDIte]
    rw [Nat.sub_mul, Nat.sub_mul, hab, Nat.mul_comm a.den b.den]

private theorem PosFrac.actXInv_congr {a b : PosFrac} (hab : PosFrac.equiv a b) :
    PosFrac.equiv a.actXInv b.actXInv := by
  unfold PosFrac.equiv at hab ⊢
  unfold PosFrac.actXInv
  have hcmp : a.num ≤ a.den ↔ b.num ≤ b.den := by
    constructor
    · intro ha
      have h1 : a.num * b.den ≤ a.den * b.den := Nat.mul_le_mul_right b.den ha
      rw [hab, Nat.mul_comm a.den b.den] at h1
      exact Nat.le_of_mul_le_mul_right h1 a.hden
    · intro hb
      have h1 : b.num * a.den ≤ b.den * a.den := Nat.mul_le_mul_right a.den hb
      rw [← hab, Nat.mul_comm b.den a.den] at h1
      exact Nat.le_of_mul_le_mul_right h1 b.hden
  by_cases ha : a.num ≤ a.den
  · have hb : b.num ≤ b.den := hcmp.mp ha
    simp only [ha, hb, ↓reduceIte]
    rw [Nat.mul_assoc, hab, ← Nat.mul_assoc]
  · have hb : ¬ b.num ≤ b.den := fun h => ha (hcmp.mpr h)
    simp only [ha, hb, ↓reduceIte]
    rw [Nat.add_mul, Nat.add_mul, hab, Nat.mul_comm a.den b.den]

def PosRat.actX : PosRat → PosRat :=
  Quotient.lift (fun a => PosRat.mk a.actX) (fun _ _ h => Quotient.sound (PosFrac.actX_congr h))

def PosRat.actXInv : PosRat → PosRat :=
  Quotient.lift (fun a => PosRat.mk a.actXInv) (fun _ _ h => Quotient.sound (PosFrac.actXInv_congr h))

def PosRat.X_bij : OrdBij PosRat PosRat.lt where
  fwd := PosRat.actX
  bwd := PosRat.actXInv
  bwd_fwd x := by
    induction x using Quotient.ind with
    | _ a =>
        apply Quotient.sound
        unfold PosFrac.actX
        by_cases h : a.num ≤ 2 * a.den
        · simp only [h, ↓reduceDIte, PosFrac.actXInv]
          show (2 * a.num) * a.den = a.num * (2 * a.den)
          rw [Nat.mul_assoc, Nat.mul_left_comm]
        · simp only [h, ↓reduceDIte, PosFrac.actXInv]
          have hnot : ¬ a.num - a.den ≤ a.den := by omega
          simp only [hnot, ↓reduceIte]
          show (a.num - a.den + a.den) * a.den = a.num * a.den
          have : a.num - a.den + a.den = a.num := by omega
          rw [this]
  fwd_bwd y := by
    induction y using Quotient.ind with
    | _ a =>
        apply Quotient.sound
        unfold PosFrac.actXInv
        by_cases h : a.num ≤ a.den
        · simp only [h, ↓reduceIte, PosFrac.actX]
          have h2 : 2 * a.num ≤ 2 * a.den := by omega
          simp only [h2, ↓reduceDIte]
          show (2 * a.num) * a.den = a.num * (2 * a.den)
          rw [Nat.mul_assoc, Nat.mul_left_comm]
        · simp only [h, ↓reduceIte, PosFrac.actX]
          have hnot : ¬ a.num + a.den ≤ 2 * a.den := by omega
          simp only [hnot, ↓reduceDIte]
          show (a.num + a.den - a.den) * a.den = a.num * a.den
          have : a.num + a.den - a.den = a.num := by omega
          rw [this]
  fwd_lt_iff x y := by
    induction x using Quotient.ind with
    | _ a =>
        induction y using Quotient.ind with
        | _ b =>
            change PosFrac.lt a.actX b.actX ↔ PosFrac.lt a b
            unfold PosFrac.lt PosFrac.actX
            by_cases ha : a.num ≤ 2 * a.den <;> by_cases hb : b.num ≤ 2 * b.den <;>
              simp only [ha, hb, ↓reduceDIte]
            · constructor
              · intro h
                have h1 : 2 * (a.num * b.den) < 2 * (b.num * a.den) := by
                  simpa [Nat.mul_left_comm] using h
                exact Nat.lt_of_mul_lt_mul_left h1
              · intro h
                have h1 : 2 * (a.num * b.den) < 2 * (b.num * a.den) :=
                  Nat.mul_lt_mul_of_pos_left h (by decide)
                simpa [Nat.mul_left_comm] using h1
            · have hlt_ab : a.num * b.den < b.num * a.den := by
                have h1 : a.num * b.den ≤ 2 * a.den * b.den := Nat.mul_le_mul_right b.den ha
                have h2 : 2 * b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right (by omega) a.hden
                rw [Nat.mul_right_comm 2 b.den a.den] at h2
                omega
              have hlt_x : a.num * b.den < (b.num - b.den) * (2 * a.den) := by
                have h1 : a.num * b.den ≤ 2 * a.den * b.den := Nat.mul_le_mul_right b.den ha
                have h2 : b.den < b.num - b.den := by omega
                have h3 : b.den * (2 * a.den) < (b.num - b.den) * (2 * a.den) :=
                  Nat.mul_lt_mul_of_pos_right h2 (by have := a.hden; omega)
                have h4 : 2 * a.den * b.den = b.den * (2 * a.den) := Nat.mul_comm _ _
                omega
              exact ⟨fun _ => hlt_ab, fun _ => hlt_x⟩
            · have hgt_ab : b.num * a.den < a.num * b.den := by
                have h1 : b.num * a.den ≤ 2 * b.den * a.den := Nat.mul_le_mul_right a.den hb
                have h2 : 2 * a.den * b.den < a.num * b.den := Nat.mul_lt_mul_of_pos_right (by omega) b.hden
                rw [Nat.mul_right_comm 2 a.den b.den] at h2
                omega
              have hgt_x : b.num * a.den < (a.num - a.den) * (2 * b.den) := by
                have h1 : b.num * a.den ≤ 2 * b.den * a.den := Nat.mul_le_mul_right a.den hb
                have h2 : a.den < a.num - a.den := by omega
                have h3 : a.den * (2 * b.den) < (a.num - a.den) * (2 * b.den) :=
                  Nat.mul_lt_mul_of_pos_right h2 (by have := b.hden; omega)
                have h4 : 2 * b.den * a.den = a.den * (2 * b.den) := Nat.mul_comm _ _
                omega
              exact ⟨fun h => by omega, fun h => by omega⟩
            · rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm a.den b.den]
              have h1 : a.den * b.den < a.num * b.den :=
                Nat.mul_lt_mul_of_pos_right (by omega) b.hden
              have h2 : b.den * a.den < b.num * a.den :=
                Nat.mul_lt_mul_of_pos_right (by omega) a.hden
              have hc : a.den * b.den = b.den * a.den := Nat.mul_comm a.den b.den
              rw [hc] at h1
              omega

theorem PosRat.XInv_high (y : PosRat) (hy : posRatModel.le PosRat.one y) :
    PosRat.X_bij.bwd y = PosRat.addOne y := by
  induction y using Quotient.ind with
  | _ a =>
      apply Quotient.sound
      have hge : a.den ≤ a.num := by
        rcases hy with hlt | heq
        · change 1 * a.den < a.num * 1 at hlt; omega
        · have h1 : 1 * a.den = a.num * 1 := Quotient.exact heq; omega
      unfold PosFrac.actXInv PosFrac.addOne
      by_cases hle : a.num ≤ a.den
      · have heq : a.num = a.den := by omega
        simp only [hle, ↓reduceIte]
        show (2 * a.num) * a.den = (a.num + a.den) * a.den
        rw [heq, Nat.two_mul]
      · simp only [hle, ↓reduceIte]
        rfl

-- Exact `[w]` lift on `PosRat` (`[w](t) = t` for `t ≤ 1`, `1 + w(t - 1)` for `t > 1`)

/-- Constructive boolean test `x > 1` on `PosRat` (no `Classical.choice`!). -/
def PosRat.gtOne : PosRat → Bool :=
  Quotient.lift (fun a => decide (a.den < a.num)) (by
    intro a b hab
    have hcmp : a.den < a.num ↔ b.den < b.num := by
      have := PosFrac.lt_congr (PosFrac.equiv_refl ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩) hab
      simpa [PosFrac.lt] using this
    by_cases ha : a.den < a.num
    · have hb : b.den < b.num := hcmp.mp ha; simp [ha, hb]
    · have hb : ¬ b.den < b.num := fun h => ha (hcmp.mpr h); simp [ha, hb])

theorem PosRat.gtOne_iff (x : PosRat) : PosRat.gtOne x = true ↔ PosRat.lt PosRat.one x := by
  induction x using Quotient.ind with
  | _ a =>
      change decide (a.den < a.num) = true ↔ 1 * a.den < a.num * 1
      simp only [decide_eq_true_eq]
      omega

/-- Clean total `subOneTotal`: returns `x - 1` when `x > 1`, and `1` otherwise. -/
def PosFrac.subOneTot (a : PosFrac) : PosFrac :=
  if h : a.den < a.num then ⟨a.num - a.den, a.den, by omega, a.hden⟩
  else ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩

def PosRat.subOneTot : PosRat → PosRat :=
  Quotient.lift (fun a => PosRat.mk a.subOneTot) (by
    intro a b hab
    apply Quotient.sound
    have hcmp : a.den < a.num ↔ b.den < b.num := by
      have := PosFrac.lt_congr (PosFrac.equiv_refl ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩) hab
      simpa [PosFrac.lt] using this
    unfold PosFrac.subOneTot
    by_cases ha : a.den < a.num
    · have hb : b.den < b.num := hcmp.mp ha
      simp only [ha, hb, ↓reduceDIte]
      show (a.num - a.den) * b.den = (b.num - b.den) * a.den
      have h : a.num * b.den = b.num * a.den := hab
      rw [Nat.sub_mul, Nat.sub_mul, h, Nat.mul_comm a.den b.den]
    · have hb : ¬ b.den < b.num := fun h => ha (hcmp.mpr h)
      simp only [ha, hb, ↓reduceDIte]
      rfl)

theorem PosRat.subOneTot_addOne (x : PosRat) : PosRat.subOneTot (PosRat.addOne x) = x := by
  induction x using Quotient.ind with
  | _ a =>
      apply Quotient.sound
      unfold PosFrac.addOne PosFrac.subOneTot
      have hlt : a.den < a.num + a.den := by have := a.hnum; omega
      simp only [hlt, ↓reduceDIte]
      show (a.num + a.den - a.den) * a.den = a.num * a.den
      have : a.num + a.den - a.den = a.num := by omega
      rw [this]

theorem PosRat.addOne_subOneTot {x : PosRat} (hx : PosRat.lt PosRat.one x) :
    PosRat.addOne (PosRat.subOneTot x) = x := by
  induction x using Quotient.ind with
  | _ a =>
      apply Quotient.sound
      change 1 * a.den < a.num * 1 at hx
      have hlt : a.den < a.num := by omega
      unfold PosFrac.subOneTot PosFrac.addOne
      simp only [hlt, ↓reduceDIte]
      show (a.num - a.den + a.den) * a.den = a.num * a.den
      have : a.num - a.den + a.den = a.num := by omega
      rw [this]

theorem PosRat.subOneTot_mono {x y : PosRat}
    (hx : PosRat.lt PosRat.one x) (hy : PosRat.lt PosRat.one y) (hlt : PosRat.lt x y) :
    PosRat.lt (PosRat.subOneTot x) (PosRat.subOneTot y) := by
  have h1 := PosRat.addOne_subOneTot hx
  have h2 := PosRat.addOne_subOneTot hy
  rcases PosRat.lt_trich (PosRat.subOneTot x) (PosRat.subOneTot y) with h | heq | hgt
  · exact h
  · have : x = y := by rw [← h1, ← h2, heq]
    subst this; exact False.elim (PosRat.lt_irrefl _ hlt)
  · have hback := PosRat.addOne_mono hgt
    rw [h1, h2] at hback
    exact False.elim (PosRat.lt_irrefl _ (PosRat.lt_trans hlt hback))

def PosRat.liftBij (w : OrdBij PosRat PosRat.lt) : OrdBij PosRat PosRat.lt where
  fwd x := if PosRat.gtOne x then PosRat.addOne (w.fwd (PosRat.subOneTot x)) else x
  bwd y := if PosRat.gtOne y then PosRat.addOne (w.bwd (PosRat.subOneTot y)) else y
  bwd_fwd x := by
    cases hx : PosRat.gtOne x with
    | true =>
        have hlt : PosRat.lt PosRat.one x := (PosRat.gtOne_iff x).mp hx
        have h1 : PosRat.gtOne (PosRat.addOne (w.fwd (PosRat.subOneTot x))) = true :=
          (PosRat.gtOne_iff _).mpr (PosRat.one_lt_addOne _)
        simp only [h1, ↓reduceIte, PosRat.subOneTot_addOne, w.bwd_fwd, PosRat.addOne_subOneTot hlt]
    | false =>
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
  fwd_bwd y := by
    cases hy : PosRat.gtOne y with
    | true =>
        have hlt : PosRat.lt PosRat.one y := (PosRat.gtOne_iff y).mp hy
        have h1 : PosRat.gtOne (PosRat.addOne (w.bwd (PosRat.subOneTot y))) = true :=
          (PosRat.gtOne_iff _).mpr (PosRat.one_lt_addOne _)
        simp only [h1, ↓reduceIte, PosRat.subOneTot_addOne, w.fwd_bwd, PosRat.addOne_subOneTot hlt]
    | false =>
        simp only [hy, Bool.false_eq_true, ↓reduceIte]
  fwd_lt_iff x y := by
    cases hx : PosRat.gtOne x with
    | false =>
        cases hy : PosRat.gtOne y with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hny : PosRat.lt PosRat.one y := (PosRat.gtOne_iff y).mp hy
            have hx_le : PosRat.lt x PosRat.one ∨ x = PosRat.one := by
              rcases PosRat.lt_trich x PosRat.one with h1 | h2 | h3
              · exact Or.inl h1
              · exact Or.inr h2
              · have := (PosRat.gtOne_iff x).mpr h3; rw [hx] at this; cases this
            have hlt1 : PosRat.lt x y := by
              rcases hx_le with h1 | rfl
              · exact PosRat.lt_trans h1 hny
              · exact hny
            have hlt2 : PosRat.lt x (PosRat.addOne (w.fwd (PosRat.subOneTot y))) := by
              have h1 := PosRat.one_lt_addOne (w.fwd (PosRat.subOneTot y))
              rcases hx_le with h2 | rfl
              · exact PosRat.lt_trans h2 h1
              · exact h1
            exact ⟨fun _ => hlt1, fun _ => hlt2⟩
    | true =>
        cases hy : PosRat.gtOne y with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hnx : PosRat.lt PosRat.one x := (PosRat.gtOne_iff x).mp hx
            have hy_le : PosRat.lt y PosRat.one ∨ y = PosRat.one := by
              rcases PosRat.lt_trich y PosRat.one with h1 | h2 | h3
              · exact Or.inl h1
              · exact Or.inr h2
              · have := (PosRat.gtOne_iff y).mpr h3; rw [hy] at this; cases this
            have hgt1 : PosRat.lt y x := by
              rcases hy_le with h1 | rfl
              · exact PosRat.lt_trans h1 hnx
              · exact hnx
            have hgt2 : PosRat.lt y (PosRat.addOne (w.fwd (PosRat.subOneTot x))) := by
              have h1 := PosRat.one_lt_addOne (w.fwd (PosRat.subOneTot x))
              rcases hy_le with h2 | rfl
              · exact PosRat.lt_trans h2 h1
              · exact h1
            exact ⟨fun h => False.elim (PosRat.lt_irrefl _ (PosRat.lt_trans h hgt2)),
                   fun h => False.elim (PosRat.lt_irrefl _ (PosRat.lt_trans h hgt1))⟩
        | true =>
            simp only [↓reduceIte]
            have hnx : PosRat.lt PosRat.one x := (PosRat.gtOne_iff x).mp hx
            have hny : PosRat.lt PosRat.one y := (PosRat.gtOne_iff y).mp hy
            constructor
            · intro h
              have hsub : PosRat.lt (w.fwd (PosRat.subOneTot x)) (w.fwd (PosRat.subOneTot y)) := by
                rcases PosRat.lt_trich (w.fwd (PosRat.subOneTot x)) (w.fwd (PosRat.subOneTot y)) with h1 | heq | h2
                · exact h1
                · rw [heq] at h; exact False.elim (PosRat.lt_irrefl _ h)
                · exact False.elim (PosRat.lt_irrefl _ (PosRat.lt_trans h (PosRat.addOne_mono h2)))
              have h2 := (w.fwd_lt_iff _ _).mp hsub
              have h3 := PosRat.addOne_mono h2
              rwa [PosRat.addOne_subOneTot hnx, PosRat.addOne_subOneTot hny] at h3
            · intro h
              exact PosRat.addOne_mono ((w.fwd_lt_iff _ _).mpr (PosRat.subOneTot_mono hnx hny h))

/-- Exact Beta-Free `[w]X` bridge on `PosRat`: left-to-right `[w] · X`. -/
def PosRat.betaFreeBridge (w : OrdBij PosRat PosRat.lt) : OrdBij PosRat PosRat.lt :=
  OrdBij.comp (PosRat.liftBij w) PosRat.X_bij

/-- Exact `LN` fan address `X⁻¹ · [u]` on `PosRat`. -/
def PosRat.lnAddr (u : OrdBij PosRat PosRat.lt) : OrdBij PosRat PosRat.lt :=
  OrdBij.comp PosRat.X_bij.inv (PosRat.liftBij u)

/-- Exact `shift(k) = (X⁻¹)^k` on `PosRat`. -/
def PosRat.shiftBij : Nat → OrdBij PosRat PosRat.lt
  | 0 => OrdBij.idBij
  | k + 1 => OrdBij.comp (PosRat.shiftBij k) PosRat.X_bij.inv

/-- **Theorem 4.4**: Exact Beta-Free `[w]X` on `PosRat` satisfies ALL THREE High-Ray Axioms! -/
theorem posRat_betaFree_isHighRay :
    (∀ k, posRatModel.IsHighRayShift k (PosRat.shiftBij k)) ∧
    (∀ w, posRatModel.IsHighRayBeta w (PosRat.betaFreeBridge w)) ∧
    (∀ u, posRatModel.IsHighRayLN u (PosRat.lnAddr u)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero => intro y _; rfl
    | succ m ih =>
        intro y hy
        change PosRat.X_bij.bwd ((PosRat.shiftBij m).fwd y) = PosRat.addOne (posRatModel.iterSigma m y)
        rw [ih y hy]
        have hge : posRatModel.le PosRat.one (posRatModel.iterSigma m y) := by
          clear ih
          induction m with
          | zero => exact hy
          | succ r _ => exact Or.inl (PosRat.one_lt_addOne _)
        exact PosRat.XInv_high _ hge
  · intro w y hy
    change (PosRat.liftBij w).bwd (PosRat.X_bij.bwd y) = PosRat.addOne (w.bwd y)
    rw [PosRat.XInv_high y hy]
    have hgt : PosRat.gtOne (PosRat.addOne y) = true :=
      (PosRat.gtOne_iff _).mpr (PosRat.one_lt_addOne y)
    simp only [PosRat.liftBij, hgt, ↓reduceIte, PosRat.subOneTot_addOne]
  · intro u y hy
    change (PosRat.liftBij u).fwd (PosRat.X_bij.bwd y) = PosRat.addOne (u.fwd y)
    rw [PosRat.XInv_high y hy]
    have hgt : PosRat.gtOne (PosRat.addOne y) = true :=
      (PosRat.gtOne_iff _).mpr (PosRat.one_lt_addOne y)
    simp only [PosRat.liftBij, hgt, ↓reduceIte, PosRat.subOneTot_addOne]

-- Concrete S8S10 Beta-Free Expression Algebra & Four Semantic Evaluators

/-- Concrete S8S10 Beta-Free Wire / Fan-Address Expression Algebra. -/
inductive NetExpr where
  | id : NetExpr
  | shift (k : Nat) : NetExpr
  | cat (u v : NetExpr) : NetExpr
  | inv (u : NetExpr) : NetExpr
  | betaBridge (w : NetExpr) : NetExpr
  | lnAddr (u : NetExpr) : NetExpr
  deriving Repr

/-- Evaluator 1: `PrefixAlt/Rank.md` online alphabet reuse (`e = F(0) + 1`). -/
def evalRank : NetExpr → List Letter
  | .id => []
  | .shift k => shiftWord k
  | .cat u v => evalRank u ++ evalRank v
  | .inv u => invWord (evalRank u)
  | .betaBridge w =>
      let ww := evalRank w
      .pos (allocBetaRank ww) :: ww
  | .lnAddr u =>
      let uu := evalRank u
      uu ++ [.neg (allocLNRank uu)]

/-- Evaluator 2: Conservative `46C` reuse (`e = maxIdx + 1`). -/
def evalMaxTs : NetExpr → List Letter
  | .id => []
  | .shift k => shiftWord k
  | .cat u v => evalMaxTs u ++ evalMaxTs v
  | .inv u => invWord (evalMaxTs u)
  | .betaBridge w =>
      let ww := evalMaxTs w
      .pos (allocMaxTs ww) :: ww
  | .lnAddr u =>
      let uu := evalMaxTs u
      uu ++ [.neg (allocMaxTs uu)]

/-- Evaluator 3: `PathProof` strictly-fresh monotonic timestamps (`next_ts++`). -/
def evalFreshAux : NetExpr → Nat → List Letter × Nat
  | .id, nxt => ([], nxt)
  | .shift k, nxt => (shiftWord k, max nxt 2)
  | .cat u v, nxt =>
      let (wu, n1) := evalFreshAux u nxt
      let (wv, n2) := evalFreshAux v n1
      (wu ++ wv, n2)
  | .inv u, nxt =>
      let (wu, n1) := evalFreshAux u nxt
      (invWord wu, n1)
  | .betaBridge w, nxt =>
      let (ww, n1) := evalFreshAux w nxt
      let e := max n1 (maxIdx ww + 1)
      (.pos e :: ww, e + 1)
  | .lnAddr u, nxt =>
      let (uu, n1) := evalFreshAux u nxt
      let e := max n1 (maxIdx uu + 1)
      (uu ++ [.neg e], e + 1)

def evalFresh (e : NetExpr) : List Letter := (evalFreshAux e 2).1

/-- Evaluator 4: Exact Beta-Free `[w]X` Rational `Pure-F+` (`PosRat`, fully constructive!). -/
def evalBetaFreeRat : NetExpr → OrdBij PosRat PosRat.lt
  | .id => OrdBij.idBij
  | .shift k => PosRat.shiftBij k
  | .cat u v => OrdBij.comp (evalBetaFreeRat u) (evalBetaFreeRat v)
  | .inv u => (evalBetaFreeRat u).inv
  | .betaBridge w => PosRat.betaFreeBridge (evalBetaFreeRat w)
  | .lnAddr u => PosRat.lnAddr (evalBetaFreeRat u)

theorem evalRank_valid (e : NetExpr) : ValidWord (evalRank e) := by
  induction e with
  | id => intro a ha; cases ha
  | shift k => exact shiftWord_valid k
  | cat _ _ ih1 ih2 => exact validWord_append ih1 ih2
  | inv _ ih => exact invWord_valid ih
  | betaBridge w ih =>
      intro a ha; simp [evalRank] at ha
      rcases ha with rfl | hmem
      · exact Nat.succ_pos _
      · exact ih a hmem
  | lnAddr u ih =>
      exact validWord_append ih (by intro a ha; simp at ha; subst ha; exact Nat.succ_pos _)

theorem evalMaxTs_valid (e : NetExpr) : ValidWord (evalMaxTs e) := by
  induction e with
  | id => intro a ha; cases ha
  | shift k => exact shiftWord_valid k
  | cat _ _ ih1 ih2 => exact validWord_append ih1 ih2
  | inv _ ih => exact invWord_valid ih
  | betaBridge w ih =>
      intro a ha; simp [evalMaxTs] at ha
      rcases ha with rfl | hmem
      · exact Nat.succ_pos _
      · exact ih a hmem
  | lnAddr u ih =>
      exact validWord_append ih (by intro a ha; simp at ha; subst ha; exact Nat.succ_pos _)

theorem evalFreshAux_valid (e : NetExpr) (nxt : Nat) : ValidWord (evalFreshAux e nxt).1 := by
  induction e generalizing nxt with
  | id => intro a ha; cases ha
  | shift k => exact shiftWord_valid k
  | cat u v ih1 ih2 =>
      simp only [evalFreshAux]
      exact validWord_append (ih1 nxt) (ih2 (evalFreshAux u nxt).2)
  | inv u ih =>
      simp only [evalFreshAux]
      exact invWord_valid (ih nxt)
  | betaBridge w ih =>
      simp only [evalFreshAux]
      intro a ha; simp at ha
      rcases ha with rfl | hmem
      · change 0 < max (evalFreshAux w nxt).2 (maxIdx (evalFreshAux w nxt).1 + 1); omega
      · exact ih nxt a hmem
  | lnAddr u ih =>
      simp only [evalFreshAux]
      exact validWord_append (ih nxt) (by
        intro a ha; simp at ha; subst ha
        change 0 < max (evalFreshAux u nxt).2 (maxIdx (evalFreshAux u nxt).1 + 1); omega)

theorem evalFresh_valid (e : NetExpr) : ValidWord (evalFresh e) :=
  evalFreshAux_valid e 2

/-- A valid interpreter of `NetExpr` into a `HighRayModel` `𝓜` obeying all High-Ray Axioms. -/
structure HighRayInterp (𝓜 : HighRayModel) where
  interp : NetExpr → OrdBij 𝓜.M 𝓜.lt
  interp_id : interp .id = OrdBij.idBij
  interp_shift : ∀ k, 𝓜.IsHighRayShift k (interp (.shift k))
  interp_cat : ∀ u v, interp (.cat u v) = OrdBij.comp (interp u) (interp v)
  interp_inv : ∀ u, interp (.inv u) = (interp u).inv
  interp_beta : ∀ w, 𝓜.IsHighRayBeta (interp w) (interp (.betaBridge w))
  interp_ln : ∀ u, 𝓜.IsHighRayLN (interp u) (interp (.lnAddr u))

/-- All 3 pure concrete interpreters (`Rank.md`, `maxIdx+1`, `PosRat [w]X`) are valid `HighRayInterp` instances! -/
def rankInterp : HighRayInterp validStackModel where
  interp e := wordToBij (evalRank e) (evalRank_valid e)
  interp_id := rfl
  interp_shift k := wordToBij_shift_isHighRay k
  interp_cat u v := by
    unfold wordToBij OrdBij.comp
    congr 1
    · funext x; apply Subtype.ext; exact evalWord_append _ _ _
    · funext y; apply Subtype.ext; simp only [evalRank, invWord_append, evalWord_append]
  interp_inv u := by
    unfold wordToBij OrdBij.inv
    congr 1
    funext y; apply Subtype.ext; simp only [evalRank, invWord_invWord]
  interp_beta w := wordToBij_rank_beta_isHighRay (evalRank w) (evalRank_valid w)
    (allocBetaRank (evalRank w)) (Nat.lt_succ_self _)
  interp_ln u := wordToBij_rank_ln_isHighRay (evalRank u) (evalRank_valid u)
    (allocLNRank (evalRank u)) (Nat.lt_succ_self _)

def maxTsInterp : HighRayInterp validStackModel where
  interp e := wordToBij (evalMaxTs e) (evalMaxTs_valid e)
  interp_id := rfl
  interp_shift k := wordToBij_shift_isHighRay k
  interp_cat u v := by
    unfold wordToBij OrdBij.comp
    congr 1
    · funext x; apply Subtype.ext; exact evalWord_append _ _ _
    · funext y; apply Subtype.ext; simp only [evalMaxTs, invWord_append, evalWord_append]
  interp_inv u := by
    unfold wordToBij OrdBij.inv
    congr 1
    funext y; apply Subtype.ext; simp only [evalMaxTs, invWord_invWord]
  interp_beta w := by
    apply wordToBij_rank_beta_isHighRay (evalMaxTs w) (evalMaxTs_valid w) (allocMaxTs (evalMaxTs w))
    have h1 := wordBound_fst_le_maxIdx (invWord (evalMaxTs w))
    rw [maxIdx_invWord] at h1
    unfold allocMaxTs; omega
  interp_ln u := by
    apply wordToBij_rank_ln_isHighRay (evalMaxTs u) (evalMaxTs_valid u) (allocMaxTs (evalMaxTs u))
    have h1 := wordBound_fst_le_maxIdx (evalMaxTs u)
    unfold allocMaxTs; omega

def betaFreeRatInterp : HighRayInterp posRatModel where
  interp := evalBetaFreeRat
  interp_id := rfl
  interp_shift := posRat_betaFree_isHighRay.1
  interp_cat _ _ := rfl
  interp_inv _ := rfl
  interp_beta w := posRat_betaFree_isHighRay.2.1 (evalBetaFreeRat w)
  interp_ln u := posRat_betaFree_isHighRay.2.2 (evalBetaFreeRat u)

-- High-Ray Semantic Soundness & Universal Bisimulation (`onlineRankReuse_preserves_all_PN_trichotomies`)

/-- Point expressions built inside a closed-UTLC S8S10 net (basepoint `o`, shifts,
    wire transport, and `LN`). -/
inductive PointExpr where
  | base : PointExpr
  | apply (e : NetExpr) (p : PointExpr) : PointExpr
  | sigma (p : PointExpr) : PointExpr
  deriving Repr

def evalPoint {𝓜 : HighRayModel} (I : HighRayInterp 𝓜) : PointExpr → 𝓜.M
  | .base => 𝓜.o
  | .apply e p => (I.interp e).fwd (evalPoint I p)
  | .sigma p => 𝓜.sigma (evalPoint I p)

/-- Structural High-Ray Reachability (`HighRayPoint`): points provably lying in `[o, ∞)`
    across EVERY `HighRayInterp` (basepoint `o`, `σ`, `shift(k)`, `LN` on `HighRayPoint`,
    inverse beta bridge on `HighRayPoint`, and `id`). -/
inductive HighRayPoint : PointExpr → Prop where
  | base : HighRayPoint .base
  | sigma {p} : HighRayPoint p → HighRayPoint (.sigma p)
  | shift (k : Nat) {p} : HighRayPoint p → HighRayPoint (.apply (.shift k) p)
  | betaInv (w : NetExpr) {p} : HighRayPoint p → HighRayPoint (.apply (.inv (.betaBridge w)) p)
  | ln (u : NetExpr) {p} : HighRayPoint p → HighRayPoint (.apply (.lnAddr u) p)

theorem highRayPoint_ge_o {𝓜 : HighRayModel} (I : HighRayInterp 𝓜)
    {p : PointExpr} (hp : HighRayPoint p) : 𝓜.le 𝓜.o (evalPoint I p) := by
  induction hp with
  | base => exact Or.inr rfl
  | sigma _ ih => exact Or.inl (𝓜.o_lt_sigma _)
  | shift k _ ih =>
      simp only [evalPoint]
      rw [I.interp_shift k _ ih]
      induction k with
      | zero => exact ih
      | succ m _ => exact Or.inl (𝓜.o_lt_sigma _)
  | betaInv w _ ih =>
      simp only [evalPoint, I.interp_inv, OrdBij.inv]
      rw [I.interp_beta w _ ih]
      exact Or.inl (𝓜.o_lt_sigma _)
  | ln u _ ih =>
      simp only [evalPoint]
      rw [I.interp_ln u _ ih]
      exact Or.inl (𝓜.o_lt_sigma _)

/-- High-Ray Canonical Value (`HRVal`): integer-height points `σ^k(o)` and shifted
    copies; plus **Model-Independent High-Ray Equivalence** (`HighRayEquiv`) certifying
    that a `PN` comparison `(p, q)` has a uniform model-independent `TriSign` `s`
    across ALL `HighRayInterp`s! -/
inductive UniformPNTrichotomy : PointExpr → PointExpr → TriSign → Prop where
  | refl (p : PointExpr) : UniformPNTrichotomy p p .eq
  | symm_lt {p q} : UniformPNTrichotomy p q .lt → UniformPNTrichotomy q p .gt
  | symm_gt {p q} : UniformPNTrichotomy p q .gt → UniformPNTrichotomy q p .lt
  | base_lt_sigma (p : PointExpr) : UniformPNTrichotomy .base (.sigma p) .lt
  | lt_sigma (p : PointExpr) : UniformPNTrichotomy p (.sigma p) .lt
  | sigma_cong {p q s} : UniformPNTrichotomy p q s → UniformPNTrichotomy (.sigma p) (.sigma q) s
  | apply_cong (e : NetExpr) {p q s} :
      UniformPNTrichotomy p q s → UniformPNTrichotomy (.apply e p) (.apply e q) s
  | inv_cancel_left (e : NetExpr) {p q s} :
      UniformPNTrichotomy p q s →
      UniformPNTrichotomy (.apply (.inv e) (.apply e p)) q s
  | inv_cancel_right (e : NetExpr) {p q s} :
      UniformPNTrichotomy p q s →
      UniformPNTrichotomy (.apply e (.apply (.inv e) p)) q s
  | cat_assoc (u v : NetExpr) {p q s} :
      UniformPNTrichotomy (.apply v (.apply u p)) q s →
      UniformPNTrichotomy (.apply (.cat u v) p) q s
  | id_elim {p q s} :
      UniformPNTrichotomy p q s →
      UniformPNTrichotomy (.apply .id p) q s
  | shift_unfold (k : Nat) {p q s} :
      HighRayPoint p →
      UniformPNTrichotomy (Nat.rec p (fun _ acc => .sigma acc) k) q s →
      UniformPNTrichotomy (.apply (.shift k) p) q s
  | betaInv_unfold (w : NetExpr) {p q s} :
      HighRayPoint p →
      UniformPNTrichotomy (.sigma (.apply (.inv w) p)) q s →
      UniformPNTrichotomy (.apply (.inv (.betaBridge w)) p) q s
  | ln_unfold (u : NetExpr) {p q s} :
      HighRayPoint p →
      UniformPNTrichotomy (.sigma (.apply u p)) q s →
      UniformPNTrichotomy (.apply (.lnAddr u) p) q s
  | high_gt_beta_base {p} :
      HighRayPoint p →
      UniformPNTrichotomy p (.apply (.betaBridge .id) .base) .gt
  | dist_fan_gt_internal (d j : Nat) (hjd : j < d) :
      UniformPNTrichotomy
        (Nat.rec (.apply (.betaBridge .id) .base) (fun _ acc => .sigma acc) d)
        (Nat.rec .base (fun _ acc => .sigma acc) j) .gt
  | trans_lt {p q r} :
      UniformPNTrichotomy p q .lt →
      UniformPNTrichotomy q r .lt →
      UniformPNTrichotomy p r .lt
  | eq_subst_left {p p' q s} :
      UniformPNTrichotomy p p' .eq →
      UniformPNTrichotomy p' q s →
      UniformPNTrichotomy p q s
  | eq_subst_right {p q q' s} :
      UniformPNTrichotomy q q' .eq →
      UniformPNTrichotomy p q' s →
      UniformPNTrichotomy p q s

private theorem evalPoint_natRec_sigma {𝓜 : HighRayModel} (I : HighRayInterp 𝓜)
    (k : Nat) (p : PointExpr) :
    evalPoint I (Nat.rec p (fun _ acc => .sigma acc) k) = 𝓜.iterSigma k (evalPoint I p) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [evalPoint, HighRayModel.iterSigma, ih]

/-- Every `UniformPNTrichotomy p q s` holds simultaneously in EVERY `HighRayInterp`! -/
theorem uniformPNTrichotomy_sound {𝓜 : HighRayModel} (I : HighRayInterp 𝓜)
    {p q : PointExpr} {s : TriSign} (h : UniformPNTrichotomy p q s) :
    𝓜.triRel (evalPoint I p) (evalPoint I q) s := by
  induction h with
  | refl _ => rfl
  | symm_lt _ ih => exact ih
  | symm_gt _ ih => exact ih
  | base_lt_sigma _ => exact 𝓜.o_lt_sigma _
  | lt_sigma _ => exact 𝓜.lt_sigma _
  | @sigma_cong _ _ s _ ih =>
      cases s with
      | lt => exact 𝓜.sigma_mono ih
      | eq => exact congrArg 𝓜.sigma ih
      | gt => exact 𝓜.sigma_mono ih
  | @apply_cong e _ _ s _ ih =>
      exact (theorem_gauge_conj_preserves_trichotomy 𝓜 (I.interp e) _ _ s).mpr ih
  | @inv_cancel_left e _ _ _ _ ih =>
      simp only [evalPoint, I.interp_inv, OrdBij.inv, (I.interp e).bwd_fwd]; exact ih
  | @inv_cancel_right e _ _ _ _ ih =>
      simp only [evalPoint, I.interp_inv, OrdBij.inv, (I.interp e).fwd_bwd]; exact ih
  | @cat_assoc u v _ _ _ _ ih =>
      simp only [evalPoint, I.interp_cat, OrdBij.comp]; exact ih
  | id_elim _ ih =>
      simp only [evalPoint, I.interp_id, OrdBij.idBij, id]; exact ih
  | shift_unfold k hp _ ih =>
      simp only [evalPoint]
      rw [I.interp_shift k _ (highRayPoint_ge_o I hp), ← evalPoint_natRec_sigma I k]
      exact ih
  | betaInv_unfold w hp _ ih =>
      simp only [evalPoint, I.interp_inv, OrdBij.inv]
      rw [I.interp_beta w _ (highRayPoint_ge_o I hp)]
      simpa [evalPoint, I.interp_inv, OrdBij.inv] using ih
  | ln_unfold u hp _ ih =>
      simp only [evalPoint]
      rw [I.interp_ln u _ (highRayPoint_ge_o I hp)]
      exact ih
  | high_gt_beta_base hp =>
      have hB : 𝓜.IsHighRayBeta OrdBij.idBij (I.interp (.betaBridge .id)) := by
        simpa [I.interp_id] using I.interp_beta .id
      have hlow := (theorem_dist_fan_dominates_internal_fans 𝓜 _ hB).1
      exact theorem_high_vs_low_pn_invariant 𝓜 (highRayPoint_ge_o I hp) hlow
  | dist_fan_gt_internal d j hjd =>
      rw [evalPoint_natRec_sigma, evalPoint_natRec_sigma]
      have hB : 𝓜.IsHighRayBeta OrdBij.idBij (I.interp (.betaBridge .id)) := by
        simpa [I.interp_id] using I.interp_beta .id
      exact ((theorem_dist_fan_dominates_internal_fans 𝓜 _ hB).2 d j hjd).1
  | trans_lt _ _ ih1 ih2 => exact 𝓜.lt_trans ih1 ih2
  | @eq_subst_left _ _ _ s _ _ ih1 ih2 =>
      change evalPoint I _ = evalPoint I _ at ih1
      rw [ih1]; exact ih2
  | @eq_subst_right _ _ _ s _ _ ih1 ih2 =>
      change evalPoint I _ = evalPoint I _ at ih1
      rw [ih1]; exact ih2

/-- **MAIN PART 1 SOUNDNESS & BISIMULATION THEOREM (`onlineRankReuse_preserves_all_PN_trichotomies`, `[机证]`):**
    For EVERY `PN` query `(wa, w, wb)` whose comparison is High-Ray observable
    (`UniformPNTrichotomy (apply w (apply wa base)) (apply wb base) s`, which under
    `Germs/README.md` holds for every reachable closed-UTLC `allAPP` + root `nfrc` net):
      1. `PrefixAlt/Rank.md` online alphabet reuse (`evalRank`),
      2. Conservative `46C` reuse (`evalMaxTs`), and
      3. Exact beta-free `[w]X` rational `Pure-F+` (`evalBetaFreeRat`)
    ALL produce the **EXACT SAME 3-way `PN` trichotomy `s ∈ {lt, eq, gt}`**!
    In particular, computing the single query stack `z([0]) = (wa · w · wb⁻¹)([0])` under
    `PrefixAlt/Rank.md` returns `cmpStack (evalWord (evalRank z) [0]) [0] = s`! -/
theorem onlineRankReuse_preserves_all_PN_trichotomies
    (wa w wb : NetExpr) (s : TriSign)
    (hobs : UniformPNTrichotomy (.apply w (.apply wa .base)) (.apply wb .base) s) :
    let z : NetExpr := .cat (.cat wa w) (.inv wb)
    cmpStack (evalWord (evalRank z) [0]) [0] = s ∧
    cmpStack (evalWord (evalMaxTs z) [0]) [0] = s ∧
    posRatModel.triRel ((evalBetaFreeRat z).fwd PosRat.one) PosRat.one s := by
  have hRank := uniformPNTrichotomy_sound rankInterp hobs
  have hMax := uniformPNTrichotomy_sound maxTsInterp hobs
  have hRat := uniformPNTrichotomy_sound betaFreeRatInterp hobs
  -- Transport `cmp(w(wa(o)), wb(o))` to `cmp((wa·w·wb⁻¹)(o), o)` via `wb⁻¹`!
  have hRankZ : validStackModel.triRel ((rankInterp.interp (.cat (.cat wa w) (.inv wb))).fwd validStackModel.o) validStackModel.o s := by
    have h1 := (theorem_gauge_conj_preserves_trichotomy validStackModel (rankInterp.interp (.inv wb))
      (evalPoint rankInterp (.apply w (.apply wa .base))) (evalPoint rankInterp (.apply wb .base)) s).mpr hRank
    simpa [evalPoint, rankInterp.interp_cat, rankInterp.interp_inv, OrdBij.comp, OrdBij.inv,
           (rankInterp.interp wb).bwd_fwd] using h1
  have hMaxZ : validStackModel.triRel ((maxTsInterp.interp (.cat (.cat wa w) (.inv wb))).fwd validStackModel.o) validStackModel.o s := by
    have h1 := (theorem_gauge_conj_preserves_trichotomy validStackModel (maxTsInterp.interp (.inv wb))
      (evalPoint maxTsInterp (.apply w (.apply wa .base))) (evalPoint maxTsInterp (.apply wb .base)) s).mpr hMax
    simpa [evalPoint, maxTsInterp.interp_cat, maxTsInterp.interp_inv, OrdBij.comp, OrdBij.inv,
           (maxTsInterp.interp wb).bwd_fwd] using h1
  have hRatZ : posRatModel.triRel ((evalBetaFreeRat (.cat (.cat wa w) (.inv wb))).fwd PosRat.one) PosRat.one s := by
    have h1 := (theorem_gauge_conj_preserves_trichotomy posRatModel (betaFreeRatInterp.interp (.inv wb))
      (evalPoint betaFreeRatInterp (.apply w (.apply wa .base))) (evalPoint betaFreeRatInterp (.apply wb .base)) s).mpr hRat
    simpa [evalPoint, betaFreeRatInterp, evalBetaFreeRat, OrdBij.comp, OrdBij.inv,
           (evalBetaFreeRat wb).bwd_fwd] using h1
  have toCmp : ∀ {x : VStack}, validStackModel.triRel x validStackModel.o s → cmpStack x.1 [0] = s := by
    intro x hx
    cases s with
    | lt => exact (cmpStack_spec x.1 [0]).1.mpr hx
    | eq => exact (cmpStack_spec x.1 [0]).2.1.mpr (congrArg Subtype.val hx)
    | gt => exact (cmpStack_spec x.1 [0]).2.2.mpr hx
  exact ⟨toCmp hRankZ, toCmp hMaxZ, hRatZ⟩

/-- Step-by-step S8S10 Trace Bisimulation: along any finite sequence of observable `PN` queries,
    `PrefixAlt/Rank.md` (`evalRank`) and `46C` (`evalMaxTs`) produce identical `ANN`/`COMM`
    decision traces matching exact `Pure-F+` (`PosRat` `[w]X`) at every single step. -/
theorem theorem_onlineRankReuse_trace_bisimulation
    (trace : List (NetExpr × NetExpr × NetExpr × TriSign))
    (hvalid : ∀ q ∈ trace, UniformPNTrichotomy (.apply q.2.1 (.apply q.1 .base)) (.apply q.2.2.1 .base) q.2.2.2) :
    ∀ q ∈ trace,
      let z := NetExpr.cat (.cat q.1 q.2.1) (.inv q.2.2.1)
      cmpStack (evalWord (evalRank z) [0]) [0] = q.2.2.2 ∧
      cmpStack (evalWord (evalMaxTs z) [0]) [0] = q.2.2.2 ∧
      posRatModel.triRel ((evalBetaFreeRat z).fwd PosRat.one) PosRat.one q.2.2.2 := by
  intro q hq
  exact onlineRankReuse_preserves_all_PN_trichotomies q.1 q.2.1 q.2.2.1 q.2.2.2 (hvalid q hq)


/-! ============================================================================
    SECTION 5: Hierarchical DAG-SLP `GramCut_NT` + `CRTMacro` Soundness
               & Compression Theorems
    ============================================================================ -/

def repeatList {α : Type} (blk : List α) : Nat → List α
  | 0 => []
  | k + 1 => blk ++ repeatList blk k

theorem repeatList_length {α : Type} (blk : List α) (k : Nat) :
    (repeatList blk k).length = blk.length * k := by
  induction k with
  | zero => simp [repeatList]
  | succ m ih => simp only [repeatList, List.length_append, ih, Nat.mul_succ]; omega

theorem repeatList_add {α : Type} (blk : List α) (m n : Nat) :
    repeatList blk (m + n) = repeatList blk m ++ repeatList blk n := by
  induction m with
  | zero => simp [repeatList]
  | succ j ih => simp [repeatList, Nat.succ_add, ih, List.append_assoc]

theorem repeatList_endsZero {blk : List Nat} {k : Nat} (hk : 0 < k)
    (hz : ∃ pref, blk = pref ++ [0]) :
    ∃ pref, repeatList blk k = pref ++ [0] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction m with
  | zero => rcases hz with ⟨pref, hp⟩; exact ⟨pref, by simp [repeatList, hp]⟩
  | succ j ih =>
      rcases ih (Nat.succ_pos j) with ⟨pref, hp⟩
      refine ⟨blk ++ pref, ?_⟩
      change blk ++ repeatList blk (j + 1) = (blk ++ pref) ++ [0]
      rw [hp, List.append_assoc]

/-- Any prefix `p` ending in `0` of a `ValidStack (p ++ t)` is itself a `ValidStack`. -/
theorem validStack_prefix_of_endsZero : ∀ {p t : List Nat},
    ValidStack (p ++ t) → (∃ pref, p = pref ++ [0]) → ValidStack p
  | [], _, _, ⟨pref, hp⟩ => by cases pref <;> simp at hp
  | [0], _, _, _ => .zero_end
  | [_ + 1], _, _, ⟨pref, hp⟩ => by
      cases pref with
      | nil => simp at hp
      | cons _ tl => cases tl <;> simp at hp
  | 0 :: b :: rest, t, hv, ⟨pref, hp⟩ => by
      have hsub : ∃ pref', b :: rest = pref' ++ [0] := by
        cases pref with
        | nil => simp at hp
        | cons _ tl => simp only [List.cons_append, List.cons.injEq] at hp; exact ⟨tl, hp.2⟩
      cases hv with | cons_zero hvt => exact .cons_zero (validStack_prefix_of_endsZero hvt hsub)
  | (a + 1) :: 0 :: rest, t, hv, ⟨pref, hp⟩ => by
      have hsub : ∃ pref', 0 :: rest = pref' ++ [0] := by
        cases pref with
        | nil => simp at hp
        | cons _ tl => simp only [List.cons_append, List.cons.injEq] at hp; exact ⟨tl, hp.2⟩
      cases hv with | cons_pos_zero hvt => exact .cons_pos_zero (validStack_prefix_of_endsZero hvt hsub)
  | (a + 1) :: (b + 1) :: rest, t, hv, ⟨pref, hp⟩ => by
      have hsub : ∃ pref', (b + 1) :: rest = pref' ++ [0] := by
        cases pref with
        | nil => simp at hp
        | cons _ tl => simp only [List.cons_append, List.cons.injEq] at hp; exact ⟨tl, hp.2⟩
      cases hv with | cons_pos_pos hba hvt => exact .cons_pos_pos hba (validStack_prefix_of_endsZero hvt hsub)

-- 5A. True Hierarchical DAG-SLP Nonterminal Store (`DagRule`, `DagWF`, `expandDagAt`)

/-- Indexed hierarchical DAG-SLP rule (`cat` & `rep` reference earlier rule IDs `< cur`). -/
inductive DagRule where
  | lit (s : Nat)
  | zeroRun (k : Nat)
  | cat (i j : Nat)
  | rep (i k : Nat)
  deriving DecidableEq, Repr

/-- Acyclic well-formedness: rule at index `idx` only references indices strictly `< idx`. -/
def RuleWF (idx : Nat) : DagRule → Prop
  | .lit _ => True
  | .zeroRun _ => True
  | .cat i j => i < idx ∧ j < idx
  | .rep i _ => i < idx

def DagWF (rules : List DagRule) : Prop :=
  ∀ idx (h : idx < rules.length), RuleWF idx rules[idx]

/-- Structurally terminating DAG-SLP expansion on acyclic rule store `rules` (by `idx`). -/
def expandDagAt (rules : List DagRule) (idx : Nat) : List Nat :=
  match rules[idx]? with
  | none => []
  | some (.lit s) => [s]
  | some (.zeroRun k) => List.replicate k 0
  | some (.cat i j) =>
      if _ : i < idx ∧ j < idx then
        expandDagAt rules i ++ expandDagAt rules j
      else []
  | some (.rep i k) =>
      if _ : i < idx then
        repeatList (expandDagAt rules i) k
      else []
termination_by idx

/-- Bottom-up zero-termination certificate on a DAG-SLP rule. -/
def endsZeroDag (rules : List DagRule) (idx : Nat) : Bool :=
  match rules[idx]? with
  | none => false
  | some (.lit s) => s == 0
  | some (.zeroRun k) => k != 0
  | some (.cat i j) =>
      if _ : i < idx ∧ j < idx then
        endsZeroDag rules j
      else false
  | some (.rep i k) =>
      if _ : i < idx then
        (k != 0) && endsZeroDag rules i
      else false
termination_by idx

theorem replicate_zero_endsZero {k : Nat} (hk : 0 < k) :
    ∃ pref, List.replicate k 0 = pref ++ [0] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  clear hk
  refine ⟨List.replicate m 0, ?_⟩
  induction m with
  | zero => rfl
  | succ r ihr =>
      change 0 :: List.replicate (r + 1) 0 = (0 :: List.replicate r 0) ++ [0]
      rw [ihr]
      rfl

theorem endsZeroDag_sound (rules : List DagRule) :
    ∀ idx, endsZeroDag rules idx = true → ∃ pref, expandDagAt rules idx = pref ++ [0] := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind n ih =>
      intro hz
      unfold endsZeroDag at hz
      unfold expandDagAt
      cases hget : rules[n]? with
      | none =>
          simp only [hget] at hz
          cases hz
      | some r =>
          simp only [hget] at hz ⊢
          cases r with
          | lit s =>
              dsimp only at hz ⊢
              simp only [beq_iff_eq] at hz
              subst hz; exact ⟨[], rfl⟩
          | zeroRun k =>
              dsimp only at hz ⊢
              simp only [bne_iff_ne, ne_eq] at hz
              exact replicate_zero_endsZero (Nat.pos_of_ne_zero hz)
          | cat i j =>
              dsimp only at hz ⊢
              by_cases hlt : i < n ∧ j < n
              · rw [dif_pos hlt] at hz ⊢
                rcases ih j hlt.2 hz with ⟨pref, hp⟩
                exact ⟨expandDagAt rules i ++ pref, by rw [hp, List.append_assoc]⟩
              · rw [dif_neg hlt] at hz
                cases hz
          | rep i k =>
              dsimp only at hz ⊢
              by_cases hlt : i < n
              · rw [dif_pos hlt] at hz ⊢
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hz
                exact repeatList_endsZero (Nat.pos_of_ne_zero hz.1) (ih i hlt hz.2)
              · rw [dif_neg hlt] at hz
                cases hz

-- 5B. Hierarchical `GramCut_NT` Cut State & Exact Bidirectional Trichotomy Soundness

/-- A `GramCutState` is a list of `(rule_id, repeat_count)` items referencing a DAG-SLP store. -/
abbrev GramCutState := List (Nat × Nat)

def expandCutState (rules : List DagRule) : GramCutState → List Nat
  | [] => []
  | (rid, rep) :: rest => repeatList (expandDagAt rules rid) rep ++ expandCutState rules rest

def CutStateZeroTerm (rules : List DagRule) (st : GramCutState) : Prop :=
  st ≠ [] ∧ ∀ p ∈ st, 0 < p.2 ∧ endsZeroDag rules p.1 = true

def truncCutState (budget : Nat) (st : GramCutState) : GramCutState :=
  st.take budget

theorem expandCutState_append (rules : List DagRule) (a b : GramCutState) :
    expandCutState rules (a ++ b) = expandCutState rules a ++ expandCutState rules b := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨rid, rep⟩
      simp only [List.cons_append, expandCutState, ih, List.append_assoc]

theorem expandCutState_endsZero (rules : List DagRule) :
    ∀ {st : GramCutState}, CutStateZeroTerm rules st →
      ∃ pref, expandCutState rules st = pref ++ [0]
  | [], ⟨hne, _⟩ => False.elim (hne rfl)
  | [(rid, rep)], ⟨_, hall⟩ => by
      have h1 := hall (rid, rep) (by simp)
      rcases repeatList_endsZero h1.1 (endsZeroDag_sound rules rid h1.2) with ⟨pref, hp⟩
      exact ⟨pref, by simp [expandCutState, hp]⟩
  | (rid, rep) :: b :: rest, ⟨_, hall⟩ => by
      have hsub : CutStateZeroTerm rules (b :: rest) :=
        ⟨by simp, fun p hp => hall p (by simp [hp])⟩
      rcases expandCutState_endsZero rules hsub with ⟨pref, hp⟩
      refine ⟨repeatList (expandDagAt rules rid) rep ++ pref, ?_⟩
      change repeatList (expandDagAt rules rid) rep ++ expandCutState rules (b :: rest) = _
      rw [hp, List.append_assoc]

theorem truncCutState_sound (rules : List DagRule) (budget : Nat) (hb : 0 < budget)
    (st : GramCutState) (hzt : CutStateZeroTerm rules st)
    (hv : ValidStack (expandCutState rules st)) :
    ValidStack (expandCutState rules (truncCutState budget st)) ∧
    StackLe (expandCutState rules (truncCutState budget st)) (expandCutState rules st) := by
  have hsplit : st = st.take budget ++ st.drop budget := (List.take_append_drop budget st).symm
  have hexp : expandCutState rules st =
      expandCutState rules (st.take budget) ++ expandCutState rules (st.drop budget) := by
    conv => lhs; rw [hsplit]
    exact expandCutState_append rules _ _
  have hle : StackLe (expandCutState rules (st.take budget)) (expandCutState rules st) := by
    rw [hexp]; exact stackLe_append_right _ _
  have hzt_take : CutStateZeroTerm rules (st.take budget) := by
    refine ⟨?_, fun p hp => hzt.2 p (List.mem_of_mem_take hp)⟩
    cases st with
    | nil => exact False.elim (hzt.1 rfl)
    | cons hd tl =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
        simp [List.take]
  have hv_take : ValidStack (expandCutState rules (st.take budget)) := by
    rw [hexp] at hv
    exact validStack_prefix_of_endsZero hv (expandCutState_endsZero rules hzt_take)
  exact ⟨hv_take, hle⟩

/-- Abstract sound hierarchical `GramCut_NT` evaluator specification (instantiated by any
    exact DAG-SLP step + zero-terminated truncation `truncCutState budget`). -/
structure HierGramCutEngine (S : Type) where
  expand : S → List Nat
  init : S
  init_expand : expand init = [0]
  step : Letter → S → S
  step_valid : ∀ a st, a.isValid → ValidStack (expand st) → ValidStack (expand (step a st))
  step_lower : ∀ a st, a.isValid → ValidStack (expand st) →
    StackLe (expand (step a st)) (actLetter a (expand st))

def HierGramCutEngine.eval {S : Type} (E : HierGramCutEngine S) : List Letter → S → S
  | [], st => st
  | a :: ws, st => E.eval ws (E.step a st)

/-- Weak acceptance (`≥ [0]`): top symbol is `0`. -/
def isWeakAccept (s : List Nat) : Bool :=
  match s with
  | 0 :: _ => true
  | _ => false

/-- Strict acceptance (`> [0]`): top symbol is `0` AND length `≥ 2` (`0 :: a :: _`). -/
def isStrictAccept (s : List Nat) : Bool :=
  match s with
  | 0 :: _ :: _ => true
  | _ => false

/-- Bidirectional `GramCut_NT` trichotomy decider running on BOTH `w` and `invWord w`. -/
def hierGramCutDecide {S : Type} (E : HierGramCutEngine S) (w : List Letter) : Option TriSign :=
  let fwd := E.expand (E.eval w E.init)
  let bwd := E.expand (E.eval (invWord w) E.init)
  if isStrictAccept fwd then some .gt
  else if isStrictAccept bwd then some .lt
  else if isWeakAccept fwd && isWeakAccept bwd then some .eq
  else none

private theorem evalWord_mono_le {w : List Letter} (hw : ValidWord w) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hle : StackLe s t) :
    StackLe (evalWord w s) (evalWord w t) :=
  (evalWord_le_iff hw hvs hvt).mpr hle

theorem hierGramCut_invariant {S : Type} (E : HierGramCutEngine S)
    (w : List Letter) (hw : ValidWord w) :
    ValidStack (E.expand (E.eval w E.init)) ∧
    StackLe (E.expand (E.eval w E.init)) (evalWord w [0]) := by
  have hgen : ∀ (u : List Letter) (st : S) (s : List Nat),
      ValidWord u → ValidStack (E.expand st) → ValidStack s → StackLe (E.expand st) s →
      ValidStack (E.expand (E.eval u st)) ∧ StackLe (E.expand (E.eval u st)) (evalWord u s) := by
    intro u
    induction u with
    | nil => intro st s _ hv _ hle; exact ⟨hv, hle⟩
    | cons a ws ih =>
        intro st s hu hv hvs hle
        have ha : a.isValid := hu a (by simp)
        have hws : ValidWord ws := fun b hb => hu b (by simp [hb])
        have hv1 := E.step_valid a st ha hv
        have hle1 := E.step_lower a st ha hv
        have hle2 : StackLe (actLetter a (E.expand st)) (actLetter a s) := by
          rcases hle with hlt | heq
          · exact Or.inl (actLetter_strict_mono ha hv hvs hlt)
          · rw [heq]; exact Or.inr rfl
        exact ih (E.step a st) (actLetter a s) hws hv1 (actLetter_valid ha hvs) (StackLe.trans hle1 hle2)
  have hinitV : ValidStack (E.expand E.init) := E.init_expand ▸ ValidStack.zero_end
  exact hgen w E.init [0] hw hinitV .zero_end (E.init_expand ▸ StackLe.refl [0])

/-- **MAIN PART 4A THEOREM (`theorem_hier_gramCut_trichotomy_sound`, `[机证]`):**
    For EVERY hierarchical `GramCut_NT` engine `E` and EVERY valid word `w`:
      1. Mutual exclusivity: forward strict acceptance and backward strict acceptance
         CANNOT both occur (`¬ (isStrictAccept fwd = true ∧ isStrictAccept bwd = true)`),
      2. Exact 3-way soundness: whenever `hierGramCutDecide E w = some s`, the TRUE exact
         stack comparison unconditionally equals `s` (`cmpStack (evalWord w [0]) [0] = s`) —
         covering ALL THREE trichotomy outcomes (`gt`, `lt`, AND exact `eq` = `ANN`)! -/
theorem theorem_hier_gramCut_trichotomy_sound {S : Type} (E : HierGramCutEngine S)
    (w : List Letter) (hw : ValidWord w) :
    let fwd := E.expand (E.eval w E.init)
    let bwd := E.expand (E.eval (invWord w) E.init)
    ¬ (isStrictAccept fwd = true ∧ isStrictAccept bwd = true) ∧
    (∀ s : TriSign, hierGramCutDecide E w = some s → cmpStack (evalWord w [0]) [0] = s) := by
  have hF := hierGramCut_invariant E w hw
  have hB := hierGramCut_invariant E (invWord w) (invWord_valid hw)
  have hV_w : ValidStack (evalWord w [0]) := evalWord_valid hw .zero_end
  have hV_iw : ValidStack (evalWord (invWord w) [0]) := evalWord_valid (invWord_valid hw) .zero_end
  have h_strict_fwd : isStrictAccept (E.expand (E.eval w E.init)) = true →
      StackLt [0] (evalWord w [0]) := by
    intro hs
    unfold isStrictAccept at hs
    cases hexp : E.expand (E.eval w E.init) with
    | nil => rw [hexp] at hs; cases hs
    | cons a tl =>
        cases a with
        | succ _ => rw [hexp] at hs; cases hs
        | zero =>
            cases tl with
            | nil => rw [hexp] at hs; cases hs
            | cons b tl2 =>
                have hgt : StackLt [0] (0 :: b :: tl2) := .head_eq (.nil_cons b tl2)
                rcases hexp ▸ hF.2 with hlt | heq
                · exact StackLt.trans hgt hlt
                · exact heq ▸ hgt
  have h_strict_bwd : isStrictAccept (E.expand (E.eval (invWord w) E.init)) = true →
      StackLt (evalWord w [0]) [0] := by
    intro hs
    unfold isStrictAccept at hs
    cases hexp : E.expand (E.eval (invWord w) E.init) with
    | nil => rw [hexp] at hs; cases hs
    | cons a tl =>
        cases a with
        | succ _ => rw [hexp] at hs; cases hs
        | zero =>
            cases tl with
            | nil => rw [hexp] at hs; cases hs
            | cons b tl2 =>
                have hgt : StackLt [0] (0 :: b :: tl2) := .head_eq (.nil_cons b tl2)
                have hlt_inv : StackLt [0] (evalWord (invWord w) [0]) := by
                  rcases hexp ▸ hB.2 with hlt | heq
                  · exact StackLt.trans hgt hlt
                  · exact heq ▸ hgt
                have hback := evalWord_strict_mono hw .zero_end hV_iw hlt_inv
                rwa [evalWord_inv_right hw .zero_end] at hback
  have h_weak_fwd : isWeakAccept (E.expand (E.eval w E.init)) = true →
      StackLe [0] (evalWord w [0]) := by
    intro hw1
    unfold isWeakAccept at hw1
    cases hexp : E.expand (E.eval w E.init) with
    | nil => rw [hexp] at hw1; cases hw1
    | cons a tl =>
        cases a with
        | succ _ => rw [hexp] at hw1; cases hw1
        | zero =>
            have hv0 : ValidStack (0 :: tl) := hexp ▸ hF.1
            have hge0 : StackLe [0] (0 :: tl) := (highRay_iff_tau_zero hv0).mpr rfl
            exact StackLe.trans hge0 (hexp ▸ hF.2)
  have h_weak_bwd : isWeakAccept (E.expand (E.eval (invWord w) E.init)) = true →
      StackLe (evalWord w [0]) [0] := by
    intro hw2
    unfold isWeakAccept at hw2
    cases hexp : E.expand (E.eval (invWord w) E.init) with
    | nil => rw [hexp] at hw2; cases hw2
    | cons a tl =>
        cases a with
        | succ _ => rw [hexp] at hw2; cases hw2
        | zero =>
            have hv0 : ValidStack (0 :: tl) := hexp ▸ hB.1
            have hge0 : StackLe [0] (0 :: tl) := (highRay_iff_tau_zero hv0).mpr rfl
            have hle_inv : StackLe [0] (evalWord (invWord w) [0]) := StackLe.trans hge0 (hexp ▸ hB.2)
            have hback := evalWord_mono_le hw .zero_end hV_iw hle_inv
            rwa [evalWord_inv_right hw .zero_end] at hback
  refine ⟨?_, ?_⟩
  · rintro ⟨hf, hb⟩
    exact StackLt.asymm (h_strict_fwd hf) (h_strict_bwd hb)
  · intro s hdec
    unfold hierGramCutDecide at hdec
    cases hf : isStrictAccept (E.expand (E.eval w E.init)) with
    | true =>
        simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
        subst hdec
        exact (cmpStack_spec (evalWord w [0]) [0]).2.2.mpr (h_strict_fwd hf)
    | false =>
        cases hb : isStrictAccept (E.expand (E.eval (invWord w) E.init)) with
        | true =>
            simp only [hf, hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
            subst hdec
            exact (cmpStack_spec (evalWord w [0]) [0]).1.mpr (h_strict_bwd hb)
        | false =>
            cases hwk : (isWeakAccept (E.expand (E.eval w E.init)) &&
                         isWeakAccept (E.expand (E.eval (invWord w) E.init))) with
            | true =>
                simp only [hf, hb, hwk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
                subst hdec
                have ⟨hw1, hw2⟩ := Bool.and_eq_true _ _ |>.mp hwk
                have heq := StackLe.antisymm (h_weak_bwd hw2) (h_weak_fwd hw1)
                exact (cmpStack_spec (evalWord w [0]) [0]).2.1.mpr heq
            | false =>
                simp only [hf, hb, hwk, Bool.false_eq_true, ↓reduceIte] at hdec
                cases hdec

-- 5C. Exponential Hierarchical DAG-SLP Compression (`2^n` length in `n + 1` rules!)

/-- Depth-`n` doubling DAG-SLP: rule `0 = zeroRun 1`, rule `k+1 = cat k k`. -/
def doublingDag : Nat → List DagRule
  | 0 => [.zeroRun 1]
  | n + 1 => doublingDag n ++ [.cat n n]

theorem doublingDag_length (n : Nat) : (doublingDag n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [doublingDag, ih]

theorem doublingDag_getElem?_prefix (n : Nat) {i : Nat} (hi : i ≤ n) :
    (doublingDag (n + 1))[i]? = (doublingDag n)[i]? := by
  have hlen : i < (doublingDag n).length := by rw [doublingDag_length]; omega
  change (doublingDag n ++ [.cat n n])[i]? = (doublingDag n)[i]?
  exact List.getElem?_append_left hlen

theorem doublingDag_expand_prefix (n : Nat) :
    ∀ i, i ≤ n → expandDagAt (doublingDag (n + 1)) i = expandDagAt (doublingDag n) i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind m ih =>
      intro hm
      unfold expandDagAt
      rw [doublingDag_getElem?_prefix n hm]
      cases hget : (doublingDag n)[m]? with
      | none => rfl
      | some r =>
          cases r with
          | lit _ => rfl
          | zeroRun _ => rfl
          | cat a b =>
              dsimp only
              by_cases hlt : a < m ∧ b < m
              · rw [dif_pos hlt, dif_pos hlt, ih a hlt.1 (by omega), ih b hlt.2 (by omega)]
              · rw [dif_neg hlt, dif_neg hlt]
          | rep a k =>
              dsimp only
              by_cases hlt : a < m
              · rw [dif_pos hlt, dif_pos hlt, ih a hlt (by omega)]
              · rw [dif_neg hlt, dif_neg hlt]

/-- **Theorem 5B (`theorem_hier_dag_slp_exp_compression`, `[机证]`):**
    The hierarchical DAG-SLP `doublingDag n` has strictly `n + 1` rules (`DagWF` acyclic,
    zero-terminated) yet expands to exact length `2^n`! -/
theorem theorem_hier_dag_slp_exp_compression (n : Nat) :
    (doublingDag n).length = n + 1 ∧
    (expandDagAt (doublingDag n) n).length = 2 ^ n ∧
    endsZeroDag (doublingDag n) n = true := by
  induction n with
  | zero =>
      refine ⟨rfl, ?_, ?_⟩
      · unfold expandDagAt; simp [doublingDag]
      · unfold endsZeroDag; simp [doublingDag]
  | succ m ih =>
      have hlen : (doublingDag (m + 1)).length = m + 2 := doublingDag_length (m + 1)
      have hlast : (doublingDag (m + 1))[m + 1]? = some (.cat m m) := by
        unfold doublingDag
        have hlm : (doublingDag m).length = m + 1 := doublingDag_length m
        rw [List.getElem?_append_right (by omega), hlm, Nat.sub_self]
        rfl
      have hexp : expandDagAt (doublingDag (m + 1)) (m + 1) =
          expandDagAt (doublingDag m) m ++ expandDagAt (doublingDag m) m := by
        conv => lhs; unfold expandDagAt
        rw [hlast]
        have hlt : m < m + 1 ∧ m < m + 1 := ⟨Nat.lt_succ_self m, Nat.lt_succ_self m⟩
        simp only [dif_pos hlt]
        rw [doublingDag_expand_prefix m m (Nat.le_refl m)]
      have hend : endsZeroDag (doublingDag (m + 1)) (m + 1) = true := by
        have hpref_end : ∀ k, k ≤ m → endsZeroDag (doublingDag (m + 1)) k = endsZeroDag (doublingDag m) k := by
          intro k
          induction k using Nat.strongRecOn with
          | ind t iht =>
              intro ht
              unfold endsZeroDag
              rw [doublingDag_getElem?_prefix m ht]
              cases hget : (doublingDag m)[t]? with
              | none => rfl
              | some r =>
                  cases r with
                  | lit _ => rfl
                  | zeroRun _ => rfl
                  | cat a b =>
                      dsimp only
                      by_cases hlt : a < t ∧ b < t
                      · rw [dif_pos hlt, dif_pos hlt]; exact iht b hlt.2 (by omega)
                      · rw [dif_neg hlt, dif_neg hlt]
                  | rep a _ =>
                      dsimp only
                      by_cases hlt : a < t
                      · rw [dif_pos hlt, dif_pos hlt, iht a hlt (by omega)]
                      · rw [dif_neg hlt, dif_neg hlt]
        conv => lhs; unfold endsZeroDag
        rw [hlast]
        have hlt : m < m + 1 ∧ m < m + 1 := ⟨Nat.lt_succ_self m, Nat.lt_succ_self m⟩
        simp only [dif_pos hlt]
        rw [hpref_end m (Nat.le_refl m), ih.2.2]
      refine ⟨hlen, ?_, hend⟩
      rw [hexp, List.length_append, ih.2.1, Nat.pow_succ]
      omega

-- 5D. `CRTMacro` Periodic Product Soundness & `O(p + q)` Space/Time Theorem

/-- Exact coprimality `Nat.Coprime (2^d + 1) (2^(d+1) + 1)` for all `d`. -/
theorem coprime_pow2_succ (d : Nat) : Nat.Coprime (2 ^ d + 1) (2 ^ (d + 1) + 1) := by
  unfold Nat.Coprime
  let g := Nat.gcd (2 ^ d + 1) (2 ^ (d + 1) + 1)
  rcases Nat.gcd_dvd_left (2 ^ d + 1) (2 ^ (d + 1) + 1) with ⟨a, ha⟩
  rcases Nat.gcd_dvd_right (2 ^ d + 1) (2 ^ (d + 1) + 1) with ⟨b, hb⟩
  have hrel : 2 * (2 ^ d + 1) = (2 ^ (d + 1) + 1) + 1 := by rw [Nat.pow_succ]; omega
  have hdiff : g * (2 * a) = g * b + 1 := by
    calc g * (2 * a) = 2 * (g * a) := by rw [Nat.mul_left_comm]
      _ = 2 * (2 ^ d + 1) := by rw [← ha]
      _ = (2 ^ (d + 1) + 1) + 1 := hrel
      _ = g * b + 1 := by rw [← hb]
  have hba : b < 2 * a := by
    by_cases hge : 2 * a ≤ b
    · have := Nat.mul_le_mul_left g hge; omega
    · omega
  have hsub : g * (2 * a - b) = 1 := by rw [Nat.mul_sub_left_distrib]; omega
  cases hg : g with
  | zero => rw [hg, Nat.zero_mul] at hsub; omega
  | succ m =>
      cases m with
      | zero => exact hg
      | succ r =>
          cases hk : (2 * a - b) with
          | zero => rw [hk, Nat.mul_zero] at hsub; omega
          | succ t =>
              rw [hg, hk] at hsub
              simp only [Nat.mul_succ, Nat.add_mul] at hsub
              omega

/-- General 2-Period `CRTMacro`: stores two period tables of lengths `p` and `q`
    (total space `p + q` instead of multiplicative `p * q`) with `O(1)` modular evaluation. -/
structure CRTMacro (α β : Type) where
  p : Nat
  q : Nat
  hp : 0 < p
  hq : 0 < q
  tblA : List α
  tblB : List α
  hA : tblA.length = p
  hB : tblB.length = q
  comb : α → α → β

def CRTMacro.space {α β : Type} (m : CRTMacro α β) : Nat :=
  m.tblA.length + m.tblB.length

def CRTMacro.evalCell {α β : Type} (m : CRTMacro α β) (i : Nat) : β :=
  m.comb (m.tblA[i % m.p]'(by rw [m.hA]; exact Nat.mod_lt i m.hp))
         (m.tblB[i % m.q]'(by rw [m.hB]; exact Nat.mod_lt i m.hq))

def markA (p i : Nat) : Nat := if (i + 1) % p = 0 then 1 else 0
def markB (q i : Nat) : Nat := if (i + 1) % q = 0 then 1 else 0
def crtExp (p q i : Nat) : Nat := 2 + markA p i + 2 * markB q i

def buildMarkerTable (T : Nat) : List Nat :=
  List.ofFn (fun j : Fin T => if (j.1 + 1) % T = 0 then 1 else 0)

theorem buildMarkerTable_length (T : Nat) : (buildMarkerTable T).length = T :=
  List.length_ofFn

theorem buildMarkerTable_get (T : Nat) (hT : 0 < T) (i : Nat) :
    (buildMarkerTable T)[i % T]'(by rw [buildMarkerTable_length]; exact Nat.mod_lt i hT) =
      if (i + 1) % T = 0 then 1 else 0 := by
  unfold buildMarkerTable
  rw [List.getElem_ofFn]
  have hmod : (i % T + 1) % T = (i + 1) % T := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simp only [hmod]

/-- Concrete `CRTMacro` for the `cdd102/CRT` 2-array single-overlap exponent product `crtExp p q`. -/
def crtExpMacro (p q : Nat) (hp : 0 < p) (hq : 0 < q) : CRTMacro Nat Nat where
  p := p
  q := q
  hp := hp
  hq := hq
  tblA := buildMarkerTable p
  tblB := buildMarkerTable q
  hA := buildMarkerTable_length p
  hB := buildMarkerTable_length q
  comb a b := 2 + a + 2 * b

/-- **MAIN PART 4B THEOREM (`theorem_crt_macro_sound_and_compression`, `[机证]`):**
    1. Exactness: `(crtExpMacro p q hp hq).evalCell i = crtExp p q i` for EVERY `i : Nat`.
    2. Exact product periodicity: `evalCell (i + p * q) = evalCell i` for EVERY `i : Nat`.
    3. Additive `O(p + q)` space: `(crtExpMacro p q hp hq).space = p + q`.
    4. Exact minimal period `p * q` for coprime `p, q ≥ 2`: any period `T > 0` of `crtExp p q`
       satisfies `p * q ≤ T`, proving the exact `O(p + q)` vs `Ω(p * q)` compression gap
       (instantiated on `p = 2^d + 1, q = 2^(d+1) + 1`: additive `3 * 2^d + 2` vs `p * q`!). -/
theorem theorem_crt_macro_sound_and_compression (p q : Nat)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    let m := crtExpMacro p q (by omega) (by omega)
    m.space = p + q ∧
    (∀ i, m.evalCell i = crtExp p q i) ∧
    (∀ i, m.evalCell (i + p * q) = m.evalCell i) ∧
    (∀ T, 0 < T → (∀ i, m.evalCell (i + T) = m.evalCell i) → p * q ≤ T) := by
  intro m
  have heval : ∀ i, m.evalCell i = crtExp p q i := by
    intro i
    change 2 + (buildMarkerTable p)[i % p]'(by rw [buildMarkerTable_length]; exact Nat.mod_lt i (by omega)) +
           2 * (buildMarkerTable q)[i % q]'(by rw [buildMarkerTable_length]; exact Nat.mod_lt i (by omega))
           = 2 + markA p i + 2 * markB q i
    rw [buildMarkerTable_get p (by omega) i, buildMarkerTable_get q (by omega) i]
    rfl
  have hper : ∀ i, m.evalCell (i + p * q) = m.evalCell i := by
    intro i
    rw [heval, heval]
    unfold crtExp markA markB
    have h1 : (i + p * q + 1) % p = (i + 1) % p := by
      have : i + p * q + 1 = (i + 1) + p * q := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have h2 : (i + p * q + 1) % q = (i + 1) % q := by
      have : i + p * q + 1 = (i + 1) + q * p := by rw [Nat.mul_comm p q]; omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [h1, h2]
  have hmin : ∀ T, 0 < T → (∀ i, m.evalCell (i + T) = m.evalCell i) → p * q ≤ T := by
    intro T hT hperT
    -- Evaluate at `i = p * q - 1`: both `p ∣ (i+1)` and `q ∣ (i+1)`, so `crtExp = 5`!
    have hpq_pos : 0 < p * q := Nat.mul_pos (by omega) (by omega)
    let i0 := p * q - 1
    have hi0 : i0 + 1 = p * q := by omega
    have hEq := hperT i0
    rw [heval, heval] at hEq
    have hA0 : markA p i0 = 1 := by
      unfold markA; rw [hi0, Nat.mul_mod_right]; rfl
    have hB0 : markB q i0 = 1 := by
      unfold markB; rw [hi0, Nat.mul_mod_left]; rfl
    have h5 : crtExp p q (i0 + T) = 5 := by
      rw [hEq]; unfold crtExp; rw [hA0, hB0]
    unfold crtExp markA markB at h5
    have hdivP : p ∣ T := by
      by_cases h1 : (i0 + T + 1) % p = 0
      · have hmod : (p * q + T) % p = 0 := by rwa [show i0 + T + 1 = p * q + T by omega] at h1
        rw [Nat.mul_add_mod] at hmod
        exact Nat.dvd_of_mod_eq_zero hmod
      · simp only [h1, ↓reduceIte] at h5
        split at h5 <;> omega
    have hdivQ : q ∣ T := by
      by_cases h2 : (i0 + T + 1) % q = 0
      · have hmod : (q * p + T) % q = 0 := by
          have : i0 + T + 1 = q * p + T := by rw [Nat.mul_comm q p]; omega
          rwa [this] at h2
        rw [Nat.mul_add_mod] at hmod
        exact Nat.dvd_of_mod_eq_zero hmod
      · simp only [h2, ↓reduceIte] at h5
        split at h5 <;> omega
    have hdivPQ : p * q ∣ T := hcop.mul_dvd_of_dvd_of_dvd hdivP hdivQ
    exact Nat.le_of_dvd hT hdivPQ
  exact ⟨by simp [m, CRTMacro.space, crtExpMacro, buildMarkerTable_length], heval, hper, hmin⟩

/-- Corollary on the canonical coprime family `p = 2^d + 1`, `q = 2^(d+1) + 1`:
    additive space `3 * 2^d + 2` vs minimal period `(2^d + 1) * (2^(d+1) + 1)`. -/
theorem theorem_crt_pow2_family_compression (d : Nat) :
    let p := 2 ^ d + 1
    let q := 2 ^ (d + 1) + 1
    let m := crtExpMacro p q (Nat.succ_pos _) (Nat.succ_pos _)
    m.space = 3 * 2 ^ d + 2 ∧
    (∀ i, m.evalCell i = crtExp p q i) ∧
    (∀ T, 0 < T → (∀ i, m.evalCell (i + T) = m.evalCell i) → p * q ≤ T) := by
  have hp2 : 2 ≤ 2 ^ d + 1 := by have := Nat.one_le_two_pow (n := d); omega
  have hq2 : 2 ≤ 2 ^ (d + 1) + 1 := by have := Nat.one_le_two_pow (n := d + 1); omega
  have h := theorem_crt_macro_sound_and_compression (2 ^ d + 1) (2 ^ (d + 1) + 1) hp2 hq2 (coprime_pow2_succ d)
  refine ⟨?_, h.2.1, h.2.2.2⟩
  rw [h.1, Nat.pow_succ]
  omega

/-- Zero-terminated `CRTMacro` expansion into concrete stack items (integrating `CRTMacro`
    directly with `GramCut_NT` sound truncation!). -/
def expandCRTSegments (m : CRTMacro (List Nat) (List Nat)) (off : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => m.evalCell off ++ expandCRTSegments m (off + 1) n

theorem expandCRTSegments_add (m : CRTMacro (List Nat) (List Nat)) (off a b : Nat) :
    expandCRTSegments m off (a + b) =
      expandCRTSegments m off a ++ expandCRTSegments m (off + a) b := by
  induction a generalizing off with
  | zero => simp [expandCRTSegments]
  | succ k ih =>
      simp only [Nat.succ_add, expandCRTSegments, List.append_assoc]
      rw [ih (off + 1), show off + 1 + k = off + (k + 1) by omega]

theorem expandCRTSegments_endsZero (m : CRTMacro (List Nat) (List Nat))
    (hcells : ∀ i, ∃ pref, m.evalCell i = pref ++ [0]) (off n : Nat) (hn : 0 < n) :
    ∃ pref, expandCRTSegments m off n = pref ++ [0] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  clear hn
  induction k generalizing off with
  | zero =>
      rcases hcells off with ⟨pref, hp⟩
      exact ⟨pref, by simp [expandCRTSegments, hp]⟩
  | succ j ih =>
      rcases ih (off + 1) with ⟨pref, hp⟩
      refine ⟨m.evalCell off ++ pref, ?_⟩
      change m.evalCell off ++ expandCRTSegments m (off + 1) (j + 1) = (m.evalCell off ++ pref) ++ [0]
      rw [hp, List.append_assoc]

/-- **Theorem 5C (`theorem_crt_gramCut_trunc_sound`, `[机证]`):**
    Truncating a `CRTMacro` periodic-product block from `n` cells to `budget` (`1 ≤ budget ≤ n`)
    preserves `ValidStack` and yields an exact sound `OrderCut` lower bound (`StackLe`) in `O(1)`
    metadata update without unfolding the `p * q` period! -/
theorem theorem_crt_gramCut_trunc_sound (m : CRTMacro (List Nat) (List Nat))
    (hcells : ∀ i, ∃ pref, m.evalCell i = pref ++ [0])
    (off budget n : Nat) (hb : 0 < budget) (hbn : budget ≤ n)
    (hv : ValidStack (expandCRTSegments m off n)) :
    ValidStack (expandCRTSegments m off budget) ∧
    StackLe (expandCRTSegments m off budget) (expandCRTSegments m off n) := by
  have hsum : budget + (n - budget) = n := by omega
  have hexp : expandCRTSegments m off n =
      expandCRTSegments m off budget ++ expandCRTSegments m (off + budget) (n - budget) := by
    have h1 := expandCRTSegments_add m off budget (n - budget)
    rwa [hsum] at h1
  rw [hexp] at hv ⊢
  exact ⟨validStack_prefix_of_endsZero hv (expandCRTSegments_endsZero m hcells off budget hb),
         stackLe_append_right _ _⟩

end S8S10.LocalRankAndGramCut
