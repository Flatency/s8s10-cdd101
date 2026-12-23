/-
  Track 49C — Standalone Lean 4.24.0 Machine-Checked Proof (zero extra deps):
  Online Dynamic `(g + 1)`-Anchor Synthesizer for `GramCut_Q`, Sound Monotone
  Interval Endomorphisms (`MonoIntervalEnd g`), Dynamic Anchor-Refinement
  Projection & Consistency, Hash-Consed Cardinality Bounds (`binom (2g+1) g ≤ 4^g`
  and `≤ 16^g`), and the Amortized Online Near-Linear `O(N log² N)` Complexity Bridge.

  Architecture:
    SECTION 1: Concrete Valid Stacks, Strict Order `StackLt`, `P_d` Word Automorphisms,
               Exact `O(1)` Invisible-Word & Invertible Affine-Shift Monoid Laws
               (`top_aff` on `m = maxIdx` and `z_aff` on leading zero runs).
    SECTION 2: Ordered Dynamic Anchor Chains (`AnchorChain g`), Bucket Indexing
               (`bucketOf`, `strictBucketOf`), Single-Anchor Insertion Refinement
               (`refineChain`), and Monotone Coarsening Projection (`coarsenProj`).
    SECTION 3: Sound Monotone Interval Endomorphisms (`MonoIntervalEnd g`), Exact
               Composition Homomorphism (`theorem_compiled_monoEnd_homomorphism`),
               Affine-Shift Meet Tightening, Bidirectional Trichotomy Soundness, and
               Dynamic Refinement Soundness & Precision Preservation
               (`theorem_online_refinement_preserves_soundness`).
    SECTION 4: Constructive Enumeration of Monotone Endomorphisms (`monoLists`),
               Exact Cardinality `binom (2g+1) g ≤ 4^g`, Interval Endomorphism Ceiling
               `≤ binom (2g+1) g ^ 2 ≤ 16^g`, and Hash-Consed Table Deduplication.
    SECTION 5: Amortized Online Refinement + Incremental Per-Node Compilation Complexity:
               Exact `O(|D| · (g_dyn + 1)² + u · (g_dyn + 1))` Work Bound,
               Constructive Near-Linear `O(N · log² N)` Bridge under `g_dyn = O(log N)`,
               and Full End-to-End Online `DetPolyRAM(n + u)` Bridge!
-/

namespace S8S10.OnlineDynamicGramCutSynthesizer

/-! ============================================================================
    SECTION 1: Concrete Valid Stacks, `P_d` Automorphisms & Exact O(1) Affine Shifts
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

/-- Strict stack order (larger symbol = smaller point; empty sentinel is smallest). -/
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

theorem StackLt.trans_le {x y z : List Nat} (h1 : StackLt x y) (h2 : StackLe y z) : StackLt x z := by
  rcases h2 with h2 | rfl
  · exact StackLt.trans h1 h2
  · exact h1

theorem StackLe.trans_lt {x y z : List Nat} (h1 : StackLe x y) (h2 : StackLt y z) : StackLt x z := by
  rcases h1 with h1 | rfl
  · exact StackLt.trans h1 h2
  · exact h2

theorem StackLe.antisymm {x y : List Nat} (h1 : StackLe x y) (h2 : StackLe y x) : x = y := by
  rcases h1 with hlt1 | rfl
  · rcases h2 with hlt2 | heq
    · exact False.elim (StackLt.asymm hlt1 hlt2)
    · exact heq.symm
  · rfl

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

theorem cmpStack_ne_gt_iff (s t : List Nat) : cmpStack s t ≠ .gt ↔ StackLe s t := by
  have hs := cmpStack_spec s t
  constructor
  · intro hne
    rcases StackLt.trichotomy s t with h1 | rfl | h3
    · exact Or.inl h1
    · exact Or.inr rfl
    · exact False.elim (hne (hs.2.2.mpr h3))
  · intro hle hgt
    have hlt := hs.2.2.mp hgt
    rcases hle with h1 | rfl
    · exact StackLt.asymm h1 hlt
    · exact StackLt.irrefl _ hlt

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

theorem actLetter_mono_le {a : Letter} (ha : a.isValid) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hle : StackLe s t) :
    StackLe (actLetter a s) (actLetter a t) := by
  rcases hle with hlt | rfl
  · exact Or.inl (actLetter_strict_mono ha hvs hvt hlt)
  · exact Or.inr rfl

theorem actLetter_inv_left {a : Letter} (ha : a.isValid) {s : List Nat} (hv : ValidStack s) :
    actLetter (invLetter a) (actLetter a s) = s := by
  cases a with
  | pos e => exact actNeg_actPos ha hv
  | neg e => exact actPos_actNeg ha hv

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

theorem invWord_invWord (w : List Letter) : invWord (invWord w) = w := by
  unfold invWord
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hid : invLetter ∘ invLetter = id := by funext a; cases a <;> rfl
  rw [hid, List.map_id]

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

theorem evalWord_mono_le {w : List Letter} (hw : ValidWord w) {s t : List Nat}
    (hvs : ValidStack s) (hvt : ValidStack t) (hle : StackLe s t) :
    StackLe (evalWord w s) (evalWord w t) := by
  rcases hle with hlt | rfl
  · exact Or.inl (evalWord_strict_mono hw hvs hvt hlt)
  · exact Or.inr rfl

/-- Exact invisible-letter law: if every letter in `w` has index `< h + 1`, `w` fixes `(h + 1) :: rest`. -/
theorem theorem_invisible_word_id (w : List Letter) (h : Nat) (rest : List Nat)
    (hlt : ∀ a ∈ w, a.idx < h + 1) :
    evalWord w ((h + 1) :: rest) = (h + 1) :: rest := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
      have ha : a.idx < h + 1 := hlt a (by simp)
      have hws : ∀ b ∈ ws, b.idx < h + 1 := fun b hb => hlt b (by simp [hb])
      have hstep : actLetter a ((h + 1) :: rest) = (h + 1) :: rest := by
        cases a with
        | pos e => simp only [Letter.idx] at ha; simp only [actLetter, actPos, ha, ↓reduceIte]
        | neg e => simp only [Letter.idx] at ha; simp only [actLetter, actNeg, ha, ↓reduceIte]
      simp only [evalWord, hstep]
      exact ih hws


/-! ============================================================================
    SECTION 2: Ordered Dynamic Anchor Chains (`AnchorChain g`), Bucket Indexing,
               Single-Anchor Refinement (`refineChain`) & Coarsening Projection
    ============================================================================ -/

/-- Monotone endomorphism predicate on `Fin n`. -/
def IsMonoEnd {n : Nat} (f : Fin n → Fin n) : Prop :=
  ∀ i j : Fin n, i.1 ≤ j.1 → (f i).1 ≤ (f j).1

theorem isMonoEnd_id (n : Nat) : IsMonoEnd (fun x : Fin n => x) :=
  fun _ _ h => h

theorem isMonoEnd_comp {n : Nat} {f g : Fin n → Fin n}
    (hf : IsMonoEnd f) (hg : IsMonoEnd g) : IsMonoEnd (fun x => g (f x)) :=
  fun _ _ h => hg _ _ (hf _ _ h)

/-- Strictly increasing concrete anchor list predicate. -/
def StrictlySorted (xs : List (List Nat)) : Prop :=
  ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → StackLt xs[i] xs[j]

/-- Ordered dynamic chain of `g` concrete valid anchor stacks `a_0 < a_1 < ... < a_{g-1}`,
    inducing the `g + 1` contiguous order buckets `Fin (g + 1)`:
      * bucket `0`: `(-∞, a_0)`
      * bucket `i` (`1 ≤ i < g`): `[a_{i-1}, a_i)`
      * bucket `g`: `[a_{g-1}, +∞)`
    At `g = 0`, `anchors = []` gives the trivial 1-state cut chain `Fin 1`. -/
structure AnchorChain (g : Nat) where
  anchors : List (List Nat)
  len_eq : anchors.length = g
  all_valid : ∀ a ∈ anchors, ValidStack a
  sorted : StrictlySorted anchors

/-- Empty `g = 0` initial anchor chain (trivial 1-state chain). -/
def emptyAnchorChain : AnchorChain 0 where
  anchors := []
  len_eq := rfl
  all_valid := fun _ h => nomatch h
  sorted := fun _ _ hi _ _ => by simp at hi

/-- Exact number of anchors `a ∈ xs` with `a ≤ s` (lower bucket index). -/
def countLe : List (List Nat) → List Nat → Nat
  | [], _ => 0
  | a :: rest, s => (if cmpStack a s = .gt then 0 else 1) + countLe rest s

/-- Exact number of anchors `a ∈ xs` with `a < s` (strict upper bucket index). -/
def countLt : List (List Nat) → List Nat → Nat
  | [], _ => 0
  | a :: rest, s => (if cmpStack a s = .lt then 1 else 0) + countLt rest s

theorem countLe_le_length : ∀ (xs : List (List Nat)) (s : List Nat), countLe xs s ≤ xs.length
  | [], _ => Nat.le_refl 0
  | a :: rest, s => by
      simp only [countLe, List.length_cons]
      have ih := countLe_le_length rest s
      split <;> omega

theorem countLt_le_countLe : ∀ (xs : List (List Nat)) (s : List Nat), countLt xs s ≤ countLe xs s
  | [], _ => Nat.le_refl 0
  | a :: rest, s => by
      simp only [countLt, countLe]
      have ih := countLt_le_countLe rest s
      cases h : cmpStack a s <;> simp <;> omega

theorem countLt_le_length (xs : List (List Nat)) (s : List Nat) : countLt xs s ≤ xs.length :=
  Nat.le_trans (countLt_le_countLe xs s) (countLe_le_length xs s)

theorem countLe_append : ∀ (l1 l2 : List (List Nat)) (s : List Nat),
    countLe (l1 ++ l2) s = countLe l1 s + countLe l2 s
  | [], l2, s => by simp [countLe]
  | a :: rest, l2, s => by
      simp only [List.cons_append, countLe, countLe_append rest l2 s, Nat.add_assoc]

theorem countLt_append : ∀ (l1 l2 : List (List Nat)) (s : List Nat),
    countLt (l1 ++ l2) s = countLt l1 s + countLt l2 s
  | [], l2, s => by simp [countLt]
  | a :: rest, l2, s => by
      simp only [List.cons_append, countLt, countLt_append rest l2 s, Nat.add_assoc]

theorem countLe_mono : ∀ (xs : List (List Nat)) {s t : List Nat},
    StackLe s t → countLe xs s ≤ countLe xs t
  | [], _, _, _ => Nat.le_refl 0
  | a :: rest, s, t, hst => by
      simp only [countLe]
      have ih := countLe_mono rest hst
      by_cases h1 : cmpStack a s = .gt
      · simp only [h1, ↓reduceIte]; omega
      · have has : StackLe a s := (cmpStack_ne_gt_iff a s).mp h1
        have hat : StackLe a t := StackLe.trans has hst
        have h2 : ¬ cmpStack a t = .gt := (cmpStack_ne_gt_iff a t).mpr hat
        simp only [h1, h2, ↓reduceIte]; omega

theorem countLt_mono : ∀ (xs : List (List Nat)) {s t : List Nat},
    StackLe s t → countLt xs s ≤ countLt xs t
  | [], _, _, _ => Nat.le_refl 0
  | a :: rest, s, t, hst => by
      simp only [countLt]
      have ih := countLt_mono rest hst
      by_cases h1 : cmpStack a s = .lt
      · have has : StackLt a s := (cmpStack_spec a s).1.mp h1
        have hat : StackLt a t := StackLt.trans_le has hst
        have h2 : cmpStack a t = .lt := (cmpStack_spec a t).1.mpr hat
        simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, ↓reduceIte]; omega

theorem countLe_le_countLt_of_lt : ∀ (xs : List (List Nat)) {y x : List Nat},
    StackLt y x → countLe xs y ≤ countLt xs x
  | [], _, _, _ => Nat.le_refl 0
  | a :: rest, y, x, hyx => by
      simp only [countLe, countLt]
      have ih := countLe_le_countLt_of_lt rest hyx
      by_cases h1 : cmpStack a y = .gt
      · simp only [h1, ↓reduceIte]; omega
      · have hay : StackLe a y := (cmpStack_ne_gt_iff a y).mp h1
        have hax : StackLt a x := StackLe.trans_lt hay hyx
        have h2 : cmpStack a x = .lt := (cmpStack_spec a x).1.mpr hax
        simp only [h1, h2, ↓reduceIte]; omega

theorem countLe_all_le : ∀ (xs : List (List Nat)) (s : List Nat),
    (∀ a ∈ xs, StackLe a s) → countLe xs s = xs.length
  | [], _, _ => rfl
  | a :: rest, s, hall => by
      have ha : ¬ cmpStack a s = .gt := (cmpStack_ne_gt_iff a s).mpr (hall a (by simp))
      simp only [countLe, ha, ↓reduceIte, List.length_cons]
      have ih := countLe_all_le rest s (fun b hb => hall b (by simp [hb]))
      omega

theorem countLe_all_gt : ∀ (xs : List (List Nat)) (s : List Nat),
    (∀ a ∈ xs, StackLt s a) → countLe xs s = 0
  | [], _, _ => rfl
  | a :: rest, s, hall => by
      have ha : cmpStack a s = .gt := (cmpStack_spec a s).2.2.mpr (hall a (by simp))
      simp only [countLe, ha, ↓reduceIte]
      have ih := countLe_all_gt rest s (fun b hb => hall b (by simp [hb]))
      omega

theorem countLt_all_lt : ∀ (xs : List (List Nat)) (s : List Nat),
    (∀ a ∈ xs, StackLt a s) → countLt xs s = xs.length
  | [], _, _ => rfl
  | a :: rest, s, hall => by
      have ha : cmpStack a s = .lt := (cmpStack_spec a s).1.mpr (hall a (by simp))
      simp only [countLt, ha, ↓reduceIte, List.length_cons]
      have ih := countLt_all_lt rest s (fun b hb => hall b (by simp [hb]))
      omega

theorem countLt_all_ge : ∀ (xs : List (List Nat)) (s : List Nat),
    (∀ a ∈ xs, StackLe s a) → countLt xs s = 0
  | [], _, _ => rfl
  | a :: rest, s, hall => by
      have hna : ¬ cmpStack a s = .lt := by
        intro hlt
        have h1 := (cmpStack_spec a s).1.mp hlt
        rcases hall a (by simp) with h2 | rfl
        · exact StackLt.asymm h1 h2
        · exact StackLt.irrefl _ h1
      simp only [countLt, hna, ↓reduceIte]
      have ih := countLt_all_ge rest s (fun b hb => hall b (by simp [hb]))
      omega

/-- Concrete anchor lookup `A.anc k` for `k : Fin g`. -/
def AnchorChain.anc {g : Nat} (A : AnchorChain g) (k : Fin g) : List Nat :=
  A.anchors[k.1]'(by rw [A.len_eq]; exact k.2)

theorem AnchorChain.anc_valid {g : Nat} (A : AnchorChain g) (k : Fin g) :
    ValidStack (A.anc k) :=
  A.all_valid _ (List.getElem_mem _)

theorem AnchorChain.anc_strict_mono {g : Nat} (A : AnchorChain g) {i j : Fin g} (hlt : i.1 < j.1) :
    StackLt (A.anc i) (A.anc j) :=
  A.sorted i.1 j.1 (by rw [A.len_eq]; exact i.2) (by rw [A.len_eq]; exact j.2) hlt

theorem AnchorChain.anc_mono_le {g : Nat} (A : AnchorChain g) {i j : Fin g} (hle : i.1 ≤ j.1) :
    StackLe (A.anc i) (A.anc j) := by
  by_cases hlt : i.1 < j.1
  · exact Or.inl (A.anc_strict_mono hlt)
  · have heq : i = j := Fin.ext (by omega)
    subst heq; exact Or.inr rfl

/-- Exact bucket index `bucketOf A s : Fin (g + 1)`. -/
def bucketOf {g : Nat} (A : AnchorChain g) (s : List Nat) : Fin (g + 1) :=
  ⟨countLe A.anchors s, by
    have h := countLe_le_length A.anchors s
    rw [A.len_eq] at h; omega⟩

/-- Exact strict-upper bucket index `strictBucketOf A s : Fin (g + 1)`. -/
def strictBucketOf {g : Nat} (A : AnchorChain g) (s : List Nat) : Fin (g + 1) :=
  ⟨countLt A.anchors s, by
    have h := countLt_le_length A.anchors s
    rw [A.len_eq] at h; omega⟩

theorem bucketOf_mono {g : Nat} (A : AnchorChain g) {s t : List Nat} (hle : StackLe s t) :
    (bucketOf A s).1 ≤ (bucketOf A t).1 :=
  countLe_mono A.anchors hle

theorem strictBucketOf_mono {g : Nat} (A : AnchorChain g) {s t : List Nat} (hle : StackLe s t) :
    (strictBucketOf A s).1 ≤ (strictBucketOf A t).1 :=
  countLt_mono A.anchors hle

theorem bucketOf_le_strictBucketOf_of_lt {g : Nat} (A : AnchorChain g) {y x : List Nat}
    (hlt : StackLt y x) :
    (bucketOf A y).1 ≤ (strictBucketOf A x).1 :=
  countLe_le_countLt_of_lt A.anchors hlt

private theorem list_split_at_idx {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) :
    xs = xs.take k ++ xs[k] :: xs.drop (k + 1) := by
  have h1 : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  have h2 : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [h2] at h1
  exact h1

/-- Bucket boundary characterization: `k + 1 ≤ bucketOf A s ↔ A.anc k ≤ s`. -/
theorem bucketOf_ge_iff {g : Nat} (A : AnchorChain g) (k : Fin g) (s : List Nat) :
    k.1 + 1 ≤ (bucketOf A s).1 ↔ StackLe (A.anc k) s := by
  have hk : k.1 < A.anchors.length := by rw [A.len_eq]; exact k.2
  have hsplit := list_split_at_idx A.anchors k.1 hk
  have htake_len : (A.anchors.take k.1).length = k.1 := by simp [Nat.min_eq_left (Nat.le_of_lt hk)]
  have hleft_lt : ∀ a ∈ A.anchors.take k.1, StackLt a (A.anc k) := by
    intro a ha
    rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
    have hi_k : i < k.1 := by rw [htake_len] at hi; exact hi
    have hi_len : i < A.anchors.length := Nat.lt_trans hi_k hk
    rw [List.getElem_take]
    exact A.sorted i k.1 hi_len hk hi_k
  have hright_gt : ∀ b ∈ A.anchors.drop (k.1 + 1), StackLt (A.anc k) b := by
    intro b hb
    rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
    rw [List.length_drop] at hi
    have hi_len : k.1 + 1 + i < A.anchors.length := by omega
    rw [List.getElem_drop]
    exact A.sorted k.1 (k.1 + 1 + i) hk hi_len (by omega)
  simp only [bucketOf]
  rw [hsplit, countLe_append]
  simp only [countLe]
  constructor
  · intro hge
    rcases StackLt.trichotomy (A.anc k) s with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · have hgt_eq : cmpStack (A.anc k) s = .gt := (cmpStack_spec _ _).2.2.mpr hgt
      have hdrop0 : countLe (A.anchors.drop (k.1 + 1)) s = 0 :=
        countLe_all_gt _ s (fun b hb => StackLt.trans hgt (hright_gt b hb))
      have htake_le : countLe (A.anchors.take k.1) s ≤ k.1 := by
        have h := countLe_le_length (A.anchors.take k.1) s; omega
      change countLe (A.anchors.take k.1) s +
        ((if cmpStack (A.anc k) s = .gt then 0 else 1) + countLe (A.anchors.drop (k.1 + 1)) s) ≥ k.1 + 1 at hge
      rw [hgt_eq, hdrop0] at hge
      simp only [↓reduceIte] at hge
      omega
  · intro hle
    have hne : ¬ cmpStack (A.anc k) s = .gt := (cmpStack_ne_gt_iff _ _).mpr hle
    have htake_eq : countLe (A.anchors.take k.1) s = k.1 := by
      rw [countLe_all_le _ s (fun a ha => Or.inl (StackLt.trans_le (hleft_lt a ha) hle)), htake_len]
    change k.1 + 1 ≤ countLe (A.anchors.take k.1) s +
      ((if cmpStack (A.anc k) s = .gt then 0 else 1) + countLe (A.anchors.drop (k.1 + 1)) s)
    rw [htake_eq]
    simp only [hne, ↓reduceIte]
    omega

/-- Dual bucket boundary characterization: `bucketOf A s ≤ k ↔ s < A.anc k`. -/
theorem bucketOf_le_iff {g : Nat} (A : AnchorChain g) (k : Fin g) (s : List Nat) :
    (bucketOf A s).1 ≤ k.1 ↔ StackLt s (A.anc k) := by
  constructor
  · intro hle
    rcases StackLt.trichotomy s (A.anc k) with hlt | heq | hgt
    · exact hlt
    · have hge := (bucketOf_ge_iff A k s).mpr (Or.inr heq.symm); omega
    · have hge := (bucketOf_ge_iff A k s).mpr (Or.inl hgt); omega
  · intro hlt
    by_cases h : (bucketOf A s).1 ≤ k.1
    · exact h
    · have hge : k.1 + 1 ≤ (bucketOf A s).1 := by omega
      have hle := (bucketOf_ge_iff A k s).mp hge
      rcases hle with h1 | heq
      · exact False.elim (StackLt.asymm hlt h1)
      · exact False.elim (StackLt.irrefl _ (heq ▸ hlt))

theorem bucketOf_anc {g : Nat} (A : AnchorChain g) (k : Fin g) :
    (bucketOf A (A.anc k)).1 = k.1 + 1 := by
  have hge : k.1 + 1 ≤ (bucketOf A (A.anc k)).1 := (bucketOf_ge_iff A k (A.anc k)).mpr (StackLe.refl _)
  by_cases hlast : k.1 + 1 < g
  · have hle : (bucketOf A (A.anc k)).1 ≤ k.1 + 1 :=
      (bucketOf_le_iff A ⟨k.1 + 1, hlast⟩ (A.anc k)).mpr (A.anc_strict_mono (by dsimp only; omega))
    omega
  · have hbound := (bucketOf A (A.anc k)).2
    omega

-- 2B. Dynamic Anchor-Chain Insertion (`refineChain`) & Monotone Coarsening Projection (`coarsenProj`)

/-- Monotone surjective coarsening projection `π_pos : Fin (g + 2) → Fin (g + 1)`
    associated with inserting one new anchor at position `pos : Fin (g + 1)`. -/
def coarsenProj {g : Nat} (pos : Fin (g + 1)) (j : Fin (g + 2)) : Fin (g + 1) :=
  if h : j.1 ≤ pos.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩

theorem coarsenProj_mono {g : Nat} (pos : Fin (g + 1)) :
    ∀ j1 j2 : Fin (g + 2), j1.1 ≤ j2.1 → (coarsenProj pos j1).1 ≤ (coarsenProj pos j2).1 := by
  intro j1 j2 hle
  unfold coarsenProj
  by_cases h1 : j1.1 ≤ pos.1 <;> by_cases h2 : j2.1 ≤ pos.1 <;> simp only [h1, h2, ↓reduceDIte] <;> omega

theorem coarsenProj_surj {g : Nat} (pos : Fin (g + 1)) :
    ∀ i : Fin (g + 1), ∃ j : Fin (g + 2), coarsenProj pos j = i := by
  intro i
  by_cases h : i.1 ≤ pos.1
  · refine ⟨⟨i.1, by omega⟩, ?_⟩
    apply Fin.ext; unfold coarsenProj; simp only [h, ↓reduceDIte]
  · refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
    apply Fin.ext; unfold coarsenProj
    have hnot : ¬ (i.1 + 1 ≤ pos.1) := by omega
    simp only [hnot, ↓reduceDIte]; omega

/-- Constructive single-anchor insertion `A ↦ A'` inserting `c` at `pos : Fin (g + 1)`
    between `A.anchors.take pos` and `A.anchors.drop pos`. -/
def refineChain {g : Nat} (A : AnchorChain g) (pos : Fin (g + 1)) (c : List Nat)
    (hc_valid : ValidStack c)
    (hlt_left : ∀ k : Fin g, k.1 < pos.1 → StackLt (A.anc k) c)
    (hlt_right : ∀ k : Fin g, pos.1 ≤ k.1 → StackLt c (A.anc k)) :
    AnchorChain (g + 1) := by
  let l1 := A.anchors.take pos.1
  let l2 := A.anchors.drop pos.1
  have hpos_le : pos.1 ≤ A.anchors.length := by rw [A.len_eq]; omega
  have hl1_len : l1.length = pos.1 := by simp [l1, Nat.min_eq_left hpos_le]
  have hl2_len : l2.length = g - pos.1 := by simp [l2, A.len_eq]
  refine ⟨l1 ++ c :: l2, ?_, ?_, ?_⟩
  · simp [hl1_len, hl2_len]; omega
  · intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact A.all_valid a (List.mem_of_mem_take h1)
    · simp only [List.mem_cons] at h2
      rcases h2 with rfl | h3
      · exact hc_valid
      · exact A.all_valid a (List.mem_of_mem_drop h3)
  · intro i j hi hj hij
    have hlen_l1 : l1.length = pos.1 := hl1_len
    have hget_left : ∀ (t : Nat) (ht : t < pos.1) (ht' : t < (l1 ++ c :: l2).length),
        (l1 ++ c :: l2)[t]'ht' = A.anc ⟨t, by omega⟩ := by
      intro t ht ht'
      rw [List.getElem_append_left (by omega)]
      simp only [l1, List.getElem_take, AnchorChain.anc]
    have hget_mid : ∀ (hm : pos.1 < (l1 ++ c :: l2).length),
        (l1 ++ c :: l2)[pos.1]'hm = c := by
      intro hm
      rw [List.getElem_append_right (by omega)]
      simp [hlen_l1]
    have hget_right : ∀ (t : Nat) (ht : pos.1 < t) (ht' : t < (l1 ++ c :: l2).length),
        (l1 ++ c :: l2)[t]'ht' = A.anc ⟨t - 1, by simp [hl1_len, hl2_len] at ht'; omega⟩ := by
      intro t ht ht'
      have ht_g : t - pos.1 - 1 < l2.length := by simp [hl1_len, hl2_len] at ht' ⊢; omega
      have ht_cl2 : t - l1.length < (c :: l2).length := by simp [hl1_len, hl2_len] at ht' ⊢; omega
      rw [List.getElem_append_right (by omega)]
      have hsub : t - l1.length = (t - pos.1 - 1) + 1 := by omega
      have hidx : (c :: l2)[t - l1.length]'ht_cl2 = l2[t - pos.1 - 1]'ht_g := by
        simp only [hsub, List.getElem_cons_succ]
      rw [hidx]
      simp only [l2, List.getElem_drop, AnchorChain.anc]
      congr 1; omega
    by_cases hi_lt : i < pos.1
    · rw [hget_left i hi_lt hi]
      by_cases hj_lt : j < pos.1
      · rw [hget_left j hj_lt hj]; exact A.anc_strict_mono (by dsimp only; omega)
      · by_cases hj_eq : j = pos.1
        · subst hj_eq; rw [hget_mid hj]; exact hlt_left ⟨i, by omega⟩ hi_lt
        · have hj_gt : pos.1 < j := by omega
          rw [hget_right j hj_gt hj]
          exact A.anc_strict_mono (by dsimp only; omega)
    · by_cases hi_eq : i = pos.1
      · subst hi_eq
        rw [hget_mid hi]
        have hj_gt : pos.1 < j := by omega
        rw [hget_right j hj_gt hj]
        exact hlt_right ⟨j - 1, by simp [hl1_len, hl2_len] at hj; omega⟩ (by dsimp only; omega)
      · have hi_gt : pos.1 < i := by omega
        have hj_gt : pos.1 < j := by omega
        rw [hget_right i hi_gt hi, hget_right j hj_gt hj]
        exact A.anc_strict_mono (by dsimp only; omega)

/-- Exact commutation of coarsening projection with `bucketOf`: `π_pos (bucketOf A' s) = bucketOf A s`. -/
theorem coarsenProj_bucketOf {g : Nat} (A : AnchorChain g) (pos : Fin (g + 1)) (c : List Nat)
    (hc_valid : ValidStack c)
    (hlt_left : ∀ k : Fin g, k.1 < pos.1 → StackLt (A.anc k) c)
    (hlt_right : ∀ k : Fin g, pos.1 ≤ k.1 → StackLt c (A.anc k))
    (s : List Nat) :
    coarsenProj pos (bucketOf (refineChain A pos c hc_valid hlt_left hlt_right) s) = bucketOf A s := by
  let l1 := A.anchors.take pos.1
  let l2 := A.anchors.drop pos.1
  have hpos_le : pos.1 ≤ A.anchors.length := by rw [A.len_eq]; omega
  have hl1_len : l1.length = pos.1 := by simp [l1, Nat.min_eq_left hpos_le]
  have hsplit : A.anchors = l1 ++ l2 := (List.take_append_drop pos.1 A.anchors).symm
  have hleft_lt : ∀ a ∈ l1, StackLt a c := by
    intro a ha
    rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
    have hi_p : i < pos.1 := by rw [hl1_len] at hi; exact hi
    simp only [l1, List.getElem_take]
    exact hlt_left ⟨i, by omega⟩ hi_p
  have hright_gt : ∀ b ∈ l2, StackLt c b := by
    intro b hb
    rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
    rw [List.length_drop, A.len_eq] at hi
    simp only [l2, List.getElem_drop]
    exact hlt_right ⟨pos.1 + i, by omega⟩ (by dsimp only; omega)
  have hcntA : countLe A.anchors s = countLe l1 s + countLe l2 s := by
    rw [hsplit, countLe_append]
  have hcntA' : countLe (refineChain A pos c hc_valid hlt_left hlt_right).anchors s =
      countLe l1 s + ((if cmpStack c s = .gt then 0 else 1) + countLe l2 s) := by
    dsimp only [refineChain]
    rw [countLe_append]; rfl
  apply Fin.ext
  unfold coarsenProj bucketOf
  dsimp only
  rcases StackLt.trichotomy s c with hsc | heq | hcs
  · have hc_gt : cmpStack c s = .gt := (cmpStack_spec c s).2.2.mpr hsc
    have hl2_0 : countLe l2 s = 0 := countLe_all_gt l2 s (fun b hb => StackLt.trans hsc (hright_gt b hb))
    have hl1_le : countLe l1 s ≤ pos.1 := by have h := countLe_le_length l1 s; omega
    have hval' : countLe (refineChain A pos c hc_valid hlt_left hlt_right).anchors s = countLe l1 s := by
      rw [hcntA', hc_gt, hl2_0]; simp
    have hle' : countLe (refineChain A pos c hc_valid hlt_left hlt_right).anchors s ≤ pos.1 := by omega
    rw [dif_pos hle']
    dsimp only
    rw [hval', hcntA, hl2_0]; omega
  · subst heq
    have hc_ng : ¬ cmpStack s s = .gt := (cmpStack_ne_gt_iff s s).mpr (StackLe.refl s)
    have hl1_eq : countLe l1 s = pos.1 := by
      rw [countLe_all_le l1 s (fun a ha => Or.inl (hleft_lt a ha)), hl1_len]
    have hval' : countLe (refineChain A pos s hc_valid hlt_left hlt_right).anchors s = pos.1 + 1 + countLe l2 s := by
      rw [hcntA', hl1_eq]; simp only [hc_ng, ↓reduceIte]; omega
    have hnot : ¬ countLe (refineChain A pos s hc_valid hlt_left hlt_right).anchors s ≤ pos.1 := by omega
    rw [dif_neg hnot]
    dsimp only
    rw [hval', hcntA, hl1_eq]; omega
  · have hc_ng : ¬ cmpStack c s = .gt := (cmpStack_ne_gt_iff c s).mpr (Or.inl hcs)
    have hl1_eq : countLe l1 s = pos.1 := by
      rw [countLe_all_le l1 s (fun a ha => Or.inl (StackLt.trans (hleft_lt a ha) hcs)), hl1_len]
    have hval' : countLe (refineChain A pos c hc_valid hlt_left hlt_right).anchors s = pos.1 + 1 + countLe l2 s := by
      rw [hcntA', hl1_eq]; simp only [hc_ng, ↓reduceIte]; omega
    have hnot : ¬ countLe (refineChain A pos c hc_valid hlt_left hlt_right).anchors s ≤ pos.1 := by omega
    rw [dif_neg hnot]
    dsimp only
    rw [hval', hcntA, hl1_eq]; omega

/-- Exact commutation of coarsening projection with `strictBucketOf`:
    `π_pos (strictBucketOf A' s) = strictBucketOf A s`. -/
theorem coarsenProj_strictBucketOf {g : Nat} (A : AnchorChain g) (pos : Fin (g + 1)) (c : List Nat)
    (hc_valid : ValidStack c)
    (hlt_left : ∀ k : Fin g, k.1 < pos.1 → StackLt (A.anc k) c)
    (hlt_right : ∀ k : Fin g, pos.1 ≤ k.1 → StackLt c (A.anc k))
    (s : List Nat) :
    coarsenProj pos (strictBucketOf (refineChain A pos c hc_valid hlt_left hlt_right) s) =
      strictBucketOf A s := by
  let l1 := A.anchors.take pos.1
  let l2 := A.anchors.drop pos.1
  have hpos_le : pos.1 ≤ A.anchors.length := by rw [A.len_eq]; omega
  have hl1_len : l1.length = pos.1 := by simp [l1, Nat.min_eq_left hpos_le]
  have hsplit : A.anchors = l1 ++ l2 := (List.take_append_drop pos.1 A.anchors).symm
  have hleft_lt : ∀ a ∈ l1, StackLt a c := by
    intro a ha
    rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
    have hi_p : i < pos.1 := by rw [hl1_len] at hi; exact hi
    simp only [l1, List.getElem_take]
    exact hlt_left ⟨i, by omega⟩ hi_p
  have hright_gt : ∀ b ∈ l2, StackLt c b := by
    intro b hb
    rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
    rw [List.length_drop, A.len_eq] at hi
    simp only [l2, List.getElem_drop]
    exact hlt_right ⟨pos.1 + i, by omega⟩ (by dsimp only; omega)
  have hcntA : countLt A.anchors s = countLt l1 s + countLt l2 s := by
    rw [hsplit, countLt_append]
  have hcntA' : countLt (refineChain A pos c hc_valid hlt_left hlt_right).anchors s =
      countLt l1 s + ((if cmpStack c s = .lt then 1 else 0) + countLt l2 s) := by
    dsimp only [refineChain]
    rw [countLt_append]; rfl
  apply Fin.ext
  unfold coarsenProj strictBucketOf
  dsimp only
  rcases StackLt.trichotomy c s with hcs | heq | hsc
  · have hc_lt : cmpStack c s = .lt := (cmpStack_spec c s).1.mpr hcs
    have hl1_eq : countLt l1 s = pos.1 := by
      rw [countLt_all_lt l1 s (fun a ha => StackLt.trans (hleft_lt a ha) hcs), hl1_len]
    have hval' : countLt (refineChain A pos c hc_valid hlt_left hlt_right).anchors s = pos.1 + 1 + countLt l2 s := by
      rw [hcntA', hl1_eq]; simp only [hc_lt, ↓reduceIte]; omega
    have hnot : ¬ countLt (refineChain A pos c hc_valid hlt_left hlt_right).anchors s ≤ pos.1 := by omega
    rw [dif_neg hnot]
    dsimp only
    rw [hval', hcntA, hl1_eq]; omega
  · subst heq
    have hc_nlt : ¬ cmpStack c c = .lt := fun h => StackLt.irrefl c ((cmpStack_spec c c).1.mp h)
    have hl2_0 : countLt l2 c = 0 := countLt_all_ge l2 c (fun b hb => Or.inl (hright_gt b hb))
    have hl1_le : countLt l1 c ≤ pos.1 := by have h := countLt_le_length l1 c; omega
    have hval' : countLt (refineChain A pos c hc_valid hlt_left hlt_right).anchors c = countLt l1 c := by
      rw [hcntA', hl2_0]; simp only [hc_nlt, ↓reduceIte]; omega
    have hle' : countLt (refineChain A pos c hc_valid hlt_left hlt_right).anchors c ≤ pos.1 := by omega
    rw [dif_pos hle']
    dsimp only
    rw [hval', hcntA, hl2_0]; omega
  · have hc_nlt : ¬ cmpStack c s = .lt := fun h => StackLt.asymm hsc ((cmpStack_spec c s).1.mp h)
    have hl2_0 : countLt l2 s = 0 :=
      countLt_all_ge l2 s (fun b hb => Or.inl (StackLt.trans hsc (hright_gt b hb)))
    have hl1_le : countLt l1 s ≤ pos.1 := by have h := countLt_le_length l1 s; omega
    have hval' : countLt (refineChain A pos c hc_valid hlt_left hlt_right).anchors s = countLt l1 s := by
      rw [hcntA', hl2_0]; simp only [hc_nlt, ↓reduceIte]; omega
    have hle' : countLt (refineChain A pos c hc_valid hlt_left hlt_right).anchors s ≤ pos.1 := by omega
    rw [dif_pos hle']
    dsimp only
    rw [hval', hcntA, hl2_0]; omega


/-! ============================================================================
    SECTION 3: Sound Monotone Interval Endomorphisms (`MonoIntervalEnd g`),
               Exact Homomorphism, Trichotomy & Refinement Preservation
    ============================================================================ -/

/-- Exact sound monotone interval endomorphism `Φ = (lo, hi)` on `Fin (g + 1)`:
    maps each bucket `i : Fin (g + 1)` to the non-empty bucket interval `[lo i, hi i]`
    with BOTH `lo` and `hi` order-preserving (`IsMonoEnd`). -/
structure MonoIntervalEnd (g : Nat) where
  lo : Fin (g + 1) → Fin (g + 1)
  hi : Fin (g + 1) → Fin (g + 1)
  lo_mono : IsMonoEnd lo
  hi_mono : IsMonoEnd hi
  lo_le_hi : ∀ i : Fin (g + 1), (lo i).1 ≤ (hi i).1

def MonoIntervalEnd.id (g : Nat) : MonoIntervalEnd g where
  lo := fun i => i
  hi := fun i => i
  lo_mono := isMonoEnd_id (g + 1)
  hi_mono := isMonoEnd_id (g + 1)
  lo_le_hi := fun i => Nat.le_refl i.1

/-- Sequential composition `F.comp G` representing action `F` followed by action `G`
    (`(lo_G ∘ lo_F, hi_G ∘ hi_F)`), computed in `2 * (g + 1)` lookups! -/
def MonoIntervalEnd.comp {g : Nat} (F G : MonoIntervalEnd g) : MonoIntervalEnd g where
  lo := fun i => G.lo (F.lo i)
  hi := fun i => G.hi (F.hi i)
  lo_mono := isMonoEnd_comp F.lo_mono G.lo_mono
  hi_mono := isMonoEnd_comp F.hi_mono G.hi_mono
  lo_le_hi := fun i => Nat.le_trans (G.lo_mono _ _ (F.lo_le_hi i)) (G.lo_le_hi (F.hi i))

theorem MonoIntervalEnd.ext {g : Nat} {F G : MonoIntervalEnd g}
    (hlo : ∀ i, F.lo i = G.lo i) (hhi : ∀ i, F.hi i = G.hi i) : F = G := by
  cases F; cases G
  have hl : _ = _ := funext hlo
  have hh : _ = _ := funext hhi
  subst hl; subst hh; rfl

theorem MonoIntervalEnd.comp_id_left {g : Nat} (F : MonoIntervalEnd g) :
    (MonoIntervalEnd.id g).comp F = F :=
  MonoIntervalEnd.ext (fun _ => rfl) (fun _ => rfl)

theorem MonoIntervalEnd.comp_id_right {g : Nat} (F : MonoIntervalEnd g) :
    F.comp (MonoIntervalEnd.id g) = F :=
  MonoIntervalEnd.ext (fun _ => rfl) (fun _ => rfl)

theorem MonoIntervalEnd.comp_assoc {g : Nat} (F G H : MonoIntervalEnd g) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  MonoIntervalEnd.ext (fun _ => rfl) (fun _ => rfl)

/-- Exact concrete soundness of `Φ : MonoIntervalEnd g` for word `w` over `AnchorChain g`. -/
def SoundIntervalEnd {g : Nat} (A : AnchorChain g) (w : List Letter) (Φ : MonoIntervalEnd g) : Prop :=
  ∀ s : List Nat, ValidStack s →
    (Φ.lo (bucketOf A s)).1 ≤ (bucketOf A (evalWord w s)).1 ∧
    (bucketOf A (evalWord w s)).1 ≤ (Φ.hi (bucketOf A s)).1

theorem soundIntervalEnd_id {g : Nat} (A : AnchorChain g) :
    SoundIntervalEnd A [] (MonoIntervalEnd.id g) :=
  fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- Exact composition soundness of monotone interval endomorphisms! -/
theorem soundIntervalEnd_comp {g : Nat} (A : AnchorChain g) {u v : List Letter}
    (hu : ValidWord u) {Fu Fv : MonoIntervalEnd g}
    (hsu : SoundIntervalEnd A u Fu) (hsv : SoundIntervalEnd A v Fv) :
    SoundIntervalEnd A (u ++ v) (Fu.comp Fv) := by
  intro s hs
  rw [evalWord_append]
  have h1 := hsu s hs
  have hv_u : ValidStack (evalWord u s) := evalWord_valid hu hs
  have h2 := hsv (evalWord u s) hv_u
  exact ⟨Nat.le_trans (Fv.lo_mono _ _ h1.1) h2.1,
         Nat.le_trans h2.2 (Fv.hi_mono _ _ h1.2)⟩

/-- Exact pointwise meet (intersection) of two sound monotone interval endomorphisms
    (formalizing `48C`'s `O(1)` invisible / `top_aff` / `z_aff` tightening inside `OnlineGramCut_Q`!). -/
def meetIntervalEnd {g : Nat} (F G : MonoIntervalEnd g)
    (hcompat : ∀ i : Fin (g + 1), max (F.lo i).1 (G.lo i).1 ≤ min (F.hi i).1 (G.hi i).1) :
    MonoIntervalEnd g where
  lo := fun i => ⟨max (F.lo i).1 (G.lo i).1, by have h1 := (F.lo i).2; have h2 := (G.lo i).2; omega⟩
  hi := fun i => ⟨min (F.hi i).1 (G.hi i).1, by have h1 := (F.hi i).2; have h2 := (G.hi i).2; omega⟩
  lo_mono := fun i j hij => by
    have h1 := F.lo_mono i j hij
    have h2 := G.lo_mono i j hij
    dsimp only; omega
  hi_mono := fun i j hij => by
    have h1 := F.hi_mono i j hij
    have h2 := G.hi_mono i j hij
    dsimp only; omega
  lo_le_hi := fun i => hcompat i

theorem meetIntervalEnd_sound {g : Nat} (A : AnchorChain g) {w : List Letter}
    {F G : MonoIntervalEnd g}
    (hF : SoundIntervalEnd A w F) (hG : SoundIntervalEnd A w G)
    (hcompat : ∀ i : Fin (g + 1), max (F.lo i).1 (G.lo i).1 ≤ min (F.hi i).1 (G.hi i).1) :
    SoundIntervalEnd A w (meetIntervalEnd F G hcompat) := by
  intro s hs
  have h1 := hF s hs
  have h2 := hG s hs
  simp only [meetIntervalEnd]
  constructor <;> omega

/-- Tightest exact monotone interval endomorphism for a single valid letter `a` on `AnchorChain g`:
    * `lo(0) = 0`, `lo(k + 1) = bucketOf A (actLetter a (A.anc k))`
    * `hi(k) = strictBucketOf A (actLetter a (A.anc k))` for `k < g`, `hi(g) = g`! -/
def letterIntervalEnd {g : Nat} (A : AnchorChain g) (a : Letter) (ha : a.isValid) :
    MonoIntervalEnd g where
  lo := fun i =>
    if h : i.1 = 0 then ⟨0, Nat.succ_pos g⟩
    else bucketOf A (actLetter a (A.anc ⟨i.1 - 1, by omega⟩))
  hi := fun i =>
    if h : i.1 < g then strictBucketOf A (actLetter a (A.anc ⟨i.1, h⟩))
    else ⟨g, Nat.lt_succ_self g⟩
  lo_mono := by
    intro i j hij
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte]; exact Nat.zero_le _
    · have hj0 : ¬ j.1 = 0 := by omega
      simp only [hi0, hj0, ↓reduceDIte]
      have hle_anc := A.anc_mono_le (i := ⟨i.1 - 1, by omega⟩) (j := ⟨j.1 - 1, by omega⟩) (by dsimp only; omega)
      exact bucketOf_mono A (actLetter_mono_le ha (A.anc_valid _) (A.anc_valid _) hle_anc)
  hi_mono := by
    intro i j hij
    by_cases hjg : j.1 < g
    · have hig : i.1 < g := by omega
      simp only [hig, hjg, ↓reduceDIte]
      have hle_anc := A.anc_mono_le (i := ⟨i.1, hig⟩) (j := ⟨j.1, hjg⟩) hij
      exact strictBucketOf_mono A (actLetter_mono_le ha (A.anc_valid _) (A.anc_valid _) hle_anc)
    · simp only [hjg, ↓reduceDIte]
      by_cases hig : i.1 < g
      · simp only [hig, ↓reduceDIte]
        have hlt := (strictBucketOf A (actLetter a (A.anc ⟨i.1, hig⟩))).2; omega
      · simp only [hig, ↓reduceDIte]; exact Nat.le_refl g
  lo_le_hi := by
    intro i
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte]; exact Nat.zero_le _
    · by_cases hig : i.1 < g
      · simp only [hi0, hig, ↓reduceDIte]
        have hlt_anc : StackLt (A.anc ⟨i.1 - 1, by omega⟩) (A.anc ⟨i.1, hig⟩) :=
          A.anc_strict_mono (by dsimp only; omega)
        have hlt_act := actLetter_strict_mono ha (A.anc_valid _) (A.anc_valid _) hlt_anc
        exact bucketOf_le_strictBucketOf_of_lt A hlt_act
      · simp only [hi0, hig, ↓reduceDIte]
        have hlt := (bucketOf A (actLetter a (A.anc ⟨i.1 - 1, by omega⟩))).2; omega

theorem letterIntervalEnd_sound {g : Nat} (A : AnchorChain g) (a : Letter) (ha : a.isValid) :
    SoundIntervalEnd A [a] (letterIntervalEnd A a ha) := by
  intro s hs
  simp only [evalWord, letterIntervalEnd]
  constructor
  · by_cases h0 : (bucketOf A s).1 = 0
    · simp only [h0, ↓reduceDIte]; exact Nat.zero_le _
    · simp only [h0, ↓reduceDIte]
      let k : Fin g := ⟨(bucketOf A s).1 - 1, by have h := (bucketOf A s).2; omega⟩
      have hge : k.1 + 1 ≤ (bucketOf A s).1 := by dsimp [k]; omega
      have hanc_le : StackLe (A.anc k) s := (bucketOf_ge_iff A k s).mp hge
      exact bucketOf_mono A (actLetter_mono_le ha (A.anc_valid k) hs hanc_le)
  · by_cases hg : (bucketOf A s).1 < g
    · simp only [hg, ↓reduceDIte]
      let k : Fin g := ⟨(bucketOf A s).1, hg⟩
      have hs_lt : StackLt s (A.anc k) := (bucketOf_le_iff A k s).mp (Nat.le_refl _)
      have hact_lt : StackLt (actLetter a s) (actLetter a (A.anc k)) :=
        actLetter_strict_mono ha hs (A.anc_valid k) hs_lt
      exact bucketOf_le_strictBucketOf_of_lt A hact_lt
    · simp only [hg, ↓reduceDIte]
      have hlt := (bucketOf A (actLetter a s)).2; omega

/-- Compiled monotone interval endomorphism for any valid word `w`. -/
def compileWordPhi {g : Nat} (A : AnchorChain g) : (w : List Letter) → ValidWord w → MonoIntervalEnd g
  | [], _ => MonoIntervalEnd.id g
  | a :: ws, hw =>
      (letterIntervalEnd A a (hw a (by simp))).comp
        (compileWordPhi A ws (fun b hb => hw b (by simp [hb])))

/-- **MAIN HOMOMORPHISM THEOREM A (`theorem_compiled_monoEnd_homomorphism`)**:
    Compiled monotone interval endomorphisms satisfy the EXACT composition homomorphism
    `Φ_{u ++ v} = Φ_u.comp Φ_v` (i.e. `lo_{u++v} = lo_v ∘ lo_u` and `hi_{u++v} = hi_v ∘ hi_u`)
    AND unconditional soundness for ALL valid words `u, v`! -/
theorem theorem_compiled_monoEnd_homomorphism {g : Nat} (A : AnchorChain g)
    (u v : List Letter) (hu : ValidWord u) (hv : ValidWord v) :
    compileWordPhi A (u ++ v) (validWord_append hu hv) =
      (compileWordPhi A u hu).comp (compileWordPhi A v hv) := by
  induction u with
  | nil =>
      simp only [List.nil_append, compileWordPhi]
      exact (MonoIntervalEnd.comp_id_left _).symm
  | cons a us ih =>
      simp only [List.cons_append, compileWordPhi]
      have hus : ValidWord us := fun b hb => hu b (by simp [hb])
      rw [ih hus, MonoIntervalEnd.comp_assoc]

theorem compileWordPhi_sound {g : Nat} (A : AnchorChain g) (w : List Letter) (hw : ValidWord w) :
    SoundIntervalEnd A w (compileWordPhi A w hw) := by
  induction w with
  | nil => exact soundIntervalEnd_id A
  | cons a ws ih =>
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have h1 := letterIntervalEnd_sound A a ha
      have h2 := ih hws
      have hcomp := soundIntervalEnd_comp A (u := [a]) (v := ws)
        (fun b hb => by simp at hb; subst hb; exact ha) h1 h2
      simpa only [List.singleton_append, compileWordPhi] using hcomp

-- 3B. Acyclic Word-SLP DAG Compiler (`WordSLPRule`, `compileSLPPhi`)

inductive WordSLPRule where
  | lit (a : Letter)
  | cat (i j : Nat)
  deriving DecidableEq, Repr

def WordRuleWF (idx : Nat) : WordSLPRule → Prop
  | .lit a => a.isValid
  | .cat i j => i < idx ∧ j < idx

def WordSLPWF (G : List WordSLPRule) : Prop :=
  ∀ idx (h : idx < G.length), WordRuleWF idx G[idx]

def expandSLP (G : List WordSLPRule) (idx : Nat) : List Letter :=
  match G[idx]? with
  | none => []
  | some (.lit a) => [a]
  | some (.cat i j) =>
      if _ : i < idx ∧ j < idx then expandSLP G i ++ expandSLP G j else []
termination_by idx

theorem expandSLP_valid (G : List WordSLPRule) (hwf : WordSLPWF G) :
    ∀ idx, ValidWord (expandSLP G idx) := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind n ih =>
      unfold expandSLP
      cases hget : G[n]? with
      | none => intro a ha; simp at ha
      | some r =>
          have hlt_len : n < G.length := by
            by_cases h : n < G.length
            · exact h
            · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          have hwf_r : WordRuleWF n r := by
            have h1 := hwf n hlt_len
            have h2 : G[n]? = some G[n] := List.getElem?_eq_getElem hlt_len
            rw [h2] at hget; injection hget with hEq; subst hEq; exact h1
          cases r with
          | lit a => intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact hwf_r
          | cat i j =>
              dsimp only
              by_cases hlt : i < n ∧ j < n
              · rw [dif_pos hlt]; exact validWord_append (ih i hlt.1) (ih j hlt.2)
              · rw [dif_neg hlt]; intro a ha; simp at ha

private theorem compileWordPhi_eq_of_eq {g : Nat} (A : AnchorChain g) {w1 w2 : List Letter}
    (heq : w1 = w2) (h1 : ValidWord w1) (h2 : ValidWord w2) :
    compileWordPhi A w1 h1 = compileWordPhi A w2 h2 := by
  subst heq; rfl

/-- Exact incremental per-node Word-SLP compiler: each `Cat(i, j)` node computes ONLY
    `(compileSLPPhi i).comp (compileSLPPhi j)` in `2 * (g + 1)` lookups! -/
def compileSLPPhi {g : Nat} (A : AnchorChain g) (G : List WordSLPRule) (hwf : WordSLPWF G)
    (idx : Nat) : MonoIntervalEnd g :=
  match hget : G[idx]? with
  | none => MonoIntervalEnd.id g
  | some (.lit a) =>
      letterIntervalEnd A a (by
        have hlt_len : idx < G.length := by
          by_cases h : idx < G.length
          · exact h
          · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
        have h1 := hwf idx hlt_len
        have h2 : G[idx]? = some G[idx] := List.getElem?_eq_getElem hlt_len
        rw [h2] at hget; injection hget with hEq; rw [hEq] at h1; exact h1)
  | some (.cat i j) =>
      if h : i < idx ∧ j < idx then
        (compileSLPPhi A G hwf i).comp (compileSLPPhi A G hwf j)
      else MonoIntervalEnd.id g
termination_by idx

/-- **MAIN HOMOMORPHISM THEOREM B (`theorem_compileSLPPhi_eq_expand`)**:
    For EVERY well-formed Word-SLP DAG `G` and EVERY node `idx`, incremental `O(g)` DAG
    compilation `compileSLPPhi` equals exact expanded-word compilation `compileWordPhi`
    and is unconditionally sound! -/
theorem theorem_compileSLPPhi_eq_expand {g : Nat} (A : AnchorChain g) (G : List WordSLPRule)
    (hwf : WordSLPWF G) :
    ∀ idx, compileSLPPhi A G hwf idx = compileWordPhi A (expandSLP G idx) (expandSLP_valid G hwf idx) := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind n ih =>
      unfold compileSLPPhi
      split
      · next hget =>
          have hexp : expandSLP G n = [] := by unfold expandSLP; rw [hget]
          rw [compileWordPhi_eq_of_eq A hexp _ (fun _ h => nomatch h)]
          rfl
      · next a hget =>
          have hexp : expandSLP G n = [a] := by unfold expandSLP; rw [hget]
          have ha : a.isValid := by
            have hlt_len : n < G.length := by
              by_cases h : n < G.length
              · exact h
              · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
            have h1 := hwf n hlt_len
            have h2 : G[n]? = some G[n] := List.getElem?_eq_getElem hlt_len
            rw [h2] at hget; injection hget with hEq; rw [hEq] at h1; exact h1
          have hval1 : ValidWord [a] := fun b hb => by simp at hb; subst hb; exact ha
          rw [compileWordPhi_eq_of_eq A hexp _ hval1]
          simp only [compileWordPhi]
          exact (MonoIntervalEnd.comp_id_right _).symm
      · next i j hget =>
          by_cases hlt : i < n ∧ j < n
          · rw [dif_pos hlt]
            have hexp : expandSLP G n = expandSLP G i ++ expandSLP G j := by
              rw [expandSLP]; rw [hget]; exact dif_pos hlt
            rw [compileWordPhi_eq_of_eq A hexp _ (validWord_append (expandSLP_valid G hwf i) (expandSLP_valid G hwf j))]
            rw [ih i hlt.1, ih j hlt.2]
            exact (theorem_compiled_monoEnd_homomorphism A
              (expandSLP G i) (expandSLP G j)
              (expandSLP_valid G hwf i) (expandSLP_valid G hwf j)).symm
          · rw [dif_neg hlt]
            have hexp : expandSLP G n = [] := by
              rw [expandSLP]; rw [hget]; exact dif_neg hlt
            rw [compileWordPhi_eq_of_eq A hexp _ (fun _ h => nomatch h)]
            rfl

theorem compileSLPPhi_sound {g : Nat} (A : AnchorChain g) (G : List WordSLPRule)
    (hwf : WordSLPWF G) (idx : Nat) :
    SoundIntervalEnd A (expandSLP G idx) (compileSLPPhi A G hwf idx) := by
  rw [theorem_compileSLPPhi_eq_expand A G hwf idx]
  exact compileWordPhi_sound A _ (expandSLP_valid G hwf idx)

-- 3C. Bidirectional Interval Trichotomy Decider & Exact Soundness

/-- Bidirectional `OrderCut` trichotomy decider driven by `(Φ_fwd, Φ_bwd)` at `zeroIdx`
    where `A.anc zeroIdx = [0]` (so `bucketOf A [0] = zeroIdx + 1`). -/
def intervalDecide {g : Nat} (zeroIdx : Fin g)
    (phiFwd phiBwd : MonoIntervalEnd g) : Option TriSign :=
  let zB : Fin (g + 1) := ⟨zeroIdx.1 + 1, by omega⟩
  let lf := (phiFwd.lo zB).1
  let hf := (phiFwd.hi zB).1
  let lb := (phiBwd.lo zB).1
  let hb := (phiBwd.hi zB).1
  if zB.1 < lf || hb ≤ zeroIdx.1 then some .gt
  else if hf ≤ zeroIdx.1 || zB.1 < lb then some .lt
  else if zB.1 ≤ lf && zB.1 ≤ lb then some .eq
  else none

/-- Exact soundness & mutual exclusivity of `intervalDecide` for ANY sound pair `(Φ_fwd, Φ_bwd)`. -/
theorem theorem_intervalDecide_sound {g : Nat} (A : AnchorChain g)
    (zeroIdx : Fin g) (hzero : A.anc zeroIdx = [0])
    (w : List Letter) (hw : ValidWord w)
    (phiFwd phiBwd : MonoIntervalEnd g)
    (hsf : SoundIntervalEnd A w phiFwd)
    (hsb : SoundIntervalEnd A (invWord w) phiBwd) :
    let zB : Fin (g + 1) := ⟨zeroIdx.1 + 1, by omega⟩
    ¬ ((zB.1 < (phiFwd.lo zB).1 ∨ (phiBwd.hi zB).1 ≤ zeroIdx.1) ∧
       ((phiFwd.hi zB).1 ≤ zeroIdx.1 ∨ zB.1 < (phiBwd.lo zB).1)) ∧
    (∀ s : TriSign, intervalDecide zeroIdx phiFwd phiBwd = some s →
      cmpStack (evalWord w [0]) [0] = s) := by
  intro zB
  have hzb_eq : bucketOf A [0] = zB := by
    apply Fin.ext
    rw [← hzero]
    exact bucketOf_anc A zeroIdx
  have hf_snd := hsf [0] .zero_end
  have hb_snd := hsb [0] .zero_end
  rw [hzb_eq] at hf_snd hb_snd
  have hv_iw : ValidStack (evalWord (invWord w) [0]) := evalWord_valid (invWord_valid hw) .zero_end
  have h_gt_of_lf : zB.1 < (phiFwd.lo zB).1 → StackLt [0] (evalWord w [0]) := by
    intro hlt
    have hlt1 : zeroIdx.1 + 1 < (phiFwd.lo zB).1 := hlt
    have hb_gt : zeroIdx.1 + 1 < (bucketOf A (evalWord w [0])).1 := Nat.lt_of_lt_of_le hlt1 hf_snd.1
    have hlt_g : zeroIdx.1 + 1 < g := by have h := (bucketOf A (evalWord w [0])).2; omega
    let k1 : Fin g := ⟨zeroIdx.1 + 1, hlt_g⟩
    have hle1 : StackLe (A.anc k1) (evalWord w [0]) :=
      (bucketOf_ge_iff A k1 _).mp (by dsimp [k1]; omega)
    have h0_lt : StackLt [0] (A.anc k1) := by
      have h := A.anc_strict_mono (i := zeroIdx) (j := k1) (by dsimp [k1]; omega)
      rwa [hzero] at h
    exact StackLt.trans_le h0_lt hle1
  have h_gt_of_hb : (phiBwd.hi zB).1 ≤ zeroIdx.1 → StackLt [0] (evalWord w [0]) := by
    intro hle
    have h1 : (bucketOf A (evalWord (invWord w) [0])).1 ≤ zeroIdx.1 := Nat.le_trans hb_snd.2 hle
    have h2 : StackLt (evalWord (invWord w) [0]) [0] := by
      have h := (bucketOf_le_iff A zeroIdx (evalWord (invWord w) [0])).mp h1
      rwa [hzero] at h
    have h3 := evalWord_strict_mono hw hv_iw .zero_end h2
    rwa [evalWord_inv_right hw .zero_end] at h3
  have h_lt_of_hf : (phiFwd.hi zB).1 ≤ zeroIdx.1 → StackLt (evalWord w [0]) [0] := by
    intro hle
    have h1 : (bucketOf A (evalWord w [0])).1 ≤ zeroIdx.1 := Nat.le_trans hf_snd.2 hle
    have h := (bucketOf_le_iff A zeroIdx (evalWord w [0])).mp h1
    rwa [hzero] at h
  have h_lt_of_lb : zB.1 < (phiBwd.lo zB).1 → StackLt (evalWord w [0]) [0] := by
    intro hlt
    have hlt1 : zeroIdx.1 + 1 < (phiBwd.lo zB).1 := hlt
    have hb_gt : zeroIdx.1 + 1 < (bucketOf A (evalWord (invWord w) [0])).1 := Nat.lt_of_lt_of_le hlt1 hb_snd.1
    have hlt_g : zeroIdx.1 + 1 < g := by have h := (bucketOf A (evalWord (invWord w) [0])).2; omega
    let k1 : Fin g := ⟨zeroIdx.1 + 1, hlt_g⟩
    have hle1 : StackLe (A.anc k1) (evalWord (invWord w) [0]) :=
      (bucketOf_ge_iff A k1 _).mp (by dsimp [k1]; omega)
    have h0_lt : StackLt [0] (A.anc k1) := by
      have h := A.anc_strict_mono (i := zeroIdx) (j := k1) (by dsimp [k1]; omega)
      rwa [hzero] at h
    have h2 : StackLt [0] (evalWord (invWord w) [0]) := StackLt.trans_le h0_lt hle1
    have h3 := evalWord_strict_mono hw .zero_end hv_iw h2
    rwa [evalWord_inv_right hw .zero_end] at h3
  have h_ge_of_lf : zB.1 ≤ (phiFwd.lo zB).1 → StackLe [0] (evalWord w [0]) := by
    intro hle
    have h1 : zeroIdx.1 + 1 ≤ (bucketOf A (evalWord w [0])).1 := Nat.le_trans hle hf_snd.1
    have h := (bucketOf_ge_iff A zeroIdx (evalWord w [0])).mp h1
    rwa [hzero] at h
  have h_le_of_lb : zB.1 ≤ (phiBwd.lo zB).1 → StackLe (evalWord w [0]) [0] := by
    intro hle
    have h1 : zeroIdx.1 + 1 ≤ (bucketOf A (evalWord (invWord w) [0])).1 := Nat.le_trans hle hb_snd.1
    have h2 : StackLe [0] (evalWord (invWord w) [0]) := by
      have h := (bucketOf_ge_iff A zeroIdx (evalWord (invWord w) [0])).mp h1
      rwa [hzero] at h
    have h3 := evalWord_mono_le hw .zero_end hv_iw h2
    rwa [evalWord_inv_right hw .zero_end] at h3
  refine ⟨?_, ?_⟩
  · rintro ⟨hgt_c, hlt_c⟩
    have hgt : StackLt [0] (evalWord w [0]) := hgt_c.elim h_gt_of_lf h_gt_of_hb
    have hlt : StackLt (evalWord w [0]) [0] := hlt_c.elim h_lt_of_hf h_lt_of_lb
    exact StackLt.asymm hgt hlt
  · intro s hdec
    unfold intervalDecide at hdec
    dsimp only at hdec
    change (if (decide (zB.1 < (phiFwd.lo zB).1) || decide ((phiBwd.hi zB).1 ≤ zeroIdx.1)) = true then some TriSign.gt
      else if (decide ((phiFwd.hi zB).1 ≤ zeroIdx.1) || decide (zB.1 < (phiBwd.lo zB).1)) = true then some TriSign.lt
      else if (decide (zB.1 ≤ (phiFwd.lo zB).1) && decide (zB.1 ≤ (phiBwd.lo zB).1)) = true then some TriSign.eq
      else none) = some s at hdec
    by_cases hgt_b : (decide (zB.1 < (phiFwd.lo zB).1) || decide ((phiBwd.hi zB).1 ≤ zeroIdx.1)) = true
    · rw [if_pos hgt_b] at hdec
      injection hdec with hs; subst hs
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hgt_b
      exact (cmpStack_spec _ _).2.2.mpr (hgt_b.elim h_gt_of_lf h_gt_of_hb)
    · rw [if_neg hgt_b] at hdec
      by_cases hlt_b : (decide ((phiFwd.hi zB).1 ≤ zeroIdx.1) || decide (zB.1 < (phiBwd.lo zB).1)) = true
      · rw [if_pos hlt_b] at hdec
        injection hdec with hs; subst hs
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hlt_b
        exact (cmpStack_spec _ _).1.mpr (hlt_b.elim h_lt_of_hf h_lt_of_lb)
      · rw [if_neg hlt_b] at hdec
        by_cases heq_b : (decide (zB.1 ≤ (phiFwd.lo zB).1) && decide (zB.1 ≤ (phiBwd.lo zB).1)) = true
        · rw [if_pos heq_b] at hdec
          injection hdec with hs; subst hs
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at heq_b
          exact (cmpStack_spec _ _).2.1.mpr (StackLe.antisymm (h_le_of_lb heq_b.2) (h_ge_of_lf heq_b.1))
        · rw [if_neg heq_b] at hdec
          cases hdec

-- 3D. Dynamic Refinement Tightening & Certified Trichotomy Preservation

/-- Exact index of a refined anchor `A'.anc k` relative to `A`, `pos`, and `c`. -/
private theorem refineChain_anc_eq {g : Nat} (A : AnchorChain g) (pos : Fin (g + 1)) (c : List Nat)
    (hc_valid : ValidStack c)
    (hlt_left : ∀ k : Fin g, k.1 < pos.1 → StackLt (A.anc k) c)
    (hlt_right : ∀ k : Fin g, pos.1 ≤ k.1 → StackLt c (A.anc k))
    (k : Fin (g + 1)) :
    let A' := refineChain A pos c hc_valid hlt_left hlt_right
    (∀ h : k.1 < pos.1, A'.anc k = A.anc ⟨k.1, by omega⟩) ∧
    (k.1 = pos.1 → A'.anc k = c) ∧
    (∀ h : pos.1 < k.1, A'.anc k = A.anc ⟨k.1 - 1, by omega⟩) := by
  intro A'
  have hpos_le : pos.1 ≤ A.anchors.length := by rw [A.len_eq]; omega
  have hl1_len : (A.anchors.take pos.1).length = pos.1 := by simp [Nat.min_eq_left hpos_le]
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    simp only [AnchorChain.anc, A', refineChain]
    rw [List.getElem_append_left (by omega)]
    simp only [List.getElem_take]
  · intro heq
    simp only [AnchorChain.anc, A', refineChain]
    rw [List.getElem_append_right (by omega)]
    simp [hl1_len, heq]
  · intro hgt
    simp only [AnchorChain.anc, A', refineChain]
    rw [List.getElem_append_right (by omega)]
    have hsub : k.1 - (A.anchors.take pos.1).length = (k.1 - pos.1 - 1) + 1 := by omega
    have hidx : (c :: A.anchors.drop pos.1)[k.1 - (A.anchors.take pos.1).length]'(by
        simp [hl1_len, A.len_eq]; omega) =
        (A.anchors.drop pos.1)[k.1 - pos.1 - 1]'(by simp [A.len_eq]; omega) := by
      simp only [hsub, List.getElem_cons_succ]
    rw [hidx, List.getElem_drop]
    congr 1; omega

/-- Single-letter interval endomorphism strictly tightens under anchor refinement `A ↦ A'`. -/
theorem letterIntervalEnd_refine_tightens {g : Nat} (A : AnchorChain g) (pos : Fin (g + 1)) (c : List Nat)
    (hc_valid : ValidStack c)
    (hlt_left : ∀ k : Fin g, k.1 < pos.1 → StackLt (A.anc k) c)
    (hlt_right : ∀ k : Fin g, pos.1 ≤ k.1 → StackLt c (A.anc k))
    (a : Letter) (ha : a.isValid) (j : Fin (g + 2)) :
    let A' := refineChain A pos c hc_valid hlt_left hlt_right
    ((letterIntervalEnd A a ha).lo (coarsenProj pos j)).1 ≤
      (coarsenProj pos ((letterIntervalEnd A' a ha).lo j)).1 ∧
    (coarsenProj pos ((letterIntervalEnd A' a ha).hi j)).1 ≤
      ((letterIntervalEnd A a ha).hi (coarsenProj pos j)).1 := by
  intro A'
  have hpi_b := coarsenProj_bucketOf A pos c hc_valid hlt_left hlt_right
  have hpi_s := coarsenProj_strictBucketOf A pos c hc_valid hlt_left hlt_right
  have hanc := refineChain_anc_eq A pos c hc_valid hlt_left hlt_right
  constructor
  · -- Lower bound tightening: lo_A(π j) ≤ π(lo_{A'}(j))
    by_cases hj0 : j.1 = 0
    · have hpi0 : (coarsenProj pos j).1 = 0 := by
        unfold coarsenProj; have h : j.1 ≤ pos.1 := by omega
        simp only [h, ↓reduceDIte]; exact hj0
      simp only [letterIntervalEnd, hpi0, ↓reduceDIte]; exact Nat.zero_le _
    · simp only [letterIntervalEnd, hj0, ↓reduceDIte]
      rw [hpi_b]
      by_cases hj_le : j.1 ≤ pos.1
      · have hpi_eq : (coarsenProj pos j).1 = j.1 := by unfold coarsenProj; simp only [hj_le, ↓reduceDIte]
        have hpi_ne0 : ¬ (coarsenProj pos j).1 = 0 := by omega
        simp only [hpi_ne0, ↓reduceDIte]
        have heq_a := (hanc ⟨j.1 - 1, by omega⟩).1 (by dsimp only; omega)
        dsimp only at heq_a
        rw [heq_a]
        have hfin : (⟨(coarsenProj pos j).1 - 1, by omega⟩ : Fin g) = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin]; exact Nat.le_refl _
      · by_cases hj_eq : j.1 = pos.1 + 1
        · have hpi_eq : (coarsenProj pos j).1 = pos.1 := by unfold coarsenProj; simp only [hj_le, ↓reduceDIte]; omega
          by_cases hp0 : pos.1 = 0
          · have hpi0 : (coarsenProj pos j).1 = 0 := by omega
            simp only [hpi0, ↓reduceDIte]; exact Nat.zero_le _
          · have hpi_ne0 : ¬ (coarsenProj pos j).1 = 0 := by omega
            simp only [hpi_ne0, ↓reduceDIte]
            have heq_c := (hanc ⟨j.1 - 1, by omega⟩).2.1 (by dsimp only; omega)
            rw [heq_c]
            have hlt_c := hlt_left ⟨(coarsenProj pos j).1 - 1, by omega⟩ (by dsimp only; omega)
            exact bucketOf_mono A (actLetter_mono_le ha (A.anc_valid _) hc_valid (Or.inl hlt_c))
        · have hj_gt : pos.1 + 1 < j.1 := by omega
          have hpi_eq : (coarsenProj pos j).1 = j.1 - 1 := by unfold coarsenProj; simp only [hj_le, ↓reduceDIte]
          have hpi_ne0 : ¬ (coarsenProj pos j).1 = 0 := by omega
          simp only [hpi_ne0, ↓reduceDIte]
          have heq_r := (hanc ⟨j.1 - 1, by omega⟩).2.2 (by dsimp only; omega)
          dsimp only at heq_r
          rw [heq_r]
          have hfin : (⟨(coarsenProj pos j).1 - 1, by omega⟩ : Fin g) = ⟨j.1 - 1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin]; exact Nat.le_refl _
  · -- Upper bound tightening: π(hi_{A'}(j)) ≤ hi_A(π j)
    by_cases hj_end : j.1 < g + 1
    · simp only [letterIntervalEnd, hj_end, ↓reduceDIte]
      rw [hpi_s]
      by_cases hj_lt : j.1 < pos.1
      · have hj_le : j.1 ≤ pos.1 := by omega
        have hpi_eq : (coarsenProj pos j).1 = j.1 := by unfold coarsenProj; simp only [hj_le, ↓reduceDIte]
        have hpi_g : (coarsenProj pos j).1 < g := by omega
        simp only [hpi_g, ↓reduceDIte]
        have heq_l := (hanc ⟨j.1, hj_end⟩).1 hj_lt
        dsimp only at heq_l
        rw [heq_l]
        have hfin : (⟨(coarsenProj pos j).1, hpi_g⟩ : Fin g) = ⟨j.1, by omega⟩ := Fin.ext hpi_eq
        rw [hfin]; exact Nat.le_refl _
      · by_cases hj_eq : j.1 = pos.1
        · have hj_le : j.1 ≤ pos.1 := by omega
          have hpi_eq : (coarsenProj pos j).1 = pos.1 := by unfold coarsenProj; simp only [hj_le, ↓reduceDIte]; exact hj_eq
          by_cases hpg : pos.1 < g
          · have hpi_g : (coarsenProj pos j).1 < g := by omega
            simp only [hpi_g, ↓reduceDIte]
            have heq_c := (hanc ⟨j.1, hj_end⟩).2.1 hj_eq
            rw [heq_c]
            have hlt_r := hlt_right ⟨(coarsenProj pos j).1, hpi_g⟩ (by dsimp only; omega)
            exact strictBucketOf_mono A (actLetter_mono_le ha hc_valid (A.anc_valid _) (Or.inl hlt_r))
          · have hpi_ng : ¬ (coarsenProj pos j).1 < g := by omega
            simp only [hpi_ng, ↓reduceDIte]
            have hlt := (strictBucketOf A (actLetter a (A'.anc ⟨j.1, hj_end⟩))).2; omega
        · have hj_gt : pos.1 < j.1 := by omega
          have hj_nle : ¬ j.1 ≤ pos.1 := by omega
          have hpi_eq : (coarsenProj pos j).1 = j.1 - 1 := by unfold coarsenProj; simp only [hj_nle, ↓reduceDIte]
          have hpi_g : (coarsenProj pos j).1 < g := by omega
          simp only [hpi_g, ↓reduceDIte]
          have heq_r := (hanc ⟨j.1, hj_end⟩).2.2 hj_gt
          dsimp only at heq_r
          rw [heq_r]
          have hfin : (⟨(coarsenProj pos j).1, hpi_g⟩ : Fin g) = ⟨j.1 - 1, by omega⟩ := Fin.ext hpi_eq
          rw [hfin]; exact Nat.le_refl _
    · simp only [letterIntervalEnd, hj_end, ↓reduceDIte]
      have hj_eq_top : j.1 = g + 1 := by omega
      have hpi_top : (coarsenProj pos j).1 = g := by
        unfold coarsenProj
        have hnot : ¬ j.1 ≤ pos.1 := by omega
        simp only [hnot, ↓reduceDIte]; omega
      have hpi_ng : ¬ (coarsenProj pos j).1 < g := by omega
      simp only [hpi_ng, ↓reduceDIte]
      have htop_le : (coarsenProj pos ⟨g + 1, Nat.lt_succ_self (g + 1)⟩).1 ≤ g := by
        have h := (coarsenProj pos ⟨g + 1, Nat.lt_succ_self (g + 1)⟩).2; omega
      exact htop_le

/-- Refinement Tightening Invariant for ALL compiled words `w` (and Word-SLPs):
    `lo_A(w)(π j) ≤ π(lo_{A'}(w)(j)) ≤ π(hi_{A'}(w)(j)) ≤ hi_A(w)(π j)`! -/
theorem compileWordPhi_refine_tightens {g : Nat} (A : AnchorChain g) (pos : Fin (g + 1)) (c : List Nat)
    (hc_valid : ValidStack c)
    (hlt_left : ∀ k : Fin g, k.1 < pos.1 → StackLt (A.anc k) c)
    (hlt_right : ∀ k : Fin g, pos.1 ≤ k.1 → StackLt c (A.anc k))
    (w : List Letter) (hw : ValidWord w) :
    let A' := refineChain A pos c hc_valid hlt_left hlt_right
    ∀ j : Fin (g + 2),
      ((compileWordPhi A w hw).lo (coarsenProj pos j)).1 ≤
        (coarsenProj pos ((compileWordPhi A' w hw).lo j)).1 ∧
      (coarsenProj pos ((compileWordPhi A' w hw).hi j)).1 ≤
        ((compileWordPhi A w hw).hi (coarsenProj pos j)).1 := by
  intro A'
  induction w with
  | nil =>
      intro j; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons a ws ih =>
      intro j
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have h1 := letterIntervalEnd_refine_tightens A pos c hc_valid hlt_left hlt_right a ha j
      have h2_lo := ih hws ((letterIntervalEnd A' a ha).lo j)
      have h2_hi := ih hws ((letterIntervalEnd A' a ha).hi j)
      simp only [compileWordPhi, MonoIntervalEnd.comp]
      constructor
      · exact Nat.le_trans ((compileWordPhi A ws hws).lo_mono _ _ h1.1) h2_lo.1
      · exact Nat.le_trans h2_hi.2 ((compileWordPhi A ws hws).hi_mono _ _ h1.2)

/-- Index of `[0]` inside `A' := refineChain A pos c ...` given its index `zeroIdx` in `A`. -/
def shiftedZeroIdx {g : Nat} (pos : Fin (g + 1)) (zeroIdx : Fin g) : Fin (g + 1) :=
  if zeroIdx.1 < pos.1 then ⟨zeroIdx.1, by omega⟩ else ⟨zeroIdx.1 + 1, by omega⟩

theorem shiftedZeroIdx_anc {g : Nat} (A : AnchorChain g) (pos : Fin (g + 1)) (c : List Nat)
    (hc_valid : ValidStack c)
    (hlt_left : ∀ k : Fin g, k.1 < pos.1 → StackLt (A.anc k) c)
    (hlt_right : ∀ k : Fin g, pos.1 ≤ k.1 → StackLt c (A.anc k))
    (zeroIdx : Fin g) (hzero : A.anc zeroIdx = [0]) :
    (refineChain A pos c hc_valid hlt_left hlt_right).anc (shiftedZeroIdx pos zeroIdx) = [0] := by
  have hanc := refineChain_anc_eq A pos c hc_valid hlt_left hlt_right (shiftedZeroIdx pos zeroIdx)
  unfold shiftedZeroIdx at hanc ⊢
  by_cases h : zeroIdx.1 < pos.1
  · simp only [h, ↓reduceIte] at hanc ⊢
    rw [hanc.1 trivial]; exact hzero
  · simp only [h, ↓reduceIte] at hanc ⊢
    have hgt : pos.1 < zeroIdx.1 + 1 := by omega
    rw [hanc.2.2 hgt]
    have hfin : (⟨zeroIdx.1 + 1 - 1, by omega⟩ : Fin g) = zeroIdx := Fin.ext (by dsimp only; omega)
    rw [hfin]; exact hzero

/-- **MAIN PART 2A THEOREM (`theorem_online_refinement_preserves_soundness`)**:
    Whenever an ordered anchor chain `A` of size `g` (containing `[0]` at `zeroIdx`) is refined
    online to `A'` of size `g + 1` by inserting one new valid anchor `c` at `pos`:
      1. `coarsenProj pos : Fin (g + 2) → Fin (g + 1)` is monotone & surjective with
         `coarsenProj pos (bucketOf A' s) = bucketOf A s` for all `s`;
      2. For EVERY well-formed Word-SLP `G` and paired nodes `(iFwd, iBwd)` with
         `expandSLP G iBwd = invWord (expandSLP G iFwd)`:
         * Compiled monotone interval endomorphisms tighten strictly under `A'`,
         * EVERY previously certified `lt`/`eq`/`gt` trichotomy under `A` **UNCONDITIONALLY
           REMAINS CERTIFIED WITH THE EXACT SAME SIGN** under `A'`!
         * Every decision under `A'` matches the exact concrete `P_d` stack order
           `cmpStack (evalWord (expandSLP G iFwd) [0]) [0] = s`! -/
theorem theorem_online_refinement_preserves_soundness {g : Nat} (A : AnchorChain g)
    (pos : Fin (g + 1)) (c : List Nat) (hc_valid : ValidStack c)
    (hlt_left : ∀ k : Fin g, k.1 < pos.1 → StackLt (A.anc k) c)
    (hlt_right : ∀ k : Fin g, pos.1 ≤ k.1 → StackLt c (A.anc k))
    (zeroIdx : Fin g) (hzero : A.anc zeroIdx = [0])
    (G : List WordSLPRule) (hwf : WordSLPWF G) (iFwd iBwd : Nat)
    (hinv : expandSLP G iBwd = invWord (expandSLP G iFwd)) :
    let A' := refineChain A pos c hc_valid hlt_left hlt_right
    let zeroIdx' := shiftedZeroIdx pos zeroIdx
    let phiF := compileSLPPhi A G hwf iFwd
    let phiB := compileSLPPhi A G hwf iBwd
    let phiF' := compileSLPPhi A' G hwf iFwd
    let phiB' := compileSLPPhi A' G hwf iBwd
    (∀ j1 j2, j1.1 ≤ j2.1 → (coarsenProj pos j1).1 ≤ (coarsenProj pos j2).1) ∧
    (∀ s, coarsenProj pos (bucketOf A' s) = bucketOf A s) ∧
    (∀ s : TriSign, intervalDecide zeroIdx phiF phiB = some s →
      intervalDecide zeroIdx' phiF' phiB' = some s ∧
      cmpStack (evalWord (expandSLP G iFwd) [0]) [0] = s) := by
  intro A' zeroIdx' phiF phiB phiF' phiB'
  have hzero' : A'.anc zeroIdx' = [0] :=
    shiftedZeroIdx_anc A pos c hc_valid hlt_left hlt_right zeroIdx hzero
  have hwF : ValidWord (expandSLP G iFwd) := expandSLP_valid G hwf iFwd
  have hwB : ValidWord (expandSLP G iBwd) := expandSLP_valid G hwf iBwd
  have htightF : ∀ j : Fin (g + 2),
      (phiF.lo (coarsenProj pos j)).1 ≤ (coarsenProj pos (phiF'.lo j)).1 ∧
      (coarsenProj pos (phiF'.hi j)).1 ≤ (phiF.hi (coarsenProj pos j)).1 := by
    intro j
    dsimp only [phiF, phiF']
    rw [theorem_compileSLPPhi_eq_expand A G hwf iFwd, theorem_compileSLPPhi_eq_expand A' G hwf iFwd]
    exact compileWordPhi_refine_tightens A pos c hc_valid hlt_left hlt_right _ hwF j
  have htightB : ∀ j : Fin (g + 2),
      (phiB.lo (coarsenProj pos j)).1 ≤ (coarsenProj pos (phiB'.lo j)).1 ∧
      (coarsenProj pos (phiB'.hi j)).1 ≤ (phiB.hi (coarsenProj pos j)).1 := by
    intro j
    dsimp only [phiB, phiB']
    rw [theorem_compileSLPPhi_eq_expand A G hwf iBwd, theorem_compileSLPPhi_eq_expand A' G hwf iBwd]
    exact compileWordPhi_refine_tightens A pos c hc_valid hlt_left hlt_right _ hwB j
  let zB : Fin (g + 1) := ⟨zeroIdx.1 + 1, by omega⟩
  let zB' : Fin (g + 2) := ⟨zeroIdx'.1 + 1, by omega⟩
  have hpi_zB : coarsenProj pos zB' = zB := by
    apply Fin.ext
    dsimp only [coarsenProj, zB', zB, zeroIdx', shiftedZeroIdx]
    by_cases h : zeroIdx.1 < pos.1
    · simp only [h, ↓reduceIte]
      have hle : zeroIdx.1 + 1 ≤ pos.1 := by omega
      simp only [hle, ↓reduceDIte]
    · simp only [h, ↓reduceIte]
      have hgt : ¬ (zeroIdx.1 + 1 + 1 ≤ pos.1) := by omega
      simp only [hgt, ↓reduceDIte]; omega
  -- Helper threshold-lift lemmas across `coarsenProj pos` at `zeroIdx` vs `zeroIdx'`
  have lift_gt : ∀ x : Fin (g + 2), zB.1 < (coarsenProj pos x).1 → zB'.1 < x.1 := by
    intro x hlt
    dsimp only [coarsenProj, zB] at hlt
    dsimp only [zB', zeroIdx', shiftedZeroIdx]
    by_cases hz : zeroIdx.1 < pos.1 <;> by_cases hx : x.1 ≤ pos.1 <;>
      simp only [hz, hx, ↓reduceIte, ↓reduceDIte] at hlt ⊢ <;> omega
  have lift_ge : ∀ x : Fin (g + 2), zB.1 ≤ (coarsenProj pos x).1 → zB'.1 ≤ x.1 := by
    intro x hle
    dsimp only [coarsenProj, zB] at hle
    dsimp only [zB', zeroIdx', shiftedZeroIdx]
    by_cases hz : zeroIdx.1 < pos.1 <;> by_cases hx : x.1 ≤ pos.1 <;>
      simp only [hz, hx, ↓reduceIte, ↓reduceDIte] at hle ⊢ <;> omega
  have lift_le : ∀ x : Fin (g + 2), (coarsenProj pos x).1 ≤ zeroIdx.1 → x.1 ≤ zeroIdx'.1 := by
    intro x hle
    dsimp only [coarsenProj] at hle
    dsimp only [zeroIdx', shiftedZeroIdx]
    by_cases hz : zeroIdx.1 < pos.1 <;> by_cases hx : x.1 ≤ pos.1 <;>
      simp only [hz, hx, ↓reduceIte, ↓reduceDIte] at hle ⊢ <;> omega
  have hF_z := htightF zB'; rw [hpi_zB] at hF_z
  have hB_z := htightB zB'; rw [hpi_zB] at hB_z
  have hsndA := theorem_intervalDecide_sound A zeroIdx hzero (expandSLP G iFwd) hwF phiF phiB
    (compileSLPPhi_sound A G hwf iFwd) (by rw [← hinv]; exact compileSLPPhi_sound A G hwf iBwd)
  have hsndA' := theorem_intervalDecide_sound A' zeroIdx' hzero' (expandSLP G iFwd) hwF phiF' phiB'
    (compileSLPPhi_sound A' G hwf iFwd) (by rw [← hinv]; exact compileSLPPhi_sound A' G hwf iBwd)
  refine ⟨coarsenProj_mono pos, coarsenProj_bucketOf A pos c hc_valid hlt_left hlt_right, ?_⟩
  intro s hdec
  have hcmp : cmpStack (evalWord (expandSLP G iFwd) [0]) [0] = s := hsndA.2 s hdec
  refine ⟨?_, hcmp⟩
  unfold intervalDecide at hdec ⊢
  dsimp only at hdec ⊢
  change (if (decide (zB.1 < (phiF.lo zB).1) || decide ((phiB.hi zB).1 ≤ zeroIdx.1)) = true then some TriSign.gt
    else if (decide ((phiF.hi zB).1 ≤ zeroIdx.1) || decide (zB.1 < (phiB.lo zB).1)) = true then some TriSign.lt
    else if (decide (zB.1 ≤ (phiF.lo zB).1) && decide (zB.1 ≤ (phiB.lo zB).1)) = true then some TriSign.eq
    else none) = some s at hdec
  change (if (decide (zB'.1 < (phiF'.lo zB').1) || decide ((phiB'.hi zB').1 ≤ zeroIdx'.1)) = true then some TriSign.gt
    else if (decide ((phiF'.hi zB').1 ≤ zeroIdx'.1) || decide (zB'.1 < (phiB'.lo zB').1)) = true then some TriSign.lt
    else if (decide (zB'.1 ≤ (phiF'.lo zB').1) && decide (zB'.1 ≤ (phiB'.lo zB').1)) = true then some TriSign.eq
    else none) = some s
  by_cases hgt_b : (decide (zB.1 < (phiF.lo zB).1) || decide ((phiB.hi zB).1 ≤ zeroIdx.1)) = true
  · rw [if_pos hgt_b] at hdec
    injection hdec with hs; subst hs
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hgt_b
    have hgt' : zB'.1 < (phiF'.lo zB').1 ∨ (phiB'.hi zB').1 ≤ zeroIdx'.1 := by
      rcases hgt_b with h1 | h2
      · exact Or.inl (lift_gt _ (Nat.lt_of_lt_of_le h1 hF_z.1))
      · exact Or.inr (lift_le _ (Nat.le_trans hB_z.2 h2))
    have hgt_b' : (decide (zB'.1 < (phiF'.lo zB').1) || decide ((phiB'.hi zB').1 ≤ zeroIdx'.1)) = true := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hgt'
    rw [if_pos hgt_b']
  · rw [if_neg hgt_b] at hdec
    by_cases hlt_b : (decide ((phiF.hi zB).1 ≤ zeroIdx.1) || decide (zB.1 < (phiB.lo zB).1)) = true
    · rw [if_pos hlt_b] at hdec
      injection hdec with hs; subst hs
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hlt_b
      have hlt' : (phiF'.hi zB').1 ≤ zeroIdx'.1 ∨ zB'.1 < (phiB'.lo zB').1 := by
        rcases hlt_b with h1 | h2
        · exact Or.inl (lift_le _ (Nat.le_trans hF_z.2 h1))
        · exact Or.inr (lift_gt _ (Nat.lt_of_lt_of_le h2 hB_z.1))
      have hnot_gt' : ¬ (zB'.1 < (phiF'.lo zB').1 ∨ (phiB'.hi zB').1 ≤ zeroIdx'.1) :=
        fun hgt' => hsndA'.1 ⟨hgt', hlt'⟩
      have hgt_f' : ¬ ((decide (zB'.1 < (phiF'.lo zB').1) || decide ((phiB'.hi zB').1 ≤ zeroIdx'.1)) = true) := by
        intro h
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        exact hnot_gt' h
      have hlt_b' : (decide ((phiF'.hi zB').1 ≤ zeroIdx'.1) || decide (zB'.1 < (phiB'.lo zB').1)) = true := by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hlt'
      rw [if_neg hgt_f', if_pos hlt_b']
    · rw [if_neg hlt_b] at hdec
      by_cases heq_b : (decide (zB.1 ≤ (phiF.lo zB).1) && decide (zB.1 ≤ (phiB.lo zB).1)) = true
      · rw [if_pos heq_b] at hdec
        injection hdec with hs; subst hs
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at heq_b
        have hgeF' : zB'.1 ≤ (phiF'.lo zB').1 := lift_ge _ (Nat.le_trans heq_b.1 hF_z.1)
        have hgeB' : zB'.1 ≤ (phiB'.lo zB').1 := lift_ge _ (Nat.le_trans heq_b.2 hB_z.1)
        have heq_w : evalWord (expandSLP G iFwd) [0] = [0] := (cmpStack_spec _ _).2.1.mp hcmp
        have hgt_f' : ¬ ((decide (zB'.1 < (phiF'.lo zB').1) || decide ((phiB'.hi zB').1 ≤ zeroIdx'.1)) = true) := by
          intro h
          have hdec_gt : intervalDecide zeroIdx' phiF' phiB' = some .gt := by
            unfold intervalDecide; dsimp only
            change (if (decide (zB'.1 < (phiF'.lo zB').1) || decide ((phiB'.hi zB').1 ≤ zeroIdx'.1)) = true then some TriSign.gt else _) = _
            rw [if_pos h]
          have hbad := hsndA'.2 .gt hdec_gt
          rw [heq_w] at hbad
          have h0 := (cmpStack_spec [0] [0]).2.1.mpr rfl
          rw [h0] at hbad; cases hbad
        have hlt_f' : ¬ ((decide ((phiF'.hi zB').1 ≤ zeroIdx'.1) || decide (zB'.1 < (phiB'.lo zB').1)) = true) := by
          intro h
          have hdec_lt : intervalDecide zeroIdx' phiF' phiB' = some .lt := by
            unfold intervalDecide; dsimp only
            change (if (decide (zB'.1 < (phiF'.lo zB').1) || decide ((phiB'.hi zB').1 ≤ zeroIdx'.1)) = true then some TriSign.gt
                    else if (decide ((phiF'.hi zB').1 ≤ zeroIdx'.1) || decide (zB'.1 < (phiB'.lo zB').1)) = true then some TriSign.lt else _) = _
            rw [if_neg hgt_f', if_pos h]
          have hbad := hsndA'.2 .lt hdec_lt
          rw [heq_w] at hbad
          have h0 := (cmpStack_spec [0] [0]).2.1.mpr rfl
          rw [h0] at hbad; cases hbad
        have heq_b' : (decide (zB'.1 ≤ (phiF'.lo zB').1) && decide (zB'.1 ≤ (phiB'.lo zB').1)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨hgeF', hgeB'⟩
        rw [if_neg hgt_f', if_neg hlt_f', if_pos heq_b']
      · rw [if_neg heq_b] at hdec
        cases hdec


/-! ============================================================================
    SECTION 4: Exact Monotone Endomorphism Cardinality (`binom (2g+1) g ≤ 4^g`),
               Interval Endomorphism Ceiling (`≤ 16^g`) & Hash-Consed Dedup Bound
    ============================================================================ -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_gt_zero : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, hlt => by
      simp only [binom]
      rw [binom_gt_zero (by omega), binom_gt_zero (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by simp only [binom, binom_self n, binom_gt_zero (Nat.lt_succ_self n)]

theorem binom_symm : ∀ (n k : Nat), k ≤ n → binom n (n - k) = binom n k
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by simp only [Nat.sub_zero, binom_self, binom_zero_right]
  | n + 1, k + 1, hle => by
      by_cases heq : k + 1 = n + 1
      · rw [heq, Nat.sub_self, binom_zero_right, binom_self]
      · have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hsub]; simp only [binom]
        have h1 : binom n (n - (k + 1)) = binom n (k + 1) := binom_symm n (k + 1) (by omega)
        have h2 : n - (k + 1) + 1 = n - k := by omega
        have h3 : binom n (n - (k + 1) + 1) = binom n k := by rw [h2]; exact binom_symm n k (by omega)
        rw [h1, h3, Nat.add_comm]

def sumBinom (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | m + 1 => sumBinom n m + binom n (m + 1)

theorem sumBinom_mono (n : Nat) : ∀ {a b : Nat}, a ≤ b → sumBinom n a ≤ sumBinom n b := by
  intro a b hle
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact Nat.le_refl _
  | succ m ih =>
      by_cases hab : a ≤ m
      · exact Nat.le_trans (ih hab) (Nat.le_add_right _ _)
      · have ha : a = m + 1 := by omega
        subst ha; exact Nat.le_refl _

private theorem sumBinom_succ_step (n : Nat) : ∀ m : Nat,
    sumBinom (n + 1) (m + 1) = sumBinom n m + sumBinom n (m + 1) := by
  intro m
  induction m with
  | zero => simp only [sumBinom, binom, binom_zero_right]
  | succ r ih => simp only [sumBinom] at ih ⊢; rw [ih]; simp only [binom]; omega

theorem sumBinom_full_eq_pow2 : ∀ n : Nat, sumBinom n n = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      rw [sumBinom_succ_step n n]
      have h1 : sumBinom n (n + 1) = sumBinom n n := by
        simp only [sumBinom, binom_gt_zero (Nat.lt_succ_self n), Nat.add_zero]
      rw [h1, sumBinom_full_eq_pow2 n, Nat.pow_succ]; omega

theorem pow_two_double (g : Nat) : 2 ^ (2 * g) = 4 ^ g := by
  induction g with
  | zero => rfl
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]; omega

theorem pow_four_sq (g : Nat) : 4 ^ g * 4 ^ g = 16 ^ g := by
  induction g with
  | zero => rfl
  | succ m ih =>
      rw [Nat.pow_succ, Nat.pow_succ, ← ih]
      calc 4 ^ m * 4 * (4 ^ m * 4)
          = 4 ^ m * (4 * (4 ^ m * 4)) := Nat.mul_assoc _ _ _
        _ = 4 ^ m * (4 ^ m * (4 * 4)) := by rw [Nat.mul_left_comm 4 (4 ^ m) 4]
        _ = (4 ^ m * 4 ^ m) * 16 := (Nat.mul_assoc _ _ _).symm

theorem theorem_binom_central_le_pow4 (g : Nat) : binom (2 * g + 1) g ≤ 4 ^ g := by
  have hsym : binom (2 * g + 1) (g + 1) = binom (2 * g + 1) g := by
    have h := binom_symm (2 * g + 1) g (by omega)
    rwa [show 2 * g + 1 - g = g + 1 by omega] at h
  have hle1 : binom (2 * g + 1) g + binom (2 * g + 1) (g + 1) ≤ sumBinom (2 * g + 1) (g + 1) := by
    cases g with
    | zero => simp [sumBinom]
    | succ r => simp only [sumBinom]; omega
  have hle : binom (2 * g + 1) g + binom (2 * g + 1) (g + 1) ≤ 2 ^ (2 * g + 1) := by
    rw [← sumBinom_full_eq_pow2 (2 * g + 1)]
    exact Nat.le_trans hle1 (sumBinom_mono (2 * g + 1) (by omega))
  rw [hsym, Nat.pow_succ, pow_two_double] at hle
  omega

inductive IsNonDec : List Nat → Prop where
  | nil : IsNonDec []
  | single (a : Nat) : IsNonDec [a]
  | cons {a b : Nat} {xs : List Nat} : a ≤ b → IsNonDec (b :: xs) → IsNonDec (a :: b :: xs)

def BoundedBy (m : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, x ≤ m

private theorem isNonDec_replicate (n : Nat) : IsNonDec (List.replicate n 0) := by
  induction n with
  | zero => exact .nil
  | succ k ih =>
      cases k with
      | zero => exact .single 0
      | succ _ => exact .cons (Nat.le_refl 0) ih

private theorem isNonDec_append_last {xs : List Nat} {m : Nat}
    (hnd : IsNonDec xs) (hb : BoundedBy m xs) : IsNonDec (xs ++ [m]) := by
  induction hnd with
  | nil => exact .single m
  | single a => exact .cons (hb a (by simp)) (.single m)
  | @cons a b rest hab _ ih =>
      exact .cons hab (ih (fun x hx => hb x (by simp [hx])))

private theorem isNonDec_of_append_last {xs : List Nat} {m : Nat}
    (hnd : IsNonDec (xs ++ [m])) : IsNonDec xs ∧ BoundedBy m xs := by
  induction xs with
  | nil => exact ⟨.nil, fun _ hx => nomatch hx⟩
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases hnd with
          | cons ham _ =>
              refine ⟨.single a, fun x hx => ?_⟩
              simp only [List.mem_singleton] at hx; subst hx; exact ham
      | cons b tl =>
          cases hnd with
          | cons hab htail =>
              have ⟨hnd_r, hb_r⟩ := ih htail
              refine ⟨.cons hab hnd_r, fun x hx => ?_⟩
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hmem
              · exact Nat.le_trans hab (hb_r b (by simp))
              · exact hb_r x (by simp [hmem])

def monoLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, 0 => [List.replicate (n + 1) 0]
  | n + 1, m + 1 =>
      monoLists (n + 1) m ++ (monoLists n (m + 1)).map (fun xs => xs ++ [m + 1])

theorem monoLists_length : ∀ n m : Nat, (monoLists n m).length = binom (n + m) n
  | 0, m => by simp [monoLists, binom_zero_right]
  | n + 1, 0 => by simp [monoLists, binom_self]
  | n + 1, m + 1 => by
      simp only [monoLists, List.length_append, List.length_map]
      rw [monoLists_length (n + 1) m, monoLists_length n (m + 1)]
      have h1 : (n + 1) + m = n + m + 1 := by omega
      have h2 : n + (m + 1) = n + m + 1 := by omega
      have h3 : (n + 1) + (m + 1) = (n + m + 1) + 1 := by omega
      rw [h1, h2, h3]; simp only [binom]; omega

private theorem exists_append_last {α : Type} : ∀ {xs : List α}, xs ≠ [] →
    ∃ ys last, xs = ys ++ [last]
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ => by
      rcases exists_append_last (xs := b :: rest) (by simp) with ⟨ys, last, h⟩
      exact ⟨a :: ys, last, by rw [h]; rfl⟩

theorem mem_monoLists_iff : ∀ (n m : Nat) (xs : List Nat),
    xs ∈ monoLists n m ↔ xs.length = n ∧ IsNonDec xs ∧ BoundedBy m xs
  | 0, m, xs => by
      simp only [monoLists, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, .nil, fun _ hx => nomatch hx⟩
      · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | n + 1, 0, xs => by
      simp only [monoLists, List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨by simp, isNonDec_replicate (n + 1), fun x hx => ?_⟩
        rw [List.eq_of_mem_replicate hx]; exact Nat.le_refl 0
      · rintro ⟨hlen, _, hb⟩
        exact List.eq_replicate_iff.mpr ⟨hlen, fun x hx => Nat.le_zero.mp (hb x hx)⟩
  | n + 1, m + 1, xs => by
      simp only [monoLists, List.mem_append, List.mem_map]
      constructor
      · rintro (hleft | ⟨ys, hys, rfl⟩)
        · have ⟨hl, hnd, hb⟩ := (mem_monoLists_iff (n + 1) m xs).mp hleft
          exact ⟨hl, hnd, fun x hx => Nat.le_trans (hb x hx) (Nat.le_succ m)⟩
        · have ⟨hl, hnd, hb⟩ := (mem_monoLists_iff n (m + 1) ys).mp hys
          refine ⟨by simp [hl], isNonDec_append_last hnd hb, fun x hx => ?_⟩
          rcases List.mem_append.mp hx with h1 | h2
          · exact hb x h1
          · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
      · rintro ⟨hlen, hnd, hb⟩
        have hne : xs ≠ [] := by intro h; subst h; simp at hlen
        rcases exists_append_last hne with ⟨ys, last, hsplit⟩
        subst hsplit
        have hlast_le : last ≤ m + 1 := hb last (by simp)
        by_cases hlast_eq : last = m + 1
        · subst hlast_eq
          right
          have ⟨hnd_y, hb_y⟩ := isNonDec_of_append_last hnd
          have hlen_y : ys.length = n := by simp at hlen; omega
          exact ⟨ys, (mem_monoLists_iff n (m + 1) ys).mpr ⟨hlen_y, hnd_y, hb_y⟩, rfl⟩
        · left
          have hlast_m : last ≤ m := by omega
          have ⟨_, hb_y⟩ := isNonDec_of_append_last hnd
          have hb_m : BoundedBy m (ys ++ [last]) := by
            intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact Nat.le_trans (hb_y x h1) hlast_m
            · simp only [List.mem_singleton] at h2; subst h2; exact hlast_m
          exact (mem_monoLists_iff (n + 1) m _).mpr ⟨hlen, hnd, hb_m⟩

private theorem nodup_erase_length {α : Type} [DecidableEq α] : ∀ (l : List α) (a : α),
    a ∈ l → (l.erase a).length + 1 = l.length
  | [], _, ha => nomatch ha
  | b :: l, a, ha => by
      by_cases hab : b = a
      · subst hab; simp [List.erase]
      · have hne : (b == a) = false := beq_false_of_ne hab
        simp only [List.erase, hne, List.length_cons]
        have ha' : a ∈ l := by
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hmem
          · exact False.elim (hab rfl)
          · exact hmem
        have ih := nodup_erase_length l a ha'
        omega

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] : ∀ {l : List α} {a x : α},
    x ∈ l → x ≠ a → x ∈ l.erase a
  | [], _, _, hx, _ => nomatch hx
  | b :: l, a, x, hx, hxa => by
      by_cases hba : b = a
      · subst hba
        simp only [List.erase, beq_self_eq_true]
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact False.elim (hxa rfl)
        · exact hm
      · have hne : (b == a) = false := beq_false_of_ne hba
        simp only [List.erase, hne, List.mem_cons]
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (mem_erase_of_ne hm hxa)

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] : ∀ (l1 l2 : List α),
    l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have ha2 : a ∈ l2 := hsub a (by simp)
      have hsub' : ∀ x, x ∈ l1 → x ∈ l2.erase a := by
        intro x hx
        have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact mem_erase_of_ne (hsub x (by simp [hx])) hxa
      have ih := nodup_length_le_of_subset l1 (l2.erase a) hnd.2 hsub'
      have hel := nodup_erase_length l2 a ha2
      simp only [List.length_cons]; omega

def tableOfEnd {g : Nat} (f : Fin (g + 1) → Fin (g + 1)) : List Nat :=
  List.ofFn (fun i : Fin (g + 1) => (f i).1)

def tableOfIntervalEnd {g : Nat} (Φ : MonoIntervalEnd g) : List Nat × List Nat :=
  (tableOfEnd Φ.lo, tableOfEnd Φ.hi)

theorem tableOfEnd_length {g : Nat} (f : Fin (g + 1) → Fin (g + 1)) :
    (tableOfEnd f).length = g + 1 := by simp [tableOfEnd]

private theorem isNonDec_of_getElem : ∀ (xs : List Nat),
    (∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i] ≤ xs[j]) →
    IsNonDec xs
  | [], _ => .nil
  | [a], _ => .single a
  | a :: b :: rest, h => by
      have hab : a ≤ b := h 0 1 (by simp) (by simp) (by omega)
      have htail : IsNonDec (b :: rest) := by
        apply isNonDec_of_getElem (b :: rest)
        intro i j hi hj hij
        exact h (i + 1) (j + 1) (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)
      exact .cons hab htail

theorem tableOfEnd_mem_monoLists {g : Nat} {f : Fin (g + 1) → Fin (g + 1)}
    (hm : IsMonoEnd f) : tableOfEnd f ∈ monoLists (g + 1) g := by
  rw [mem_monoLists_iff]
  refine ⟨tableOfEnd_length f, ?_, ?_⟩
  · apply isNonDec_of_getElem
    intro i j hi hj hij
    have hi' : i < g + 1 := by rw [tableOfEnd_length] at hi; exact hi
    have hj' : j < g + 1 := by rw [tableOfEnd_length] at hj; exact hj
    unfold tableOfEnd
    simp only [List.getElem_ofFn]
    exact hm ⟨i, hi'⟩ ⟨j, hj'⟩ hij
  · intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hi' : i < g + 1 := by rw [tableOfEnd_length] at hi; exact hi
    unfold tableOfEnd
    simp only [List.getElem_ofFn]
    have hlt := (f ⟨i, hi'⟩).2; omega

/-- Cartesian product enumeration of all pairs in `l1 × l2`. -/
def listProd {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: rest, l2 => l2.map (fun b => (a, b)) ++ listProd rest l2

theorem listProd_length {α β : Type} : ∀ (l1 : List α) (l2 : List β),
    (listProd l1 l2).length = l1.length * l2.length
  | [], l2 => by simp [listProd]
  | a :: rest, l2 => by
      simp only [listProd, List.length_append, List.length_map, List.length_cons,
                 listProd_length rest l2, Nat.succ_mul, Nat.add_comm]

theorem mem_listProd {α β : Type} : ∀ {l1 : List α} {l2 : List β} {a : α} {b : β},
    a ∈ l1 → b ∈ l2 → (a, b) ∈ listProd l1 l2
  | [], _, _, _, ha, _ => nomatch ha
  | x :: rest, l2, a, b, ha, hb => by
      simp only [listProd, List.mem_append, List.mem_map]
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hrest
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr (mem_listProd hrest hb)

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupList xs
      if x ∈ rest then rest else x :: rest

theorem dedupList_nodup {α : Type} [DecidableEq α] : ∀ ls : List α, (dedupList ls).Nodup
  | [] => .nil
  | x :: xs => by
      simp only [dedupList]
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte]; exact dedupList_nodup xs
      · simp only [hx, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hx, dedupList_nodup xs⟩

theorem mem_dedupList_iff {α : Type} [DecidableEq α] : ∀ (ls : List α) (y : α),
    y ∈ dedupList ls ↔ y ∈ ls
  | [], y => by simp [dedupList]
  | x :: xs, y => by
      simp only [dedupList]
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte, List.mem_cons]
        rw [mem_dedupList_iff xs y]
        constructor
        · exact Or.inr
        · rintro (rfl | hm)
          · exact (mem_dedupList_iff xs y).mp hx
          · exact hm
      · simp only [hx, ↓reduceIte, List.mem_cons, mem_dedupList_iff xs y]

/-- Hash-consed distinct `lo`-endomorphism table count & full interval endomorphism table count
    across ALL nodes `0 .. G.length - 1` of any Word-SLP DAG `G`. -/
def distinctLoTables {g : Nat} (A : AnchorChain g) (G : List WordSLPRule) (hwf : WordSLPWF G) :
    List (List Nat) :=
  dedupList ((List.range G.length).map (fun idx => tableOfEnd (compileSLPPhi A G hwf idx).lo))

def distinctIntervalTables {g : Nat} (A : AnchorChain g) (G : List WordSLPRule) (hwf : WordSLPWF G) :
    List (List Nat × List Nat) :=
  dedupList ((List.range G.length).map (fun idx => tableOfIntervalEnd (compileSLPPhi A G hwf idx)))

/-- **MAIN CARDINALITY THEOREM (`theorem_hashConsed_monoIntervalEnd_bound`)**:
    For EVERY anchor chain `A : AnchorChain g` and EVERY well-formed Word-SLP DAG `G`
    (of arbitrary size `|G|`), hash-consed compiled transfer functions satisfy:
      1. Distinct `lo`-component monotone endomorphisms:
         `|(distinctLoTables A G hwf)| ≤ binom (2 * g + 1) g ≤ 4 ^ g`;
      2. Distinct full monotone interval endomorphisms `Φ_v = (lo_v, hi_v)`:
         `|(distinctIntervalTables A G hwf)| ≤ binom (2 * g + 1) g * binom (2 * g + 1) g ≤ 16 ^ g`! -/
theorem theorem_hashConsed_monoIntervalEnd_bound {g : Nat} (A : AnchorChain g)
    (G : List WordSLPRule) (hwf : WordSLPWF G) :
    (distinctLoTables A G hwf).length ≤ binom (2 * g + 1) g ∧
    (distinctLoTables A G hwf).length ≤ 4 ^ g ∧
    (distinctIntervalTables A G hwf).length ≤ binom (2 * g + 1) g * binom (2 * g + 1) g ∧
    (distinctIntervalTables A G hwf).length ≤ 16 ^ g := by
  have hml_len : (monoLists (g + 1) g).length = binom (2 * g + 1) g := by
    rw [monoLists_length (g + 1) g, show g + 1 + g = 2 * g + 1 by omega]
    have hsym := binom_symm (2 * g + 1) g (by omega)
    rw [show 2 * g + 1 - g = g + 1 by omega] at hsym; exact hsym
  have hpow4 : binom (2 * g + 1) g ≤ 4 ^ g := theorem_binom_central_le_pow4 g
  have hlo_sub : ∀ xs, xs ∈ distinctLoTables A G hwf → xs ∈ monoLists (g + 1) g := by
    intro xs hxs
    unfold distinctLoTables at hxs
    rw [mem_dedupList_iff, List.mem_map] at hxs
    rcases hxs with ⟨idx, _, rfl⟩
    exact tableOfEnd_mem_monoLists (compileSLPPhi A G hwf idx).lo_mono
  have hlo_le : (distinctLoTables A G hwf).length ≤ binom (2 * g + 1) g := by
    have h := nodup_length_le_of_subset _ (monoLists (g + 1) g) (dedupList_nodup _) hlo_sub
    rwa [hml_len] at h
  have hint_sub : ∀ p, p ∈ distinctIntervalTables A G hwf →
      p ∈ listProd (monoLists (g + 1) g) (monoLists (g + 1) g) := by
    intro p hp
    unfold distinctIntervalTables at hp
    rw [mem_dedupList_iff, List.mem_map] at hp
    rcases hp with ⟨idx, _, rfl⟩
    unfold tableOfIntervalEnd
    exact mem_listProd
      (tableOfEnd_mem_monoLists (compileSLPPhi A G hwf idx).lo_mono)
      (tableOfEnd_mem_monoLists (compileSLPPhi A G hwf idx).hi_mono)
  have hint_le : (distinctIntervalTables A G hwf).length ≤
      binom (2 * g + 1) g * binom (2 * g + 1) g := by
    have h := nodup_length_le_of_subset _
      (listProd (monoLists (g + 1) g) (monoLists (g + 1) g))
      (dedupList_nodup _) hint_sub
    rw [listProd_length, hml_len] at h
    exact h
  have hpow16 : binom (2 * g + 1) g * binom (2 * g + 1) g ≤ 16 ^ g := by
    rw [← pow_four_sq g]
    exact Nat.mul_le_mul hpow4 hpow4
  exact ⟨hlo_le, Nat.le_trans hlo_le hpow4, hint_le, Nat.le_trans hint_le hpow16⟩


/-! ============================================================================
    SECTION 5: Amortized Online Refinement + Incremental Per-Node Compilation
               Exact `O(g_dyn² · |D| + u · g_dyn)` & Near-Linear `O(N log² N)` Bridge!
    ============================================================================ -/

/-- Exact integer floor base-2 logarithm (`floorLog2 m = ⌊log₂ m⌋` for `m ≥ 1`). -/
def floorLog2 (m : Nat) : Nat :=
  if h : m < 2 then 0
  else 1 + floorLog2 (m / 2)
termination_by m

theorem two_pow_floorLog2_le : ∀ m : Nat, 0 < m → 2 ^ floorLog2 m ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      unfold floorLog2
      by_cases hlt : n < 2
      · simp only [hlt, ↓reduceDIte, Nat.pow_zero]; omega
      · simp only [hlt, ↓reduceDIte]
        have h1 := ih (n / 2) (by omega) (by omega)
        rw [Nat.add_comm, Nat.pow_succ]; omega

theorem floorLog2_le (m : Nat) : floorLog2 m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
      unfold floorLog2
      by_cases hlt : n < 2
      · simp only [hlt, ↓reduceDIte]; omega
      · simp only [hlt, ↓reduceDIte]
        have h1 := ih (n / 2) (by omega); omega

/-- Cumulative sum `∑_{e=0}^{k-1} (e + 1) = 1 + 2 + ... + k`: exact total per-node work
    across all dynamic refinement epochs `g = 0, 1, ..., g_dyn` (`k = g_dyn + 1`). -/
def sumEpochWidths : Nat → Nat
  | 0 => 0
  | k + 1 => sumEpochWidths k + (k + 1)

theorem sumEpochWidths_double : ∀ k : Nat, 2 * sumEpochWidths k = k * (k + 1)
  | 0 => rfl
  | k + 1 => by
      simp only [sumEpochWidths]
      have ih := sumEpochWidths_double k
      rw [Nat.mul_add, ih, Nat.mul_comm (k + 1) (k + 2)]
      simp only [Nat.succ_mul, Nat.mul_succ]; omega

theorem sumEpochWidths_le_sq : ∀ k : Nat, sumEpochWidths k ≤ k * k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      simp only [sumEpochWidths]
      have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        simp only [Nat.succ_mul, Nat.mul_succ]; omega
      omega

/-- **Amortized Online Dynamic `OnlineGramCut_Q` Compilation & Query RAM Cost**:
    Over a `u`-step interaction-net trace on input size `n` creating a DAG of size `dagSize`
    whose dynamic anchor chain grows `0 → 1 → ... → gDyn` (at most `gDyn` total refinements):
      * Initialization: `cInit * n`
      * Incremental + Refinement DAG compilation (`Φ_{Cat(a,b)} = Φ_b ∘ Φ_a` in `O(e+1)` per
        node across epochs `e = 0 .. gDyn`): `cComp * dagSize * sumEpochWidths (gDyn + 1)`
      * Online `PN` queries (`u` steps): `cQry * u * (gDyn + 1)`
    Notice there is **NO `4^{gDyn}` scan factor** because each DAG node stores ONE vector
    `Φ_v` of length `e + 1` composed directly from its two child pointers! -/
def onlineDynCompileCost (cInit cComp cQry n u dagSize gDyn : Nat) : Nat :=
  cInit * n + cComp * dagSize * sumEpochWidths (gDyn + 1) + cQry * u * (gDyn + 1)

/-- Full End-to-End Online Dynamic RAM Cost ALSO accounting explicitly for:
      * Atom transition table updates across `d` distinct atoms and `gDyn` refinements
        with max anchor comparison cost `ancCost`: `cAtom * d * sumEpochWidths (gDyn + 1) * ancCost`
      * Witness-discovery / refinement fallback work `tRef` invoked at most `gDyn` times:
        `gDyn * tRef`! -/
def onlineDynTotalCost (cInit cComp cQry cAtom n u dagSize d gDyn ancCost tRef : Nat) : Nat :=
  onlineDynCompileCost cInit cComp cQry n u dagSize gDyn +
    cAtom * d * sumEpochWidths (gDyn + 1) * ancCost +
    gDyn * tRef

/-- **Exact Amortized Refinement Work Bound (`theorem_amortized_online_work_bound`)**:
    Unconditionally bounds incremental compilation + query work by
    `cInit * n + cComp * dagSize * (gDyn + 1)² + cQry * u * (gDyn + 1)`! -/
theorem theorem_amortized_online_work_bound (cInit cComp cQry n u dagSize gDyn : Nat) :
    onlineDynCompileCost cInit cComp cQry n u dagSize gDyn ≤
      cInit * n + cComp * dagSize * ((gDyn + 1) * (gDyn + 1)) + cQry * u * (gDyn + 1) := by
  unfold onlineDynCompileCost
  have hs := sumEpochWidths_le_sq (gDyn + 1)
  have hm := Nat.mul_le_mul_left (cComp * dagSize) hs
  omega

/-- **MAIN NEAR-LINEAR `O(N · log² N)` DISCOVERY THEOREM (`theorem_online_near_linear_log_sq_bridge`)**:
    Suppose an online `OnlineGramCut_Q` trace on input size `n` and `u` steps builds a DAG
    of linear size `dagSize ≤ C_D * (n + u + 1)` (with `d ≤ C_D * (n + u + 1)` atoms),
    and its final dynamic anchor count satisfies `gDyn ≤ c * floorLog2 (n + u + 1) + K`.
    Let `N := n + u + 1` and `L := floorLog2 N + 1`. Then:
      1. **NEAR-LINEAR `O(N · log² N)` Incremental Compilation + Query Cost** (ZERO `4^K` or `N^{2c}` factor!):
         `onlineDynCompileCost cInit cComp cQry n u dagSize gDyn ≤ C_nl * N * L * L`
         where `C_nl = cInit + cComp * C_D * (c + K + 1)² + cQry * (c + K + 1)` depends ONLY on
         the constants `(cInit, cComp, cQry, C_D, c, K)`!
      2. **NEAR-LINEAR `O(N · log² N)` FULL End-to-End Total Cost** whenever `ancCost ≤ C_anc`
         and each of the `≤ gDyn` refinement witness calls costs `tRef ≤ C_ref * N * L`:
         `onlineDynTotalCost ... ≤ C_tot * N * L * L`!
      3. **Polynomial Hash-Consed Transfer Cardinality** on the final anchor chain `A`:
         `|(distinctLoTables A G hwf)| ≤ binom (2 * gDyn + 1) gDyn ≤ 4^K * N^(2 * c)` AND
         `|(distinctIntervalTables A G hwf)| ≤ binom (2 * gDyn + 1) gDyn ^ 2 ≤ 16^K * N^(4 * c)`! -/
theorem theorem_online_near_linear_log_sq_bridge
    {gDyn n u dagSize d c K cInit cComp cQry cAtom C_D C_anc C_ref ancCost tRef : Nat}
    (A : AnchorChain gDyn) (G : List WordSLPRule) (hwf : WordSLPWF G)
    (hdag : dagSize ≤ C_D * (n + u + 1))
    (hd : d ≤ C_D * (n + u + 1))
    (hg : gDyn ≤ c * floorLog2 (n + u + 1) + K)
    (hanc : ancCost ≤ C_anc)
    (htref : tRef ≤ C_ref * (n + u + 1) * (floorLog2 (n + u + 1) + 1)) :
    let N := n + u + 1
    let L := floorLog2 N + 1
    let alpha := c + K + 1
    let C_nl := cInit + cComp * C_D * (alpha * alpha) + cQry * alpha
    let C_tot := C_nl + cAtom * C_D * (alpha * alpha) * C_anc + alpha * C_ref
    onlineDynCompileCost cInit cComp cQry n u dagSize gDyn ≤ C_nl * N * L * L ∧
    onlineDynTotalCost cInit cComp cQry cAtom n u dagSize d gDyn ancCost tRef ≤ C_tot * N * L * L ∧
    (distinctLoTables A G hwf).length ≤ 4 ^ K * N ^ (2 * c) ∧
    (distinctIntervalTables A G hwf).length ≤ 16 ^ K * N ^ (4 * c) := by
  intro N L alpha C_nl C_tot
  have hL1 : 1 ≤ L := by omega
  have hN1 : 1 ≤ N := by omega
  have hL_le_LL : L ≤ L * L := Nat.le_mul_of_pos_right L hL1
  have h1_le_LL : 1 ≤ L * L := Nat.le_trans hL1 hL_le_LL
  -- Linear bound `gDyn + 1 ≤ alpha * L`
  have hg_L : gDyn + 1 ≤ alpha * L := by
    have hg' : gDyn ≤ c * floorLog2 N + K := hg
    have h1 : c * floorLog2 N ≤ c * L := Nat.mul_le_mul_left c (by omega)
    have h2 : K + 1 ≤ (K + 1) * L := Nat.le_mul_of_pos_right (K + 1) hL1
    have h3 : alpha * L = c * L + (K + 1) * L := by
      rw [show alpha = c + (K + 1) by omega, Nat.add_mul]
    omega
  -- Quadratic epoch-sum bound `sumEpochWidths (gDyn + 1) ≤ (alpha * alpha) * (L * L)`
  have hsum_sq : sumEpochWidths (gDyn + 1) ≤ (alpha * alpha) * (L * L) := by
    have h1 := sumEpochWidths_le_sq (gDyn + 1)
    have h2 : (gDyn + 1) * (gDyn + 1) ≤ (alpha * L) * (alpha * L) := Nat.mul_le_mul hg_L hg_L
    have h3 : (alpha * L) * (alpha * L) = (alpha * alpha) * (L * L) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L alpha, ← Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans h1 (h3 ▸ h2)
  -- Bound Term 1: `cInit * n ≤ cInit * N * L * L`
  have ht1 : cInit * n ≤ cInit * N * L * L := by
    have h1 : cInit * n ≤ cInit * N := Nat.mul_le_mul_left cInit (by omega)
    have h2 : cInit * N ≤ cInit * N * (L * L) := Nat.le_mul_of_pos_right _ h1_le_LL
    have h3 : cInit * N * (L * L) = cInit * N * L * L := (Nat.mul_assoc (cInit * N) L L).symm
    exact Nat.le_trans h1 (h3 ▸ h2)
  -- Bound Term 2: `cComp * dagSize * sumEpochWidths (gDyn + 1) ≤ (cComp * C_D * (alpha * alpha)) * N * L * L`
  have ht2 : cComp * dagSize * sumEpochWidths (gDyn + 1) ≤
      (cComp * C_D * (alpha * alpha)) * N * L * L := by
    have h1 : cComp * dagSize ≤ cComp * C_D * N := by
      calc cComp * dagSize ≤ cComp * (C_D * N) := Nat.mul_le_mul_left cComp hdag
        _ = cComp * C_D * N := (Nat.mul_assoc _ _ _).symm
    have h2 : (cComp * dagSize) * sumEpochWidths (gDyn + 1) ≤
        (cComp * C_D * N) * ((alpha * alpha) * (L * L)) := Nat.mul_le_mul h1 hsum_sq
    have hr : (cComp * C_D * N) * ((alpha * alpha) * (L * L)) =
        (cComp * C_D * (alpha * alpha)) * N * L * L := by
      calc (cComp * C_D * N) * ((alpha * alpha) * (L * L))
          = (cComp * C_D) * (N * ((alpha * alpha) * (L * L))) := Nat.mul_assoc _ _ _
        _ = (cComp * C_D) * ((alpha * alpha) * (N * (L * L))) := by rw [Nat.mul_left_comm N (alpha * alpha)]
        _ = (cComp * C_D * (alpha * alpha)) * (N * (L * L)) := (Nat.mul_assoc _ _ _).symm
        _ = (cComp * C_D * (alpha * alpha)) * N * (L * L) := (Nat.mul_assoc _ N (L * L)).symm
        _ = (cComp * C_D * (alpha * alpha)) * N * L * L := (Nat.mul_assoc _ L L).symm
    exact hr ▸ h2
  -- Bound Term 3: `cQry * u * (gDyn + 1) ≤ (cQry * alpha) * N * L * L`
  have ht3 : cQry * u * (gDyn + 1) ≤ (cQry * alpha) * N * L * L := by
    have hu : cQry * u ≤ cQry * N := Nat.mul_le_mul_left cQry (by omega)
    have h1 : (cQry * u) * (gDyn + 1) ≤ (cQry * N) * (alpha * L) := Nat.mul_le_mul hu hg_L
    have h2 : (cQry * N) * (alpha * L) = (cQry * alpha) * N * L := by
      calc (cQry * N) * (alpha * L)
          = cQry * (N * (alpha * L)) := Nat.mul_assoc _ _ _
        _ = cQry * (alpha * (N * L)) := by rw [Nat.mul_left_comm N alpha]
        _ = (cQry * alpha) * (N * L) := (Nat.mul_assoc _ _ _).symm
        _ = (cQry * alpha) * N * L := (Nat.mul_assoc _ N L).symm
    have h3 : (cQry * alpha) * N * L ≤ (cQry * alpha) * N * L * L := Nat.le_mul_of_pos_right _ hL1
    exact Nat.le_trans (h2 ▸ h1) h3
  have hcomp_nl : onlineDynCompileCost cInit cComp cQry n u dagSize gDyn ≤ C_nl * N * L * L := by
    unfold onlineDynCompileCost
    dsimp only [C_nl]
    have hdist : (cInit + cComp * C_D * (alpha * alpha) + cQry * alpha) * N * L * L =
        cInit * N * L * L + cComp * C_D * (alpha * alpha) * N * L * L + cQry * alpha * N * L * L := by
      simp only [Nat.add_mul]
    rw [hdist]
    exact Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
  -- Bound Term 4 (atom update cost)
  have ht4 : cAtom * d * sumEpochWidths (gDyn + 1) * ancCost ≤
      (cAtom * C_D * (alpha * alpha) * C_anc) * N * L * L := by
    have h1 : cAtom * d ≤ cAtom * C_D * N := by
      calc cAtom * d ≤ cAtom * (C_D * N) := Nat.mul_le_mul_left cAtom hd
        _ = cAtom * C_D * N := (Nat.mul_assoc _ _ _).symm
    have h2 : cAtom * d * sumEpochWidths (gDyn + 1) ≤
        (cAtom * C_D * (alpha * alpha)) * N * (L * L) := by
      have ha := Nat.mul_le_mul h1 hsum_sq
      have hr : (cAtom * C_D * N) * ((alpha * alpha) * (L * L)) =
          (cAtom * C_D * (alpha * alpha)) * N * (L * L) := by
        calc (cAtom * C_D * N) * ((alpha * alpha) * (L * L))
            = (cAtom * C_D) * (N * ((alpha * alpha) * (L * L))) := Nat.mul_assoc _ _ _
          _ = (cAtom * C_D) * ((alpha * alpha) * (N * (L * L))) := by rw [Nat.mul_left_comm N (alpha * alpha)]
          _ = (cAtom * C_D * (alpha * alpha)) * (N * (L * L)) := (Nat.mul_assoc _ _ _).symm
          _ = (cAtom * C_D * (alpha * alpha)) * N * (L * L) := (Nat.mul_assoc _ N (L * L)).symm
      exact hr ▸ ha
    have h3 := Nat.mul_le_mul h2 hanc
    have hr2 : (cAtom * C_D * (alpha * alpha)) * N * (L * L) * C_anc =
        (cAtom * C_D * (alpha * alpha) * C_anc) * N * L * L := by
      calc (cAtom * C_D * (alpha * alpha)) * N * (L * L) * C_anc
          = ((cAtom * C_D * (alpha * alpha)) * (N * (L * L))) * C_anc := by rw [Nat.mul_assoc (cAtom * C_D * (alpha * alpha))]
        _ = (cAtom * C_D * (alpha * alpha)) * ((N * (L * L)) * C_anc) := Nat.mul_assoc _ _ _
        _ = (cAtom * C_D * (alpha * alpha)) * (C_anc * (N * (L * L))) := by rw [Nat.mul_comm (N * (L * L)) C_anc]
        _ = (cAtom * C_D * (alpha * alpha) * C_anc) * (N * (L * L)) := (Nat.mul_assoc _ _ _).symm
        _ = (cAtom * C_D * (alpha * alpha) * C_anc) * N * (L * L) := (Nat.mul_assoc _ N (L * L)).symm
        _ = (cAtom * C_D * (alpha * alpha) * C_anc) * N * L * L := (Nat.mul_assoc _ L L).symm
    exact hr2 ▸ h3
  -- Bound Term 5 (witness refinement cost)
  have ht5 : gDyn * tRef ≤ (alpha * C_ref) * N * L * L := by
    have hg1 : gDyn ≤ alpha * L := by omega
    have h1 : gDyn * tRef ≤ (alpha * L) * (C_ref * N * L) := Nat.mul_le_mul hg1 htref
    have hr : (alpha * L) * (C_ref * N * L) = (alpha * C_ref) * N * L * L := by
      calc (alpha * L) * (C_ref * N * L)
          = alpha * (L * ((C_ref * N) * L)) := Nat.mul_assoc _ _ _
        _ = alpha * ((C_ref * N) * (L * L)) := by rw [Nat.mul_left_comm L (C_ref * N) L]
        _ = (alpha * (C_ref * N)) * (L * L) := (Nat.mul_assoc _ _ _).symm
        _ = ((alpha * C_ref) * N) * (L * L) := by rw [Nat.mul_assoc alpha C_ref N]
        _ = (alpha * C_ref) * N * L * L := (Nat.mul_assoc _ L L).symm
    exact hr ▸ h1
  have htot_nl : onlineDynTotalCost cInit cComp cQry cAtom n u dagSize d gDyn ancCost tRef ≤
      C_tot * N * L * L := by
    unfold onlineDynTotalCost
    dsimp only [C_tot]
    have hdist : (C_nl + cAtom * C_D * (alpha * alpha) * C_anc + alpha * C_ref) * N * L * L =
        C_nl * N * L * L + cAtom * C_D * (alpha * alpha) * C_anc * N * L * L + alpha * C_ref * N * L * L := by
      simp only [Nat.add_mul]
    rw [hdist]
    exact Nat.add_le_add (Nat.add_le_add hcomp_nl ht4) ht5
  -- Cardinality bounds from Section 4
  have hcard := theorem_hashConsed_monoIntervalEnd_bound A G hwf
  have hlog : 2 ^ floorLog2 N ≤ N := two_pow_floorLog2_le N hN1
  have h4_bound : 4 ^ gDyn ≤ 4 ^ K * N ^ (2 * c) := by
    have h4m : 4 ^ gDyn ≤ 4 ^ (c * floorLog2 N + K) := Nat.pow_le_pow_right (by omega) hg
    have h4s : 4 ^ (c * floorLog2 N + K) ≤ 4 ^ K * N ^ (2 * c) := by
      rw [Nat.pow_add, Nat.mul_comm (4 ^ (c * floorLog2 N)) (4 ^ K)]
      apply Nat.mul_le_mul_left (4 ^ K)
      rw [← pow_two_double (c * floorLog2 N)]
      rw [show 2 * (c * floorLog2 N) = floorLog2 N * (2 * c) by
            rw [Nat.mul_comm c (floorLog2 N), ← Nat.mul_assoc, Nat.mul_comm 2 (floorLog2 N), Nat.mul_assoc]]
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left hlog (2 * c)
    exact Nat.le_trans h4m h4s
  have h16_bound : 16 ^ gDyn ≤ 16 ^ K * N ^ (4 * c) := by
    rw [← pow_four_sq gDyn, ← pow_four_sq K]
    have hmul := Nat.mul_le_mul h4_bound h4_bound
    have hr : (4 ^ K * N ^ (2 * c)) * (4 ^ K * N ^ (2 * c)) = (4 ^ K * 4 ^ K) * N ^ (4 * c) := by
      calc (4 ^ K * N ^ (2 * c)) * (4 ^ K * N ^ (2 * c))
          = 4 ^ K * (N ^ (2 * c) * (4 ^ K * N ^ (2 * c))) := Nat.mul_assoc _ _ _
        _ = 4 ^ K * (4 ^ K * (N ^ (2 * c) * N ^ (2 * c))) := by rw [Nat.mul_left_comm (N ^ (2 * c)) (4 ^ K)]
        _ = (4 ^ K * 4 ^ K) * (N ^ (2 * c) * N ^ (2 * c)) := (Nat.mul_assoc _ _ _).symm
        _ = (4 ^ K * 4 ^ K) * N ^ (4 * c) := by rw [← Nat.pow_add N (2 * c) (2 * c), show 2 * c + 2 * c = 4 * c by omega]
    exact hr ▸ hmul
  exact ⟨hcomp_nl, htot_nl,
         Nat.le_trans hcard.2.1 h4_bound,
         Nat.le_trans hcard.2.2.2 h16_bound⟩

/-- **General Polynomial `DetPolyRAM(n + u)` Online Bridge (`theorem_online_detPolyRAM_bridge`)**:
    Even WITHOUT `O(1)` anchor cost or `O(N log N)` refinement discovery, whenever
    `gDyn ≤ c * floorLog2 N + K` (so `L ≤ N`), `ancCost ≤ C_anc * N ^ d_anc`, and
    `tRef ≤ C_ref * N ^ d_ref`, total end-to-end online `OnlineGramCut_Q` work is
    UNCONDITIONALLY polynomial in `N = n + u + 1` (`DetPolyRAM(n + u)`)! -/
theorem theorem_online_detPolyRAM_bridge
    {gDyn n u dagSize d c K cInit cComp cQry cAtom C_D C_anc C_ref d_anc d_ref ancCost tRef : Nat}
    (A : AnchorChain gDyn) (G : List WordSLPRule) (hwf : WordSLPWF G)
    (hdag : dagSize ≤ C_D * (n + u + 1))
    (hd : d ≤ C_D * (n + u + 1))
    (hg : gDyn ≤ c * floorLog2 (n + u + 1) + K)
    (hanc : ancCost ≤ C_anc * (n + u + 1) ^ d_anc)
    (htref : tRef ≤ C_ref * (n + u + 1) ^ d_ref) :
    let N := n + u + 1
    let alpha := c + K + 1
    let deg := max 3 (max (3 + d_anc) (1 + d_ref))
    let C_poly := cInit + cComp * C_D * (alpha * alpha) + cQry * alpha +
                  cAtom * C_D * (alpha * alpha) * C_anc + alpha * C_ref
    onlineDynTotalCost cInit cComp cQry cAtom n u dagSize d gDyn ancCost tRef ≤ C_poly * N ^ deg ∧
    (distinctLoTables A G hwf).length ≤ 4 ^ K * N ^ (2 * c) ∧
    (distinctIntervalTables A G hwf).length ≤ 16 ^ K * N ^ (4 * c) := by
  intro N alpha deg C_poly
  have hN1 : 1 ≤ N := by omega
  have hfl : floorLog2 N ≤ N := floorLog2_le N
  have hg_N : gDyn + 1 ≤ alpha * N := by
    have hg' : gDyn ≤ c * floorLog2 N + K := hg
    have h1 : c * floorLog2 N ≤ c * N := Nat.mul_le_mul_left c hfl
    have h2 : K + 1 ≤ (K + 1) * N := Nat.le_mul_of_pos_right (K + 1) hN1
    have h3 : alpha * N = c * N + (K + 1) * N := by
      rw [show alpha = c + (K + 1) by omega, Nat.add_mul]
    omega
  have hsum_N : sumEpochWidths (gDyn + 1) ≤ (alpha * alpha) * (N * N) := by
    have h1 := sumEpochWidths_le_sq (gDyn + 1)
    have h2 : (gDyn + 1) * (gDyn + 1) ≤ (alpha * N) * (alpha * N) := Nat.mul_le_mul hg_N hg_N
    have h3 : (alpha * N) * (alpha * N) = (alpha * alpha) * (N * N) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm N alpha, ← Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans h1 (h3 ▸ h2)
  have hpow_le : ∀ e : Nat, e ≤ deg → N ^ e ≤ N ^ deg :=
    fun e he => Nat.pow_le_pow_right hN1 he
  have hN3 : N * (N * N) = N ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_comm N (N * N)]
  have ht1 : cInit * n ≤ cInit * N ^ deg := by
    have h1 : n ≤ N ^ 1 := by rw [Nat.pow_one]; omega
    exact Nat.mul_le_mul_left cInit (Nat.le_trans h1 (hpow_le 1 (by omega)))
  have ht2 : cComp * dagSize * sumEpochWidths (gDyn + 1) ≤
      (cComp * C_D * (alpha * alpha)) * N ^ deg := by
    have h1 : cComp * dagSize ≤ cComp * C_D * N := by
      calc cComp * dagSize ≤ cComp * (C_D * N) := Nat.mul_le_mul_left cComp hdag
        _ = cComp * C_D * N := (Nat.mul_assoc _ _ _).symm
    have h2 := Nat.mul_le_mul h1 hsum_N
    have hr : (cComp * C_D * N) * ((alpha * alpha) * (N * N)) =
        (cComp * C_D * (alpha * alpha)) * (N * (N * N)) := by
      calc (cComp * C_D * N) * ((alpha * alpha) * (N * N))
          = (cComp * C_D) * (N * ((alpha * alpha) * (N * N))) := Nat.mul_assoc _ _ _
        _ = (cComp * C_D) * ((alpha * alpha) * (N * (N * N))) := by rw [Nat.mul_left_comm N (alpha * alpha)]
        _ = (cComp * C_D * (alpha * alpha)) * (N * (N * N)) := (Nat.mul_assoc _ _ _).symm
    rw [hr, hN3] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_left _ (hpow_le 3 (by omega)))
  have ht3 : cQry * u * (gDyn + 1) ≤ (cQry * alpha) * N ^ deg := by
    have hu : cQry * u ≤ cQry * N := Nat.mul_le_mul_left cQry (by omega)
    have h1 := Nat.mul_le_mul hu hg_N
    have hr : (cQry * N) * (alpha * N) = (cQry * alpha) * (N ^ 2) := by
      calc (cQry * N) * (alpha * N)
          = cQry * (N * (alpha * N)) := Nat.mul_assoc _ _ _
        _ = cQry * (alpha * (N * N)) := by rw [Nat.mul_left_comm N alpha]
        _ = (cQry * alpha) * (N * N) := (Nat.mul_assoc _ _ _).symm
        _ = (cQry * alpha) * (N ^ 2) := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hr] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (hpow_le 2 (by omega)))
  have ht4 : cAtom * d * sumEpochWidths (gDyn + 1) * ancCost ≤
      (cAtom * C_D * (alpha * alpha) * C_anc) * N ^ deg := by
    have h1 : cAtom * d ≤ cAtom * C_D * N := by
      calc cAtom * d ≤ cAtom * (C_D * N) := Nat.mul_le_mul_left cAtom hd
        _ = cAtom * C_D * N := (Nat.mul_assoc _ _ _).symm
    have h2 := Nat.mul_le_mul h1 hsum_N
    have hr : (cAtom * C_D * N) * ((alpha * alpha) * (N * N)) =
        (cAtom * C_D * (alpha * alpha)) * N ^ 3 := by
      calc (cAtom * C_D * N) * ((alpha * alpha) * (N * N))
          = (cAtom * C_D) * (N * ((alpha * alpha) * (N * N))) := Nat.mul_assoc _ _ _
        _ = (cAtom * C_D) * ((alpha * alpha) * (N * (N * N))) := by rw [Nat.mul_left_comm N (alpha * alpha)]
        _ = (cAtom * C_D * (alpha * alpha)) * (N * (N * N)) := (Nat.mul_assoc _ _ _).symm
        _ = (cAtom * C_D * (alpha * alpha)) * N ^ 3 := by rw [hN3]
    rw [hr] at h2
    have h3 := Nat.mul_le_mul h2 hanc
    have hr2 : (cAtom * C_D * (alpha * alpha) * N ^ 3) * (C_anc * N ^ d_anc) =
        (cAtom * C_D * (alpha * alpha) * C_anc) * N ^ (3 + d_anc) := by
      calc (cAtom * C_D * (alpha * alpha) * N ^ 3) * (C_anc * N ^ d_anc)
          = (cAtom * C_D * (alpha * alpha)) * (N ^ 3 * (C_anc * N ^ d_anc)) := Nat.mul_assoc _ _ _
        _ = (cAtom * C_D * (alpha * alpha)) * (C_anc * (N ^ 3 * N ^ d_anc)) := by rw [Nat.mul_left_comm (N ^ 3) C_anc]
        _ = (cAtom * C_D * (alpha * alpha) * C_anc) * (N ^ 3 * N ^ d_anc) := (Nat.mul_assoc _ _ _).symm
        _ = (cAtom * C_D * (alpha * alpha) * C_anc) * N ^ (3 + d_anc) := by rw [← Nat.pow_add]
    rw [hr2] at h3
    exact Nat.le_trans h3 (Nat.mul_le_mul_left _ (hpow_le (3 + d_anc) (by omega)))
  have ht5 : gDyn * tRef ≤ (alpha * C_ref) * N ^ deg := by
    have hg1 : gDyn ≤ alpha * N := by omega
    have h1 := Nat.mul_le_mul hg1 htref
    have hr : (alpha * N) * (C_ref * N ^ d_ref) = (alpha * C_ref) * N ^ (1 + d_ref) := by
      calc (alpha * N) * (C_ref * N ^ d_ref)
          = alpha * (N * (C_ref * N ^ d_ref)) := Nat.mul_assoc _ _ _
        _ = alpha * (C_ref * (N * N ^ d_ref)) := by rw [Nat.mul_left_comm N C_ref]
        _ = (alpha * C_ref) * (N * N ^ d_ref) := (Nat.mul_assoc _ _ _).symm
        _ = (alpha * C_ref) * N ^ (1 + d_ref) := by rw [Nat.add_comm 1 d_ref, Nat.pow_succ, Nat.mul_comm (N ^ d_ref) N]
    rw [hr] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (hpow_le (1 + d_ref) (by omega)))
  have htot : onlineDynTotalCost cInit cComp cQry cAtom n u dagSize d gDyn ancCost tRef ≤
      C_poly * N ^ deg := by
    unfold onlineDynTotalCost onlineDynCompileCost
    dsimp only [C_poly]
    simp only [Nat.add_mul]
    omega
  have hnl := theorem_online_near_linear_log_sq_bridge
    (cInit := cInit) (cComp := cComp) (cQry := cQry) (cAtom := cAtom)
    (C_D := C_D) (C_anc := 0) (C_ref := 0) (ancCost := 0) (tRef := 0)
    A G hwf hdag hd hg (Nat.le_refl 0) (Nat.zero_le _)
  exact ⟨htot, hnl.2.2.1, hnl.2.2.2⟩

end S8S10.OnlineDynamicGramCutSynthesizer
