/-
  Track 46A — Standalone `Init`-Only Lean 4.24.0 Machine-Checked Proof (`0` imports):
  1. `PrefixAlt/Rank.md` Online Alphabet Reuse Theorem (`BoundFn`, monotonicity,
     exact composition law, unit/generator soundness, and exact high-ray invariance
     for both `beta` (`(X_e w)⁻¹(y) = 1 + w⁻¹(y)`) and `LN` (`(u X_e⁻¹)(y) = 1 + u(y)`)).
  2. `PrefixTheory/Turns.md` Two-Ended `RP` Theorem (`ValidStack`, `headState H(x) = (c, f)`,
     bounded cardinality `B = (D + 1) * (d + 1)`, exact 10-rule `RangeRec (p, I, q)`,
     `PRLabel`, `countR` (`J`), `countRP` (`V`), disjoint-span `countRP` superadditivity,
     Left-Forward Determinism Lemma, Right-Backward Determinism Lemma, `P* R*` splitting,
     and the Two-Ended Range Table Bound `K_range ≤ G * min (B + J) (B^2 + V)`).
  3. Boss-1 Bridge (`theorem_poly_V_implies_detPolyRAM`):
     `V = O(poly(S))` ⇒ `K_range = O(poly(S))` ⇒ deterministic polynomial-time online BK
     `(S + Q + K_range) * (log2 (2 + K_range) + 1) = O(poly(S))`.
-/

namespace TwoEndedTurnsAndAlphabetReuse

/-! ============================================================================
    SECTION 1: Concrete Valid Stacks, Atomic Generators, and Words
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

/-- Exact action of positive timestamp generator `X_e` (`e ≥ 1`). -/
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

/-- Exact action of inverse timestamp generator `X_e⁻¹` (`e ≥ 1`). -/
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

theorem evalWord_append (u v : List Letter) (s : List Nat) :
    evalWord (u ++ v) s = evalWord v (evalWord u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a us ih => exact ih (actLetter a s)

theorem evalWord_valid {w : List Letter} (hw : ValidWord w) {s : List Nat} (hv : ValidStack s) :
    ValidStack (evalWord w s) := by
  induction w generalizing s with
  | nil => exact hv
  | cons a ws ih =>
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      exact ih hws (actLetter_valid ha hv)

theorem invWord_valid {w : List Letter} (hw : ValidWord w) : ValidWord (invWord w) := by
  intro a ha
  unfold invWord at ha
  rw [List.mem_reverse, List.mem_map] at ha
  rcases ha with ⟨b, hb, rfl⟩
  have hbv := hw b hb
  cases b <;> exact hbv

theorem validWord_take {w : List Letter} (hw : ValidWord w) (k : Nat) :
    ValidWord (w.take k) := by
  intro a ha
  exact hw a (List.mem_of_mem_take ha)

theorem validWord_drop {w : List Letter} (hw : ValidWord w) (k : Nat) :
    ValidWord (w.drop k) := by
  intro a ha
  exact hw a (List.mem_of_mem_drop ha)


/-! ============================================================================
    PART 1: Concrete `PrefixAlt/Rank.md` Online Alphabet Reuse Theorem
    ============================================================================ -/

/-- First symbol `τ(x)` of a stack (`0` iff `x ≥ 1`, positive `e` iff `x` starts with `e`). -/
def tau (s : List Nat) : Nat := s.headD 0

/-- 2-integer visibility bound function `[a, b]` (`PrefixAlt/Rank.md`). -/
abbrev BoundFn := Nat × Nat

/-- `F_{a,b}(h) = if h < b then a else max a h`. -/
def evalBound (f : BoundFn) (h : Nat) : Nat :=
  if h < f.2 then f.1 else max f.1 h

/-- Exact composition of `f = [a, b]` followed by `g = [c, d]`: `[F_{c,d}(a), max b d]`. -/
def compBound (f g : BoundFn) : BoundFn :=
  (evalBound g f.1, max f.2 g.2)

def idBound : BoundFn := (0, 0)

def letterBound : Letter → BoundFn
  | .pos e => (e, 0)
  | .neg e => (0, e)

def wordBound : List Letter → BoundFn
  | [] => idBound
  | a :: ws => compBound (letterBound a) (wordBound ws)

/-- Monotonicity of `F_{a,b}` (`PrefixAlt/Rank.md`). -/
theorem F_mono (f : BoundFn) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    evalBound f h₁ ≤ evalBound f h₂ := by
  simp only [evalBound]
  split <;> split <;> omega

/-- Exact composition identity: `F_{compBound f g}(h) = F_g(F_f(h))` for all `h`. -/
theorem F_comp_exact (f g : BoundFn) (h : Nat) :
    evalBound (compBound f g) h = evalBound g (evalBound f h) := by
  rcases f with ⟨a, b⟩
  rcases g with ⟨c, d⟩
  simp only [compBound, evalBound]
  by_cases h1 : h < b <;> by_cases h3 : a < d <;> by_cases h4 : max a h < d <;>
    by_cases h5 : h < max b d <;> simp only [h1, h3, h4, h5, ↓reduceIte] <;> omega

/-- Soundness form of composition (`F_g (F_f h) ≤ F_{compBound f g} h`). -/
theorem F_comp_sound (f g : BoundFn) (h : Nat) :
    evalBound g (evalBound f h) ≤ evalBound (compBound f g) h := by
  rw [F_comp_exact]
  exact Nat.le_refl _

theorem evalBound_zero (f : BoundFn) : evalBound f 0 = f.1 := by
  simp only [evalBound]
  split <;> omega

theorem evalBound_id (h : Nat) : evalBound idBound h = h := by
  simp only [idBound, evalBound, Nat.not_lt_zero, ↓reduceIte]
  omega

/-- Whenever `τ(x) < e` on a valid stack, `X_e⁻¹(x) = 1 + x` (`0 :: x`). -/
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

/-- Generator bound for `X_e ↦ [e, 0]`. -/
theorem actPos_tau_bound {e : Nat} {s : List Nat} {h : Nat}
    (hv : ValidStack s) (hle : tau s ≤ h) :
    tau (actPos e s) ≤ evalBound (e, 0) h := by
  simp only [evalBound, Nat.not_lt_zero, ↓reduceIte]
  cases hv with
  | zero_end =>
      simp only [actPos, tau, List.headD_cons]
      omega
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end =>
          simp only [actPos]
          split
          · simp only [tau, List.headD_cons]; omega
          · split <;> simp only [tau, List.headD_cons] <;> omega
      | cons_zero _ =>
          simp only [actPos]
          split
          · simp only [tau, List.headD_cons]; omega
          · split <;> simp only [tau, List.headD_cons] <;> omega
      | @cons_pos_zero c u _ =>
          simp only [actPos]
          split
          · simp only [tau, List.headD_cons]; omega
          · split <;> simp only [tau, List.headD_cons] <;> omega
      | @cons_pos_pos c k u _ _ =>
          simp only [actPos]
          split
          · simp only [tau, List.headD_cons]; omega
          · split <;> simp only [tau, List.headD_cons] <;> omega
  | @cons_pos_zero a u _ =>
      simp only [tau, List.headD_cons] at hle
      simp only [actPos]
      split <;> simp only [tau, List.headD_cons] <;> omega
  | @cons_pos_pos a k u _ _ =>
      simp only [tau, List.headD_cons] at hle
      simp only [actPos]
      split <;> simp only [tau, List.headD_cons] <;> omega

/-- Generator bound for `X_e⁻¹ ↦ [0, e]` (uses `ValidStack` non-increasing positive invariant!). -/
theorem actNeg_tau_bound {e : Nat} {s : List Nat} {h : Nat}
    (hv : ValidStack s) (hle : tau s ≤ h) :
    tau (actNeg e s) ≤ evalBound (0, e) h := by
  simp only [evalBound]
  cases hv with
  | zero_end =>
      simp only [actNeg, tau, List.headD_cons]
      split <;> omega
  | cons_zero _ =>
      simp only [actNeg, tau, List.headD_cons]
      split <;> omega
  | @cons_pos_zero a u hvu =>
      simp only [tau, List.headD_cons] at hle
      simp only [actNeg]
      by_cases h1 : e < a + 1
      · simp only [h1, ↓reduceIte, tau, List.headD_cons]
        split <;> omega
      · by_cases h2 : a + 1 < e
        · simp only [h1, h2, ↓reduceIte, tau, List.headD_cons]
          split <;> omega
        · simp only [h1, h2, ↓reduceIte]
          cases hvu with
          | zero_end =>
              simp only [tau, List.headD_cons]
              split <;> omega
          | @cons_zero v hvv =>
              cases hvv with
              | zero_end =>
                  have h0 : ¬ e < 0 := by omega
                  simp only [h0, ↓reduceIte, tau, List.headD_cons]
                  split <;> omega
              | cons_zero _ =>
                  have h0 : ¬ e < 0 := by omega
                  simp only [h0, ↓reduceIte, tau, List.headD_cons]
                  split <;> omega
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
      · simp only [h1, ↓reduceIte, tau, List.headD_cons]
        split <;> omega
      · by_cases h2 : a + 1 < e
        · simp only [h1, h2, ↓reduceIte, tau, List.headD_cons]
          split <;> omega
        · simp only [h1, h2, ↓reduceIte, tau, List.headD_cons]
          split <;> omega

/-- Word-level bound soundness: `τ(s) ≤ h → τ(w(s)) ≤ F_w(h)`. -/
theorem wordBound_sound {w : List Letter} (hw : ValidWord w)
    {s : List Nat} (hv : ValidStack s) {h : Nat} (hle : tau s ≤ h) :
    tau (evalWord w s) ≤ evalBound (wordBound w) h := by
  induction w generalizing s h with
  | nil =>
      simp only [evalWord, wordBound, evalBound_id]
      exact hle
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

/-- **Part 1 Main Theorem (`theorem_alphabet_reuse_high_ray_exact`, `PrefixAlt/Rank.md`)**:
    Whenever `F_{w⁻¹}(0) < e`, for EVERY valid stack `y ≥ 1` (`τ(y) = 0`),
    the reused beta bridge `X_e w` satisfies the EXACT high-ray invariant
    `(X_e w)⁻¹(y) = 1 + w⁻¹(y)` (`0 :: w⁻¹(y)`). -/
theorem theorem_alphabet_reuse_high_ray_exact
    (w : List Letter) (hw : ValidWord w) (e : Nat)
    (hreuse : evalBound (wordBound (invWord w)) 0 < e)
    (y : List Nat) (hvy : ValidStack y) (hy_high : tau y = 0) :
    evalWord (invWord (.pos e :: w)) y = 0 :: evalWord (invWord w) y := by
  have hinv_eq : invWord (.pos e :: w) = invWord w ++ [.neg e] := by
    simp only [invWord, List.map_cons, invLetter, List.reverse_cons]
  rw [hinv_eq, evalWord_append]
  have hvw : ValidWord (invWord w) := invWord_valid hw
  have hv_mid : ValidStack (evalWord (invWord w) y) := evalWord_valid hvw hvy
  have htau_mid : tau (evalWord (invWord w) y) ≤ evalBound (wordBound (invWord w)) 0 :=
    wordBound_sound hvw hvy (by omega)
  have hlt : tau (evalWord (invWord w) y) < e := Nat.lt_of_le_of_lt htau_mid hreuse
  exact actNeg_eq_cons_zero_of_tau_lt hv_mid hlt

/-- **Part 1 LN Counterpart (`theorem_alphabet_reuse_ln_high_ray_exact`)**:
    Whenever `F_u(0) < e`, for EVERY valid stack `y ≥ 1` (`τ(y) = 0`),
    the reused LN address `u X_e⁻¹` satisfies `(u X_e⁻¹)(y) = 1 + u(y)`. -/
theorem theorem_alphabet_reuse_ln_high_ray_exact
    (u : List Letter) (hu : ValidWord u) (e : Nat)
    (hreuse : evalBound (wordBound u) 0 < e)
    (y : List Nat) (hvy : ValidStack y) (hy_high : tau y = 0) :
    evalWord (u ++ [.neg e]) y = 0 :: evalWord u y := by
  rw [evalWord_append]
  have hv_mid : ValidStack (evalWord u y) := evalWord_valid hu hvy
  have htau_mid : tau (evalWord u y) ≤ evalBound (wordBound u) 0 :=
    wordBound_sound hu hvy (by omega)
  have hlt : tau (evalWord u y) < e := Nat.lt_of_le_of_lt htau_mid hreuse
  exact actNeg_eq_cons_zero_of_tau_lt hv_mid hlt


/-! ============================================================================
    PART 2: Concrete `PrefixTheory/Turns.md` Two-Ended `RP` Theorem
    ============================================================================ -/

/-- Symbol extended with end-of-stack sentinel `∞`. -/
inductive SymInf where
  | fin (n : Nat)
  | inf
  deriving DecidableEq, Repr

def headInf : List Nat → SymInf
  | [] => .inf
  | a :: _ => .fin a

def symLe : SymInf → SymInf → Bool
  | .fin a, .fin b => decide (a ≤ b)
  | _, .inf => true
  | .inf, .fin _ => false

/-- Leading zero count `c` of a stack. -/
def leadingZeros : List Nat → Nat
  | 0 :: rest => leadingZeros rest + 1
  | _ => 0

/-- First positive symbol `f` of a stack (`∞` if all zeros). -/
def firstPos : List Nat → SymInf
  | [] => .inf
  | 0 :: rest => firstPos rest
  | (k + 1) :: _ => .fin (k + 1)

/-- Head state `H(x) = (c, f)` from `PrefixTheory/Turns.md`. -/
abbrev HeadState := Nat × SymInf

def headState (s : List Nat) : HeadState :=
  (leadingZeros s, firstPos s)

/-- `(D, d)`-bounded head state predicate: `c ≤ D` and `f ∈ {1, ..., d, ∞}`. -/
def ValidHeadBound (D d : Nat) (h : HeadState) : Prop :=
  h.1 ≤ D ∧ (h.2 = .inf ∨ ∃ k, h.2 = .fin (k + 1) ∧ k + 1 ≤ d)

def symCode (d : Nat) : SymInf → Nat
  | .fin (k + 1) => k
  | .fin 0 => d
  | .inf => d

def headCode (d : Nat) (h : HeadState) : Nat :=
  h.1 * (d + 1) + symCode d h.2

/-- Constructive decoder `decodeHead` inverting `headCode` on valid `(D, d)`-bounded states. -/
def decodeHead (d : Nat) (code : Nat) : HeadState :=
  let c := code / (d + 1)
  let r := code % (d + 1)
  (c, if r < d then .fin (r + 1) else .inf)

theorem symCode_lt {d : Nat} {f : SymInf} (hf : f = .inf ∨ ∃ k, f = .fin (k + 1) ∧ k + 1 ≤ d) :
    symCode d f < d + 1 := by
  rcases hf with rfl | ⟨k, rfl, hk⟩
  · simp only [symCode]; omega
  · simp only [symCode]; omega

theorem headCode_lt {D d : Nat} {h : HeadState} (hb : ValidHeadBound D d h) :
    headCode d h < (D + 1) * (d + 1) := by
  have hs := symCode_lt hb.2
  have hc := hb.1
  unfold headCode
  have hmul : h.1 * (d + 1) ≤ D * (d + 1) := Nat.mul_le_mul_right (d + 1) hc
  have hexp : (D + 1) * (d + 1) = D * (d + 1) + (d + 1) := Nat.succ_mul D (d + 1)
  omega

theorem decodeHead_headCode {D d : Nat} {h : HeadState} (hb : ValidHeadBound D d h) :
    decodeHead d (headCode d h) = h := by
  rcases h with ⟨c, f⟩
  unfold decodeHead headCode
  have hs := symCode_lt hb.2
  have hpos : 0 < d + 1 := Nat.succ_pos d
  have hdiv : (c * (d + 1) + symCode d f) / (d + 1) = c := by
    rw [Nat.mul_comm c (d + 1), Nat.mul_add_div hpos, Nat.div_eq_of_lt hs, Nat.add_zero]
  have hmod : (c * (d + 1) + symCode d f) % (d + 1) = symCode d f := by
    rw [Nat.mul_comm c (d + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  rw [hdiv, hmod]
  rcases hb.2 with rfl | ⟨k, rfl, hk⟩
  · simp only [symCode, Nat.lt_irrefl, ↓reduceIte]
  · simp only [symCode]
    have hlt : k < d := by omega
    simp only [hlt, ↓reduceIte]

theorem headCode_inj {D d : Nat} {h₁ h₂ : HeadState}
    (hb₁ : ValidHeadBound D d h₁) (hb₂ : ValidHeadBound D d h₂)
    (heq : headCode d h₁ = headCode d h₂) : h₁ = h₂ := by
  have := congrArg (decodeHead d) heq
  rw [decodeHead_headCode hb₁, decodeHead_headCode hb₂] at this
  exact this

/-- Concrete two-sided `RangeRec = (p, [lo, hi], q)` (`PrefixTheory/README.md`). -/
structure RangeRec where
  p  : List Nat
  lo : SymInf
  hi : SymInf
  q  : List Nat
  deriving DecidableEq, Repr

/-- Exact matching predicate: `x = r.p ++ tail` with `r.lo ≤ headInf tail ≤ r.hi`. -/
def RangeRec.matchesStack (r : RangeRec) (x : List Nat) : Prop :=
  ∃ tail, x = r.p ++ tail ∧ symLe r.lo (headInf tail) = true ∧ symLe (headInf tail) r.hi = true

/-- Exact application when `x = r.p ++ tail`. -/
def RangeRec.apply (r : RangeRec) (x : List Nat) : List Nat :=
  r.q ++ x.drop r.p.length

/-- All exact atomic `RangeRec` rules for `X_e` (5 rules) and `X_e⁻¹` (5 inverse rules). -/
def atomicRangeRec : Letter → List Nat → RangeRec
  | .pos e, 0 :: [] =>
      { p := [0], lo := .fin (e + 1), hi := .inf, q := [e, 0] }
  | .pos e, 0 :: c :: _ =>
      if c < e then { p := [0], lo := .fin 0, hi := .fin (e - 1), q := [] }
      else if c = e then { p := [0, e], lo := .fin 0, hi := .fin e, q := [e, 0] }
      else { p := [0], lo := .fin (e + 1), hi := .inf, q := [e, 0] }
  | .pos e, (h + 1) :: _ =>
      if e < h + 1 then { p := [], lo := .fin (e + 1), hi := .inf, q := [] }
      else { p := [], lo := .fin 1, hi := .fin e, q := [e] }
  | .pos _, [] =>
      { p := [], lo := .fin 0, hi := .inf, q := [] }
  | .neg e, 0 :: _ =>
      { p := [], lo := .fin 0, hi := .fin (e - 1), q := [0] }
  | .neg e, (h + 1) :: rest =>
      if e < h + 1 then { p := [], lo := .fin (e + 1), hi := .inf, q := [] }
      else if h + 1 < e then { p := [], lo := .fin 0, hi := .fin (e - 1), q := [0] }
      else
        match rest with
        | 0 :: [] => { p := [e, 0], lo := .fin (e + 1), hi := .inf, q := [0] }
        | 0 :: c :: _ =>
            if e < c then { p := [e, 0], lo := .fin (e + 1), hi := .inf, q := [0] }
            else { p := [e, 0], lo := .fin 0, hi := .fin e, q := [0, e] }
        | _ :: _ => { p := [e], lo := .fin 1, hi := .fin e, q := [] }
        | [] => { p := [], lo := .fin 0, hi := .inf, q := [] }
  | .neg _, [] =>
      { p := [], lo := .fin 0, hi := .inf, q := [] }

/-- Soundness of `atomicRangeRec`: on every valid stack, the emitted atomic record
    matches `x` AND its `.apply` equals `actLetter a x`. -/
theorem atomicRangeRec_sound {a : Letter} (ha : a.isValid) {x : List Nat} (hv : ValidStack x) :
    (atomicRangeRec a x).matchesStack x ∧ (atomicRangeRec a x).apply x = actLetter a x := by
  cases a with
  | pos e =>
      change 0 < e at ha
      cases hv with
      | zero_end =>
          constructor
          · exact ⟨[], rfl, rfl, rfl⟩
          · rfl
      | @cons_zero t hvt =>
          cases hvt with
          | zero_end =>
              simp only [atomicRangeRec, ha, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply,
                actLetter, actPos]
              constructor
              · refine ⟨[0], rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
              · rfl
          | @cons_zero u _ =>
              simp only [atomicRangeRec, ha, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply,
                actLetter, actPos]
              constructor
              · refine ⟨0 :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
              · rfl
          | @cons_pos_zero c u _ =>
              simp only [atomicRangeRec, actLetter, actPos]
              by_cases h1 : c + 1 < e
              · simp only [h1, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                constructor
                · refine ⟨(c + 1) :: 0 :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
                · rfl
              · by_cases h2 : c + 1 = e
                · have hne : ¬ e < e := Nat.lt_irrefl e
                  simp only [h2, hne, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                  constructor
                  · refine ⟨0 :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe]
                  · rfl
                · simp only [h1, h2, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                  constructor
                  · refine ⟨(c + 1) :: 0 :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
                  · rfl
          | @cons_pos_pos c k u hkc _ =>
              simp only [atomicRangeRec, actLetter, actPos]
              by_cases h1 : c + 1 < e
              · simp only [h1, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                constructor
                · refine ⟨(c + 1) :: (k + 1) :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
                · rfl
              · by_cases h2 : c + 1 = e
                · have hne : ¬ e < e := Nat.lt_irrefl e
                  simp only [h2, hne, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                  constructor
                  · refine ⟨(k + 1) :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
                  · rfl
                · simp only [h1, h2, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                  constructor
                  · refine ⟨(c + 1) :: (k + 1) :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
                  · rfl
      | @cons_pos_zero h u _ =>
          simp only [atomicRangeRec, actLetter, actPos]
          by_cases h1 : e < h + 1
          · simp only [h1, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
            constructor
            · refine ⟨(h + 1) :: 0 :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
            · rfl
          · simp only [h1, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
            constructor
            · refine ⟨(h + 1) :: 0 :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
            · rfl
      | @cons_pos_pos h k u _ _ =>
          simp only [atomicRangeRec, actLetter, actPos]
          by_cases h1 : e < h + 1
          · simp only [h1, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
            constructor
            · refine ⟨(h + 1) :: (k + 1) :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
            · rfl
          · simp only [h1, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
            constructor
            · refine ⟨(h + 1) :: (k + 1) :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
            · rfl
  | neg e =>
      change 0 < e at ha
      cases hv with
      | zero_end =>
          simp only [atomicRangeRec, RangeRec.matchesStack, RangeRec.apply, actLetter, actNeg]
          constructor
          · refine ⟨[0], rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
          · rfl
      | @cons_zero t _ =>
          simp only [atomicRangeRec, RangeRec.matchesStack, RangeRec.apply, actLetter, actNeg]
          constructor
          · refine ⟨0 :: t, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
          · rfl
      | @cons_pos_zero h u hvu =>
          simp only [atomicRangeRec, actLetter, actNeg]
          by_cases h1 : e < h + 1
          · simp only [h1, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
            constructor
            · refine ⟨(h + 1) :: 0 :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
            · rfl
          · by_cases h2 : h + 1 < e
            · simp only [h1, h2, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
              constructor
              · refine ⟨(h + 1) :: 0 :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
              · rfl
            · have heq : h + 1 = e := by omega
              simp only [h1, h2, ↓reduceIte]
              cases hvu with
              | zero_end =>
                  simp only [RangeRec.matchesStack, RangeRec.apply]
                  constructor
                  · refine ⟨[], by simp [heq], rfl, rfl⟩
                  · rfl
              | @cons_zero v hvv =>
                  cases hvv with
                  | zero_end =>
                      have h0 : ¬ e < 0 := by omega
                      simp only [h0, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                      constructor
                      · refine ⟨[0], by simp [heq], ?_, ?_⟩ <;> simp [headInf, symLe]
                      · rfl
                  | @cons_zero w _ =>
                      have h0 : ¬ e < 0 := by omega
                      simp only [h0, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                      constructor
                      · refine ⟨0 :: w, by simp [heq], ?_, ?_⟩ <;> simp [headInf, symLe]
                      · rfl
                  | @cons_pos_zero c w _ =>
                      by_cases hc : e < c + 1
                      · simp only [hc, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                        constructor
                        · refine ⟨(c + 1) :: 0 :: w, by simp [heq], ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
                        · rfl
                      · simp only [hc, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                        constructor
                        · refine ⟨(c + 1) :: 0 :: w, by simp [heq], ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
                        · rfl
                  | @cons_pos_pos c k w _ _ =>
                      by_cases hc : e < c + 1
                      · simp only [hc, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                        constructor
                        · refine ⟨(c + 1) :: (k + 1) :: w, by simp [heq], ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
                        · rfl
                      · simp only [hc, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
                        constructor
                        · refine ⟨(c + 1) :: (k + 1) :: w, by simp [heq], ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
                        · rfl
      | @cons_pos_pos h k u hkh _ =>
          simp only [atomicRangeRec, actLetter, actNeg]
          by_cases h1 : e < h + 1
          · simp only [h1, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
            constructor
            · refine ⟨(h + 1) :: (k + 1) :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
            · rfl
          · by_cases h2 : h + 1 < e
            · simp only [h1, h2, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
              constructor
              · refine ⟨(h + 1) :: (k + 1) :: u, rfl, ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
              · rfl
            · have heq : h + 1 = e := by omega
              simp only [h1, h2, ↓reduceIte, RangeRec.matchesStack, RangeRec.apply]
              constructor
              · refine ⟨(k + 1) :: u, by simp [heq], ?_, ?_⟩ <;> simp [headInf, symLe] <;> omega
              · rfl

/-- Interval intersection max/min on `SymInf`. -/
def symMax : SymInf → SymInf → SymInf
  | .inf, _ => .inf
  | _, .inf => .inf
  | .fin a, .fin b => .fin (max a b)

def symMin : SymInf → SymInf → SymInf
  | .inf, x => x
  | x, .inf => x
  | .fin a, .fin b => .fin (min a b)

/-- Composition of two consecutive `RangeRec`s `(p₁, I₁, q₁)` and `(p₂, I₂, q₂)`. -/
def composeRec (r1 r2 : RangeRec) : RangeRec :=
  if r1.q.length = r2.p.length then
    { p := r1.p, lo := symMax r1.lo r2.lo, hi := symMin r1.hi r2.hi, q := r2.q }
  else if r2.p.length < r1.q.length then
    { p := r1.p, lo := r1.lo, hi := r1.hi, q := r2.q ++ r1.q.drop r2.p.length }
  else
    { p := r1.p ++ r2.p.drop r1.q.length, lo := r2.lo, hi := r2.hi, q := r2.q }

def idRec : RangeRec := { p := [], lo := .fin 0, hi := .inf, q := [] }

/-- Full list of atomic `RangeRec`s produced along executing word `w` from stack `x`. -/
def traceAtomicRecs : List Letter → List Nat → List RangeRec
  | [], _ => []
  | a :: ws, x => atomicRangeRec a x :: traceAtomicRecs ws (actLetter a x)

/-- Composed `RangeRec` for executing word `w` from stack `x`. -/
def foldRecs : List RangeRec → RangeRec
  | [] => idRec
  | [r] => r
  | r :: rs => composeRec r (foldRecs rs)

def execRangeRec (w : List Letter) (x : List Nat) : RangeRec :=
  foldRecs (traceAtomicRecs w x)

theorem traceAtomicRecs_append (u v : List Letter) (x : List Nat) :
    traceAtomicRecs (u ++ v) x = traceAtomicRecs u x ++ traceAtomicRecs v (evalWord u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a us ih =>
      simp only [List.cons_append, traceAtomicRecs, evalWord]
      rw [ih (actLetter a x)]

/-! ### PR Labels (`P` / `R` / `none`), `J = countR`, and `V = countRP` -/

inductive PRLabel where
  | none
  | P
  | R
  deriving DecidableEq, Repr

/-- Exact `Turns.md` labeling:
    - `X_e⁻¹` with input stack top `= e` → `R`
    - `X_e` with output stack top `= e` → `P`
    - otherwise → `none`. -/
def stepLabel : Letter → List Nat → PRLabel
  | .neg e, x => if x.headD 0 = e then .R else .none
  | .pos e, x => if (actPos e x).headD 0 = e then .P else .none

def traceLabels : List Letter → List Nat → List PRLabel
  | [], _ => []
  | a :: ws, x => stepLabel a x :: traceLabels ws (actLetter a x)

theorem traceLabels_append (u v : List Letter) (x : List Nat) :
    traceLabels (u ++ v) x = traceLabels u x ++ traceLabels v (evalWord u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a us ih =>
      simp only [List.cons_append, traceLabels, evalWord]
      rw [ih (actLetter a x)]

theorem traceLabels_length (w : List Letter) (x : List Nat) :
    (traceLabels w x).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a ws ih => simp only [traceLabels, List.length_cons, ih]

/-- Delete all `.none` labels before counting adjacent `RP` pairs (`Turns.md`). -/
def stripNone : List PRLabel → List PRLabel
  | [] => []
  | .none :: rest => stripNone rest
  | .P :: rest => .P :: stripNone rest
  | .R :: rest => .R :: stripNone rest

def NoNone : List PRLabel → Prop
  | [] => True
  | .none :: _ => False
  | .P :: rest => NoNone rest
  | .R :: rest => NoNone rest

theorem stripNone_noNone (ls : List PRLabel) : NoNone (stripNone ls) := by
  induction ls with
  | nil => trivial
  | cons l ls ih => cases l <;> exact ih

theorem stripNone_append (a b : List PRLabel) :
    stripNone (a ++ b) = stripNone a ++ stripNone b := by
  induction a with
  | nil => rfl
  | cons l ls ih =>
      cases l <;> simp only [List.cons_append, stripNone, ih]

/-- Count adjacent `[.R, .P]` pairs in a stripped label list. -/
def countRPStripped : List PRLabel → Nat
  | [] => 0
  | [_] => 0
  | .R :: .P :: rest => 1 + countRPStripped (.P :: rest)
  | _ :: b :: rest => countRPStripped (b :: rest)

def countRP (ls : List PRLabel) : Nat :=
  countRPStripped (stripNone ls)

def countR : List PRLabel → Nat
  | [] => 0
  | .R :: rest => 1 + countR rest
  | _ :: rest => countR rest

def countP : List PRLabel → Nat
  | [] => 0
  | .P :: rest => 1 + countP rest
  | _ :: rest => countP rest

theorem countR_append (a b : List PRLabel) : countR (a ++ b) = countR a + countR b := by
  induction a with
  | nil => simp [countR]
  | cons l ls ih => cases l <;> simp [countR, ih] <;> omega

theorem countP_append (a b : List PRLabel) : countP (a ++ b) = countP a + countP b := by
  induction a with
  | nil => simp [countP]
  | cons l ls ih => cases l <;> simp [countP, ih] <;> omega

theorem countR_stripNone (ls : List PRLabel) : countR (stripNone ls) = countR ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => cases l <;> simp [stripNone, countR, ih]

theorem countP_stripNone (ls : List PRLabel) : countP (stripNone ls) = countP ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => cases l <;> simp [stripNone, countP, ih]

theorem countRPStripped_le_countR : ∀ ls : List PRLabel, countRPStripped ls ≤ countR ls
  | [] => Nat.le_refl 0
  | [_] => by simp [countRPStripped]
  | .R :: .P :: rest => by
      have ih := countRPStripped_le_countR (.P :: rest)
      simp only [countRPStripped, countR] at ih ⊢
      omega
  | .R :: .R :: rest => by
      have ih := countRPStripped_le_countR (.R :: rest)
      simp only [countRPStripped, countR] at ih ⊢
      omega
  | .R :: .none :: rest => by
      have ih := countRPStripped_le_countR (.none :: rest)
      simp only [countRPStripped, countR] at ih ⊢
      omega
  | .P :: b :: rest => by
      have ih := countRPStripped_le_countR (b :: rest)
      simp only [countRPStripped, countR] at ih ⊢
      exact ih
  | .none :: b :: rest => by
      have ih := countRPStripped_le_countR (b :: rest)
      simp only [countRPStripped, countR] at ih ⊢
      exact ih

/-- `V ≤ J` (`Turns.md`). -/
theorem countRP_le_countR (ls : List PRLabel) : countRP ls ≤ countR ls := by
  unfold countRP
  rw [← countR_stripNone ls]
  exact countRPStripped_le_countR (stripNone ls)

/-- Superadditivity of `countRPStripped` across concatenation. -/
theorem countRPStripped_append_ge (a b : List PRLabel) :
    countRPStripped a + countRPStripped b ≤ countRPStripped (a ++ b) := by
  induction a with
  | nil => simp [countRPStripped]
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases b with
          | nil => simp [countRPStripped]
          | cons y ys =>
              cases x <;> cases y <;> simp [countRPStripped] <;> omega
      | cons x2 xs2 =>
          cases x <;> cases x2 <;> simp only [List.cons_append, countRPStripped] at ih ⊢ <;> omega

theorem countRP_append_ge (a b : List PRLabel) :
    countRP a + countRP b ≤ countRP (a ++ b) := by
  unfold countRP
  rw [stripNone_append]
  exact countRPStripped_append_ge (stripNone a) (stripNone b)

/-- Disjoint-span superadditivity: summing `countRP` over disjoint blocks `≤ countRP` of full trace. -/
theorem sum_countRP_disjoint_le (blocks : List (List PRLabel)) :
    (blocks.map countRP).sum ≤ countRP blocks.flatten := by
  induction blocks with
  | nil => simp [countRP, stripNone, countRPStripped]
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons]
      have h1 := countRP_append_ge b bs.flatten
      omega

/-- Number of disjoint blocks containing at least one `RP` pair is `≤ countRP` of full trace. -/
theorem rp_hitting_blocks_le_total (blocks : List (List PRLabel)) :
    (blocks.filter (fun b => decide (0 < countRP b))).length ≤ countRP blocks.flatten := by
  have h1 : (blocks.filter (fun b => decide (0 < countRP b))).length ≤ (blocks.map countRP).sum := by
    induction blocks with
    | nil => simp
    | cons b bs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hp : 0 < countRP b
        · simp only [hp, decide_true, ↓reduceIte, List.length_cons]; omega
        · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  exact Nat.le_trans h1 (sum_countRP_disjoint_le blocks)

/-- If a `NoNone` list starts with `.R` and has `countRPStripped = 0`, it contains NO `.P`. -/
theorem noNone_starts_R_no_RP_implies_no_P :
    ∀ rest : List PRLabel, NoNone rest → countRPStripped (.R :: rest) = 0 → countP rest = 0
  | [], _, _ => rfl
  | .none :: _, hnn, _ => False.elim hnn
  | .P :: _, _, h => by simp [countRPStripped] at h
  | .R :: r, hnn, h => by
      simp only [countRPStripped] at h
      simp only [countP]
      exact noNone_starts_R_no_RP_implies_no_P r hnn h

/-- Position of the first `.R` in a label list (or `ls.length` if no `.R`). -/
def firstRPos : List PRLabel → Nat
  | [] => 0
  | .R :: _ => 0
  | .P :: rest => firstRPos rest + 1
  | .none :: rest => firstRPos rest + 1

/-- Prefix strictly before `firstRPos` contains NO `.R`. -/
theorem countR_take_firstRPos : ∀ ls : List PRLabel, countR (ls.take (firstRPos ls)) = 0
  | [] => rfl
  | .R :: _ => rfl
  | .P :: rest => by
      simp only [firstRPos, List.take_succ_cons, countR]
      exact countR_take_firstRPos rest
  | .none :: rest => by
      simp only [firstRPos, List.take_succ_cons, countR]
      exact countR_take_firstRPos rest

/-- `P* R*` Split Lemma: if `countRP ls = 0`, then the suffix from `firstRPos ls` contains NO `.P`. -/
theorem countP_drop_firstRPos : ∀ ls : List PRLabel,
    countRP ls = 0 → countP (ls.drop (firstRPos ls)) = 0
  | [], _ => rfl
  | .R :: rest, hrp => by
      simp only [firstRPos, List.drop_zero, countP]
      have h1 : countRPStripped (.R :: stripNone rest) = 0 := hrp
      have h2 := noNone_starts_R_no_RP_implies_no_P (stripNone rest) (stripNone_noNone rest) h1
      rw [countP_stripNone] at h2
      exact h2
  | .P :: rest, hrp => by
      simp only [firstRPos, List.drop_succ_cons]
      have hle : countRP [.P] + countRP rest ≤ countRP ([.P] ++ rest) := countRP_append_ge [.P] rest
      have hrp' : countRP rest = 0 := by
        simp only [List.singleton_append] at hle
        omega
      exact countP_drop_firstRPos rest hrp'
  | .none :: rest, hrp => by
      simp only [firstRPos, List.drop_succ_cons]
      exact countP_drop_firstRPos rest hrp

/-! ### Left-Forward Determinism Lemma (No `R` ⇒ `H(x)` Uniquely Determines Every Step) -/

def isRFromHead : Letter → HeadState → Bool
  | .pos _, _ => false
  | .neg e, (0, .fin v) => decide (v = e)
  | .neg _, _ => false

def fwdAtomicRec : Letter → HeadState → RangeRec
  | .pos e, (0, .fin v) =>
      if e < v then { p := [], lo := .fin (e + 1), hi := .inf, q := [] }
      else { p := [], lo := .fin 1, hi := .fin e, q := [e] }
  | .pos e, (1, .fin v) =>
      if v < e then { p := [0], lo := .fin 0, hi := .fin (e - 1), q := [] }
      else if v = e then { p := [0, e], lo := .fin 0, hi := .fin e, q := [e, 0] }
      else { p := [0], lo := .fin (e + 1), hi := .inf, q := [e, 0] }
  | .pos e, (1, .inf) =>
      { p := [0], lo := .fin (e + 1), hi := .inf, q := [e, 0] }
  | .pos e, (_ + 2, _) =>
      { p := [0], lo := .fin 0, hi := .fin (e - 1), q := [] }
  | .pos _, (0, .inf) => idRec
  | .neg e, (0, .fin v) =>
      if e < v then { p := [], lo := .fin (e + 1), hi := .inf, q := [] }
      else { p := [], lo := .fin 0, hi := .fin (e - 1), q := [0] }
  | .neg e, (_ + 1, _) =>
      { p := [], lo := .fin 0, hi := .fin (e - 1), q := [0] }
  | .neg _, (0, .inf) => idRec

def fwdNextHead : Letter → HeadState → HeadState
  | .pos e, (0, .fin v) => if e < v then (0, .fin v) else (0, .fin e)
  | .pos e, (1, .fin v) => if v < e then (0, .fin v) else (0, .fin e)
  | .pos e, (1, .inf) => (0, .fin e)
  | .pos _, (c + 2, f) => (c + 1, f)
  | .pos _, (0, .inf) => (0, .inf)
  | .neg e, (0, .fin v) => if e < v then (0, .fin v) else (1, .fin v)
  | .neg _, (c + 1, f) => (c + 2, f)
  | .neg _, (0, .inf) => (0, .inf)

/-- Single-step Left-Forward Determinism on concrete `ValidStack`. -/
theorem left_forward_step_exact {a : Letter} (ha : a.isValid) {x : List Nat} (hv : ValidStack x) :
    (stepLabel a x = .R ↔ isRFromHead a (headState x) = true) ∧
    (stepLabel a x ≠ .R →
      atomicRangeRec a x = fwdAtomicRec a (headState x) ∧
      headState (actLetter a x) = fwdNextHead a (headState x)) := by
  cases a with
  | pos e =>
      change 0 < e at ha
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      have hneR : stepLabel (.pos (m + 1)) x ≠ .R := by
        simp only [stepLabel]; split <;> intro h <;> cases h
      constructor
      · simp only [isRFromHead, Bool.false_eq_true, iff_false]
        exact hneR
      · intro _
        cases hv with
        | zero_end =>
            constructor <;> rfl
        | @cons_zero t hvt =>
            cases hvt with
            | zero_end =>
                constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                  actLetter, actPos, fwdNextHead, Nat.zero_lt_succ, ↓reduceIte]
            | @cons_zero u _ =>
                constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                  actLetter, actPos, fwdNextHead, Nat.zero_lt_succ, ↓reduceIte]
            | @cons_pos_zero c u _ =>
                by_cases h1 : c + 1 < m + 1
                · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                    actLetter, actPos, fwdNextHead, h1, ↓reduceIte]
                · by_cases h2 : c + 1 = m + 1
                  · have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
                    constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                      actLetter, actPos, fwdNextHead, h2, hnm, ↓reduceIte]
                  · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                      actLetter, actPos, fwdNextHead, h1, h2, ↓reduceIte]
            | @cons_pos_pos c k u _ _ =>
                by_cases h1 : c + 1 < m + 1
                · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                    actLetter, actPos, fwdNextHead, h1, ↓reduceIte]
                · by_cases h2 : c + 1 = m + 1
                  · have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
                    constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                      actLetter, actPos, fwdNextHead, h2, hnm, ↓reduceIte]
                  · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                      actLetter, actPos, fwdNextHead, h1, h2, ↓reduceIte]
        | @cons_pos_zero h u _ =>
            by_cases h1 : m + 1 < h + 1
            · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                actLetter, actPos, fwdNextHead, h1, ↓reduceIte]
            · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                actLetter, actPos, fwdNextHead, h1, ↓reduceIte]
        | @cons_pos_pos h k u _ _ =>
            by_cases h1 : m + 1 < h + 1
            · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                actLetter, actPos, fwdNextHead, h1, ↓reduceIte]
            · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                actLetter, actPos, fwdNextHead, h1, ↓reduceIte]
  | neg e =>
      change 0 < e at ha
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      cases hv with
      | zero_end =>
          constructor
          · simp [stepLabel, isRFromHead, headState, leadingZeros, firstPos]
          · intro _
            constructor <;> rfl
      | @cons_zero t _ =>
          constructor
          · simp [stepLabel, isRFromHead, headState, leadingZeros, firstPos]
          · intro _
            constructor <;> rfl
      | @cons_pos_zero h u _ =>
          constructor
          · simp [stepLabel, isRFromHead, headState, leadingZeros, firstPos]
          · intro hne
            have hne' : h + 1 ≠ m + 1 := by
              intro heq; apply hne; simp [stepLabel, heq]
            by_cases h1 : m + 1 < h + 1
            · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                actLetter, actNeg, fwdNextHead, h1, ↓reduceIte]
            · have h2 : h + 1 < m + 1 := by omega
              constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                actLetter, actNeg, fwdNextHead, h1, h2, ↓reduceIte]
      | @cons_pos_pos h k u _ _ =>
          constructor
          · simp [stepLabel, isRFromHead, headState, leadingZeros, firstPos]
          · intro hne
            have hne' : h + 1 ≠ m + 1 := by
              intro heq; apply hne; simp [stepLabel, heq]
            by_cases h1 : m + 1 < h + 1
            · constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                actLetter, actNeg, fwdNextHead, h1, ↓reduceIte]
            · have h2 : h + 1 < m + 1 := by omega
              constructor <;> simp only [atomicRangeRec, fwdAtomicRec, headState, leadingZeros, firstPos,
                actLetter, actNeg, fwdNextHead, h1, h2, ↓reduceIte]

def predictFirstR : List Letter → HeadState → Nat
  | [], _ => 0
  | a :: ws, h => if isRFromHead a h then 0 else predictFirstR ws (fwdNextHead a h) + 1

def fwdTraceRecs : List Letter → HeadState → List RangeRec
  | [], _ => []
  | a :: ws, h => fwdAtomicRec a h :: fwdTraceRecs ws (fwdNextHead a h)

def fwdEvalHead : List Letter → HeadState → HeadState
  | [], h => h
  | a :: ws, h => fwdEvalHead ws (fwdNextHead a h)

/-- Split position `firstRPos` is uniquely determined by `(w, headState x)`. -/
theorem firstRPos_eq_predictFirstR {w : List Letter} (hw : ValidWord w)
    {x : List Nat} (hv : ValidStack x) :
    firstRPos (traceLabels w x) = predictFirstR w (headState x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a ws ih =>
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have hstep := left_forward_step_exact ha hv
      simp only [traceLabels, predictFirstR]
      cases hlbl : stepLabel a x with
      | R =>
          have his : isRFromHead a (headState x) = true := hstep.1.mp hlbl
          simp only [firstRPos, his, ↓reduceIte]
      | P =>
          have hne : stepLabel a x ≠ .R := by rw [hlbl]; intro h; cases h
          have his : isRFromHead a (headState x) = false := by
            cases hb : isRFromHead a (headState x)
            · rfl
            · exact False.elim (hne (hstep.1.mpr hb))
          have hnx := (hstep.2 hne).2
          simp only [firstRPos, his, Bool.false_eq_true, ↓reduceIte]
          rw [ih hws (actLetter_valid ha hv), hnx]
      | none =>
          have hne : stepLabel a x ≠ .R := by rw [hlbl]; intro h; cases h
          have his : isRFromHead a (headState x) = false := by
            cases hb : isRFromHead a (headState x)
            · rfl
            · exact False.elim (hne (hstep.1.mpr hb))
          have hnx := (hstep.2 hne).2
          simp only [firstRPos, his, Bool.false_eq_true, ↓reduceIte]
          rw [ih hws (actLetter_valid ha hv), hnx]

/-- **Left-Forward Determinism Lemma**:
    On any `R`-free execution of `w` from `ValidStack x`, the full list of atomic `RangeRec`s
    AND the output `headState` are uniquely determined by `(w, headState x)`. -/
theorem left_forward_determinism {w : List Letter} (hw : ValidWord w)
    {x : List Nat} (hv : ValidStack x) (hnoR : countR (traceLabels w x) = 0) :
    traceAtomicRecs w x = fwdTraceRecs w (headState x) ∧
    headState (evalWord w x) = fwdEvalHead w (headState x) := by
  induction w generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons a ws ih =>
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have hne : stepLabel a x ≠ .R := by
        intro hR
        simp only [traceLabels, hR, countR] at hnoR
        omega
      have hnoR_ws : countR (traceLabels ws (actLetter a x)) = 0 := by
        simp only [traceLabels] at hnoR
        cases hlbl : stepLabel a x
        · simp only [hlbl, countR] at hnoR; exact hnoR
        · simp only [hlbl, countR] at hnoR; exact hnoR
        · exact False.elim (hne hlbl)
      have hstep := (left_forward_step_exact ha hv).2 hne
      have ihres := ih hws (actLetter_valid ha hv) hnoR_ws
      constructor
      · simp only [traceAtomicRecs, fwdTraceRecs, hstep.1, ← hstep.2, ihres.1]
      · simp only [evalWord, fwdEvalHead, ← hstep.2, ihres.2]

/-! ### Right-Backward Determinism Lemma (No `P` ⇒ `H(y)` Uniquely Determines Every Step) -/

def isPFromHead : Letter → HeadState → Bool
  | .neg _, _ => false
  | .pos e, (0, .fin v) => decide (v = e)
  | .pos _, _ => false

/-- Backward recovery of the FORWARD atomic `RangeRec` from OUTPUT `H(y)` (`Turns.md` table). -/
def bwdAtomicRec : Letter → HeadState → RangeRec
  | .pos e, (0, .fin v) =>
      if e < v then { p := [], lo := .fin (e + 1), hi := .inf, q := [] }
      else { p := [0], lo := .fin 0, hi := .fin (e - 1), q := [] }
  | .pos e, (_ + 1, _) =>
      { p := [0], lo := .fin 0, hi := .fin (e - 1), q := [] }
  | .pos _, (0, .inf) => idRec
  | .neg e, (0, .fin v) =>
      if e < v then { p := [], lo := .fin (e + 1), hi := .inf, q := [] }
      else { p := [e], lo := .fin 1, hi := .fin e, q := [] }
  | .neg e, (1, .fin v) =>
      if v < e then { p := [], lo := .fin 0, hi := .fin (e - 1), q := [0] }
      else if v = e then { p := [e, 0], lo := .fin 0, hi := .fin e, q := [0, e] }
      else { p := [e, 0], lo := .fin (e + 1), hi := .inf, q := [0] }
  | .neg e, (1, .inf) =>
      { p := [e, 0], lo := .fin (e + 1), hi := .inf, q := [0] }
  | .neg e, (_ + 2, _) =>
      { p := [], lo := .fin 0, hi := .fin (e - 1), q := [0] }
  | .neg _, (0, .inf) => idRec

/-- Backward recovery of input `H(x)` from output `H(y)` (`Turns.md` table). -/
def bwdPrevHead : Letter → HeadState → HeadState
  | .pos e, (0, .fin v) => if e < v then (0, .fin v) else (1, .fin v)
  | .pos _, (c + 1, f) => (c + 2, f)
  | .pos _, (0, .inf) => (0, .inf)
  | .neg e, (0, .fin v) => if e < v then (0, .fin v) else (0, .fin e)
  | .neg e, (1, .fin v) => if v < e then (0, .fin v) else (0, .fin e)
  | .neg e, (1, .inf) => (0, .fin e)
  | .neg _, (c + 2, f) => (c + 1, f)
  | .neg _, (0, .inf) => (0, .inf)

/-- Single-step Right-Backward Determinism on concrete `ValidStack` (machine-checks every
    row of the `Turns.md` backward-inference table!). -/
theorem right_backward_step_exact {a : Letter} (ha : a.isValid) {x : List Nat} (hv : ValidStack x) :
    (stepLabel a x = .P ↔ isPFromHead a (headState (actLetter a x)) = true) ∧
    (stepLabel a x ≠ .P →
      atomicRangeRec a x = bwdAtomicRec a (headState (actLetter a x)) ∧
      headState x = bwdPrevHead a (headState (actLetter a x))) := by
  cases a with
  | pos e =>
      change 0 < e at ha
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      cases hv with
      | zero_end =>
          constructor
          · simp [stepLabel, isPFromHead, headState, actLetter, actPos, leadingZeros, firstPos]
          · intro hne
            exact False.elim (hne (by simp [stepLabel, actPos]))
      | @cons_zero t hvt =>
          cases hvt with
          | zero_end =>
              constructor
              · simp [stepLabel, isPFromHead, headState, actLetter, actPos, leadingZeros, firstPos]
              · intro _
                constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actPos,
                  leadingZeros, firstPos, bwdPrevHead, Nat.zero_lt_succ, ↓reduceIte]
          | @cons_zero u _ =>
              constructor
              · simp [stepLabel, isPFromHead, headState, actLetter, actPos, leadingZeros, firstPos]
              · intro _
                constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actPos,
                  leadingZeros, firstPos, bwdPrevHead, Nat.zero_lt_succ, ↓reduceIte]
          | @cons_pos_zero c u _ =>
              by_cases h1 : c + 1 < m + 1
              · have hne : c + 1 ≠ m + 1 := by omega
                have hgt : ¬ m + 1 < c + 1 := by omega
                constructor
                · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, leadingZeros, firstPos,
                    h1, hne, ↓reduceIte, List.headD_cons, decide_false]
                  constructor <;> intro h <;> cases h
                · intro _
                  constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actPos,
                    leadingZeros, firstPos, bwdPrevHead, h1, hgt, ↓reduceIte]
              · by_cases h2 : c + 1 = m + 1
                · have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
                  constructor
                  · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, leadingZeros, firstPos,
                      h2, hnm, ↓reduceIte, List.headD_cons, decide_true]
                  · intro hne
                    exact False.elim (hne (by simp only [stepLabel, actPos, h2, hnm, ↓reduceIte, List.headD_cons]))
                · constructor
                  · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, h1, h2, ↓reduceIte,
                      List.headD_cons, leadingZeros, firstPos, decide_true]
                  · intro hne
                    exact False.elim (hne (by simp only [stepLabel, actPos, h1, h2, ↓reduceIte, List.headD_cons]))
          | @cons_pos_pos c k u _ _ =>
              by_cases h1 : c + 1 < m + 1
              · have hne : c + 1 ≠ m + 1 := by omega
                have hgt : ¬ m + 1 < c + 1 := by omega
                constructor
                · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, leadingZeros, firstPos,
                    h1, hne, ↓reduceIte, List.headD_cons, decide_false]
                  constructor <;> intro h <;> cases h
                · intro _
                  constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actPos,
                    leadingZeros, firstPos, bwdPrevHead, h1, hgt, ↓reduceIte]
              · by_cases h2 : c + 1 = m + 1
                · have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
                  constructor
                  · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, leadingZeros, firstPos,
                      h2, hnm, ↓reduceIte, List.headD_cons, decide_true]
                  · intro hne
                    exact False.elim (hne (by simp only [stepLabel, actPos, h2, hnm, ↓reduceIte, List.headD_cons]))
                · constructor
                  · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, h1, h2, ↓reduceIte,
                      List.headD_cons, leadingZeros, firstPos, decide_true]
                  · intro hne
                    exact False.elim (hne (by simp only [stepLabel, actPos, h1, h2, ↓reduceIte, List.headD_cons]))
      | @cons_pos_zero h u _ =>
          by_cases h1 : m + 1 < h + 1
          · have hne : h + 1 ≠ m + 1 := by omega
            constructor
            · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, leadingZeros, firstPos,
                h1, hne, ↓reduceIte, List.headD_cons, decide_false]
              constructor <;> intro h <;> cases h
            · intro _
              constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actPos,
                leadingZeros, firstPos, bwdPrevHead, h1, ↓reduceIte]
          · constructor
            · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, h1, ↓reduceIte,
                List.headD_cons, leadingZeros, firstPos, decide_true]
            · intro hne
              exact False.elim (hne (by simp only [stepLabel, actPos, h1, ↓reduceIte, List.headD_cons]))
      | @cons_pos_pos h k u _ _ =>
          by_cases h1 : m + 1 < h + 1
          · have hne : h + 1 ≠ m + 1 := by omega
            constructor
            · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, leadingZeros, firstPos,
                h1, hne, ↓reduceIte, List.headD_cons, decide_false]
              constructor <;> intro h <;> cases h
            · intro _
              constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actPos,
                leadingZeros, firstPos, bwdPrevHead, h1, ↓reduceIte]
          · constructor
            · simp only [stepLabel, isPFromHead, headState, actLetter, actPos, h1, ↓reduceIte,
                List.headD_cons, leadingZeros, firstPos, decide_true]
            · intro hne
              exact False.elim (hne (by simp only [stepLabel, actPos, h1, ↓reduceIte, List.headD_cons]))
  | neg e =>
      change 0 < e at ha
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      have hneP : stepLabel (.neg (m + 1)) x ≠ .P := by
        simp only [stepLabel]; split <;> intro h <;> cases h
      constructor
      · simp only [isPFromHead, Bool.false_eq_true, iff_false]
        exact hneP
      · intro _
        cases hv with
        | zero_end =>
            constructor <;> rfl
        | @cons_zero t _ =>
            constructor <;> rfl
        | @cons_pos_zero h u hvu =>
            by_cases h1 : m + 1 < h + 1
            · constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                leadingZeros, firstPos, bwdPrevHead, h1, ↓reduceIte]
            · by_cases h2 : h + 1 < m + 1
              · constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                  leadingZeros, firstPos, bwdPrevHead, h1, h2, ↓reduceIte]
              · have heq : h = m := by omega
                subst h
                have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
                cases hvu with
                | zero_end =>
                    constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                      leadingZeros, firstPos, bwdPrevHead, hnm, ↓reduceIte]
                | @cons_zero v hvv =>
                    cases hvv with
                    | zero_end =>
                        have h0 : ¬ m + 1 < 0 := by omega
                        constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                          leadingZeros, firstPos, bwdPrevHead, h0, hnm, ↓reduceIte]
                    | @cons_zero w _ =>
                        have h0 : ¬ m + 1 < 0 := by omega
                        constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                          leadingZeros, firstPos, bwdPrevHead, h0, hnm, ↓reduceIte]
                    | @cons_pos_zero c w _ =>
                        by_cases hc : m + 1 < c + 1
                        · have hnc : ¬ c + 1 < m + 1 := by omega
                          have hne : c + 1 ≠ m + 1 := by omega
                          constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                            leadingZeros, firstPos, bwdPrevHead, hnm, hc, hnc, hne, ↓reduceIte]
                        · constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                            leadingZeros, firstPos, bwdPrevHead, hnm, hc, ↓reduceIte]
                    | @cons_pos_pos c k w _ _ =>
                        by_cases hc : m + 1 < c + 1
                        · have hnc : ¬ c + 1 < m + 1 := by omega
                          have hne : c + 1 ≠ m + 1 := by omega
                          constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                            leadingZeros, firstPos, bwdPrevHead, hnm, hc, hnc, hne, ↓reduceIte]
                        · constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                            leadingZeros, firstPos, bwdPrevHead, hnm, hc, ↓reduceIte]
        | @cons_pos_pos h k u hkh _ =>
            by_cases h1 : m + 1 < h + 1
            · constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                leadingZeros, firstPos, bwdPrevHead, h1, ↓reduceIte]
            · by_cases h2 : h + 1 < m + 1
              · constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                  leadingZeros, firstPos, bwdPrevHead, h1, h2, ↓reduceIte]
              · have heq : h = m := by omega
                subst h
                have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
                have hnk : ¬ m + 1 < k + 1 := by omega
                constructor <;> simp only [atomicRangeRec, bwdAtomicRec, headState, actLetter, actNeg,
                  leadingZeros, firstPos, bwdPrevHead, hnm, hnk, ↓reduceIte]

/-- Backward trace reconstruction on a reversed word from output `H(y)`. -/
def bwdTraceRev : List Letter → HeadState → List RangeRec × HeadState
  | [], hy => ([], hy)
  | a :: ws, hy =>
      let r := bwdAtomicRec a hy
      let hprev := bwdPrevHead a hy
      let res := bwdTraceRev ws hprev
      (r :: res.1, res.2)

def bwdTraceRecs (w : List Letter) (hy : HeadState) : List RangeRec :=
  (bwdTraceRev w.reverse hy).1.reverse

theorem bwdTraceRev_append (u v : List Letter) (hy : HeadState) :
    bwdTraceRev (u ++ v) hy =
      let res1 := bwdTraceRev u hy
      let res2 := bwdTraceRev v res1.2
      (res1.1 ++ res2.1, res2.2) := by
  induction u generalizing hy with
  | nil => simp [bwdTraceRev]
  | cons a us ih =>
      simp only [List.cons_append, bwdTraceRev]
      rw [ih (bwdPrevHead a hy)]

theorem bwdTraceRev_exact {w : List Letter} (hw : ValidWord w)
    {x : List Nat} (hv : ValidStack x) (hnoP : countP (traceLabels w x) = 0) :
    bwdTraceRev w.reverse (headState (evalWord w x)) =
      ((traceAtomicRecs w x).reverse, headState x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a ws ih =>
      have ha : a.isValid := hw a (by simp)
      have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
      have hne : stepLabel a x ≠ .P := by
        intro hP
        simp only [traceLabels, hP, countP] at hnoP
        omega
      have hnoP_ws : countP (traceLabels ws (actLetter a x)) = 0 := by
        simp only [traceLabels] at hnoP
        cases hlbl : stepLabel a x
        · simp only [hlbl, countP] at hnoP; exact hnoP
        · exact False.elim (hne hlbl)
        · simp only [hlbl, countP] at hnoP; exact hnoP
      have hstep := (right_backward_step_exact ha hv).2 hne
      have ihres := ih hws (actLetter_valid ha hv) hnoP_ws
      simp only [List.reverse_cons, evalWord, traceAtomicRecs]
      rw [bwdTraceRev_append, ihres]
      simp only [bwdTraceRev, ← hstep.1, ← hstep.2]

/-- **Right-Backward Determinism Lemma**:
    On any `P`-free execution of `w` from `ValidStack x`, the full list of forward atomic
    `RangeRec`s AND input `headState x` are uniquely determined by `(w, headState (evalWord w x))`. -/
theorem right_backward_determinism {w : List Letter} (hw : ValidWord w)
    {x : List Nat} (hv : ValidStack x) (hnoP : countP (traceLabels w x) = 0) :
    traceAtomicRecs w x = bwdTraceRecs w (headState (evalWord w x)) ∧
    (bwdTraceRev w.reverse (headState (evalWord w x))).2 = headState x := by
  have h := bwdTraceRev_exact hw hv hnoP
  constructor
  · unfold bwdTraceRecs
    rw [h]
    simp only [List.reverse_reverse]
  · rw [h]

/-! ### Two-Ended `RP`-Free Determinism & Counting Theorem (`Turns.md`) -/

/-- Pure two-ended reconstruction function depending ONLY on `(w, H(x), H(y))`. -/
def twoEndedTraceRecs (w : List Letter) (hx hy : HeadState) : List RangeRec :=
  let k := predictFirstR w hx
  fwdTraceRecs (w.take k) hx ++ bwdTraceRecs (w.drop k) hy

def twoEndedRec (w : List Letter) (hx hy : HeadState) : RangeRec :=
  foldRecs (twoEndedTraceRecs w hx hy)

def oneEndedRec (w : List Letter) (hx : HeadState) : RangeRec :=
  foldRecs (fwdTraceRecs w hx)

/-- **Two-Ended Determinism Theorem (`rp_free_execRangeRec_eq_twoEndedRec`)**:
    On ANY `RP`-free execution of `w` from `ValidStack x`, the complete atomic trace
    and composed `RangeRec` equal `twoEndedRec w (headState x) (headState (evalWord w x))`. -/
theorem rp_free_traceAtomicRecs_eq {w : List Letter} (hw : ValidWord w)
    {x : List Nat} (hv : ValidStack x) (hrp : countRP (traceLabels w x) = 0) :
    traceAtomicRecs w x = twoEndedTraceRecs w (headState x) (headState (evalWord w x)) := by
  let k := predictFirstR w (headState x)
  have hk : firstRPos (traceLabels w x) = k := firstRPos_eq_predictFirstR hw hv
  have hsplit : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
  have hwL : ValidWord (w.take k) := validWord_take hw k
  have hwR : ValidWord (w.drop k) := validWord_drop hw k
  have hlbl_split : traceLabels w x = traceLabels (w.take k) x ++ traceLabels (w.drop k) (evalWord (w.take k) x) := by
    have h := traceLabels_append (w.take k) (w.drop k) x
    rw [List.take_append_drop] at h
    exact h
  have hlenL : (traceLabels (w.take k) x).length = (w.take k).length := traceLabels_length (w.take k) x
  have htake_lbl : (traceLabels w x).take k = traceLabels (w.take k) x := by
    rw [hlbl_split]
    by_cases hkw : k ≤ w.length
    · have hl : (traceLabels (w.take k) x).length = k := by
        rw [hlenL, List.length_take]; omega
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · have hl : (w.take k) = w := List.take_of_length_le (by omega)
      have hdrop : (w.drop k) = [] := List.drop_of_length_le (by omega)
      simp only [hl, hdrop, traceLabels, List.append_nil]
      exact List.take_of_length_le (by rw [traceLabels_length]; omega)
  have hdrop_lbl : (traceLabels w x).drop k = traceLabels (w.drop k) (evalWord (w.take k) x) := by
    rw [hlbl_split]
    by_cases hkw : k ≤ w.length
    · have hl : (traceLabels (w.take k) x).length = k := by
        rw [hlenL, List.length_take]; omega
      rw [List.drop_append, List.drop_of_length_le (by omega), Nat.sub_eq_zero_of_le (by omega),
          List.nil_append, List.drop_zero]
    · have hl : (w.take k) = w := List.take_of_length_le (by omega)
      have hdrop : (w.drop k) = [] := List.drop_of_length_le (by omega)
      simp only [hl, hdrop, traceLabels, List.append_nil]
      exact List.drop_of_length_le (by rw [traceLabels_length]; omega)
  -- Left half is R-free!
  have hnoR_L : countR (traceLabels (w.take k) x) = 0 := by
    rw [← htake_lbl, ← hk]
    exact countR_take_firstRPos (traceLabels w x)
  -- Right half is P-free!
  have hnoP_R : countP (traceLabels (w.drop k) (evalWord (w.take k) x)) = 0 := by
    rw [← hdrop_lbl, ← hk]
    exact countP_drop_firstRPos (traceLabels w x) hrp
  have hv_mid : ValidStack (evalWord (w.take k) x) := evalWord_valid hwL hv
  have hL := (left_forward_determinism hwL hv hnoR_L).1
  have hR := (right_backward_determinism hwR hv_mid hnoP_R).1
  have heval : evalWord (w.drop k) (evalWord (w.take k) x) = evalWord w x := by
    rw [← evalWord_append, ← hsplit]
  rw [heval] at hR
  have hrec_split := traceAtomicRecs_append (w.take k) (w.drop k) x
  rw [List.take_append_drop, hL, hR] at hrec_split
  exact hrec_split

theorem rp_free_execRangeRec_eq_twoEndedRec {w : List Letter} (hw : ValidWord w)
    {x : List Nat} (hv : ValidStack x) (hrp : countRP (traceLabels w x) = 0) :
    execRangeRec w x = twoEndedRec w (headState x) (headState (evalWord w x)) := by
  unfold execRangeRec twoEndedRec
  rw [rp_free_traceAtomicRecs_eq hw hv hrp]

theorem r_free_execRangeRec_eq_oneEndedRec {w : List Letter} (hw : ValidWord w)
    {x : List Nat} (hv : ValidStack x) (hnoR : countR (traceLabels w x) = 0) :
    execRangeRec w x = oneEndedRec w (headState x) := by
  unfold execRangeRec oneEndedRec
  rw [(left_forward_determinism hw hv hnoR).1]

/-! ### Constructive Deduplication & Finite Image Cardinality (`Init`-Only) -/

def dedup [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ dedup as then dedup as else a :: dedup as

def distinctCount [DecidableEq α] (l : List α) : Nat := (dedup l).length

theorem mem_dedup [DecidableEq α] {a : α} {l : List α} : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons x xs ih =>
      simp only [dedup]
      split
      · rename_i hmem
        constructor
        · intro h; exact List.mem_cons_of_mem x (ih.mp h)
        · intro h
          cases List.mem_cons.mp h with
          | inl heq => subst heq; exact hmem
          | inr htail => exact ih.mpr htail
      · constructor
        · intro h
          cases List.mem_cons.mp h with
          | inl heq => subst heq; exact List.mem_cons_self
          | inr htail => exact List.mem_cons_of_mem x (ih.mp htail)
        · intro h
          cases List.mem_cons.mp h with
          | inl heq => subst heq; exact List.mem_cons_self
          | inr htail => exact List.mem_cons_of_mem x (ih.mpr htail)

theorem dedup_nodup [DecidableEq α] : ∀ l : List α, (dedup l).Nodup
  | [] => List.nodup_nil
  | a :: as => by
      simp only [dedup]
      split
      · exact dedup_nodup as
      · rename_i hnot
        exact List.nodup_cons.mpr ⟨hnot, dedup_nodup as⟩

theorem dedup_length_le [DecidableEq α] : ∀ l : List α, (dedup l).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: as => by
      have ih := dedup_length_le as
      simp only [dedup, List.length_cons]
      split
      · omega
      · simp only [List.length_cons]; omega

theorem dedup_append_le [DecidableEq α] (l₁ l₂ : List α) :
    (dedup (l₁ ++ l₂)).length ≤ (dedup l₁).length + (dedup l₂).length := by
  induction l₁ with
  | nil => simp [dedup]
  | cons a as ih =>
      simp only [List.cons_append, dedup]
      by_cases h1 : a ∈ dedup as
      · have h2 : a ∈ dedup (as ++ l₂) := by
          rw [mem_dedup, List.mem_append]
          exact Or.inl (mem_dedup.mp h1)
        simp only [h1, h2, ↓reduceIte]
        exact ih
      · simp only [h1, ↓reduceIte, List.length_cons]
        split
        · omega
        · simp only [List.length_cons]; omega

theorem nodup_filter_eq_le_one [DecidableEq α] {l : List α} (hnd : l.Nodup) (v : α) :
    (l.filter (fun x => decide (x = v))).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_as⟩
      simp only [List.filter_cons]
      by_cases heq : a = v
      · subst heq
        have hzero : as.filter (fun x => decide (x = a)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [decide_eq_true_eq]
          intro hxa; subst hxa; exact hnot hx
        simp [hzero]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd_as

theorem length_eq_filter_add_filter_not {α : Type u} (p : α → Bool) :
    ∀ l : List α, l.length = (l.filter p).length + (l.filter (fun x => !p x)).length
  | [] => rfl
  | a :: as => by
      have ih := length_eq_filter_add_filter_not p as
      cases hp : p a <;> simp [hp, ih] <;> omega

theorem nodup_filter {α : Type u} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_as⟩
      simp only [List.filter_cons]
      split
      · exact List.nodup_cons.mpr ⟨fun h => hnot (List.mem_filter.mp h).1, nodup_filter p hnd_as⟩
      · exact nodup_filter p hnd_as

/-- Constructive finite-image pigeonhole (`Init`-only):
    Any `Nodup` list whose elements all lie in `{f k | k < M}` has length `≤ M`. -/
theorem nodup_length_le_fin_image [DecidableEq α] (f : Nat → α) :
    ∀ (M : Nat) (l : List α), l.Nodup → (∀ x ∈ l, ∃ k < M, f k = x) → l.length ≤ M
  | 0, l, _, hcov => by
      cases l with
      | nil => exact Nat.le_refl 0
      | cons a _ =>
          rcases hcov a List.mem_cons_self with ⟨k, hk, _⟩
          omega
  | M + 1, l, hnd, hcov => by
      have hsplit := length_eq_filter_add_filter_not (fun x => decide (x = f M)) l
      have h1 : (l.filter (fun x => decide (x = f M))).length ≤ 1 :=
        nodup_filter_eq_le_one hnd (f M)
      have hnd_rest : (l.filter (fun x => !decide (x = f M))).Nodup := nodup_filter _ hnd
      have hcov_rest : ∀ x ∈ l.filter (fun x => !decide (x = f M)), ∃ k < M, f k = x := by
        intro x hx
        have hx' := List.mem_filter.mp hx
        have hne : x ≠ f M := by
          intro heq
          have := hx'.2
          simp [heq] at this
        rcases hcov x hx'.1 with ⟨k, hk, hfk⟩
        have hklt : k < M := by
          by_cases hkm : k = M
          · subst hkm; exact False.elim (hne hfk.symm)
          · omega
        exact ⟨k, hklt, hfk⟩
      have h2 := nodup_length_le_fin_image f M (l.filter (fun x => !decide (x = f M))) hnd_rest hcov_rest
      omega

theorem distinctCount_partition_le [DecidableEq α] (p : β → Bool) (g : β → α) (xs : List β) :
    distinctCount (xs.map g) ≤
      distinctCount ((xs.filter p).map g) + distinctCount ((xs.filter (fun x => !p x)).map g) := by
  have hsub : ∀ a ∈ dedup (xs.map g),
      a ∈ dedup ((xs.filter p).map g) ++ dedup ((xs.filter (fun x => !p x)).map g) := by
    intro a ha
    rw [mem_dedup, List.mem_map] at ha
    rcases ha with ⟨x, hx, rfl⟩
    rw [List.mem_append, mem_dedup, mem_dedup]
    cases hp : p x
    · exact Or.inr (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hp]⟩, rfl⟩)
    · exact Or.inl (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hp]⟩, rfl⟩)
  -- Bound via Nodup sublist / inclusion: any Nodup list contained in `u` has length `≤ u.length`!
  have hnodup_sub : ∀ (a b : List α), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
        intro b hnd hsub'
        rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_xs⟩
        have hx_in : x ∈ b := hsub' x List.mem_cons_self
        have hxs_in : ∀ y ∈ xs, y ∈ b.erase x := by
          intro y hy
          have hne : y ≠ x := fun h => by subst h; exact hnot hy
          exact (List.mem_erase_of_ne hne).mpr (hsub' y (List.mem_cons_of_mem x hy))
        have hlen := ih (b.erase x) hnd_xs hxs_in
        have herase : (b.erase x).length + 1 = b.length := by
          have := List.length_erase_of_mem hx_in
          have hpos : 0 < b.length := List.length_pos_of_mem hx_in
          omega
        simp only [List.length_cons]
        omega
  have hlen := hnodup_sub (dedup (xs.map g))
    (dedup ((xs.filter p).map g) ++ dedup ((xs.filter (fun x => !p x)).map g))
    (dedup_nodup _) hsub
  rw [List.length_append] at hlen
  exact hlen

/-! ### Per-Node and Whole-Graph Two-Ended Range Table Bounds (`Turns.md` Main Theorem!) -/

/-- A signed DAG node's trace of invocations `(w, calls)` with head bounds `(D, d)`. -/
structure NodeTrace (D d : Nat) where
  word : List Letter
  word_valid : ValidWord word
  calls : List (List Nat)
  calls_valid : ∀ x ∈ calls, ValidStack x
  in_bounded : ∀ x ∈ calls, ValidHeadBound D d (headState x)
  out_bounded : ∀ x ∈ calls, ValidHeadBound D d (headState (evalWord word x))

def NodeTrace.records {D d : Nat} (nt : NodeTrace D d) : List RangeRec :=
  nt.calls.map (execRangeRec nt.word)

def NodeTrace.distinctRecords {D d : Nat} (nt : NodeTrace D d) : Nat :=
  distinctCount nt.records

def NodeTrace.rHitCalls {D d : Nat} (nt : NodeTrace D d) : Nat :=
  (nt.calls.filter (fun x => decide (0 < countR (traceLabels nt.word x)))).length

def NodeTrace.rpHitCalls {D d : Nat} (nt : NodeTrace D d) : Nat :=
  (nt.calls.filter (fun x => decide (0 < countRP (traceLabels nt.word x)))).length

/-- Per-node one-ended bound: `W_u ≤ B + J_u`. -/
theorem node_one_ended_bound {D d : Nat} (nt : NodeTrace D d) :
    nt.distinctRecords ≤ (D + 1) * (d + 1) + nt.rHitCalls := by
  let B := (D + 1) * (d + 1)
  have hpart := distinctCount_partition_le
    (fun x => decide (countR (traceLabels nt.word x) = 0))
    (execRangeRec nt.word) nt.calls
  -- Left part: R-free calls map into image of `Fin B` via `decodeHead d`!
  let f : Nat → RangeRec := fun k => oneEndedRec nt.word (decodeHead d k)
  have hfree : distinctCount ((nt.calls.filter (fun x => decide (countR (traceLabels nt.word x) = 0))).map (execRangeRec nt.word)) ≤ B := by
    apply nodup_length_le_fin_image f B _ (dedup_nodup _)
    intro r hr
    rw [mem_dedup, List.mem_map] at hr
    rcases hr with ⟨x, hx, rfl⟩
    rcases List.mem_filter.mp hx with ⟨hx_in, hx_r⟩
    have hnoR : countR (traceLabels nt.word x) = 0 := of_decide_eq_true hx_r
    have hv := nt.calls_valid x hx_in
    have hb := nt.in_bounded x hx_in
    refine ⟨headCode d (headState x), headCode_lt hb, ?_⟩
    simp only [f]
    rw [decodeHead_headCode hb, ← r_free_execRangeRec_eq_oneEndedRec nt.word_valid hv hnoR]
  -- Right part: R-hitting calls ≤ rHitCalls!
  have hhit : distinctCount ((nt.calls.filter (fun x => !decide (countR (traceLabels nt.word x) = 0))).map (execRangeRec nt.word)) ≤ nt.rHitCalls := by
    have hfilt : (nt.calls.filter (fun x => !decide (countR (traceLabels nt.word x) = 0))) =
        (nt.calls.filter (fun x => decide (0 < countR (traceLabels nt.word x)))) := by
      congr 1; funext x
      cases countR (traceLabels nt.word x) <;> simp
    rw [hfilt]
    have h1 := dedup_length_le ((nt.calls.filter (fun x => decide (0 < countR (traceLabels nt.word x)))).map (execRangeRec nt.word))
    rw [List.length_map] at h1
    exact h1
  unfold NodeTrace.distinctRecords NodeTrace.records
  exact Nat.le_trans hpart (Nat.add_le_add hfree hhit)

/-- Per-node two-ended bound: `W_u ≤ B^2 + V_u`. -/
theorem node_two_ended_bound {D d : Nat} (nt : NodeTrace D d) :
    nt.distinctRecords ≤ ((D + 1) * (d + 1)) * ((D + 1) * (d + 1)) + nt.rpHitCalls := by
  let B := (D + 1) * (d + 1)
  have hBpos : 0 < B := Nat.mul_pos (Nat.succ_pos D) (Nat.succ_pos d)
  have hpart := distinctCount_partition_le
    (fun x => decide (countRP (traceLabels nt.word x) = 0))
    (execRangeRec nt.word) nt.calls
  -- Left part: RP-free calls map into image of `Fin (B * B)` via pair decoding!
  let f : Nat → RangeRec := fun k =>
    twoEndedRec nt.word (decodeHead d (k / B)) (decodeHead d (k % B))
  have hfree : distinctCount ((nt.calls.filter (fun x => decide (countRP (traceLabels nt.word x) = 0))).map (execRangeRec nt.word)) ≤ B * B := by
    apply nodup_length_le_fin_image f (B * B) _ (dedup_nodup _)
    intro r hr
    rw [mem_dedup, List.mem_map] at hr
    rcases hr with ⟨x, hx, rfl⟩
    rcases List.mem_filter.mp hx with ⟨hx_in, hx_rp⟩
    have hrp0 : countRP (traceLabels nt.word x) = 0 := of_decide_eq_true hx_rp
    have hv := nt.calls_valid x hx_in
    have hbin := nt.in_bounded x hx_in
    have hbout := nt.out_bounded x hx_in
    let c1 := headCode d (headState x)
    let c2 := headCode d (headState (evalWord nt.word x))
    have hc1 : c1 < B := headCode_lt hbin
    have hc2 : c2 < B := headCode_lt hbout
    have hcode_lt : c1 * B + c2 < B * B := by
      have hmul : (c1 + 1) * B ≤ B * B := Nat.mul_le_mul_right B hc1
      have hexp : (c1 + 1) * B = c1 * B + B := Nat.succ_mul c1 B
      omega
    refine ⟨c1 * B + c2, hcode_lt, ?_⟩
    simp only [f]
    have hdiv : (c1 * B + c2) / B = c1 := by
      rw [Nat.mul_comm c1 B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hc2, Nat.add_zero]
    have hmod : (c1 * B + c2) % B = c2 := by
      rw [Nat.mul_comm c1 B, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2]
    rw [hdiv, hmod, decodeHead_headCode hbin, decodeHead_headCode hbout,
        ← rp_free_execRangeRec_eq_twoEndedRec nt.word_valid hv hrp0]
  -- Right part: RP-hitting calls ≤ rpHitCalls!
  have hhit : distinctCount ((nt.calls.filter (fun x => !decide (countRP (traceLabels nt.word x) = 0))).map (execRangeRec nt.word)) ≤ nt.rpHitCalls := by
    have hfilt : (nt.calls.filter (fun x => !decide (countRP (traceLabels nt.word x) = 0))) =
        (nt.calls.filter (fun x => decide (0 < countRP (traceLabels nt.word x)))) := by
      congr 1; funext x
      cases countRP (traceLabels nt.word x) <;> simp
    rw [hfilt]
    have h1 := dedup_length_le ((nt.calls.filter (fun x => decide (0 < countRP (traceLabels nt.word x)))).map (execRangeRec nt.word))
    rw [List.length_map] at h1
    exact h1
  unfold NodeTrace.distinctRecords NodeTrace.records
  exact Nat.le_trans hpart (Nat.add_le_add hfree hhit)

/-- Combined per-node bound: `W_u ≤ min (B + J) (B^2 + V)`. -/
theorem node_range_bound {D d J V : Nat} (nt : NodeTrace D d)
    (hJ : nt.rHitCalls ≤ J) (hV : nt.rpHitCalls ≤ V) :
    nt.distinctRecords ≤
      min ((D + 1) * (d + 1) + J) (((D + 1) * (d + 1)) * ((D + 1) * (d + 1)) + V) := by
  have h1 := Nat.le_trans (node_one_ended_bound nt) (Nat.add_le_add_left hJ _)
  have h2 := Nat.le_trans (node_two_ended_bound nt) (Nat.add_le_add_left hV _)
  exact Nat.le_min.mpr ⟨h1, h2⟩

/-- Total RangeTable records `K_range` summed across all `G` signed DAG nodes. -/
def totalRangeRecords {D d : Nat} (dagNodes : List (NodeTrace D d)) : Nat :=
  (dagNodes.map NodeTrace.distinctRecords).sum

/-- Maximum per-node RangeTable width `W_range`. -/
def maxRangeWidth {D d : Nat} : List (NodeTrace D d) → Nat
  | [] => 0
  | nt :: rest => max nt.distinctRecords (maxRangeWidth rest)

/-- **Part 2 Main Theorem (`theorem_two_ended_range_bound`, `PrefixTheory/Turns.md`)**:
    Across any DAG of `G = dagNodes.length` signed nodes with total `R`-count `J` and
    total adjacent `RP`-count `V` (so each node's disjoint occurrences satisfy `rHitCalls ≤ J`
    and `rpHitCalls ≤ V`), with `B = (D + 1) * (d + 1)`:
      `W_range ≤ min (B + J) (B^2 + V)`  AND  `K_range ≤ G * min (B + J) (B^2 + V)`. -/
theorem theorem_two_ended_range_bound {D d J V : Nat}
    (dagNodes : List (NodeTrace D d))
    (hJ : ∀ nt ∈ dagNodes, nt.rHitCalls ≤ J)
    (hV : ∀ nt ∈ dagNodes, nt.rpHitCalls ≤ V) :
    let B := (D + 1) * (d + 1)
    maxRangeWidth dagNodes ≤ min (B + J) (B * B + V) ∧
    totalRangeRecords dagNodes ≤ dagNodes.length * min (B + J) (B * B + V) := by
  intro B
  induction dagNodes with
  | nil =>
      simp only [maxRangeWidth, totalRangeRecords, List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul]
      exact ⟨Nat.zero_le _, Nat.le_refl 0⟩
  | cons nt rest ih =>
      have hnt := node_range_bound nt (hJ nt List.mem_cons_self) (hV nt List.mem_cons_self)
      have hrest := ih
        (fun m hm => hJ m (List.mem_cons_of_mem nt hm))
        (fun m hm => hV m (List.mem_cons_of_mem nt hm))
      constructor
      · simp only [maxRangeWidth]
        exact Nat.max_le.mpr ⟨hnt, hrest.1⟩
      · simp only [totalRangeRecords, List.map_cons, List.sum_cons, List.length_cons]
        have hstep : (rest.length + 1) * min (B + J) (B * B + V) =
            min (B + J) (B * B + V) + rest.length * min (B + J) (B * B + V) := by
          rw [Nat.succ_mul, Nat.add_comm]
        rw [hstep]
        exact Nat.add_le_add hnt hrest.2


/-! ============================================================================
    PART 3: Boss-1 Bridge (`theorem_poly_V_implies_detPolyRAM`)
    ============================================================================ -/

/-- Persistent string operation RAM cost model (`Symbolic/Prefix.md` & `Turns.md`):
    `O((S + Q + K_range) * log2(2 + K_range))`. -/
def persistentStringRAMCost (S Q K : Nat) : Nat :=
  (S + Q + K) * (Nat.log2 (2 + K) + 1)

theorem log2_le_self (n : Nat) : Nat.log2 n ≤ n := Nat.log2_le_self n

theorem pow_mono_exp {S a b : Nat} (hS : 1 ≤ S) (hab : a ≤ b) : S ^ a ≤ S ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      rw [Nat.pow_succ]
      have : S ^ m * 1 ≤ S ^ m * S := Nat.mul_le_mul_left (S ^ m) hS
      omega

/-- **Part 3 Main Theorem (`theorem_poly_V_implies_detPolyRAM`)**:
    If `G, D, d, Q` are polynomial in input+step scale `S ≥ 1` AND `V = O(poly(S))`
    (under either raw or reused timestamps), then `K_range ≤ G * (B^2 + V)` is bounded
    by an explicit polynomial `C_K * S^deg_K`, and the deterministic persistent-string
    online BK RAM cost `(S + Q + K_range) * (log2(2 + K_range) + 1)` is bounded by an
    explicit polynomial `C_RAM * S^deg_RAM` (Boss-1 conditional deterministic Poly-RAM). -/
theorem theorem_poly_V_implies_detPolyRAM
    (S G D d Q K V : Nat) (hS : 1 ≤ S)
    (cG kG cD kD cd kd cQ kQ cV kV : Nat)
    (hG : G ≤ cG * S ^ kG)
    (hD : D ≤ cD * S ^ kD)
    (hd : d ≤ cd * S ^ kd)
    (hQ : Q ≤ cQ * S ^ kQ)
    (hV : V ≤ cV * S ^ kV)
    (hK : K ≤ G * min ((D + 1) * (d + 1) + V) (((D + 1) * (d + 1)) * ((D + 1) * (d + 1)) + V) ∨
          K ≤ G * (((D + 1) * (d + 1)) * ((D + 1) * (d + 1)) + V)) :
    let degB := kD + kd
    let cB := (cD + 1) * (cd + 1)
    let degInner := max (degB + degB) kV
    let cInner := cB * cB + cV
    let degK := kG + degInner
    let cK := cG * cInner
    let degTot := max (max 1 kQ) degK
    let cTot := 1 + cQ + cK
    K ≤ cK * S ^ degK ∧
    persistentStringRAMCost S Q K ≤ (cTot * (cK + 3)) * S ^ (degTot + degK) := by
  intro degB cB degInner cInner degK cK degTot cTot
  have hSpow : ∀ m, 1 ≤ S ^ m := fun m => Nat.one_le_pow m S hS
  have hK_ub : K ≤ G * (((D + 1) * (d + 1)) * ((D + 1) * (d + 1)) + V) := by
    rcases hK with h1 | h2
    · exact Nat.le_trans h1 (Nat.mul_le_mul_left G (Nat.min_le_right _ _))
    · exact h2
  -- Bound B = (D + 1) * (d + 1) ≤ cB * S ^ degB
  have hD1 : D + 1 ≤ (cD + 1) * S ^ kD := by
    have := hSpow kD
    have hmul : (cD + 1) * S ^ kD = cD * S ^ kD + S ^ kD := Nat.succ_mul cD (S ^ kD)
    omega
  have hd1 : d + 1 ≤ (cd + 1) * S ^ kd := by
    have := hSpow kd
    have hmul : (cd + 1) * S ^ kd = cd * S ^ kd + S ^ kd := Nat.succ_mul cd (S ^ kd)
    omega
  have hB : (D + 1) * (d + 1) ≤ cB * S ^ degB := by
    have hm := Nat.mul_le_mul hD1 hd1
    have hrew : ((cD + 1) * S ^ kD) * ((cd + 1) * S ^ kd) =
        ((cD + 1) * (cd + 1)) * (S ^ kD * S ^ kd) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc (S ^ kD), Nat.mul_comm (S ^ kD) (cd + 1),
          Nat.mul_assoc (cd + 1), ← Nat.mul_assoc]
    rw [hrew, ← Nat.pow_add] at hm
    exact hm
  have hB2 : ((D + 1) * (d + 1)) * ((D + 1) * (d + 1)) ≤ (cB * cB) * S ^ (degB + degB) := by
    have hm := Nat.mul_le_mul hB hB
    have hrew : (cB * S ^ degB) * (cB * S ^ degB) = (cB * cB) * (S ^ degB * S ^ degB) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc (S ^ degB), Nat.mul_comm (S ^ degB) cB,
          Nat.mul_assoc cB, ← Nat.mul_assoc]
    rw [hrew, ← Nat.pow_add] at hm
    exact hm
  have hInner : ((D + 1) * (d + 1)) * ((D + 1) * (d + 1)) + V ≤ cInner * S ^ degInner := by
    have h1 : (cB * cB) * S ^ (degB + degB) ≤ (cB * cB) * S ^ degInner :=
      Nat.mul_le_mul_left _ (pow_mono_exp hS (Nat.le_max_left _ _))
    have h2 : cV * S ^ kV ≤ cV * S ^ degInner :=
      Nat.mul_le_mul_left _ (pow_mono_exp hS (Nat.le_max_right _ _))
    have hsum := Nat.add_le_add (Nat.le_trans hB2 h1) (Nat.le_trans hV h2)
    rw [← Nat.add_mul] at hsum
    exact hsum
  have hK_poly : K ≤ cK * S ^ degK := by
    have hm := Nat.mul_le_mul hG hInner
    have hrew : (cG * S ^ kG) * (cInner * S ^ degInner) =
        (cG * cInner) * (S ^ kG * S ^ degInner) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc (S ^ kG), Nat.mul_comm (S ^ kG) cInner,
          Nat.mul_assoc cInner, ← Nat.mul_assoc]
    rw [hrew, ← Nat.pow_add] at hm
    exact Nat.le_trans hK_ub hm
  -- Now bound persistentStringRAMCost S Q K = (S + Q + K) * (log2 (2 + K) + 1)
  have hS_pow : S ≤ 1 * S ^ degTot := by
    rw [Nat.one_mul]
    have h1 : S ^ 1 ≤ S ^ degTot :=
      pow_mono_exp hS (Nat.le_trans (Nat.le_max_left 1 kQ) (Nat.le_max_left _ _))
    simpa [Nat.pow_one] using h1
  have hQ_pow : Q ≤ cQ * S ^ degTot :=
    Nat.le_trans hQ (Nat.mul_le_mul_left cQ (pow_mono_exp hS
      (Nat.le_trans (Nat.le_max_right 1 kQ) (Nat.le_max_left _ _))))
  have hK_pow : K ≤ cK * S ^ degTot :=
    Nat.le_trans hK_poly (Nat.mul_le_mul_left cK (pow_mono_exp hS (Nat.le_max_right _ _)))
  have hLHS : S + Q + K ≤ cTot * S ^ degTot := by
    have h1 := Nat.add_le_add (Nat.add_le_add hS_pow hQ_pow) hK_pow
    rw [← Nat.add_mul, ← Nat.add_mul] at h1
    exact h1
  have hLog : Nat.log2 (2 + K) + 1 ≤ (cK + 3) * S ^ degK := by
    have hlog_le : Nat.log2 (2 + K) ≤ 2 + K := log2_le_self (2 + K)
    have hpow1 := hSpow degK
    have hexp : (cK + 3) * S ^ degK = cK * S ^ degK + 3 * S ^ degK := Nat.add_mul cK 3 (S ^ degK)
    omega
  have hRAM : persistentStringRAMCost S Q K ≤ (cTot * (cK + 3)) * S ^ (degTot + degK) := by
    unfold persistentStringRAMCost
    have hm := Nat.mul_le_mul hLHS hLog
    have hrew : (cTot * S ^ degTot) * ((cK + 3) * S ^ degK) =
        (cTot * (cK + 3)) * (S ^ degTot * S ^ degK) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc (S ^ degTot), Nat.mul_comm (S ^ degTot) (cK + 3),
          Nat.mul_assoc (cK + 3), ← Nat.mul_assoc]
    rw [hrew, ← Nat.pow_add] at hm
    exact hm
  exact ⟨hK_poly, hRAM⟩

end TwoEndedTurnsAndAlphabetReuse
