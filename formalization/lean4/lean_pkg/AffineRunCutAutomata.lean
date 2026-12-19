/-
  Track 45C: Non-Negative Rank r_+(W) vs Signed/Arithmetic Rank r_K(W),
             Order-Monotone Subspace Flag Collapse on P_d,
             4x4 Cyclic Slack-Matrix Separation (rank_R = 3 < 4 = rank_+),
             and Run-Compressed Affine Cut Automata vs Static Linear Wall on Tower(m).

  Standalone Init-only Lean 4.24.0 formalization (zero external dependencies, completely closed proofs).
-/

namespace AffineRunCutAutomata

-- ============================================================================
-- SECTION 1: EXACT ATOMIC TIMESTAMPED STACK SEMANTICS & ORDER LAWS
-- ============================================================================

abbrev Stack := List Nat

/-- Valid stacks are non-empty lists of natural numbers ending in `0` such that
    every contiguous run of positive symbols is weakly decreasing. -/
def ValidStack : Stack → Prop
  | [] => False
  | [0] => True
  | [_ + 1] => False
  | 0 :: rest => ValidStack rest
  | (h + 1) :: t :: rest => t ≤ h + 1 ∧ ValidStack (t :: rest)

/-- Strict point order `pt(s1) < pt(s2)`:
    at the first mismatch, a smaller symbol denotes a LARGER point;
    end-of-stack sentinel `[]` is +∞ (hence strictly smaller point than any finite symbol). -/
def ptLt : Stack → Stack → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => b < a ∨ (a = b ∧ ptLt as bs)

def ptLe (s1 s2 : Stack) : Prop := s1 = s2 ∨ ptLt s1 s2

def inPdStack (s : Stack) : Prop := ptLe [0] s

theorem ptLt_irrefl : ∀ s : Stack, ¬ ptLt s s
  | [] => fun h => h
  | a :: as => fun h => by
      cases h with
      | inl hlt => exact Nat.lt_irrefl a hlt
      | inr hrest => exact ptLt_irrefl as hrest.2

theorem ptLt_trans : ∀ {s1 s2 s3 : Stack}, ptLt s1 s2 → ptLt s2 s3 → ptLt s1 s3
  | [], [], _ => fun h _ => False.elim h
  | [], _ :: _, [] => fun _ h => False.elim h
  | [], _ :: _, _ :: _ => fun _ _ => trivial
  | _ :: _, [], _ => fun h _ => False.elim h
  | _ :: _, _ :: _, [] => fun _ h => False.elim h
  | a :: as, b :: bs, c :: cs => fun h1 h2 => by
      rcases h1 with hba | ⟨rfl, h1'⟩
      · rcases h2 with hcb | ⟨rfl, _⟩
        · exact Or.inl (Nat.lt_trans hcb hba)
        · exact Or.inl hba
      · rcases h2 with hcb | ⟨rfl, h2'⟩
        · exact Or.inl hcb
        · exact Or.inr ⟨rfl, ptLt_trans h1' h2'⟩

theorem ptLt_trichotomy : ∀ s1 s2 : Stack, ptLt s1 s2 ∨ s1 = s2 ∨ ptLt s2 s1
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl trivial
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | a :: as, b :: bs => by
      by_cases h1 : b < a
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : a < b
        · exact Or.inr (Or.inr (Or.inl h2))
        · have hab : a = b := by omega
          subst hab
          rcases ptLt_trichotomy as bs with hlt | rfl | hgt
          · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, hgt⟩))

theorem ptLe_refl (s : Stack) : ptLe s s := Or.inl rfl

theorem ptLe_trans {s1 s2 s3 : Stack} (h1 : ptLe s1 s2) (h2 : ptLe s2 s3) : ptLe s1 s3 := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (ptLt_trans h1 h2)

theorem ptLe_total (s1 s2 : Stack) : ptLe s1 s2 ∨ ptLe s2 s1 := by
  rcases ptLt_trichotomy s1 s2 with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem ptLt_not_ptLe {s1 s2 : Stack} (h : ptLt s1 s2) : ¬ ptLe s2 s1 := by
  intro hle
  rcases hle with rfl | h2
  · exact ptLt_irrefl _ h
  · exact ptLt_irrefl _ (ptLt_trans h h2)

theorem inPdStack_iff_head_zero {s : Stack} (hv : ValidStack s) :
    inPdStack s ↔ ∃ rest, s = 0 :: rest := by
  constructor
  · intro h
    cases s with
    | nil => exact False.elim hv
    | cons a rest =>
      cases a with
      | zero => exact ⟨rest, rfl⟩
      | succ k =>
        rcases h with heq | hlt
        · injection heq with h0; omega
        · rcases hlt with h0 | ⟨h0, _⟩ <;> omega
  · rintro ⟨rest, rfl⟩
    cases rest with
    | nil => exact Or.inl rfl
    | cons b bs => exact Or.inr (Or.inr ⟨rfl, trivial⟩)

/-- Atomic positive timestamp action X_e (e ≥ 1). -/
def atomPos (e : Nat) : Stack → Stack
  | [] => []
  | [0] => [e, 0]
  | 0 :: t :: tail =>
      if t < e then t :: tail
      else if t = e then e :: 0 :: tail
      else e :: 0 :: t :: tail
  | (h + 1) :: rest =>
      if e < h + 1 then (h + 1) :: rest
      else e :: (h + 1) :: rest

/-- Atomic inverse timestamp action X_e^{-1} (e ≥ 1). -/
def atomNeg (e : Nat) : Stack → Stack
  | [] => []
  | h :: rest =>
      if e < h then h :: rest
      else if h < e then 0 :: h :: rest
      else
        match rest with
        | [] => [e]
        | [0] => [0]
        | 0 :: v :: tail =>
            if v ≤ e then 0 :: e :: v :: tail
            else 0 :: v :: tail
        | (u + 1) :: tail => (u + 1) :: tail

theorem validStack_cons_pos {e : Nat} (he : 1 ≤ e) {t : Nat} {rest : Stack}
    (ht : t ≤ e) (hv : ValidStack (t :: rest)) : ValidStack (e :: t :: rest) := by
  cases e with
  | zero => omega
  | succ k => exact ⟨ht, hv⟩

theorem atomPos_valid {e : Nat} (he : 1 ≤ e) :
    ∀ {s : Stack}, ValidStack s → ValidStack (atomPos e s)
  | [], hv => False.elim hv
  | [0], _ => validStack_cons_pos he (Nat.zero_le e) trivial
  | [_ + 1], hv => False.elim hv
  | 0 :: t :: tail, hv => by
      change ValidStack (t :: tail) at hv
      simp only [atomPos]
      by_cases hlt : t < e
      · simp only [hlt, ite_true]; exact hv
      · by_cases heq : t = e
        · subst heq
          simp only [hlt, ite_false, ite_true]
          cases t with
          | zero => omega
          | succ k =>
            cases tail with
            | nil => exact False.elim hv
            | cons u us =>
              exact validStack_cons_pos he (Nat.zero_le _) hv.2
        · simp only [hlt, heq, ite_false]
          exact validStack_cons_pos he (Nat.zero_le e) hv
  | (h + 1) :: t :: rest, hv => by
      simp only [atomPos]
      by_cases hgt : e < h + 1
      · simp only [hgt, ite_true]; exact hv
      · simp only [hgt, ite_false]
        have hle : h + 1 ≤ e := by omega
        exact validStack_cons_pos he hle hv

theorem atomNeg_valid {e : Nat} (he : 1 ≤ e) :
    ∀ {s : Stack}, ValidStack s → ValidStack (atomNeg e s)
  | [], hv => False.elim hv
  | [0], _ => by
      unfold atomNeg
      have h1 : ¬ (e < 0) := by omega
      have h2 : 0 < e := by omega
      simp [h1, h2, ValidStack]
  | [_ + 1], hv => False.elim hv
  | 0 :: t :: tail, hv => by
      unfold atomNeg
      have h1 : ¬ (e < 0) := by omega
      have h2 : 0 < e := by omega
      simp [h1, h2]
      exact hv
  | (h + 1) :: t :: rest, hv => by
      unfold atomNeg
      by_cases hgt : e < h + 1
      · simp [hgt]; exact hv
      · by_cases hlt : h + 1 < e
        · simp [hgt, hlt]; exact hv
        · have heq : h + 1 = e := by omega
          simp [hgt, hlt]
          cases t with
          | zero =>
            cases rest with
            | nil => trivial
            | cons v vs =>
              by_cases hve : v ≤ e
              · simp [hve]
                exact validStack_cons_pos he hve hv.2
              · simp [hve]
                exact hv.2
          | succ u =>
            exact hv.2

theorem atomNeg_atomPos {e : Nat} (he : 1 ≤ e) :
    ∀ {s : Stack}, ValidStack s → atomNeg e (atomPos e s) = s
  | [], hv => False.elim hv
  | [0], _ => by
      have h1 : ¬ (e < e) := Nat.lt_irrefl e
      simp [atomPos, atomNeg, h1]
  | [_ + 1], hv => False.elim hv
  | 0 :: t :: tail, hv => by
      change ValidStack (t :: tail) at hv
      unfold atomPos
      by_cases hlt : t < e
      · have hgt : ¬ (e < t) := by omega
        simp [hlt, atomNeg, hgt]
      · by_cases heq : t = e
        · subst heq
          have h1 : ¬ (t < t) := Nat.lt_irrefl t
          cases t with
          | zero => omega
          | succ k =>
            cases tail with
            | nil => exact False.elim hv
            | cons v vs =>
              have hvle : v ≤ k + 1 := hv.1
              simp [h1, atomNeg, hvle]
        · have hgt : t > e := by omega
          have hle : ¬ (t ≤ e) := by omega
          have hne : ¬ (e < e) := Nat.lt_irrefl e
          simp [hlt, heq, atomNeg, hne, hle]
  | (h + 1) :: t :: rest, hv => by
      unfold atomPos
      by_cases hgt : e < h + 1
      · simp [hgt, atomNeg]
      · have hne : ¬ (e < e) := Nat.lt_irrefl e
        simp [hgt, atomNeg, hne]

theorem atomPos_atomNeg {e : Nat} (he : 1 ≤ e) :
    ∀ {s : Stack}, ValidStack s → atomPos e (atomNeg e s) = s
  | [], hv => False.elim hv
  | [0], _ => by
      have h1 : ¬ (e < 0) := by omega
      have h2 : 0 < e := by omega
      simp [atomNeg, h1, h2, atomPos]
  | [_ + 1], hv => False.elim hv
  | 0 :: t :: tail, hv => by
      have h1 : ¬ (e < 0) := by omega
      have h2 : 0 < e := by omega
      simp [atomNeg, h1, h2, atomPos]
  | (h + 1) :: t :: rest, hv => by
      unfold atomNeg
      by_cases hgt : e < h + 1
      · simp [hgt, atomPos]
      · by_cases hlt : h + 1 < e
        · simp [hgt, hlt, atomPos]
        · have heq : h + 1 = e := by omega
          simp [hgt, hlt]
          cases t with
          | zero =>
            cases rest with
            | nil =>
              simp [atomPos, heq]
            | cons v vs =>
              by_cases hve : v ≤ e
              · have hne : ¬ (e < e) := Nat.lt_irrefl e
                simp [hve, atomPos, hne, heq]
              · have hvgt : ¬ (v < e) := by omega
                have hvne : v ≠ e := by omega
                simp [hve, atomPos, hvgt, hvne, heq]
          | succ u =>
            have hule : u + 1 ≤ h + 1 := hv.1
            have hnlt : ¬ (e < u + 1) := by omega
            simp [atomPos, hnlt, heq]

/-- Helper: `ptLt` between `e :: 0 :: u` and `e :: 0 :: v` reduces to `ptLt u v`. -/
theorem ptLt_cons_same (a : Nat) {s1 s2 : Stack} (h : ptLt s1 s2) :
    ptLt (a :: s1) (a :: s2) := Or.inr ⟨rfl, h⟩

/-- Helper: if `ValidStack ((e) :: tail)` with `e ≥ 1`, then `head tail ≤ e`. -/
theorem validStack_pos_tail_le {e : Nat} (he : 1 ≤ e) {tail : Stack}
    (hv : ValidStack (e :: tail)) : ∃ v vs, tail = v :: vs ∧ v ≤ e := by
  cases e with
  | zero => omega
  | succ k =>
    cases tail with
    | nil => exact False.elim hv
    | cons v vs => exact ⟨v, vs, rfl, hv.1⟩

/-- Strict monotonicity of `atomPos e` on all valid stacks. -/
theorem atomPos_strictMono {e : Nat} (he : 1 ≤ e) {s1 s2 : Stack}
    (hv1 : ValidStack s1) (hv2 : ValidStack s2) (hlt : ptLt s1 s2) :
    ptLt (atomPos e s1) (atomPos e s2) := by
  -- Helper lemmas for comparing each of the 6 ordered regions of `atomPos e`:
  -- Region 1 (largest):  0 :: t :: tail (t < e)      -> t :: tail (head < e)
  -- Region 2:            0 :: e :: tail (head ≤ e)   -> e :: 0 :: tail (3rd sym ≤ e)
  -- Region 3:            0 :: t :: tail (t > e)      -> e :: 0 :: t :: tail (3rd sym > e)
  -- Region 4:            [0]                         -> [e, 0] (3rd sym = ∞)
  -- Region 5:            h :: rest (0 < h ≤ e)       -> e :: h :: rest (2nd sym > 0)
  -- Region 6 (smallest): h :: rest (h > e)           -> h :: rest (head > e)
  cases s1 with
  | nil => exact False.elim hv1
  | cons a1 r1 =>
    cases s2 with
    | nil => exact False.elim hv2
    | cons a2 r2 =>
      cases a1 with
      | zero =>
        -- s1 starts with 0; since ptLt (0 :: r1) (a2 :: r2), we must have a2 = 0 and ptLt r1 r2.
        have ha2 : a2 = 0 := by
          rcases hlt with h | ⟨h, _⟩ <;> omega
        subst ha2
        have hrlt : ptLt r1 r2 := by
          rcases hlt with h | ⟨_, h⟩
          · omega
          · exact h
        cases r1 with
        | nil =>
          -- s1 = [0], s2 = 0 :: t2 :: tail2
          cases r2 with
          | nil => exact False.elim hrlt
          | cons t2 tail2 =>
            unfold atomPos
            by_cases ht2lt : t2 < e
            · simp [ht2lt]; exact Or.inl ht2lt
            · by_cases ht2eq : t2 = e
              · subst ht2eq
                simp [ht2lt]
                have ⟨v, vs, htail, _⟩ := validStack_pos_tail_le he hv2
                subst htail
                exact ptLt_cons_same t2 (ptLt_cons_same 0 trivial)
              · simp [ht2lt, ht2eq]
                exact ptLt_cons_same e (ptLt_cons_same 0 trivial)
        | cons t1 tail1 =>
          cases r2 with
          | nil => exact False.elim hrlt
          | cons t2 tail2 =>
            -- Both s1 = 0 :: t1 :: tail1 and s2 = 0 :: t2 :: tail2 with ptLt (t1 :: tail1) (t2 :: tail2).
            -- Note ptLt (t1 :: tail1) (t2 :: tail2) means t2 < t1 ∨ (t1 = t2 ∧ ptLt tail1 tail2), so t2 ≤ t1!
            have ht2le1 : t2 ≤ t1 := by
              rcases hrlt with h | ⟨h, _⟩ <;> omega
            unfold atomPos
            by_cases ht1lt : t1 < e
            · have ht2lt : t2 < e := by omega
              simp [ht1lt, ht2lt]; exact hrlt
            · by_cases ht1eq : t1 = e
              · subst ht1eq
                by_cases ht2lt : t2 < t1
                · simp [ht1lt, ht2lt]; exact Or.inl ht2lt
                · have ht2eq : t2 = t1 := by omega
                  subst ht2eq
                  have htaillt : ptLt tail1 tail2 := by
                    rcases hrlt with h | ⟨_, h⟩
                    · omega
                    · exact h
                  simp [ht1lt]
                  exact ptLt_cons_same t2 (ptLt_cons_same 0 htaillt)
              · -- t1 > e
                have ht1gt : e < t1 := by omega
                by_cases ht2lt : t2 < e
                · simp [ht1lt, ht1eq, ht2lt]; exact Or.inl ht2lt
                · by_cases ht2eq : t2 = e
                  · subst ht2eq
                    simp [ht1lt, ht1eq, ht2lt]
                    have ⟨v, vs, htail2, hvle⟩ := validStack_pos_tail_le he hv2
                    subst htail2
                    exact ptLt_cons_same t2 (ptLt_cons_same 0 (Or.inl (by omega)))
                  · -- t2 > e
                    simp [ht1lt, ht1eq, ht2lt, ht2eq]
                    exact ptLt_cons_same e (ptLt_cons_same 0 hrlt)
      | succ k1 =>
        -- s1 = (k1 + 1) :: r1
        cases a2 with
        | zero =>
          -- s1 starts with positive k1 + 1, s2 starts with 0!
          cases r2 with
          | nil =>
            -- s2 = [0] -> atomPos e s2 = [e, 0]
            unfold atomPos
            by_cases hk1 : e < k1 + 1
            · simp [hk1]; exact Or.inl hk1
            · simp [hk1]; exact ptLt_cons_same e (Or.inl (Nat.zero_lt_succ k1))
          | cons t2 tail2 =>
            unfold atomPos
            by_cases hk1 : e < k1 + 1
            · by_cases ht2lt : t2 < e
              · simp [hk1, ht2lt]; exact Or.inl (by omega)
              · by_cases ht2eq : t2 = e
                · simp [hk1, ht2eq]; exact Or.inl hk1
                · simp [hk1, ht2lt, ht2eq]; exact Or.inl hk1
            · by_cases ht2lt : t2 < e
              · simp [hk1, ht2lt]; exact Or.inl ht2lt
              · by_cases ht2eq : t2 = e
                · simp [hk1, ht2eq]
                  exact ptLt_cons_same e (Or.inl (Nat.zero_lt_succ k1))
                · simp [hk1, ht2lt, ht2eq]
                  exact ptLt_cons_same e (Or.inl (Nat.zero_lt_succ k1))
        | succ k2 =>
          -- s1 = (k1 + 1) :: r1, s2 = (k2 + 1) :: r2, ptLt s1 s2 => k2 + 1 ≤ k1 + 1
          have hk2le1 : k2 + 1 ≤ k1 + 1 := by
            rcases hlt with h | ⟨h, _⟩ <;> omega
          unfold atomPos
          by_cases h1 : e < k1 + 1
          · by_cases h2 : e < k2 + 1
            · simp [h1, h2]; exact hlt
            · simp [h1, h2]; exact Or.inl h1
          · have h2 : ¬ (e < k2 + 1) := by omega
            simp [h1, h2]
            exact ptLt_cons_same e hlt

theorem atomNeg_strictMono {e : Nat} (he : 1 ≤ e) {s1 s2 : Stack}
    (hv1 : ValidStack s1) (hv2 : ValidStack s2) (hlt : ptLt s1 s2) :
    ptLt (atomNeg e s1) (atomNeg e s2) := by
  have hv1' := atomNeg_valid he hv1
  have hv2' := atomNeg_valid he hv2
  rcases ptLt_trichotomy (atomNeg e s1) (atomNeg e s2) with h | heq | hgt
  · exact h
  · exfalso
    have hEq : s1 = s2 := by
      rw [← atomPos_atomNeg he hv1, ← atomPos_atomNeg he hv2, heq]
    subst hEq
    exact ptLt_irrefl s1 hlt
  · exfalso
    have hbad := atomPos_strictMono he hv2' hv1' hgt
    rw [atomPos_atomNeg he hv1, atomPos_atomNeg he hv2] at hbad
    exact ptLt_irrefl s1 (ptLt_trans hlt hbad)

-- Signed letters & words
inductive SignedLetter where
  | pos (e : Nat) : SignedLetter
  | neg (e : Nat) : SignedLetter
  deriving DecidableEq

def SignedLetter.valid : SignedLetter → Prop
  | .pos e => 1 ≤ e
  | .neg e => 1 ≤ e

def SignedLetter.inv : SignedLetter → SignedLetter
  | .pos e => .neg e
  | .neg e => .pos e

def stepLetter : SignedLetter → Stack → Stack
  | .pos e => atomPos e
  | .neg e => atomNeg e

abbrev Word := List SignedLetter

def ValidWord (w : Word) : Prop := ∀ a ∈ w, a.valid

def evalWord (w : Word) (s : Stack) : Stack :=
  w.foldl (fun acc a => stepLetter a acc) s

def invWord (w : Word) : Word := (w.reverse).map SignedLetter.inv

def inPd (w : Word) : Prop := inPdStack (evalWord w [0])

theorem evalWord_nil (s : Stack) : evalWord [] s = s := rfl

theorem evalWord_cons (a : SignedLetter) (w : Word) (s : Stack) :
    evalWord (a :: w) s = evalWord w (stepLetter a s) := rfl

theorem evalWord_append (w1 w2 : Word) (s : Stack) :
    evalWord (w1 ++ w2) s = evalWord w2 (evalWord w1 s) :=
  List.foldl_append

theorem stepLetter_valid {a : SignedLetter} (ha : a.valid) {s : Stack} (hs : ValidStack s) :
    ValidStack (stepLetter a s) := by
  cases a with
  | pos e => exact atomPos_valid ha hs
  | neg e => exact atomNeg_valid ha hs

theorem stepLetter_strictMono {a : SignedLetter} (ha : a.valid) {s1 s2 : Stack}
    (hs1 : ValidStack s1) (hs2 : ValidStack s2) (h : ptLt s1 s2) :
    ptLt (stepLetter a s1) (stepLetter a s2) := by
  cases a with
  | pos e => exact atomPos_strictMono ha hs1 hs2 h
  | neg e => exact atomNeg_strictMono ha hs1 hs2 h

theorem stepLetter_mono {a : SignedLetter} (ha : a.valid) {s1 s2 : Stack}
    (hs1 : ValidStack s1) (hs2 : ValidStack s2) (h : ptLe s1 s2) :
    ptLe (stepLetter a s1) (stepLetter a s2) := by
  rcases h with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (stepLetter_strictMono ha hs1 hs2 hlt)

theorem evalWord_valid : ∀ {w : Word}, ValidWord w → ∀ {s : Stack}, ValidStack s → ValidStack (evalWord w s)
  | [], _, _, hs => hs
  | a :: w, hw, s, hs => by
      have ha : a.valid := hw a (List.mem_cons_self ..)
      have hw' : ValidWord w := fun x hx => hw x (List.mem_cons_of_mem a hx)
      exact evalWord_valid hw' (stepLetter_valid ha hs)

theorem evalWord_strictMono : ∀ {w : Word}, ValidWord w → ∀ {s1 s2 : Stack},
    ValidStack s1 → ValidStack s2 → ptLt s1 s2 → ptLt (evalWord w s1) (evalWord w s2)
  | [], _, _, _, _, _, h => h
  | a :: w, hw, s1, s2, hs1, hs2, h => by
      have ha : a.valid := hw a (List.mem_cons_self ..)
      have hw' : ValidWord w := fun x hx => hw x (List.mem_cons_of_mem a hx)
      exact evalWord_strictMono hw' (stepLetter_valid ha hs1) (stepLetter_valid ha hs2)
        (stepLetter_strictMono ha hs1 hs2 h)

theorem evalWord_mono {w : Word} (hw : ValidWord w) {s1 s2 : Stack}
    (hs1 : ValidStack s1) (hs2 : ValidStack s2) (h : ptLe s1 s2) :
    ptLe (evalWord w s1) (evalWord w s2) := by
  rcases h with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (evalWord_strictMono hw hs1 hs2 hlt)

theorem validWord_append {w1 w2 : Word} (h1 : ValidWord w1) (h2 : ValidWord w2) :
    ValidWord (w1 ++ w2) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact h1 a h
  · exact h2 a h

/-- P_d satisfies the Ferrers (total-order monotonicity) property:
    whenever `u1 ++ v1 ∈ P_d` and `u2 ++ v2 ∈ P_d`, at least one cross-pair
    `u1 ++ v2` or `u2 ++ v1` also lies in `P_d`. -/
theorem theorem_Pd_satisfies_ferrers {u1 u2 v1 v2 : Word}
    (hu1 : ValidWord u1) (hu2 : ValidWord u2) (hv1 : ValidWord v1) (hv2 : ValidWord v2)
    (h11 : inPd (u1 ++ v1)) (h22 : inPd (u2 ++ v2)) :
    inPd (u1 ++ v2) ∨ inPd (u2 ++ v1) := by
  have hs1 : ValidStack (evalWord u1 [0]) := evalWord_valid hu1 trivial
  have hs2 : ValidStack (evalWord u2 [0]) := evalWord_valid hu2 trivial
  rcases ptLe_total (evalWord u1 [0]) (evalWord u2 [0]) with hle | hle
  · right
    unfold inPd at h11 ⊢
    rw [evalWord_append] at h11 ⊢
    exact ptLe_trans h11 (evalWord_mono hv1 hs1 hs2 hle)
  · left
    unfold inPd at h22 ⊢
    rw [evalWord_append] at h22 ⊢
    exact ptLe_trans h22 (evalWord_mono hv2 hs2 hs1 hle)

theorem replicate_pos_unfold {α : Type} {c : Nat} (hc : 1 ≤ c) (x : α) :
    List.replicate c x = x :: List.replicate (c - 1) x := by
  cases c with
  | zero => omega
  | succ n => rfl

theorem replicate_cons_comm {α : Type} (k : Nat) (x : α) (tl : List α) :
    List.replicate k x ++ x :: tl = x :: (List.replicate k x ++ tl) := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem list_reverse_ind {α : Type} {P : List α → Prop}
    (h0 : P []) (hsnoc : ∀ u a, P u → P (u ++ [a])) : ∀ l, P l := by
  intro l
  have hrev : ∀ (r : List α), P r.reverse := by
    intro r
    induction r with
    | nil => exact h0
    | cons a as ih =>
      simp only [List.reverse_cons]
      exact hsnoc as.reverse a ih
  have heq : l.reverse.reverse = l := List.reverse_reverse l
  rw [← heq]
  exact hrev l.reverse


-- ============================================================================
-- SECTION 2 (PART 1): RUN-COMPRESSED AFFINE CUT AUTOMATON (AffineRunAutomaton)
-- ============================================================================

/-- Power-compressed words: each atom `(a, k)` represents `a^k` with `k` stored in binary (O(log k) bits). -/
abbrev PowWord := List (SignedLetter × Nat)

def ValidPowWord (pw : PowWord) : Prop := ∀ p ∈ pw, p.1.valid

def expandPowWord (pw : PowWord) : Word :=
  (pw.map (fun p => List.replicate p.2 p.1)).flatten

theorem validWord_replicate {a : SignedLetter} (ha : a.valid) (k : Nat) :
    ValidWord (List.replicate k a) := by
  intro x hx
  have hx' := List.eq_of_mem_replicate hx
  subst hx'
  exact ha

theorem validWord_expandPowWord : ∀ {pw : PowWord}, ValidPowWord pw → ValidWord (expandPowWord pw)
  | [], _ => fun _ h => nomatch h
  | (a, k) :: rest, hpw => by
      have ha : a.valid := hpw (a, k) (List.mem_cons_self ..)
      have hrest : ValidPowWord rest := fun p hp => hpw p (List.mem_cons_of_mem _ hp)
      unfold expandPowWord
      simp only [List.map_cons, List.flatten_cons]
      exact validWord_append (validWord_replicate ha k) (validWord_expandPowWord hrest)

/-- Affine run-length stack state: list of `(symbol, run_length)` pairs. -/
abbrev RLEStack := List (Nat × Nat)

def rleDecode : RLEStack → Stack
  | [] => []
  | (sym, cnt) :: rest => List.replicate cnt sym ++ rleDecode rest

/-- Canonical RLE invariant: every run has length ≥ 1 and adjacent runs have distinct symbols. -/
def CanonRLE : RLEStack → Prop
  | [] => True
  | [(_, cnt)] => 1 ≤ cnt
  | (a, cnt) :: (b, cnt2) :: rest => 1 ≤ cnt ∧ a ≠ b ∧ CanonRLE ((b, cnt2) :: rest)

/-- Prepend `cnt` copies of `sym` to a canonical RLE stack in O(1). -/
def rleCons (sym cnt : Nat) (st : RLEStack) : RLEStack :=
  if cnt = 0 then st
  else match st with
    | (h, r) :: rest => if h = sym then (sym, cnt + r) :: rest else (sym, cnt) :: (h, r) :: rest
    | [] => [(sym, cnt)]

theorem rleDecode_rleCons (sym cnt : Nat) (st : RLEStack) :
    rleDecode (rleCons sym cnt st) = List.replicate cnt sym ++ rleDecode st := by
  unfold rleCons
  by_cases h0 : cnt = 0
  · simp [h0]
  · simp [h0]
    cases st with
    | nil => simp [rleDecode]
    | cons p rest =>
      rcases p with ⟨h, r⟩
      by_cases hEq : h = sym
      · subst hEq
        simp only [ite_true, rleDecode]
        rw [← List.replicate_append_replicate, List.append_assoc]
      · simp [hEq, rleDecode]

theorem canonRLE_rleCons (sym cnt : Nat) {st : RLEStack} (hc : CanonRLE st) :
    CanonRLE (rleCons sym cnt st) := by
  unfold rleCons
  by_cases h0 : cnt = 0
  · simp [h0]; exact hc
  · simp [h0]
    cases st with
    | nil => simp [CanonRLE]; omega
    | cons p rest =>
      rcases p with ⟨h, r⟩
      by_cases hEq : h = sym
      · subst hEq
        simp only [ite_true]
        cases rest with
        | nil => simp [CanonRLE] at hc ⊢; omega
        | cons q qs =>
          rcases q with ⟨b, rb⟩
          exact ⟨by omega, hc.2.1, hc.2.2⟩
      · simp only [hEq, ite_false]
        exact ⟨by omega, fun hsym => hEq hsym.symm, hc⟩

/-- O(1)-run affine execution of `(X_e)^k` on a canonical valid RLE stack. -/
def rlePowPos (e k : Nat) (st : RLEStack) : RLEStack :=
  if k = 0 then st
  else match st with
    | [] => []
    | (0, r) :: [] =>
        if k < r then [(0, r - k)]
        else [(e, k - r + 1), (0, 1)]
    | (0, r) :: (t, c) :: tail =>
        if t < e then
          if k < r then (0, r - k) :: (t, c) :: tail
          else if k = r then (t, c) :: tail
          else rleCons e (k - r) ((t, c) :: tail)
        else if t = e then
          if k < r then (0, r - k) :: (t, c) :: tail
          else
            let afterE := if c > 1 then (e, c - 1) :: tail else tail
            rleCons e (k - r + 1) (rleCons 0 1 afterE)
        else
          if k < r then (0, r - k) :: (t, c) :: tail
          else (e, k - r + 1) :: (0, 1) :: (t, c) :: tail
    | (h + 1, r) :: rest =>
        if e < h + 1 then (h + 1, r) :: rest
        else rleCons e k ((h + 1, r) :: rest)

/-- O(1)-run affine execution of `(X_e^{-1})^k` on a canonical valid RLE stack. -/
def rlePowNeg (e k : Nat) (st : RLEStack) : RLEStack :=
  if k = 0 then st
  else match st with
    | [] => []
    | (h, r) :: rest =>
        if e < h then (h, r) :: rest
        else if h < e then rleCons 0 k ((h, r) :: rest)
        else -- h = e
          if k < r then (e, r - k) :: rest
          else match rest with
            | [] => [(e, r)]
            | (0, 1) :: [] => [(0, k - r + 1)]
            | (0, 1) :: (v, vc) :: tail =>
                if v ≤ e then rleCons 0 (k - r + 1) (rleCons e 1 ((v, vc) :: tail))
                else (0, k - r + 1) :: (v, vc) :: tail
            | (0, c) :: tail => -- c ≥ 2
                (0, k - r + 1) :: (e, 1) :: (0, c - 1) :: tail
            | (u + 1, c) :: tail =>
                rleCons 0 (k - r) ((u + 1, c) :: tail)

def rleStepPow : SignedLetter → Nat → RLEStack → RLEStack
  | .pos e, k, st => rlePowPos e k st
  | .neg e, k, st => rlePowNeg e k st

def rleEvalPowWord (pw : PowWord) (st : RLEStack) : RLEStack :=
  pw.foldl (fun acc p => rleStepPow p.1 p.2 acc) st

/-- The constant-size (1-control-state!) Run-Compressed Affine Cut Automaton. -/
def affineRunAccept (pw : PowWord) : Bool :=
  match rleEvalPowWord pw [(0, 1)] with
  | (0, _) :: _ => true
  | _ => false

-- Helper iteration lemmas for `atomPos e` and `atomNeg e` on repeated runs:

theorem iter_atomPos_pos_gt {e h : Nat} (hgt : e < h + 1) (rest : Stack) :
    ∀ k, evalWord (List.replicate k (.pos e)) ((h + 1) :: rest) = (h + 1) :: rest
  | 0 => rfl
  | k + 1 => by
      simp only [List.replicate_succ, evalWord_cons, stepLetter, atomPos, hgt, ite_true]
      exact iter_atomPos_pos_gt hgt rest k

theorem iter_atomPos_pos_le {e h : Nat} (hle : h + 1 ≤ e) (rest : Stack) :
    ∀ k, evalWord (List.replicate k (.pos e)) ((h + 1) :: rest) =
      List.replicate k e ++ (h + 1) :: rest
  | 0 => rfl
  | k + 1 => by
      have hnlt : ¬ (e < h + 1) := by omega
      have hpos : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rcases hpos with ⟨e', heq⟩
      simp only [List.replicate_succ, evalWord_cons, stepLetter, atomPos, hnlt, ite_false]
      rw [heq, iter_atomPos_pos_le (by omega) ((h + 1) :: rest) k, ← heq,
          replicate_cons_comm, List.cons_append]

theorem iter_atomPos_zeros_pop {e : Nat} (he : 1 ≤ e) (tail : Stack) (hpop : ∃ a as, tail = a :: as ∧ a < e) :
    ∀ m, evalWord (List.replicate m (.pos e)) (List.replicate m 0 ++ tail) = tail
  | 0 => rfl
  | m + 1 => by
      rcases hpop with ⟨a, as, rfl, ha⟩
      cases m with
      | zero =>
        simp [List.replicate, evalWord_cons, evalWord_nil, stepLetter, atomPos, ha]
      | succ m' =>
        have h0lt : 0 < e := by omega
        simp only [List.replicate_succ, List.cons_append, evalWord_cons, stepLetter, atomPos, h0lt, ite_true]
        exact iter_atomPos_zeros_pop he (a :: as) ⟨a, as, rfl, ha⟩ (m' + 1)

theorem iter_atomPos_zeros_sub {e : Nat} (he : 1 ≤ e) (tail : Stack) :
    ∀ d k, evalWord (List.replicate k (.pos e)) (List.replicate (k + d + 1) 0 ++ tail) =
      List.replicate (d + 1) 0 ++ tail
  | d, 0 => by simp [evalWord]
  | d, k + 1 => by
      have h0lt : 0 < e := by omega
      have hrew : k + 1 + d + 1 = (k + d + 1) + 1 := by omega
      rw [hrew]
      simp only [List.replicate_succ, List.cons_append, evalWord_cons, stepLetter, atomPos, h0lt, ite_true]
      exact iter_atomPos_zeros_sub he tail d k

theorem iter_atomPos_zeros_sub' {e k r : Nat} (he : 1 ≤ e) (hkr : k < r) (tail : Stack) :
    evalWord (List.replicate k (.pos e)) (List.replicate r 0 ++ tail) =
      List.replicate (r - k) 0 ++ tail := by
  have hr : r = k + (r - k - 1) + 1 := by omega
  have hsub : r - k = (r - k - 1) + 1 := by omega
  have h := iter_atomPos_zeros_sub he tail (r - k - 1) k
  rw [← hr, ← hsub] at h
  exact h

theorem iter_atomPos_zeros_pop1 {e r : Nat} (he : 1 ≤ e) (hr : 1 ≤ r) (tail : Stack) :
    evalWord (List.replicate (r - 1) (.pos e)) (List.replicate r 0 ++ tail) = 0 :: tail := by
  have h := iter_atomPos_zeros_sub' he (k := r - 1) (r := r) (by omega) tail
  have h1 : r - (r - 1) = 1 := by omega
  rw [h1] at h
  exact h

theorem iter_atomPos_split (e a b : Nat) (s : Stack) :
    evalWord (List.replicate (a + b) (.pos e)) s =
      evalWord (List.replicate b (.pos e)) (evalWord (List.replicate a (.pos e)) s) := by
  rw [← List.replicate_append_replicate, evalWord_append]

theorem iter_atomNeg_split (e a b : Nat) (s : Stack) :
    evalWord (List.replicate (a + b) (.neg e)) s =
      evalWord (List.replicate b (.neg e)) (evalWord (List.replicate a (.neg e)) s) := by
  rw [← List.replicate_append_replicate, evalWord_append]

theorem iter_atomNeg_gt {e h : Nat} (hgt : e < h) (rest : Stack) :
    ∀ k, evalWord (List.replicate k (.neg e)) (h :: rest) = h :: rest
  | 0 => rfl
  | k + 1 => by
      simp only [List.replicate_succ, evalWord_cons, stepLetter, atomNeg, hgt, ite_true]
      exact iter_atomNeg_gt hgt rest k

theorem iter_atomNeg_lt {e h : Nat} (he : 1 ≤ e) (hlt : h < e) (rest : Stack) :
    ∀ k, evalWord (List.replicate k (.neg e)) (h :: rest) =
      List.replicate k 0 ++ h :: rest
  | 0 => rfl
  | k + 1 => by
      have hngt : ¬ (e < h) := by omega
      have h0lt : 0 < e := by omega
      simp only [List.replicate_succ, evalWord_cons, stepLetter, atomNeg, hngt, hlt, ite_false, ite_true]
      rw [iter_atomNeg_lt he h0lt (h :: rest) k, replicate_cons_comm, List.cons_append]

theorem iter_atomNeg_pop_e {e : Nat} (he : 1 ≤ e) (tail : Stack) :
    ∀ d k, evalWord (List.replicate k (.neg e)) (List.replicate (k + d + 1) e ++ tail) =
      List.replicate (d + 1) e ++ tail
  | d, 0 => by simp [evalWord]
  | d, k + 1 => by
      have hrew : k + 1 + d + 1 = (k + d + 1) + 1 := by omega
      rw [hrew]
      have hpos : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rcases hpos with ⟨e', heq⟩
      have hnlt : ¬ (e < e) := Nat.lt_irrefl e
      simp only [List.replicate_succ, List.cons_append, evalWord_cons, stepLetter]
      have hstep : atomNeg e (e :: e :: (List.replicate (k + d) e ++ tail)) =
          e :: (List.replicate (k + d) e ++ tail) := by
        unfold atomNeg
        simp only [hnlt, ite_false]
        rw [heq]
      rw [hstep]
      exact iter_atomNeg_pop_e he tail d k

theorem iter_atomNeg_pop_e' {e k r : Nat} (he : 1 ≤ e) (hkr : k < r) (tail : Stack) :
    evalWord (List.replicate k (.neg e)) (List.replicate r e ++ tail) =
      List.replicate (r - k) e ++ tail := by
  have hr : r = k + (r - k - 1) + 1 := by omega
  have hsub : r - k = (r - k - 1) + 1 := by omega
  have h := iter_atomNeg_pop_e he tail (r - k - 1) k
  rw [← hr, ← hsub] at h
  exact h

theorem iter_atomNeg_pop_e1 {e r : Nat} (he : 1 ≤ e) (hr : 1 ≤ r) (tail : Stack) :
    evalWord (List.replicate (r - 1) (.neg e)) (List.replicate r e ++ tail) = e :: tail := by
  have h := iter_atomNeg_pop_e' he (k := r - 1) (r := r) (by omega) tail
  have h1 : r - (r - 1) = 1 := by omega
  rw [h1] at h
  exact h

theorem rlePowPos_exact {e : Nat} (he : 1 ≤ e) (k : Nat) (st : RLEStack)
    (hc : CanonRLE st) (hv : ValidStack (rleDecode st)) :
    CanonRLE (rlePowPos e k st) ∧
    rleDecode (rlePowPos e k st) = evalWord (List.replicate k (.pos e)) (rleDecode st) := by
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨hc, rfl⟩
  cases st with
  | nil => exact False.elim hv
  | cons p rest =>
    rcases p with ⟨h, r⟩
    cases h with
    | zero =>
      cases rest with
      | nil =>
        have hr1 : 1 ≤ r := hc
        unfold rlePowPos
        simp only [hk0, ite_false]
        by_cases hkr : k < r
        · simp only [hkr, ite_true]
          refine ⟨by simp [CanonRLE]; omega, ?_⟩
          have h := iter_atomPos_zeros_sub' he hkr []
          simpa [rleDecode] using h.symm
        · simp only [hkr, ite_false]
          refine ⟨by simp [CanonRLE]; omega, ?_⟩
          simp only [rleDecode, List.append_nil]
          have hsplit : k = (r - 1) + (1 + (k - r)) := by omega
          have hrhs : evalWord (List.replicate k (.pos e)) (List.replicate r 0) =
              evalWord (List.replicate (k - r) (.pos e))
                (evalWord (List.replicate 1 (.pos e))
                  (evalWord (List.replicate (r - 1) (.pos e)) (List.replicate r 0))) := by
            rw [← iter_atomPos_split, ← iter_atomPos_split, ← hsplit]
          rw [hrhs]
          have h1 := iter_atomPos_zeros_pop1 he hr1 []
          simp only [List.append_nil] at h1
          rw [h1]
          simp only [List.replicate_succ, List.replicate_zero, evalWord_cons, evalWord_nil, stepLetter, atomPos]
          have hepos : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          rcases hepos with ⟨e', heq⟩
          rw [heq, iter_atomPos_pos_le (by omega) [0] (k - r), ← heq]
          exact (replicate_cons_comm (k - r) e [0]).symm
      | cons q tail =>
        rcases q with ⟨t, c⟩
        have hr1 : 1 ≤ r := hc.1
        have hne0 : 0 ≠ t := hc.2.1
        have hc_rest : CanonRLE ((t, c) :: tail) := hc.2.2
        have hc1 : 1 ≤ c := by
          cases tail with
          | nil => exact hc_rest
          | cons _ _ => exact hc_rest.1
        unfold rlePowPos
        simp only [hk0, ite_false]
        by_cases hte : t < e
        · simp only [hte, ite_true]
          by_cases hkr : k < r
          · simp only [hkr, ite_true]
            refine ⟨⟨by omega, hne0, hc_rest⟩, ?_⟩
            simp only [rleDecode]
            exact (iter_atomPos_zeros_sub' he hkr _).symm
          · by_cases hkeq : k = r
            · subst hkeq
              simp only [hkr, ite_false, ite_true]
              refine ⟨hc_rest, ?_⟩
              simp only [rleDecode]
              have htail_hd : ∃ a as, (List.replicate c t ++ rleDecode tail) = a :: as ∧ a < e := by
                have hc' : c = (c - 1) + 1 := by omega
                rw [hc', List.replicate_succ, List.cons_append]
                exact ⟨t, List.replicate (c - 1) t ++ rleDecode tail, rfl, hte⟩
              exact (iter_atomPos_zeros_pop he _ htail_hd k).symm
            · simp only [hkr, hkeq, ite_false]
              refine ⟨canonRLE_rleCons e (k - r) hc_rest, ?_⟩
              rw [rleDecode_rleCons]
              have hsplit : k = r + (k - r) := by omega
              have hrhs : evalWord (List.replicate k (.pos e)) (rleDecode ((0, r) :: (t, c) :: tail)) =
                  evalWord (List.replicate (k - r) (.pos e))
                    (evalWord (List.replicate r (.pos e)) (rleDecode ((0, r) :: (t, c) :: tail))) := by
                rw [← iter_atomPos_split, ← hsplit]
              rw [hrhs]
              simp only [rleDecode]
              have htail_hd : ∃ a as, (List.replicate c t ++ rleDecode tail) = a :: as ∧ a < e := by
                have hc' : c = (c - 1) + 1 := by omega
                rw [hc', List.replicate_succ, List.cons_append]
                exact ⟨t, List.replicate (c - 1) t ++ rleDecode tail, rfl, hte⟩
              rw [iter_atomPos_zeros_pop he _ htail_hd r]
              have htpos : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
              rcases htpos with ⟨t', hteq⟩
              have hc' : c = (c - 1) + 1 := by omega
              have hstep : evalWord (List.replicate (k - r) (.pos e)) (List.replicate c t ++ rleDecode tail) =
                  List.replicate (k - r) e ++ (List.replicate c t ++ rleDecode tail) := by
                rw [hc', List.replicate_succ, List.cons_append, hteq]
                exact iter_atomPos_pos_le (by omega) _ (k - r)
              exact hstep.symm
        · by_cases hteq : t = e
          · subst hteq
            simp only [hte, ite_false, ite_true]
            by_cases hkr : k < r
            · simp only [hkr, ite_true]
              refine ⟨⟨by omega, hne0, hc_rest⟩, ?_⟩
              simp only [rleDecode]
              exact (iter_atomPos_zeros_sub' he hkr _).symm
            · simp only [hkr, ite_false]
              have hc_after : CanonRLE (if c > 1 then (t, c - 1) :: tail else tail) := by
                by_cases hcgt : c > 1
                · simp only [hcgt, ite_true]
                  cases tail with
                  | nil => simp [CanonRLE]; omega
                  | cons q2 qs2 => exact ⟨by omega, hc_rest.2.1, hc_rest.2.2⟩
                · simp only [hcgt, ite_false]
                  cases tail with
                  | nil => trivial
                  | cons q2 qs2 => exact hc_rest.2.2
              refine ⟨canonRLE_rleCons t (k - r + 1) (canonRLE_rleCons 0 1 hc_after), ?_⟩
              rw [rleDecode_rleCons, rleDecode_rleCons]
              have hdec_after : rleDecode (if c > 1 then (t, c - 1) :: tail else tail) =
                  List.replicate (c - 1) t ++ rleDecode tail := by
                by_cases hcgt : c > 1
                · simp [hcgt, rleDecode]
                · have hceq1 : c = 1 := by omega
                  simp [hceq1]
              rw [hdec_after]
              have hsplit : k = (r - 1) + (1 + (k - r)) := by omega
              have hrhs : evalWord (List.replicate k (.pos t)) (rleDecode ((0, r) :: (t, c) :: tail)) =
                  evalWord (List.replicate (k - r) (.pos t))
                    (evalWord (List.replicate 1 (.pos t))
                      (evalWord (List.replicate (r - 1) (.pos t)) (rleDecode ((0, r) :: (t, c) :: tail)))) := by
                rw [← iter_atomPos_split, ← iter_atomPos_split, ← hsplit]
              rw [hrhs]
              simp only [rleDecode]
              rw [iter_atomPos_zeros_pop1 he hr1 _]
              have hc' : c = (c - 1) + 1 := by omega
              have h1step : evalWord (List.replicate 1 (.pos t)) (0 :: (List.replicate c t ++ rleDecode tail)) =
                  t :: 0 :: (List.replicate (c - 1) t ++ rleDecode tail) := by
                rw [replicate_pos_unfold hc1 t, List.cons_append]
                simp [evalWord_cons, evalWord_nil, stepLetter, atomPos]
              rw [h1step]
              have htpos : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
              rcases htpos with ⟨t', ht'eq⟩
              have h2step : evalWord (List.replicate (k - r) (.pos t))
                  (t :: 0 :: (List.replicate (c - 1) t ++ rleDecode tail)) =
                  List.replicate (k - r) t ++ (t :: 0 :: (List.replicate (c - 1) t ++ rleDecode tail)) := by
                rw [ht'eq]
                exact iter_atomPos_pos_le (by omega) _ (k - r)
              rw [h2step]
              exact (replicate_cons_comm (k - r) t _).symm
          · -- t > e
            simp only [hte, hteq, ite_false]
            by_cases hkr : k < r
            · simp only [hkr, ite_true]
              refine ⟨⟨by omega, hne0, hc_rest⟩, ?_⟩
              simp only [rleDecode]
              exact (iter_atomPos_zeros_sub' he hkr _).symm
            · simp only [hkr, ite_false]
              refine ⟨⟨by omega, by omega, ⟨by omega, hne0, hc_rest⟩⟩, ?_⟩
              have hsplit : k = (r - 1) + (1 + (k - r)) := by omega
              have hrhs : evalWord (List.replicate k (.pos e)) (rleDecode ((0, r) :: (t, c) :: tail)) =
                  evalWord (List.replicate (k - r) (.pos e))
                    (evalWord (List.replicate 1 (.pos e))
                      (evalWord (List.replicate (r - 1) (.pos e)) (rleDecode ((0, r) :: (t, c) :: tail)))) := by
                rw [← iter_atomPos_split, ← iter_atomPos_split, ← hsplit]
              rw [hrhs]
              simp only [rleDecode]
              rw [iter_atomPos_zeros_pop1 he hr1 _]
              have hc' : c = (c - 1) + 1 := by omega
              have h1step : evalWord (List.replicate 1 (.pos e)) (0 :: (List.replicate c t ++ rleDecode tail)) =
                  e :: 0 :: (List.replicate c t ++ rleDecode tail) := by
                rw [replicate_pos_unfold hc1 t, List.cons_append]
                simp [evalWord_cons, evalWord_nil, stepLetter, atomPos, hte, hteq]
              rw [h1step]
              have hepos : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
              rcases hepos with ⟨e', he'eq⟩
              have h2step : evalWord (List.replicate (k - r) (.pos e))
                  (e :: 0 :: (List.replicate c t ++ rleDecode tail)) =
                  List.replicate (k - r) e ++ (e :: 0 :: (List.replicate c t ++ rleDecode tail)) := by
                rw [he'eq]
                exact iter_atomPos_pos_le (by omega) _ (k - r)
              rw [h2step]
              exact (replicate_cons_comm (k - r) e _).symm
    | succ h' =>
      have hr1 : 1 ≤ r := by
        cases rest with
        | nil => exact hc
        | cons _ _ => exact hc.1
      unfold rlePowPos
      simp only [hk0, ite_false]
      by_cases hgt : e < h' + 1
      · simp only [hgt, ite_true]
        refine ⟨hc, ?_⟩
        simp only [rleDecode]
        have hr' : r = (r - 1) + 1 := by omega
        rw [hr', List.replicate_succ, List.cons_append]
        exact (iter_atomPos_pos_gt hgt _ k).symm
      · simp only [hgt, ite_false]
        refine ⟨canonRLE_rleCons e k hc, ?_⟩
        rw [rleDecode_rleCons]
        simp only [rleDecode]
        have hr' : r = (r - 1) + 1 := by omega
        rw [hr', List.replicate_succ, List.cons_append]
        exact (iter_atomPos_pos_le (by omega) _ k).symm

theorem rlePowNeg_exact {e : Nat} (he : 1 ≤ e) (k : Nat) (st : RLEStack)
    (hc : CanonRLE st) (hv : ValidStack (rleDecode st)) :
    CanonRLE (rlePowNeg e k st) ∧
    rleDecode (rlePowNeg e k st) = evalWord (List.replicate k (.neg e)) (rleDecode st) := by
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨hc, rfl⟩
  cases st with
  | nil => exact False.elim hv
  | cons p rest =>
    rcases p with ⟨h, r⟩
    have hr1 : 1 ≤ r := by
      cases rest with
      | nil => exact hc
      | cons _ _ => exact hc.1
    unfold rlePowNeg
    simp only [hk0, ite_false]
    by_cases hgt : e < h
    · simp only [hgt, ite_true]
      refine ⟨hc, ?_⟩
      simp only [rleDecode]
      have hr' : r = (r - 1) + 1 := by omega
      rw [hr', List.replicate_succ, List.cons_append]
      exact (iter_atomNeg_gt hgt _ k).symm
    · by_cases hlt : h < e
      · simp only [hgt, hlt, ite_false, ite_true]
        refine ⟨canonRLE_rleCons 0 k hc, ?_⟩
        rw [rleDecode_rleCons]
        simp only [rleDecode]
        have hr' : r = (r - 1) + 1 := by omega
        rw [hr', List.replicate_succ, List.cons_append]
        exact (iter_atomNeg_lt he hlt _ k).symm
      · have heq : h = e := by omega
        subst heq
        simp only [hgt, ite_false]
        by_cases hkr : k < r
        · simp only [hkr, ite_true]
          have hc' : CanonRLE ((h, r - k) :: rest) := by
            cases rest with
            | nil => simp [CanonRLE]; omega
            | cons _ _ => exact ⟨by omega, hc.2.1, hc.2.2⟩
          refine ⟨hc', ?_⟩
          simp only [rleDecode]
          exact (iter_atomNeg_pop_e' he hkr _).symm
        · simp only [hkr, ite_false]
          cases rest with
          | nil =>
            -- ValidStack (List.replicate r h) with h ≥ 1 is impossible!
            exfalso
            simp only [rleDecode, List.append_nil] at hv
            have hinv : ∀ n, 1 ≤ n → ¬ ValidStack (List.replicate n h) := by
              intro n hn
              induction n with
              | zero => omega
              | succ m ih =>
                cases m with
                | zero =>
                  cases h with
                  | zero => omega
                  | succ k' => exact id
                | succ m' =>
                  intro hvm
                  cases h with
                  | zero => omega
                  | succ k' => exact ih (by omega) hvm.2
            exact hinv r hr1 hv
          | cons q tail =>
            rcases q with ⟨u, c⟩
            have hne : h ≠ u := hc.2.1
            have hc_rest : CanonRLE ((u, c) :: tail) := hc.2.2
            have hc1 : 1 ≤ c := by
              cases tail with
              | nil => exact hc_rest
              | cons _ _ => exact hc_rest.1
            -- Also by ValidStack on h^r :: u^c :: tail with h ≥ 1, we know u ≤ h, hence u < h!
            have hult : u < h := by
              simp only [rleDecode] at hv
              have hlast : ∀ n, 1 ≤ n → ValidStack (List.replicate n h ++ (u :: (List.replicate (c - 1) u ++ rleDecode tail))) → u ≤ h := by
                intro n hn
                induction n with
                | zero => omega
                | succ m ih =>
                  cases m with
                  | zero =>
                    intro hvm
                    cases h with
                    | zero => omega
                    | succ k' => exact hvm.1
                  | succ m' =>
                    intro hvm
                    cases h with
                    | zero => omega
                    | succ k' => exact ih (by omega) hvm.2
              have hc' : c = (c - 1) + 1 := by omega
              rw [hc', List.replicate_succ, List.cons_append] at hv
              have hle := hlast r hr1 hv
              omega
            -- Split k = (r - 1) + 1 + (k - r)
            have hsplit : k = (r - 1) + (1 + (k - r)) := by omega
            have hsplit_rhs : ∀ (s : Stack),
                evalWord (List.replicate k (.neg h)) s =
                  evalWord (List.replicate (k - r) (.neg h))
                    (evalWord (List.replicate 1 (.neg h))
                      (evalWord (List.replicate (r - 1) (.neg h)) s)) := fun s => by
              rw [← iter_atomNeg_split, ← iter_atomNeg_split, ← hsplit]
            cases u with
            | zero =>
              cases c with
              | zero => omega
              | succ c' =>
                cases c' with
                | zero =>
                  -- (0, 1) :: tail
                  cases tail with
                  | nil =>
                    refine ⟨by simp [CanonRLE], ?_⟩
                    rw [hsplit_rhs]
                    simp only [rleDecode, List.append_nil]
                    rw [iter_atomNeg_pop_e1 he hr1 _]
                    simp only [List.replicate_succ, List.replicate_zero,
                      evalWord_cons, evalWord_nil, stepLetter, atomNeg, Nat.lt_irrefl, ite_false]
                    rw [iter_atomNeg_lt he (by omega) [] (k - r)]
                    simpa using (replicate_cons_comm (k - r) 0 []).symm
                  | cons q2 tail2 =>
                    rcases q2 with ⟨v, vc⟩
                    have h0nev : 0 ≠ v := hc_rest.2.1
                    have hc_tail2 : CanonRLE ((v, vc) :: tail2) := hc_rest.2.2
                    have hvc1 : 1 ≤ vc := by
                      cases tail2 with
                      | nil => exact hc_tail2
                      | cons _ _ => exact hc_tail2.1
                    by_cases hvh : v ≤ h
                    · simp only [hvh, ite_true]
                      refine ⟨canonRLE_rleCons 0 (k - r + 1) (canonRLE_rleCons h 1 hc_tail2), ?_⟩
                      rw [rleDecode_rleCons, rleDecode_rleCons, hsplit_rhs]
                      simp only [rleDecode]
                      rw [iter_atomNeg_pop_e1 he hr1 _]
                      have hvc' : vc = (vc - 1) + 1 := by omega
                      have h1step : evalWord (List.replicate 1 (.neg h))
                          (h :: (List.replicate 1 0 ++ (List.replicate vc v ++ rleDecode tail2))) =
                          0 :: h :: (List.replicate vc v ++ rleDecode tail2) := by
                        rw [replicate_pos_unfold hvc1 v, List.cons_append]
                        simp [evalWord_cons, evalWord_nil, stepLetter, atomNeg, hvh]
                      rw [h1step, iter_atomNeg_lt he (by omega) _ (k - r)]
                      exact (replicate_cons_comm (k - r) 0 _).symm
                    · simp only [hvh, ite_false]
                      refine ⟨⟨by omega, h0nev, hc_tail2⟩, ?_⟩
                      rw [hsplit_rhs]
                      simp only [rleDecode]
                      rw [iter_atomNeg_pop_e1 he hr1 _]
                      have hvc' : vc = (vc - 1) + 1 := by omega
                      have h1step : evalWord (List.replicate 1 (.neg h))
                          (h :: (List.replicate 1 0 ++ (List.replicate vc v ++ rleDecode tail2))) =
                          0 :: (List.replicate vc v ++ rleDecode tail2) := by
                        rw [replicate_pos_unfold hvc1 v, List.cons_append]
                        simp [evalWord_cons, evalWord_nil, stepLetter, atomNeg, hvh]
                      rw [h1step, iter_atomNeg_lt he (by omega) _ (k - r)]
                      exact (replicate_cons_comm (k - r) 0 _).symm
                | succ c'' =>
                  -- (0, c'' + 2) :: tail
                  have hc_sub : CanonRLE ((0, c'' + 1) :: tail) := by
                    cases tail with
                    | nil => simp [CanonRLE]
                    | cons _ _ => exact ⟨by omega, hc_rest.2.1, hc_rest.2.2⟩
                  refine ⟨⟨by omega, by omega, ⟨by omega, by omega, hc_sub⟩⟩, ?_⟩
                  rw [hsplit_rhs]
                  simp only [rleDecode]
                  rw [iter_atomNeg_pop_e1 he hr1 _]
                  have h0le : 0 ≤ h := Nat.zero_le h
                  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
                    evalWord_cons, evalWord_nil, stepLetter, atomNeg, Nat.lt_irrefl, ite_false, h0le, ite_true]
                  rw [iter_atomNeg_lt he (by omega) _ (k - r)]
                  exact (replicate_cons_comm (k - r) 0 _).symm
            | succ u' =>
              -- (u' + 1, c) :: tail with u' + 1 < h
              refine ⟨canonRLE_rleCons 0 (k - r) hc_rest, ?_⟩
              rw [rleDecode_rleCons, hsplit_rhs]
              simp only [rleDecode]
              rw [iter_atomNeg_pop_e1 he hr1 _]
              have hc' : c = (c - 1) + 1 := by omega
              have h1step : evalWord (List.replicate 1 (.neg h))
                  (h :: (List.replicate c (u' + 1) ++ rleDecode tail)) =
                  List.replicate c (u' + 1) ++ rleDecode tail := by
                rw [replicate_pos_unfold hc1 (u' + 1), List.cons_append]
                simp [evalWord_cons, evalWord_nil, stepLetter, atomNeg]
              rw [h1step]
              have h2step : evalWord (List.replicate (k - r) (.neg h))
                  (List.replicate c (u' + 1) ++ rleDecode tail) =
                  List.replicate (k - r) 0 ++ (List.replicate c (u' + 1) ++ rleDecode tail) := by
                rw [replicate_pos_unfold hc1 (u' + 1), List.cons_append]
                exact iter_atomNeg_lt he hult _ (k - r)
              exact h2step.symm

/-- Part 1 Main Theorem:
    Executing any power-compressed word `pw` via `O(1)`-run affine transitions `rleEvalPowWord`
    produces the EXACT same stack as expanding `pw` and executing all atomic transitions,
    and `affineRunAccept` decides `inPd` with 100% soundness and completeness. -/
theorem theorem_affine_run_step_exact_agrees_with_iterated_atomic
    (pw : PowWord) (hpw : ValidPowWord pw) :
    (∀ st, CanonRLE st → ValidStack (rleDecode st) →
      CanonRLE (rleEvalPowWord pw st) ∧
      rleDecode (rleEvalPowWord pw st) = evalWord (expandPowWord pw) (rleDecode st)) ∧
    (affineRunAccept pw = true ↔ inPd (expandPowWord pw)) := by
  have hmain : ∀ (pw : PowWord), ValidPowWord pw →
      ∀ st, CanonRLE st → ValidStack (rleDecode st) →
        CanonRLE (rleEvalPowWord pw st) ∧
        rleDecode (rleEvalPowWord pw st) = evalWord (expandPowWord pw) (rleDecode st) := by
    intro pw'
    induction pw' with
    | nil =>
      intro _ st hc _
      exact ⟨hc, rfl⟩
    | cons p rest ih =>
      intro hp st hc hv
      rcases p with ⟨a, k⟩
      have ha : a.valid := hp (a, k) (List.mem_cons_self ..)
      have hrest : ValidPowWord rest := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have hstep : CanonRLE (rleStepPow a k st) ∧
          rleDecode (rleStepPow a k st) = evalWord (List.replicate k a) (rleDecode st) := by
        cases a with
        | pos e => exact rlePowPos_exact ha k st hc hv
        | neg e => exact rlePowNeg_exact ha k st hc hv
      have hv_next : ValidStack (rleDecode (rleStepPow a k st)) := by
        rw [hstep.2]
        exact evalWord_valid (validWord_replicate ha k) hv
      have htail := ih hrest (rleStepPow a k st) hstep.1 hv_next
      refine ⟨htail.1, ?_⟩
      change rleDecode (rleEvalPowWord rest (rleStepPow a k st)) = _
      rw [htail.2, hstep.2]
      unfold expandPowWord
      simp only [List.map_cons, List.flatten_cons, evalWord_append]
  have h1 := hmain pw hpw
  refine ⟨h1, ?_⟩
  have h0 := h1 [(0, 1)] (by simp [CanonRLE]) (by simp [rleDecode, ValidStack])
  have hv_end : ValidStack (evalWord (expandPowWord pw) [0]) :=
    evalWord_valid (validWord_expandPowWord hpw) trivial
  unfold affineRunAccept inPd
  rw [inPdStack_iff_head_zero hv_end]
  have hdec : rleDecode (rleEvalPowWord pw [(0, 1)]) = evalWord (expandPowWord pw) [0] := h0.2
  have hcan : CanonRLE (rleEvalPowWord pw [(0, 1)]) := h0.1
  cases hst : rleEvalPowWord pw [(0, 1)] with
  | nil =>
    rw [hst] at hdec
    simp only [rleDecode] at hdec
    rw [← hdec] at hv_end
    exact False.elim hv_end
  | cons hd tl =>
    rcases hd with ⟨sym, cnt⟩
    rw [hst] at hdec hcan
    have hcnt : 1 ≤ cnt := by
      cases tl with
      | nil => exact hcan
      | cons _ _ => exact hcan.1
    have hcnt' : cnt = (cnt - 1) + 1 := by omega
    cases sym with
    | zero =>
      constructor
      · intro _
        rw [← hdec, rleDecode, hcnt', List.replicate_succ, List.cons_append]
        exact ⟨_, rfl⟩
      · intro _; rfl
    | succ s' =>
      constructor
      · intro h; cases h
      · rintro ⟨rest, hEq⟩
        rw [← hdec, rleDecode, hcnt', List.replicate_succ, List.cons_append] at hEq
        injection hEq with hbad
        omega


-- ============================================================================
-- SECTION 3: ABSTRACT FIELDS, LINEAR ALGEBRA & MATRIX REPRESENTATIONS
-- ============================================================================

class FieldK (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ {a}, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

namespace FieldK

variable {K : Type} [FieldK K]

def sub (a b : K) : K := add a (neg b)

theorem add_zero (a : K) : add a zero = a := by rw [add_comm, zero_add]
theorem neg_add (a : K) : add (neg a) a = zero := by rw [add_comm, add_neg]
theorem mul_one (a : K) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem inv_mul_cancel {a : K} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel ha]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by rw [mul_comm, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  apply add_left_cancel (a := mul a b)
  rw [← right_distrib, add_neg, zero_mul, add_neg]

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : neg (zero : K) = zero := by
  apply add_left_cancel (a := zero)
  rw [add_neg, add_zero]

theorem neg_add_distrib (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_neg]
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_neg, add_zero, add_neg]

theorem mul_eq_zero_iff {a b : K} : mul a b = zero ↔ a = zero ∨ b = zero := by
  constructor
  · intro h
    by_cases ha : a = zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (mul (inv a)) h
      rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

/-- Sum of `f : Fin n → K`. -/
def sumFin : (n : Nat) → (Fin n → K) → K
  | 0, _ => zero
  | n + 1, f => add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin n (fun i => f i.succ))

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (zero : K)) = zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumFin, ih, zero_add]

theorem sumFin_ext {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin, h ⟨0, Nat.zero_lt_succ m⟩]
    rw [ih (fun i => h i.succ)]

theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    sumFin n (fun i => add (f i) (g i)) = add (sumFin n f) (sumFin n g) := by
  induction n with
  | zero => simp [sumFin, zero_add]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (g ⟨0, Nat.zero_lt_succ m⟩), add_assoc]

theorem sumFin_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    sumFin n (fun i => mul c (f i)) = mul c (sumFin n f) := by
  induction n with
  | zero => simp [sumFin, mul_zero]
  | succ m ih =>
    simp only [sumFin, left_distrib]
    rw [ih (fun i => f i.succ)]

theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumFin n (fun i => mul (f i) c) = mul (sumFin n f) c := by
  induction n with
  | zero => simp [sumFin, zero_mul]
  | succ m ih =>
    simp only [sumFin, right_distrib]
    rw [ih (fun i => f i.succ)]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → K) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ m' ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.succ j), ← sumFin_add]

/-- Linear combination of a list of vectors in `Fin r → K`. -/
def linComb {r : Nat} : List K → List (Fin r → K) → (Fin r → K)
  | [], _ => fun _ => zero
  | c :: cs, vs =>
      match vs with
      | [] => fun _ => zero
      | v :: vs' => fun i => add (mul c (v i)) (linComb cs vs' i)

theorem linComb_zeros {r : Nat} : ∀ (cs : List K) (vs : List (Fin r → K)),
    (∀ c ∈ cs, c = zero) → ∀ i, linComb cs vs i = zero
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | c :: cs, v :: vs, hz, i => by
      have hc : c = zero := hz c (List.mem_cons_self ..)
      have hcs : ∀ x ∈ cs, x = zero := fun x hx => hz x (List.mem_cons_of_mem c hx)
      simp only [linComb, hc, zero_mul, zero_add]
      exact linComb_zeros cs vs hcs i

theorem linComb_append {r : Nat} : ∀ (c1 c2 : List K) (v1 v2 : List (Fin r → K)),
    c1.length = v1.length →
    ∀ i, linComb (c1 ++ c2) (v1 ++ v2) i = add (linComb c1 v1 i) (linComb c2 v2 i)
  | [], c2, [], v2, _, i => by simp [linComb, zero_add]
  | c :: c1, c2, v :: v1, v2, hlen, i => by
      simp only [List.cons_append, linComb]
      rw [linComb_append c1 c2 v1 v2 (Nat.succ.inj hlen) i, add_assoc]
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _ => by simp at hlen

theorem linComb_scale {r : Nat} (a : K) : ∀ (cs : List K) (vs : List (Fin r → K)) (i : Fin r),
    linComb (cs.map (mul a)) vs i = mul a (linComb cs vs i)
  | [], _, _ => by simp [linComb, mul_zero]
  | _ :: _, [], _ => by simp [linComb, mul_zero]
  | c :: cs, v :: vs, i => by
      simp only [List.map_cons, linComb, left_distrib, mul_assoc]
      rw [linComb_scale a cs vs i]

def LinIndep {r : Nat} (vs : List (Fin r → K)) : Prop :=
  ∀ cs : List K, cs.length = vs.length →
    (∀ i, linComb cs vs i = zero) → ∀ c ∈ cs, c = zero

/-- Gaussian elimination: any linearly independent list of vectors in `Fin r → K` has length `≤ r`. -/
theorem linIndep_le_dim : ∀ {r : Nat} (vs : List (Fin r → K)), LinIndep vs → vs.length ≤ r
  | 0, vs, hind => by
      cases vs with
      | nil => exact Nat.le_refl 0
      | cons v rest =>
        exfalso
        let cs : List K := one :: List.replicate rest.length zero
        have hlen : cs.length = (v :: rest).length := by simp [cs]
        have hzero : ∀ i : Fin 0, linComb cs (v :: rest) i = zero := fun i => Fin.elim0 i
        have h1 : (one : K) = zero := hind cs hlen hzero one (List.mem_cons_self ..)
        exact zero_ne_one h1.symm
  | r + 1, vs, hind => by
      let z0 : Fin (r + 1) := 0
      by_cases hall0 : ∀ v ∈ vs, v z0 = zero
      · -- Project to `Fin r → K` by dropping coordinate 0
        let proj : (Fin (r + 1) → K) → (Fin r → K) := fun v i => v i.succ
        have hproj : LinIndep (vs.map proj) := by
          intro cs hlen hcomb
          apply hind cs (by simpa using hlen)
          intro idx
          cases idx using Fin.cases with
          | zero =>
            have h0 : ∀ (cs' : List K) (vs' : List (Fin (r + 1) → K)),
                (∀ v ∈ vs', v z0 = zero) → linComb cs' vs' z0 = zero := by
              intro cs' vs'
              induction cs' generalizing vs' with
              | nil => intro _; rfl
              | cons c' cs'' ih =>
                intro hzv
                cases vs' with
                | nil => rfl
                | cons v' vs'' =>
                  simp only [linComb, hzv v' (List.mem_cons_self ..), mul_zero, zero_add]
                  exact ih vs'' (fun w hw => hzv w (List.mem_cons_of_mem _ hw))
            exact h0 cs vs hall0
          | succ j =>
            have hmap : ∀ (cs' : List K) (vs' : List (Fin (r + 1) → K)),
                linComb cs' (vs'.map proj) j = linComb cs' vs' j.succ := by
              intro cs' vs'
              induction cs' generalizing vs' with
              | nil => rfl
              | cons c' cs'' ih =>
                cases vs' with
                | nil => rfl
                | cons v' vs'' =>
                  simp only [List.map_cons, linComb, proj]
                  rw [ih vs'']
            rw [← hmap cs vs]
            exact hcomb j
        have hle := linIndep_le_dim (vs.map proj) hproj
        simp only [List.length_map] at hle
        omega
      · -- Pick a pivot vector `vp ∈ vs` with `vp z0 ≠ 0`
        have hex : ∃ p1 vp p2, vs = p1 ++ vp :: p2 ∧ vp z0 ≠ zero := by
          clear hind
          induction vs with
          | nil => exfalso; exact hall0 (fun _ h => nomatch h)
          | cons v rest ih =>
            by_cases hv : v z0 = zero
            · have hnot : ¬ ∀ w ∈ rest, w z0 = zero := by
                intro h; apply hall0; intro w hw
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact hv
                · exact h w hw'
              rcases ih hnot with ⟨p1, vp, p2, rfl, hvp⟩
              exact ⟨v :: p1, vp, p2, rfl, hvp⟩
            · exact ⟨[], v, rest, rfl, hv⟩
        rcases hex with ⟨p1, vp, p2, rfl, hvp⟩
        let elim : (Fin (r + 1) → K) → (Fin r → K) := fun w i =>
          sub (w i.succ) (mul (mul (w z0) (inv (vp z0))) (vp i.succ))
        let rest := p1 ++ p2
        have helim_ind : LinIndep (rest.map elim) := by
          intro cs hlen hcomb
          -- Split cs into cs1 (length p1.length) and cs2 (length p2.length)
          let cs1 := cs.take p1.length
          let cs2 := cs.drop p1.length
          have hcs_eq : cs = cs1 ++ cs2 := (List.take_append_drop p1.length cs).symm
          have hlen_rest : cs.length = p1.length + p2.length := by
            simpa [rest, List.length_append] using hlen
          have hlen1 : cs1.length = p1.length := by
            simp only [cs1, List.length_take]; omega
          have hlen2 : cs2.length = p2.length := by
            simp only [cs2, List.length_drop]; omega
          -- Compute pivot coefficient cp = - (linComb cs1 p1 z0 + linComb cs2 p2 z0) * inv (vp z0)
          let s0 := add (linComb cs1 p1 z0) (linComb cs2 p2 z0)
          let cp := neg (mul s0 (inv (vp z0)))
          let full_cs := cs1 ++ cp :: cs2
          have hfull_len : full_cs.length = (p1 ++ vp :: p2).length := by
            simp [full_cs, hlen1, hlen2]
          -- Helper: linComb cs (rest.map elim) j = linComb cs rest j.succ - (linComb cs rest z0 * inv(vp z0)) * vp j.succ
          have helim_eq : ∀ (ds : List K) (ws : List (Fin (r + 1) → K)) (j : Fin r),
              linComb ds (ws.map elim) j =
                add (linComb ds ws j.succ) (mul (neg (mul (linComb ds ws z0) (inv (vp z0)))) (vp j.succ)) := by
            intro ds ws j
            induction ds generalizing ws with
            | nil => simp [linComb, zero_mul, neg_zero, add_zero]
            | cons d ds' ih =>
              cases ws with
              | nil => simp [linComb, zero_mul, neg_zero, add_zero]
              | cons w ws' =>
                simp only [List.map_cons, linComb]
                rw [ih ws']
                simp only [elim, sub]
                -- Algebraic rearrangement
                have t1 : mul d (add (w j.succ) (neg (mul (mul (w z0) (inv (vp z0))) (vp j.succ)))) =
                    add (mul d (w j.succ)) (mul (neg (mul (mul d (w z0)) (inv (vp z0)))) (vp j.succ)) := by
                  rw [left_distrib, mul_neg, neg_mul, mul_assoc, mul_assoc, ← mul_assoc d (w z0)]
                rw [t1]
                have t2 : mul (neg (mul (add (mul d (w z0)) (linComb ds' ws' z0)) (inv (vp z0)))) (vp j.succ) =
                    add (mul (neg (mul (mul d (w z0)) (inv (vp z0)))) (vp j.succ))
                        (mul (neg (mul (linComb ds' ws' z0) (inv (vp z0)))) (vp j.succ)) := by
                  rw [right_distrib, neg_add_distrib, right_distrib]
                rw [t2]
                rw [add_assoc, add_assoc]
                congr 1
                rw [← add_assoc, add_comm (mul (neg (mul (mul d (w z0)) (inv (vp z0)))) (vp j.succ)), add_assoc]
          have hfull_zero : ∀ idx : Fin (r + 1), linComb full_cs (p1 ++ vp :: p2) idx = zero := by
            intro idx
            simp only [full_cs]
            rw [linComb_append cs1 (cp :: cs2) p1 (vp :: p2) hlen1 idx]
            simp only [linComb]
            cases idx using Fin.cases with
            | zero =>
              -- linComb cs1 p1 z0 + (cp * vp z0 + linComb cs2 p2 z0)
              have hcp : mul cp (vp z0) = neg s0 := by
                simp only [cp]
                rw [neg_mul, mul_assoc, inv_mul_cancel hvp, mul_one]
              rw [hcp]
              rw [← add_assoc, add_comm (linComb cs1 p1 z0) (neg s0), add_assoc,
                  add_comm (linComb cs1 p1 z0) (linComb cs2 p2 z0)]
              have hs0c : add (linComb cs2 p2 z0) (linComb cs1 p1 z0) = s0 := add_comm _ _
              rw [hs0c, neg_add]
            | succ j =>
              have hj := hcomb j
              rw [helim_eq cs rest j, hcs_eq] at hj
              simp only [rest] at hj
              rw [linComb_append cs1 cs2 p1 p2 hlen1 j.succ,
                  linComb_append cs1 cs2 p1 p2 hlen1 z0] at hj
              -- hj : (linComb cs1 p1 j.succ + linComb cs2 p2 j.succ) + cp * vp j.succ = zero
              rw [← add_assoc, add_comm (linComb cs1 p1 j.succ) (mul cp (vp j.succ)),
                  add_assoc, add_comm (mul cp (vp j.succ))]
              exact hj
          have hall_full := hind full_cs hfull_len hfull_zero
          intro c hc
          rw [hcs_eq] at hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact hall_full c (List.mem_append_left _ hc1)
          · exact hall_full c (List.mem_append_right _ (List.mem_cons_of_mem cp hc2))
        have hle := linIndep_le_dim (rest.map elim) helim_ind
        simp only [rest, List.length_map, List.length_append] at hle
        simp only [List.length_append, List.length_cons]
        omega

/-- Linear / signed matrix representation of dimension `r` over field `K`. -/
structure LinearRep (K : Type) [FieldK K] (r : Nat) where
  alpha : Fin r → K
  mat : SignedLetter → Fin r → Fin r → K
  omega : Fin r → K

def vecMat {K : Type} [FieldK K] {r : Nat} (v : Fin r → K) (M : Fin r → Fin r → K) : Fin r → K :=
  fun j => sumFin r (fun i => mul (v i) (M i j))

def matVec {K : Type} [FieldK K] {r : Nat} (M : Fin r → Fin r → K) (w : Fin r → K) : Fin r → K :=
  fun i => sumFin r (fun j => mul (M i j) (w j))

def dot {K : Type} [FieldK K] {r : Nat} (u v : Fin r → K) : K :=
  sumFin r (fun i => mul (u i) (v i))

theorem dot_vecMat {K : Type} [FieldK K] {r : Nat} (v : Fin r → K) (M : Fin r → Fin r → K) (w : Fin r → K) :
    dot (vecMat v M) w = dot v (matVec M w) := by
  unfold dot vecMat matVec
  apply Eq.trans (b := sumFin r (fun j => sumFin r (fun i => mul (mul (v i) (M i j)) (w j))))
  · apply sumFin_ext; intro j; exact (sumFin_mul_right _ _).symm
  · rw [sumFin_swap]
    apply sumFin_ext; intro i
    rw [← sumFin_mul_left]
    apply sumFin_ext; intro j
    exact mul_assoc _ _ _

theorem vecMat_linComb {K : Type} [FieldK K] {r : Nat} (M : Fin r → Fin r → K) :
    ∀ (cs : List K) (vs : List (Fin r → K)) (j : Fin r),
      vecMat (linComb cs vs) M j = linComb cs (vs.map (fun v => vecMat v M)) j
  | [], _, j => by
      simp only [linComb, vecMat]
      apply Eq.trans (b := sumFin r (fun _ => (zero : K)))
      · apply sumFin_ext; intro i; exact zero_mul _
      · exact sumFin_zero r
  | _ :: _, [], j => by
      simp only [linComb, List.map_nil, vecMat]
      apply Eq.trans (b := sumFin r (fun _ => (zero : K)))
      · apply sumFin_ext; intro i; exact zero_mul _
      · exact sumFin_zero r
  | c :: cs, v :: vs, j => by
      simp only [List.map_cons, linComb, vecMat]
      have h1 : (fun i => mul (add (mul c (v i)) (linComb cs vs i)) (M i j)) =
          (fun i => add (mul c (mul (v i) (M i j))) (mul (linComb cs vs i) (M i j))) := by
        funext i; rw [right_distrib, mul_assoc]
      rw [h1, sumFin_add, sumFin_mul_left]
      congr 1
      exact vecMat_linComb M cs vs j

theorem dot_linComb_left {K : Type} [FieldK K] {r : Nat} (w : Fin r → K) :
    ∀ (cs : List K) (vs : List (Fin r → K)),
      dot (linComb cs vs) w =
        (List.zipWith (fun c v => mul c (dot v w)) cs vs).foldr add zero
  | [], _ => by
      simp only [linComb, dot, List.zipWith_nil_left, List.foldr_nil]
      apply Eq.trans (b := sumFin r (fun _ => (zero : K)))
      · apply sumFin_ext; intro i; exact zero_mul _
      · exact sumFin_zero r
  | _ :: _, [] => by
      simp only [linComb, dot, List.zipWith_nil_right, List.foldr_nil]
      apply Eq.trans (b := sumFin r (fun _ => (zero : K)))
      · apply sumFin_ext; intro i; exact zero_mul _
      · exact sumFin_zero r
  | c :: cs, v :: vs => by
      simp only [linComb, dot, List.zipWith_cons_cons, List.foldr_cons]
      have h1 : (fun i => mul (add (mul c (v i)) (linComb cs vs i)) (w i)) =
          (fun i => add (mul c (mul (v i) (w i))) (mul (linComb cs vs i) (w i))) := by
        funext i; rw [right_distrib, mul_assoc]
      rw [h1, sumFin_add, sumFin_mul_left]
      congr 1
      exact dot_linComb_left w cs vs

def fwdVec {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (w : Word) : Fin r → K :=
  w.foldl (fun v a => vecMat v (rep.mat a)) rep.alpha

def bwdVec {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) : Word → (Fin r → K)
  | [] => rep.omega
  | a :: w => matVec (rep.mat a) (bwdVec rep w)

def evalRep {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (w : Word) : K :=
  dot (fwdVec rep w) rep.omega

theorem fwdVec_append {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (u v : Word) :
    fwdVec rep (u ++ v) = v.foldl (fun acc a => vecMat acc (rep.mat a)) (fwdVec rep u) :=
  List.foldl_append

theorem dot_fwd_bwd {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) :
    ∀ (v : Word) (uVec : Fin r → K),
      dot (v.foldl (fun acc a => vecMat acc (rep.mat a)) uVec) rep.omega =
      dot uVec (bwdVec rep v)
  | [], _ => rfl
  | a :: v, uVec => by
      simp only [List.foldl_cons, bwdVec]
      rw [dot_fwd_bwd rep v (vecMat uVec (rep.mat a)), dot_vecMat]

theorem evalRep_split {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (u v : Word) :
    evalRep rep (u ++ v) = dot (fwdVec rep u) (bwdVec rep v) := by
  unfold evalRep
  rw [fwdVec_append, dot_fwd_bwd]

/-- Triangular Hankel rank lower bound over ANY field `K`:
    if `h(j) = evalRep rep (u ++ A^j ++ v)` has `h(J) ≠ 0` and `h(j) = 0` for all `j > J`,
    then `J + 1 ≤ r`. -/
theorem linearRep_triangular_hankel_lb {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (u v : Word) (A : SignedLetter) (J : Nat)
    (hJ : evalRep rep (u ++ List.replicate J A ++ v) ≠ zero)
    (hzero : ∀ j, J < j → evalRep rep (u ++ List.replicate j A ++ v) = zero) :
    J + 1 ≤ r := by
  -- Build the list of J + 1 forward vectors r_i = fwdVec rep (u ++ A^i) for i = 0..J
  let rowVec : Nat → (Fin r → K) := fun i => fwdVec rep (u ++ List.replicate i A)
  let colVec : Nat → (Fin r → K) := fun j => bwdVec rep (List.replicate (J - j) A ++ v)
  have hpair : ∀ i j, j ≤ J → dot (rowVec i) (colVec j) = evalRep rep (u ++ List.replicate (i + (J - j)) A ++ v) := by
    intro i j _
    simp only [rowVec, colVec]
    rw [← evalRep_split, List.append_assoc, List.append_assoc, ← List.append_assoc (List.replicate i A),
        List.replicate_append_replicate]
  -- Build list `[rowVec 0, rowVec 1, ..., rowVec J]`
  let rowsFrom : Nat → Nat → List (Fin r → K) := fun start len =>
    (List.range len).map (fun t => rowVec (start + t))
  have hind : ∀ (len start : Nat), start + len ≤ J + 1 → LinIndep (rowsFrom start len) := by
    intro len
    induction len with
    | zero =>
      intro start _ cs hlen _ c hc
      simp [rowsFrom] at hlen
      cases cs with
      | nil => exact nomatch hc
      | cons _ _ => simp at hlen
    | succ len' ih =>
      intro start hbound cs hlen hcomb
      cases cs with
      | nil => simp [rowsFrom] at hlen
      | cons c0 cs' =>
        have hrows : rowsFrom start (len' + 1) = rowVec start :: rowsFrom (start + 1) len' := by
          simp only [rowsFrom, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
          congr 1
          apply List.map_congr_left
          intro t _
          simp only [Function.comp_apply]
          congr 1; omega
        rw [hrows] at hcomb hlen
        -- Dot with colVec start: every term with t ≥ 1 has (start + 1 + t) + (J - start) > J, hence 0!
        have hdot0 : dot (linComb (c0 :: cs') (rowVec start :: rowsFrom (start + 1) len')) (colVec start) = zero := by
          unfold dot
          apply Eq.trans (b := sumFin r (fun _ => (zero : K)))
          · apply sumFin_ext; intro k; rw [hcomb k, zero_mul]
          · exact sumFin_zero r
        rw [dot_linComb_left] at hdot0
        simp only [List.zipWith_cons_cons, List.foldr_cons] at hdot0
        have htail_zero :
            (List.zipWith (fun c w => mul c (dot w (colVec start))) cs' (rowsFrom (start + 1) len')).foldr add zero = zero := by
          have hgen : ∀ (ds : List K) (ws : List (Fin r → K)),
              (∀ w ∈ ws, dot w (colVec start) = zero) →
              (List.zipWith (fun c w => mul c (dot w (colVec start))) ds ws).foldr add zero = zero := by
            intro ds ws
            induction ds generalizing ws with
            | nil => intro _; rfl
            | cons d ds' ihd =>
              intro hwz
              cases ws with
              | nil => rfl
              | cons w ws' =>
                simp only [List.zipWith_cons_cons, List.foldr_cons, hwz w (List.mem_cons_self ..), mul_zero, zero_add]
                exact ihd ws' (fun x hx => hwz x (List.mem_cons_of_mem _ hx))
          apply hgen
          intro w hw
          simp only [rowsFrom, List.mem_map] at hw
          rcases hw with ⟨t, _, rfl⟩
          rw [hpair (start + 1 + t) start (by omega)]
          exact hzero _ (by omega)
        rw [htail_zero, add_zero] at hdot0
        rw [hpair start start (by omega)] at hdot0
        have haddJ : start + (J - start) = J := by omega
        rw [haddJ] at hdot0
        have hc0 : c0 = zero := by
          rcases mul_eq_zero_iff.mp hdot0 with h | h
          · exact h
          · exact False.elim (hJ h)
        have hcomb' : ∀ k, linComb cs' (rowsFrom (start + 1) len') k = zero := by
          intro k
          have hk := hcomb k
          simp only [linComb, hc0, zero_mul, zero_add] at hk
          exact hk
        have hcs' : ∀ c ∈ cs', c = zero :=
          ih (start + 1) (by omega) cs' (by simpa [rowsFrom] using hlen) hcomb'
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hc0
        · exact hcs' c hc'
  have hle := linIndep_le_dim (rowsFrom 0 (J + 1)) (hind (J + 1) 0 (by omega))
  simpa [rowsFrom] using hle

end FieldK

open FieldK (LinearRep evalRep fwdVec bwdVec evalRep_split fwdVec_append linearRep_triangular_hankel_lb)


-- ============================================================================
-- SECTION 4 (PART 2): CONCRETE Tower(m) SEPARATION (Ω(m) STATIC vs O(1) AFFINE)
-- ============================================================================

/-- Concrete prefix `u` generating `(0, 75, 1, 0, 2, 0)` from `[0]`. -/
def towerUPow : PowWord :=
  [(.pos 2, 1), (.neg 3, 1), (.pos 1, 1), (.pos 75, 1), (.neg 76, 1)]

/-- Concrete suffix `v_m` whose inverse after `X_40` gives `(40, 1^{m+2}, 0, 2, 0)`.
    Note `(.pos 40, 1), (.pos 2, 1), (.neg 40, 1)` is freely reduced and keeps the exact
    `X_40` cut witness from `OrderCuts/Tower.md §1`! -/
def towerVPow (m : Nat) : PowWord :=
  [(.pos 40, 1), (.pos 2, 1), (.neg 40, 1), (.neg 1, m + 2), (.pos 3, 1), (.neg 2, 1)]

/-- The power-compressed `Tower(m)` word `z_m = u · X_1^{m+1} · v_m` (CONSTANT 12 atoms!). -/
def towerPowWord (m : Nat) : PowWord :=
  towerUPow ++ [(.pos 1, m + 1)] ++ towerVPow m

def towerPerturbedPow (m j : Nat) : PowWord :=
  towerUPow ++ [(.pos 1, j)] ++ towerVPow m

theorem validPowWord_towerUPow : ValidPowWord towerUPow := by
  intro p hp
  simp only [towerUPow, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [SignedLetter.valid]

theorem validPowWord_towerVPow (m : Nat) : ValidPowWord (towerVPow m) := by
  intro p hp
  simp only [towerVPow, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SignedLetter.valid]

theorem validPowWord_towerPerturbed (m j : Nat) : ValidPowWord (towerPerturbedPow m j) := by
  intro p hp
  simp only [towerPerturbedPow, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (h | rfl) | h
  · exact validPowWord_towerUPow p h
  · simp [SignedLetter.valid]
  · exact validPowWord_towerVPow m p h

theorem validPowWord_towerPowWord (m : Nat) : ValidPowWord (towerPowWord m) :=
  validPowWord_towerPerturbed m (m + 1)

theorem towerPowWord_const_atoms (m : Nat) : (towerPowWord m).length = 12 := rfl

/-- Exact RLE evaluation of `towerUPow` from `[(0, 1)]`: produces `[(0,1), (75,1), (1,1), (0,1), (2,1), (0,1)]`. -/
theorem rle_towerU_exact :
    rleEvalPowWord towerUPow [(0, 1)] = [(0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
  decide

/-- Exact `OrderCuts/Tower.md §1` forward cut stack right after `X_40`:
    `(40, 1^{m+1}, 0, 75, 1, 0, 2, 0)`. -/
theorem tower_forward_cut_stack_exact (m : Nat) :
    rleEvalPowWord (towerUPow ++ [(.pos 1, m + 1), (.pos 40, 1)]) [(0, 1)] =
      [(40, 1), (1, m + 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
  simp only [rleEvalPowWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change rleStepPow (.pos 40) 1 (rleStepPow (.pos 1) (m + 1) (rleEvalPowWord towerUPow [(0, 1)])) = _
  rw [rle_towerU_exact]
  simp [rleStepPow, rlePowPos, rleCons]

/-- Exact `OrderCuts/Tower.md §1` backward cut stack right after `X_40` (inverse of tail after `X_40`):
    `(40, 1^{m+2}, 0, 2, 0)`. -/
theorem tower_backward_cut_stack_exact (m : Nat) :
    rleEvalPowWord [(.pos 2, 1), (.neg 3, 1), (.pos 1, m + 2), (.pos 40, 1)] [(0, 1)] =
      [(40, 1), (1, m + 2), (0, 1), (2, 1), (0, 1)] := by
  have hpref : rleEvalPowWord [(.pos 2, 1), (.neg 3, 1)] [(0, 1)] = [(0, 1), (2, 1), (0, 1)] := by decide
  change rleStepPow (.pos 40) 1 (rleStepPow (.pos 1) (m + 2) (rleEvalPowWord [(.pos 2, 1), (.neg 3, 1)] [(0, 1)])) = _
  rw [hpref]
  simp [rleStepPow, rlePowPos, rleCons]

/-- Exact final RLE stack of `towerPowWord m` (j = m + 1): top is `0`, hence ACCEPTED (`∈ P_d`)! -/
theorem rle_towerPowWord_accept (m : Nat) :
    affineRunAccept (towerPowWord m) = true := by
  unfold affineRunAccept towerPowWord
  simp only [rleEvalPowWord, List.foldl_append]
  change (match (towerVPow m).foldl (fun acc p => rleStepPow p.1 p.2 acc)
      (rleStepPow (.pos 1) (m + 1) (rleEvalPowWord towerUPow [(0, 1)])) with
    | (0, _) :: _ => true | _ => false) = true
  rw [rle_towerU_exact]
  have h1 : rleStepPow (.pos 1) (m + 1) [(0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(1, m + 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
    simp [rleStepPow, rlePowPos]
  rw [h1]
  simp only [towerVPow, List.foldl_cons, List.foldl_nil]
  have h40 : rleStepPow (.pos 40) 1 [(1, m + 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(40, 1), (1, m + 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
    simp [rleStepPow, rlePowPos, rleCons]
  rw [h40]
  have h2 : rleStepPow (.pos 2) 1 [(40, 1), (1, m + 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(40, 1), (1, m + 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
    simp [rleStepPow, rlePowPos]
  rw [h2]
  have hn40 : rleStepPow (.neg 40) 1 [(40, 1), (1, m + 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(1, m + 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
    simp [rleStepPow, rlePowNeg, rleCons]
  rw [hn40]
  have hn1 : rleStepPow (.neg 1) (m + 2) [(1, m + 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(0, 2), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
    have hlt : ¬ (m + 2 < m + 1) := by omega
    have hsub : m + 2 - (m + 1) + 1 = 2 := by omega
    simp [rleStepPow, rlePowNeg, hlt]
  rw [hn1]
  have h3 : rleStepPow (.pos 3) 1 [(0, 2), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by decide
  rw [h3]
  have hn2 : rleStepPow (.neg 2) 1 [(0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(0, 2), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by decide
  rw [hn2]

/-- Exact final RLE stack of `towerPerturbedPow m j` for ALL `j ≥ m + 2`: top is `> 0`, hence REJECTED (`∉ P_d`)! -/
theorem rle_towerPerturbed_reject (m j : Nat) (hj : m + 2 ≤ j) :
    affineRunAccept (towerPerturbedPow m j) = false := by
  unfold affineRunAccept towerPerturbedPow
  simp only [rleEvalPowWord, List.foldl_append]
  change (match (towerVPow m).foldl (fun acc p => rleStepPow p.1 p.2 acc)
      (rleStepPow (.pos 1) j (rleEvalPowWord towerUPow [(0, 1)])) with
    | (0, _) :: _ => true | _ => false) = false
  rw [rle_towerU_exact]
  have hjne0 : j ≠ 0 := by omega
  have h1 : rleStepPow (.pos 1) j [(0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(1, j), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
    have hlt : ¬ (j < 1) := by omega
    have hsub : j - 1 + 1 = j := by omega
    simp [rleStepPow, rlePowPos, hjne0, hlt, hsub]
  rw [h1]
  simp only [towerVPow, List.foldl_cons, List.foldl_nil]
  have h40 : rleStepPow (.pos 40) 1 [(1, j), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(40, 1), (1, j), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
    simp [rleStepPow, rlePowPos, rleCons]
  rw [h40]
  have h2 : rleStepPow (.pos 2) 1 [(40, 1), (1, j), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(40, 1), (1, j), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
    simp [rleStepPow, rlePowPos]
  rw [h2]
  have hn40 : rleStepPow (.neg 40) 1 [(40, 1), (1, j), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
      [(1, j), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
    simp [rleStepPow, rlePowNeg, rleCons]
  rw [hn40]
  by_cases hjeq : j = m + 2
  · subst hjeq
    have hn1 : rleStepPow (.neg 1) (m + 2) [(1, m + 2), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
        [(0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
      have hlt : ¬ (m + 2 < m + 2) := Nat.lt_irrefl _
      have hsub : m + 2 - (m + 2) + 1 = 1 := by omega
      simp [rleStepPow, rlePowNeg, hlt]
    rw [hn1]
    have h3 : rleStepPow (.pos 3) 1 [(0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
        [(3, 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by decide
    rw [h3]
    have hn2 : rleStepPow (.neg 2) 1 [(3, 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
        [(3, 1), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by decide
    rw [hn2]
  · -- j > m + 2: after X_1^{-(m+2)}, top is (1, j - (m+2))!
    have hlt : m + 2 < j := by omega
    have hn1 : rleStepPow (.neg 1) (m + 2) [(1, j), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
        [(1, j - (m + 2)), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
      simp [rleStepPow, rlePowNeg, hlt]
    rw [hn1]
    have h3 : rleStepPow (.pos 3) 1 [(1, j - (m + 2)), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
        [(3, 1), (1, j - (m + 2)), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
      simp [rleStepPow, rlePowPos, rleCons]
    rw [h3]
    have hn2 : rleStepPow (.neg 2) 1 [(3, 1), (1, j - (m + 2)), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] =
        [(3, 1), (1, j - (m + 2)), (0, 1), (75, 1), (1, 1), (0, 1), (2, 1), (0, 1)] := by
      simp [rleStepPow, rlePowNeg]
    rw [hn2]

theorem expandPowWord_append (pw1 pw2 : PowWord) :
    expandPowWord (pw1 ++ pw2) = expandPowWord pw1 ++ expandPowWord pw2 := by
  simp [expandPowWord, List.map_append, List.flatten_append]

theorem expandPowWord_single (a : SignedLetter) (k : Nat) :
    expandPowWord [(a, k)] = List.replicate k a := by
  simp [expandPowWord]

/-- Part 2 Main Theorem (`theorem_tower_nfa_linear_vs_affine_O1`):
    Simultaneous machine-checked separation on the `Tower(m)` family:
      1. EVERY static 1-letter linear/matrix representation (over ANY field `K`, arbitrary
         signed cancellations!) that is safe outside `P_d` and accepts `z_m` must have
         dimension `r ≥ m + 2` (`Ω(m)`).
      2. Our single CONSTANT-size Run-Compressed Affine Cut Automaton (`affineRunAccept`,
         1 control state, independent of `m`) is universally safe and exact on ALL power-compressed
         words, and accepts the 12-atom compressed `towerPowWord m` for ALL `m`! -/
theorem theorem_tower_nfa_linear_vs_affine_O1 (m : Nat) :
    (∀ (K : Type) [FieldK K] (r : Nat) (rep : LinearRep K r),
      (∀ w, ValidWord w → ¬ inPd w → evalRep rep w = FieldK.zero) →
      evalRep rep (expandPowWord (towerPowWord m)) ≠ FieldK.zero →
      m + 2 ≤ r) ∧
    (∀ pw, ValidPowWord pw → (affineRunAccept pw = true ↔ inPd (expandPowWord pw))) ∧
    affineRunAccept (towerPowWord m) = true ∧
    (towerPowWord m).length = 12 := by
  refine ⟨?_, ?_, rle_towerPowWord_accept m, towerPowWord_const_atoms m⟩
  · intro K _ r rep hsafe hacc
    let u := expandPowWord towerUPow
    let v := expandPowWord (towerVPow m)
    have hzm : expandPowWord (towerPowWord m) = u ++ List.replicate (m + 1) (.pos 1) ++ v := by
      simp only [towerPowWord, expandPowWord_append, expandPowWord_single, u, v]
    rw [hzm] at hacc
    have hzero : ∀ j, m + 1 < j → evalRep rep (u ++ List.replicate j (.pos 1) ++ v) = FieldK.zero := by
      intro j hj
      have hrej := rle_towerPerturbed_reject m j (by omega)
      have hnotPd : ¬ inPd (expandPowWord (towerPerturbedPow m j)) := by
        intro hpd
        have htr := (theorem_affine_run_step_exact_agrees_with_iterated_atomic
          (towerPerturbedPow m j) (validPowWord_towerPerturbed m j)).2.mpr hpd
        rw [hrej] at htr
        cases htr
      have hpert : expandPowWord (towerPerturbedPow m j) = u ++ List.replicate j (.pos 1) ++ v := by
        simp only [towerPerturbedPow, expandPowWord_append, expandPowWord_single, u, v]
      rw [← hpert]
      exact hsafe _ (validWord_expandPowWord (validPowWord_towerPerturbed m j)) hnotPd
    exact linearRep_triangular_hankel_lb rep u v (.pos 1) (m + 1) hacc hzero
  · intro pw hpw
    exact (theorem_affine_run_step_exact_agrees_with_iterated_atomic pw hpw).2


-- ============================================================================
-- SECTION 5 (PART 3): NON-NEGATIVE vs SIGNED RANK ON P_d & 4x4 SEPARATION
-- ============================================================================

/-- Ordered field (covers Q and R simultaneously). -/
class OrderedFieldK (K : Type) extends FieldK K where
  le : K → K → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (FieldK.add c a) (FieldK.add c b)
  mul_nonneg : ∀ {a b}, le FieldK.zero a → le FieldK.zero b → le FieldK.zero (FieldK.mul a b)
  zero_le_one : le FieldK.zero FieldK.one

namespace OrderedFieldK

variable {K : Type} [OrderedFieldK K]

def lt (a b : K) : Prop := le a b ∧ a ≠ b

theorem zero_lt_one : lt (FieldK.zero : K) FieldK.one :=
  ⟨zero_le_one, FieldK.zero_ne_one⟩

theorem add_nonneg {a b : K} (ha : le FieldK.zero a) (hb : le FieldK.zero b) :
    le FieldK.zero (FieldK.add a b) := by
  have h1 := add_le_add_left hb a
  rw [FieldK.add_zero] at h1
  exact le_trans ha h1

theorem add_pos_nonneg {a b : K} (ha : lt FieldK.zero a) (hb : le FieldK.zero b) :
    lt FieldK.zero (FieldK.add a b) := by
  refine ⟨add_nonneg ha.1 hb, ?_⟩
  intro heq
  have h1 := add_le_add_left hb a
  rw [FieldK.add_zero, ← heq] at h1
  exact ha.2 (le_antisymm ha.1 h1)

theorem add_nonneg_pos {a b : K} (ha : le FieldK.zero a) (hb : lt FieldK.zero b) :
    lt FieldK.zero (FieldK.add a b) := by
  rw [FieldK.add_comm]
  exact add_pos_nonneg hb ha

theorem mul_pos {a b : K} (ha : lt FieldK.zero a) (hb : lt FieldK.zero b) :
    lt FieldK.zero (FieldK.mul a b) := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro heq
  rcases FieldK.mul_eq_zero_iff.mp heq.symm with h | h
  · exact ha.2 h.symm
  · exact hb.2 h.symm

theorem sumFin_nonneg {n : Nat} {f : Fin n → K} (hf : ∀ i, le FieldK.zero (f i)) :
    le FieldK.zero (FieldK.sumFin n f) := by
  induction n with
  | zero => exact le_refl _
  | succ m ih =>
    exact add_nonneg (hf ⟨0, Nat.zero_lt_succ m⟩) (ih (fun i => hf i.succ))

theorem sumFin_pos_of_exists {n : Nat} {f : Fin n → K}
    (hf : ∀ i, le FieldK.zero (f i)) (hex : ∃ i, lt FieldK.zero (f i)) :
    lt FieldK.zero (FieldK.sumFin n f) := by
  induction n with
  | zero => rcases hex with ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    rcases hex with ⟨i, hi⟩
    cases i using Fin.cases with
    | zero =>
      exact add_pos_nonneg hi (sumFin_nonneg (fun j => hf j.succ))
    | succ j =>
      exact add_nonneg_pos (hf ⟨0, Nat.zero_lt_succ m⟩) (ih (fun k => hf k.succ) ⟨j, hi⟩)

theorem exists_pos_of_sumFin_pos {n : Nat} {f : Fin n → K}
    (hf : ∀ i, le FieldK.zero (f i)) (hpos : lt FieldK.zero (FieldK.sumFin n f)) :
    ∃ i, lt FieldK.zero (f i) := by
  induction n with
  | zero => exact False.elim (hpos.2 rfl)
  | succ m ih =>
    by_cases h0 : f ⟨0, Nat.zero_lt_succ m⟩ = FieldK.zero
    · have hrest : lt FieldK.zero (FieldK.sumFin m (fun j => f j.succ)) := by
        have hstep : FieldK.sumFin (m + 1) f = FieldK.sumFin m (fun j => f j.succ) := by
          simp only [FieldK.sumFin, h0, FieldK.zero_add]
        rw [← hstep]
        exact hpos
      rcases ih (fun j => hf j.succ) hrest with ⟨j, hj⟩
      exact ⟨j.succ, hj⟩
    · exact ⟨⟨0, Nat.zero_lt_succ m⟩, ⟨hf ⟨0, Nat.zero_lt_succ m⟩, fun heq => h0 heq.symm⟩⟩

theorem le_sumFin_of_nonneg {n : Nat} {f : Fin n → K}
    (hf : ∀ i, le FieldK.zero (f i)) (i : Fin n) :
    le (f i) (FieldK.sumFin n f) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      have h1 := add_le_add_left (sumFin_nonneg (fun j => hf j.succ)) (f ⟨0, Nat.zero_lt_succ m⟩)
      rw [FieldK.add_zero] at h1
      exact h1
    | succ j =>
      have h1 := add_le_add_left (hf ⟨0, Nat.zero_lt_succ m⟩) (FieldK.sumFin m (fun k => f k.succ))
      rw [FieldK.add_zero, FieldK.add_comm] at h1
      exact le_trans (ih (fun k => hf k.succ) j) h1

end OrderedFieldK

/-- Safe NFA with `n` states (`Fin n`). -/
structure SafeNFA (n : Nat) where
  init : Fin n → Prop
  accept : Fin n → Prop
  trans : Fin n → SignedLetter → Fin n → Prop

def nfaRun {n : Nat} (A : SafeNFA n) : Fin n → Word → Fin n → Prop
  | q, [], r => q = r
  | q, a :: w, r => ∃ q', A.trans q a q' ∧ nfaRun A q' w r

def nfaAccepts {n : Nat} (A : SafeNFA n) (w : Word) : Prop :=
  ∃ q0 qf, A.init q0 ∧ nfaRun A q0 w qf ∧ A.accept qf

def nfaSafe {n : Nat} (A : SafeNFA n) : Prop :=
  ∀ w, ValidWord w → nfaAccepts A w → inPd w

/-- Non-negative matrix representation over an ordered field `K`. -/
structure NonNegLinearRep (K : Type) [OrderedFieldK K] (r : Nat) extends LinearRep K r where
  alpha_nonneg : ∀ i, OrderedFieldK.le FieldK.zero (alpha i)
  mat_nonneg : ∀ a i j, OrderedFieldK.le FieldK.zero (mat a i j)
  omega_nonneg : ∀ i, OrderedFieldK.le FieldK.zero (omega i)

/-- Part 3A (`theorem_nonneg_ge_signed_rank`):
    Every `n`-state safe NFA compiles to an `n`-dimensional non-negative (hence signed)
    matrix representation over EVERY ordered field `K` with the exact same support. -/
theorem theorem_nonneg_ge_signed_rank (K : Type) [OrderedFieldK K] {n : Nat}
    (A : SafeNFA n)
    [DecidablePred A.init] [DecidablePred A.accept]
    [∀ q a q', Decidable (A.trans q a q')] :
    ∃ rep : NonNegLinearRep K n,
      (∀ w, OrderedFieldK.lt FieldK.zero (evalRep rep.toLinearRep w) ↔ nfaAccepts A w) ∧
      (∀ w, ¬ nfaAccepts A w → evalRep rep.toLinearRep w = FieldK.zero) := by
  let rep : NonNegLinearRep K n := {
    alpha := fun q => if A.init q then FieldK.one else FieldK.zero
    mat := fun a q q' => if A.trans q a q' then FieldK.one else FieldK.zero
    omega := fun q => if A.accept q then FieldK.one else FieldK.zero
    alpha_nonneg := fun q => by by_cases h : A.init q <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]
    mat_nonneg := fun a q q' => by by_cases h : A.trans q a q' <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]
    omega_nonneg := fun q => by by_cases h : A.accept q <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]
  }
  have hfwd_nonneg : ∀ (w : Word) (q : Fin n),
      OrderedFieldK.le FieldK.zero (fwdVec rep.toLinearRep w q) := by
    intro w
    refine list_reverse_ind (P := fun w => ∀ q : Fin n, OrderedFieldK.le FieldK.zero (fwdVec rep.toLinearRep w q))
      (fun q => rep.alpha_nonneg q) ?_ w
    intro u a ih q
    rw [fwdVec_append]
    simp only [List.foldl_cons, List.foldl_nil, FieldK.vecMat]
    exact OrderedFieldK.sumFin_nonneg (fun i => OrderedFieldK.mul_nonneg (ih i) (rep.mat_nonneg a i q))
  have hfwd_pos : ∀ (w : Word) (q : Fin n),
      OrderedFieldK.lt FieldK.zero (fwdVec rep.toLinearRep w q) ↔
        ∃ q0, A.init q0 ∧ nfaRun A q0 w q := by
    intro w
    refine list_reverse_ind (P := fun w => ∀ q : Fin n,
        OrderedFieldK.lt FieldK.zero (fwdVec rep.toLinearRep w q) ↔
          ∃ q0, A.init q0 ∧ nfaRun A q0 w q) ?_ ?_ w
    · intro q
      constructor
      · intro hpos
        by_cases hi : A.init q
        · exact ⟨q, hi, rfl⟩
        · exfalso; simp only [fwdVec, List.foldl_nil, rep, hi, ite_false] at hpos; exact hpos.2 rfl
      · rintro ⟨q0, h0, rfl⟩
        simp only [fwdVec, List.foldl_nil, rep, h0, ite_true]
        exact OrderedFieldK.zero_lt_one
    · intro u a ih q
      rw [fwdVec_append]
      simp only [List.foldl_cons, List.foldl_nil, FieldK.vecMat]
      constructor
      · intro hpos
        have ⟨i, hi⟩ := OrderedFieldK.exists_pos_of_sumFin_pos
          (fun i => OrderedFieldK.mul_nonneg (hfwd_nonneg u i) (rep.mat_nonneg a i q)) hpos
        have htrans : A.trans i a q := by
          by_cases ht : A.trans i a q
          · exact ht
          · exfalso; simp only [rep, ht, ite_false, FieldK.mul_zero] at hi; exact hi.2 rfl
        have hiu : OrderedFieldK.lt FieldK.zero (fwdVec rep.toLinearRep u i) := by
          simp only [rep, htrans, ite_true, FieldK.mul_one] at hi
          exact hi
        rcases (ih i).mp hiu with ⟨q0, h0, hrun⟩
        have hrun_app : ∀ {w1 : Word} {x y : Fin n},
            nfaRun A x w1 y → A.trans y a q → nfaRun A x (w1 ++ [a]) q := by
          intro w1
          induction w1 with
          | nil => intro x y hxy ht; subst hxy; exact ⟨q, ht, rfl⟩
          | cons b bs ihw =>
            rintro x y ⟨z, hxb, hzy⟩ ht
            exact ⟨z, hxb, ihw hzy ht⟩
        exact ⟨q0, h0, hrun_app hrun htrans⟩
      · rintro ⟨q0, h0, hrun⟩
        have hrun_split : ∀ {w1 : Word} {x z : Fin n},
            nfaRun A x (w1 ++ [a]) z → ∃ y, nfaRun A x w1 y ∧ A.trans y a z := by
          intro w1
          induction w1 with
          | nil =>
            rintro x z ⟨y, hxy, hyz⟩
            subst hyz
            exact ⟨x, rfl, hxy⟩
          | cons b bs ihw =>
            rintro x z ⟨y, hxy, hyz⟩
            rcases ihw hyz with ⟨mid, hmid, htr⟩
            exact ⟨mid, ⟨y, hxy, hmid⟩, htr⟩
        rcases hrun_split hrun with ⟨mid, hrun_u, htr⟩
        have hmid_pos := (ih mid).mpr ⟨q0, h0, hrun_u⟩
        apply OrderedFieldK.sumFin_pos_of_exists
        · intro i; exact OrderedFieldK.mul_nonneg (hfwd_nonneg u i) (rep.mat_nonneg a i q)
        · refine ⟨mid, ?_⟩
          simp only [rep, htr, ite_true, FieldK.mul_one]
          exact hmid_pos
  have heval_pos : ∀ w, OrderedFieldK.lt FieldK.zero (evalRep rep.toLinearRep w) ↔ nfaAccepts A w := by
    intro w
    unfold evalRep FieldK.dot
    constructor
    · intro hpos
      have ⟨qf, hqf⟩ := OrderedFieldK.exists_pos_of_sumFin_pos
        (fun i => OrderedFieldK.mul_nonneg (hfwd_nonneg w i) (rep.omega_nonneg i)) hpos
      have hacc : A.accept qf := by
        by_cases ha : A.accept qf
        · exact ha
        · exfalso; simp only [rep, ha, ite_false, FieldK.mul_zero] at hqf; exact hqf.2 rfl
      have hqf_pos : OrderedFieldK.lt FieldK.zero (fwdVec rep.toLinearRep w qf) := by
        simp only [rep, hacc, ite_true, FieldK.mul_one] at hqf; exact hqf
      rcases (hfwd_pos w qf).mp hqf_pos with ⟨q0, h0, hrun⟩
      exact ⟨q0, qf, h0, hrun, hacc⟩
    · rintro ⟨q0, qf, h0, hrun, hacc⟩
      apply OrderedFieldK.sumFin_pos_of_exists
      · intro i; exact OrderedFieldK.mul_nonneg (hfwd_nonneg w i) (rep.omega_nonneg i)
      · refine ⟨qf, ?_⟩
        simp only [rep, hacc, ite_true, FieldK.mul_one]
        exact (hfwd_pos w qf).mpr ⟨q0, h0, hrun⟩
  refine ⟨rep, heval_pos, ?_⟩
  intro w hnot
  have hnn : OrderedFieldK.le FieldK.zero (evalRep rep.toLinearRep w) :=
    OrderedFieldK.sumFin_nonneg (fun i => OrderedFieldK.mul_nonneg (hfwd_nonneg w i) (rep.omega_nonneg i))
  by_cases hz : evalRep rep.toLinearRep w = FieldK.zero
  · exact hz
  · exfalso
    exact hnot ((heval_pos w).mp ⟨hnn, fun h => hz h.symm⟩)

-- ============================================================================
-- SECTION 5B: MONOTONE SUBSPACE FLAG THEOREM (r_K(W) = r_+(W) ON P_d!)
-- Resolves the open question in OrderCuts/Automata.md §五!
-- ============================================================================

section MonotoneFlagCollapse

variable {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r)

/-- Linear span of `{ fwdVec rep u | ValidWord u ∧ ptLe (evalWord u [0]) x }`. -/
def ULe (x : Stack) (v : Fin r → K) : Prop :=
  ∃ (cs : List K) (us : List Word),
    cs.length = us.length ∧
    (∀ u ∈ us, ValidWord u ∧ ptLe (evalWord u [0]) x) ∧
    (∀ i, v i = FieldK.linComb cs (us.map (fwdVec rep)) i)

theorem ULe_zero (x : Stack) : ULe rep x (fun _ => FieldK.zero) :=
  ⟨[], [], rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩

theorem ULe_mem {u : Word} (hu : ValidWord u) {x : Stack} (hle : ptLe (evalWord u [0]) x) :
    ULe rep x (fwdVec rep u) := by
  refine ⟨[FieldK.one], [u], rfl, ?_, ?_⟩
  · intro w hw; rcases List.mem_cons.mp hw with rfl | h
    · exact ⟨hu, hle⟩
    · exact nomatch h
  · intro i; simp [FieldK.linComb, FieldK.one_mul, FieldK.add_zero]

theorem ULe_mono {x y : Stack} (hxy : ptLe x y) {v : Fin r → K} (hv : ULe rep x v) :
    ULe rep y v := by
  rcases hv with ⟨cs, us, hlen, hus, hEq⟩
  exact ⟨cs, us, hlen, fun u hu => ⟨(hus u hu).1, ptLe_trans (hus u hu).2 hxy⟩, hEq⟩

theorem ULe_add {x : Stack} {v1 v2 : Fin r → K} (h1 : ULe rep x v1) (h2 : ULe rep x v2) :
    ULe rep x (fun i => FieldK.add (v1 i) (v2 i)) := by
  rcases h1 with ⟨c1, u1, hl1, hu1, he1⟩
  rcases h2 with ⟨c2, u2, hl2, hu2, he2⟩
  refine ⟨c1 ++ c2, u1 ++ u2, by simp [hl1, hl2], ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact hu1 u h
    · exact hu2 u h
  · intro i
    dsimp only
    rw [List.map_append, FieldK.linComb_append c1 c2 _ _ (by simp [hl1]), he1 i, he2 i]

theorem ULe_scale {x : Stack} (a : K) {v : Fin r → K} (hv : ULe rep x v) :
    ULe rep x (fun i => FieldK.mul a (v i)) := by
  rcases hv with ⟨cs, us, hlen, hus, hEq⟩
  refine ⟨cs.map (FieldK.mul a), us, by simpa using hlen, hus, ?_⟩
  intro i
  dsimp only
  rw [FieldK.linComb_scale, hEq i]

/-- Key monotonicity-linearity bridge: `ULe x · M_a ⊆ ULe (stepLetter a x)`! -/
theorem ULe_step {x : Stack} (hx : ValidStack x) {a : SignedLetter} (ha : a.valid)
    {v : Fin r → K} (hv : ULe rep x v) :
    ULe rep (stepLetter a x) (FieldK.vecMat v (rep.mat a)) := by
  rcases hv with ⟨cs, us, hlen, hus, hEq⟩
  refine ⟨cs, us.map (fun u => u ++ [a]), by simpa using hlen, ?_, ?_⟩
  · intro w hw
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    have ⟨hvu, hleu⟩ := hus u hu
    refine ⟨validWord_append hvu (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | h
        · exact ha
        · exact nomatch h), ?_⟩
    rw [evalWord_append]
    simp only [evalWord_cons, evalWord_nil]
    exact stepLetter_mono ha (evalWord_valid hvu trivial) hx hleu
  · intro j
    have hveq : v = FieldK.linComb cs (us.map (fwdVec rep)) := funext hEq
    rw [hveq, FieldK.vecMat_linComb, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply]
    rw [fwdVec_append]
    rfl

theorem ULe_linComb {x : Stack} : ∀ (cs : List K) (vs : List (Fin r → K)),
    (∀ v ∈ vs, ULe rep x v) → ULe rep x (FieldK.linComb cs vs)
  | [], _, _ => ULe_zero rep x
  | _ :: _, [], _ => ULe_zero rep x
  | c :: cs, v :: vs, hvs =>
      ULe_add rep (ULe_scale rep c (hvs v (List.mem_cons_self ..)))
        (ULe_linComb cs vs (fun w hw => hvs w (List.mem_cons_of_mem _ hw)))

/-- Proper subspace inclusion `ULe x ⊊ ULe y`. -/
def ULeStrictSub (x y : Stack) : Prop :=
  ptLt x y ∧ ∃ v, ULe rep y v ∧ ¬ ULe rep x v

/-- A strictly ascending chain of nonzero subspaces `0 ⊊ ULe x_1 ⊊ ... ⊊ ULe x_m`. -/
def StrictSubspaceChain : List Stack → Prop
  | [] => True
  | [x] => ∃ v, ULe rep x v ∧ ¬ (∀ i, v i = FieldK.zero)
  | x :: y :: rest =>
      (∃ v, ULe rep x v ∧ ¬ (∀ i, v i = FieldK.zero)) ∧
      ULeStrictSub rep x y ∧
      (∀ (a b : Stack), (a, b) ∈ List.zip (x :: y :: rest) (y :: rest) → ULeStrictSub rep a b)

-- Even simpler recursive predicate for a strictly ascending chain of subspaces:
def SubChainAux : Stack → List Stack → Prop
  | _, [] => True
  | prev, x :: rest => ULeStrictSub rep prev x ∧ SubChainAux x rest

def SubChain : List Stack → Prop
  | [] => True
  | x :: rest => (∃ v, ULe rep x v ∧ ¬ (∀ i, v i = FieldK.zero)) ∧ SubChainAux rep x rest

theorem subChainAux_tail {prev : Stack} {xs : List Stack} (h : SubChainAux rep prev xs) :
    ∀ x ∈ xs, ptLt prev x := by
  induction xs generalizing prev with
  | nil => intro _ hm; exact nomatch hm
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1.1
    · exact ptLt_trans h.1.1 (ih h.2 x hx')

/-- Every strictly ascending subspace chain `xs` has length `≤ r`! -/
theorem subChain_length_le : ∀ (xs : List Stack), SubChain rep xs → xs.length ≤ r := by
  intro xs hch
  -- Pick witness vectors `v_k ∈ ULe xs[k] \ ULe xs[k-1]` via Classical.choose and prove LinIndep!
  have hbuild : ∀ (xs : List Stack), SubChain rep xs →
      ∃ vs : List (Fin r → K), vs.length = xs.length ∧ FieldK.LinIndep vs ∧
        (∀ prev, (∀ x ∈ xs, ptLe x prev) → ∀ v ∈ vs, ULe rep prev v) := by
    intro ys
    refine list_reverse_ind (P := fun ys => SubChain rep ys →
        ∃ vs : List (Fin r → K), vs.length = ys.length ∧ FieldK.LinIndep vs ∧
          (∀ prev, (∀ x ∈ ys, ptLe x prev) → ∀ v ∈ vs, ULe rep prev v)) ?_ ?_ ys
    · intro _
      refine ⟨[], rfl, ?_, fun _ _ _ hv => nomatch hv⟩
      intro cs hlen _ c hc
      cases cs with
      | nil => exact nomatch hc
      | cons _ _ => simp at hlen
    · intro init last ih hch_all
      -- Extract SubChain on `init` and the last witness `v_last ∈ ULe last` not in previous subspace
      refine list_reverse_ind (P := fun init =>
          (SubChain rep init →
            ∃ vs : List (Fin r → K), vs.length = init.length ∧ FieldK.LinIndep vs ∧
              (∀ prev, (∀ x ∈ init, ptLe x prev) → ∀ v ∈ vs, ULe rep prev v)) →
          SubChain rep (init ++ [last]) →
          ∃ vs : List (Fin r → K), vs.length = (init ++ [last]).length ∧ FieldK.LinIndep vs ∧
            (∀ prev, (∀ x ∈ init ++ [last], ptLe x prev) → ∀ v ∈ vs, ULe rep prev v)) ?_ ?_ init ih hch_all
      · intro _ hch_all
        simp only [List.nil_append] at hch_all ⊢
        rcases hch_all.1 with ⟨v, hv_in, hv_nz⟩
        refine ⟨[v], rfl, ?_, ?_⟩
        · intro cs hlen hcomb c hc
          cases cs with
          | nil => simp at hlen
          | cons c0 cs' =>
            cases cs' with
            | nil =>
              have hc_eq : c = c0 := by simpa using hc
              subst hc_eq
              by_cases h0 : c = FieldK.zero
              · exact h0
              · exfalso; apply hv_nz; intro i
                have hi := hcomb i
                simp only [FieldK.linComb, FieldK.add_zero] at hi
                rcases FieldK.mul_eq_zero_iff.mp hi with h | h
                · exact False.elim (h0 h)
                · exact h
            | cons _ _ => simp at hlen
        · intro prev hle w hw
          rcases List.mem_cons.mp hw with rfl | h
          · exact ULe_mono rep (hle last (List.mem_cons_self ..)) hv_in
          · exact nomatch h
      · intro init2 prev_last _ ih hch_all
        -- Split SubChain on `(init2 ++ [prev_last]) ++ [last]`
        have hsplit_aux : ∀ (a : Stack) (mid : List Stack) (p l : Stack),
            SubChainAux rep a (mid ++ [p, l]) →
            SubChainAux rep a (mid ++ [p]) ∧ ULeStrictSub rep p l ∧
            ∀ x ∈ (a :: mid ++ [p]), ptLe x p := by
          intro a mid
          induction mid generalizing a with
          | nil =>
            intro p l haux
            refine ⟨⟨haux.1, trivial⟩, haux.2.1, ?_⟩
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact Or.inr haux.1.1
            · exact Or.inl rfl
          | cons b bs ihmid =>
            intro p l haux
            rcases ihmid b p l haux.2 with ⟨h1, h2, h3⟩
            refine ⟨⟨haux.1, h1⟩, h2, ?_⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ptLe_trans (Or.inr haux.1.1) (h3 b (List.mem_cons_self ..))
            · exact h3 x hx'
        have hsub : SubChain rep (init2 ++ [prev_last]) ∧ ULeStrictSub rep prev_last last ∧
            ∀ x ∈ (init2 ++ [prev_last]), ptLe x prev_last := by
          cases init2 with
          | nil =>
            simp only [List.nil_append, List.cons_append] at hch_all ⊢
            exact ⟨⟨hch_all.1, trivial⟩, hch_all.2.1, fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact Or.inl rfl⟩
          | cons hd tl =>
            simp only [List.cons_append, List.append_assoc] at hch_all ⊢
            rcases hsplit_aux hd tl prev_last last hch_all.2 with ⟨h1, h2, h3⟩
            exact ⟨⟨hch_all.1, h1⟩, h2, h3⟩
        rcases ih hsub.1 with ⟨vs_init, hlen_init, hind_init, hin_init⟩
        rcases hsub.2.1 with ⟨hlt_pl, v_last, hv_in, hv_not⟩
        refine ⟨vs_init ++ [v_last], by simp [hlen_init], ?_, ?_⟩
        · -- Prove LinIndep (vs_init ++ [v_last])
          intro cs hlen hcomb
          let c_init := cs.take vs_init.length
          let c_tail := cs.drop vs_init.length
          have hcs_eq : cs = c_init ++ c_tail := (List.take_append_drop vs_init.length cs).symm
          have hlen_cs : cs.length = vs_init.length + 1 := by simpa using hlen
          have hlen_ci : c_init.length = vs_init.length := by simp only [c_init, List.length_take]; omega
          have hlen_ct : c_tail.length = 1 := by simp only [c_tail, List.length_drop]; omega
          cases hct : c_tail with
          | nil => rw [hct] at hlen_ct; simp at hlen_ct
          | cons c_last ct2 =>
            cases ct2 with
            | cons _ _ => rw [hct] at hlen_ct; simp at hlen_ct
            | nil =>
              rw [hct] at hcs_eq
              -- Show c_last = 0; otherwise v_last ∈ ULe prev_last!
              have hclast0 : c_last = FieldK.zero := by
                by_cases hc0 : c_last = FieldK.zero
                · exact hc0
                · exfalso; apply hv_not
                  have hv_eq : v_last = fun i =>
                      FieldK.mul (FieldK.neg (FieldK.inv c_last)) (FieldK.linComb c_init vs_init i) := by
                    funext i
                    have hi := hcomb i
                    rw [hcs_eq, FieldK.linComb_append c_init [c_last] vs_init [v_last] hlen_ci i] at hi
                    simp only [FieldK.linComb, FieldK.add_zero] at hi
                    have h1 := congrArg (FieldK.add (FieldK.neg (FieldK.linComb c_init vs_init i))) hi
                    rw [← FieldK.add_assoc, FieldK.neg_add, FieldK.zero_add, FieldK.add_zero] at h1
                    have h2 := congrArg (FieldK.mul (FieldK.inv c_last)) h1
                    rw [← FieldK.mul_assoc, FieldK.inv_mul_cancel hc0, FieldK.one_mul, FieldK.mul_neg, ← FieldK.neg_mul] at h2
                    exact h2
                  rw [hv_eq]
                  exact ULe_scale rep _ (ULe_linComb rep c_init vs_init (hin_init prev_last hsub.2.2))
              -- Now c_last = 0, so linComb c_init vs_init = 0, hence all c_init = 0!
              have hci0 : ∀ i, FieldK.linComb c_init vs_init i = FieldK.zero := by
                intro i
                have hi := hcomb i
                rw [hcs_eq, FieldK.linComb_append c_init [c_last] vs_init [v_last] hlen_ci i] at hi
                simp only [FieldK.linComb, hclast0, FieldK.zero_mul, FieldK.add_zero] at hi
                exact hi
              have hall_ci := hind_init c_init hlen_ci hci0
              intro c hc
              rw [hcs_eq] at hc
              rcases List.mem_append.mp hc with h1 | h2
              · exact hall_ci c h1
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                subst h2; exact hclast0
        · -- Containment in ULe prev
          intro prev hle w hw
          rcases List.mem_append.mp hw with h1 | h2
          · exact hin_init prev (fun x hx => hle x (List.mem_append_left _ hx)) w h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            subst h2
            exact ULe_mono rep (hle last (List.mem_append_right _ (List.mem_cons_self ..))) hv_in
  rcases hbuild xs hch with ⟨vs, hlen, hind, _⟩
  rw [← hlen]
  exact FieldK.linIndep_le_dim vs hind

/-- Existence of a maximum-length strictly ascending subspace chain `xs` (`xs.length ≤ r`). -/
theorem exists_maximal_subChain :
    ∃ xs : List Stack, SubChain rep xs ∧
      ∀ ys : List Stack, SubChain rep ys → ys.length ≤ xs.length := by
  -- Bounded downward search from `r` using Classical.em
  have hsearch : ∀ k, (∀ ys, SubChain rep ys → ys.length ≤ k) →
      ∃ xs, SubChain rep xs ∧ ∀ ys, SubChain rep ys → ys.length ≤ xs.length := by
    intro k
    induction k with
    | zero =>
      intro hle
      exact ⟨[], trivial, hle⟩
    | succ k' ih =>
      intro hle
      by_cases hex : ∃ xs, SubChain rep xs ∧ xs.length = k' + 1
      · rcases hex with ⟨xs, hch, hlen⟩
        exact ⟨xs, hch, fun ys hy => by rw [hlen]; exact hle ys hy⟩
      · apply ih
        intro ys hy
        have h1 := hle ys hy
        by_cases heq : ys.length = k' + 1
        · exact False.elim (hex ⟨ys, hy, heq⟩)
        · omega
  exact hsearch r (subChain_length_le rep)

/-- Helper: inserting a stack `x` into a `SubChain` strictly between two elements (or at start/end)
    produces a strictly longer `SubChain` of length `xs.length + 1`. -/
theorem subChain_insert_start {x : Stack} {xs : List Stack} (hch : SubChain rep xs)
    (hnz : ∃ v, ULe rep x v ∧ ¬ (∀ i, v i = FieldK.zero))
    (hhead : ∀ y ys, xs = y :: ys → ULeStrictSub rep x y) :
    SubChain rep (x :: xs) := by
  cases xs with
  | nil => exact ⟨hnz, trivial⟩
  | cons y ys => exact ⟨hnz, hhead y ys rfl, hch.2⟩

theorem subChainAux_append_end {a x : Stack} : ∀ {xs : List Stack},
    SubChainAux rep a xs →
    (xs = [] → ULeStrictSub rep a x) →
    (∀ init last, xs = init ++ [last] → ULeStrictSub rep last x) →
    SubChainAux rep a (xs ++ [x])
  | [], _, h0, _ => ⟨h0 rfl, trivial⟩
  | [y], haux, _, hlast =>
      ⟨haux.1, hlast [] y rfl, trivial⟩
  | y :: z :: rest, haux, _, hlast =>
      ⟨haux.1, subChainAux_append_end haux.2 (fun h => nomatch h)
        (fun init last heq => hlast (y :: init) last (by simp [heq]))⟩

theorem subChainAux_insert_mid {a x : Stack} : ∀ {xs : List Stack},
    SubChainAux rep a xs →
    ULeStrictSub rep a x →
    (∀ y ys, xs = y :: ys → ULeStrictSub rep x y) →
    SubChainAux rep a (x :: xs)
  | [], _, hax, _ => ⟨hax, trivial⟩
  | y :: ys, haux, hax, hxy => ⟨hax, hxy y ys rfl, haux.2⟩

/-- In a maximal subspace chain `xs`, EVERY subspace `ULe rep x` is either `{0}`
    or equal to `ULe rep xs[i]` for some `i : Fin xs.length`! -/
theorem maximal_subChain_exhaustive {xs : List Stack}
    (hch : SubChain rep xs)
    (hmax : ∀ ys, SubChain rep ys → ys.length ≤ xs.length)
    (x : Stack) :
    (∀ v, ULe rep x v → ∀ i, v i = FieldK.zero) ∨
    ∃ (i : Fin xs.length), ∀ v, ULe rep x v ↔ ULe rep (xs.get i) v := by
  by_cases hx0 : ∀ v, ULe rep x v → ∀ i, v i = FieldK.zero
  · exact Or.inl hx0
  · right
    have hnz : ∃ v, ULe rep x v ∧ ¬ (∀ i, v i = FieldK.zero) := by
      apply Classical.byContradiction
      intro h; apply hx0; intro v hv
      apply Classical.byContradiction
      intro hvnz; exact h ⟨v, hv, hvnz⟩
    -- Prove by analyzing where `x` sits relative to the sorted chain `xs`!
    -- General helper: given a chain `xs`, either `ULe x` equals `ULe xs[i]` for some `i`,
    -- or we can insert `x` to build a `SubChain` of length `xs.length + 1`!
    have hcases : ∀ (xs : List Stack), SubChain rep xs →
        (∃ i : Fin xs.length, ∀ v, ULe rep x v ↔ ULe rep (xs.get i) v) ∨
        (∃ ys, SubChain rep ys ∧ ys.length = xs.length + 1) := by
      intro ys hy
      cases ys with
      | nil =>
        right
        exact ⟨[x], ⟨hnz, trivial⟩, rfl⟩
      | cons y0 yrest =>
        -- Compare x with y0
        by_cases hxy0 : ptLt x y0
        · -- x < y0, so ULe x ⊆ ULe y0
          by_cases heq0 : ∀ v, ULe rep y0 v → ULe rep x v
          · left
            refine ⟨⟨0, Nat.zero_lt_succ _⟩, fun v => ⟨ULe_mono rep (Or.inr hxy0), heq0 v⟩⟩
          · right
            have hstrict : ULeStrictSub rep x y0 := by
              refine ⟨hxy0, ?_⟩
              apply Classical.byContradiction
              intro h; apply heq0; intro v hv
              apply Classical.byContradiction
              intro hnot; exact h ⟨v, hv, hnot⟩
            exact ⟨x :: y0 :: yrest, ⟨hnz, hstrict, hy.2⟩, rfl⟩
        · -- y0 ≤ x: walk along `y0 :: yrest` to find where `x` lands!
          have hy0le : ptLe y0 x := by
            rcases ptLt_trichotomy x y0 with h | h | h
            · exact False.elim (hxy0 h)
            · exact Or.inl h.symm
            · exact Or.inr h
          have hwalk : ∀ (a : Stack) (tl : List Stack),
              SubChainAux rep a tl → ptLe a x →
              (∀ v, ULe rep x v ↔ ULe rep a v) ∨
              (∃ i : Fin tl.length, ∀ v, ULe rep x v ↔ ULe rep (tl.get i) v) ∨
              (∃ tl', SubChainAux rep a tl' ∧ tl'.length = tl.length + 1) := by
            intro a tl
            induction tl generalizing a with
            | nil =>
              intro _ hle
              by_cases heq : ∀ v, ULe rep x v → ULe rep a v
              · exact Or.inl (fun v => ⟨heq v, ULe_mono rep hle⟩)
              · right; right
                have hlt : ptLt a x := by
                  rcases hle with rfl | hlt
                  · exfalso; exact heq (fun _ h => h)
                  · exact hlt
                have hstrict : ULeStrictSub rep a x := by
                  refine ⟨hlt, ?_⟩
                  apply Classical.byContradiction
                  intro h; apply heq; intro v hv
                  apply Classical.byContradiction
                  intro hnot; exact h ⟨v, hv, hnot⟩
                exact ⟨[x], ⟨hstrict, trivial⟩, rfl⟩
            | cons b bs ih =>
              intro haux hle
              by_cases hxb : ptLt x b
              · -- a ≤ x < b!
                by_cases heqa : ∀ v, ULe rep x v → ULe rep a v
                · exact Or.inl (fun v => ⟨heqa v, ULe_mono rep hle⟩)
                · by_cases heqb : ∀ v, ULe rep b v → ULe rep x v
                  · right; left
                    exact ⟨⟨0, Nat.zero_lt_succ _⟩, fun v => ⟨ULe_mono rep (Or.inr hxb), heqb v⟩⟩
                  · right; right
                    have hlta : ptLt a x := by
                      rcases hle with rfl | hlt
                      · exfalso; exact heqa (fun _ h => h)
                      · exact hlt
                    have hstrict1 : ULeStrictSub rep a x := by
                      refine ⟨hlta, ?_⟩
                      apply Classical.byContradiction
                      intro h; apply heqa; intro v hv
                      apply Classical.byContradiction
                      intro hnot; exact h ⟨v, hv, hnot⟩
                    have hstrict2 : ULeStrictSub rep x b := by
                      refine ⟨hxb, ?_⟩
                      apply Classical.byContradiction
                      intro h; apply heqb; intro v hv
                      apply Classical.byContradiction
                      intro hnot; exact h ⟨v, hv, hnot⟩
                    exact ⟨x :: b :: bs, ⟨hstrict1, hstrict2, haux.2⟩, rfl⟩
              · -- b ≤ x: recurse on `(b, bs)`!
                have hble : ptLe b x := by
                  rcases ptLt_trichotomy x b with h | h | h
                  · exact False.elim (hxb h)
                  · exact Or.inl h.symm
                  · exact Or.inr h
                rcases ih b haux.2 hble with heqb | ⟨j, hj⟩ | ⟨bs', hbs', hlen'⟩
                · right; left
                  exact ⟨⟨0, Nat.zero_lt_succ _⟩, heqb⟩
                · right; left
                  exact ⟨j.succ, hj⟩
                · right; right
                  exact ⟨b :: bs', ⟨haux.1, hbs'⟩, by simp [hlen']⟩
          rcases hwalk y0 yrest hy.2 hy0le with heq0 | ⟨j, hj⟩ | ⟨tl', htl', hlen'⟩
          · left; exact ⟨⟨0, Nat.zero_lt_succ _⟩, heq0⟩
          · left; exact ⟨j.succ, hj⟩
          · right; exact ⟨y0 :: tl', ⟨hy.1, htl'⟩, by simp [hlen']⟩
    rcases hcases xs hch with ⟨i, hi⟩ | ⟨ys, hys, hlen⟩
    · exact ⟨i, hi⟩
    · exfalso
      have hbad := hmax ys hys
      omega

/-- Helper: in a `SubChain`, `i < j` implies `ptLt xs[i] xs[j]` and `ULe xs[i] ⊆ ULe xs[j]`. -/
theorem subChain_get_mono {xs : List Stack} (hch : SubChain rep xs)
    {i j : Fin xs.length} (hij : i.val ≤ j.val) :
    ptLe (xs.get i) (xs.get j) := by
  have haux : ∀ (a : Stack) (tl : List Stack), SubChainAux rep a tl →
      ∀ (i j : Fin (a :: tl).length), i.val ≤ j.val → ptLe ((a :: tl).get i) ((a :: tl).get j) := by
    intro a tl
    induction tl generalizing a with
    | nil =>
      intro _ i j _
      have hi : i.val = 0 := by have h := i.isLt; simp only [List.length_singleton] at h; omega
      have hj : j.val = 0 := by have h := j.isLt; simp only [List.length_singleton] at h; omega
      have hEq : i = j := Fin.ext (by omega)
      subst hEq; exact Or.inl rfl
    | cons b bs ih =>
      intro haux i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j' =>
          have hstep := ih b haux.2 ⟨0, Nat.zero_lt_succ _⟩ j' (Nat.zero_le _)
          exact ptLe_trans (Or.inr haux.1.1) hstep
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          exact ih b haux.2 i' j' (Nat.le_of_succ_le_succ hij)
  cases xs with
  | nil => exact Fin.elim0 i
  | cons a tl => exact haux a tl hch.2 i j hij

/-- Helper: every `v ∈ ULe x` is orthogonal to `rep.omega` whenever `x < [0]` and `rep` is safe! -/
theorem ULe_lt_one_orth {x : Stack} (hx : ptLt x [0])
    (hsafe : ∀ w, ValidWord w → ¬ inPd w → evalRep rep w = FieldK.zero)
    {v : Fin r → K} (hv : ULe rep x v) :
    FieldK.dot v rep.omega = FieldK.zero := by
  rcases hv with ⟨cs, us, hlen, hus, hEq⟩
  have hv_eq : v = FieldK.linComb cs (us.map (fwdVec rep)) := funext hEq
  rw [hv_eq, FieldK.dot_linComb_left]
  have hgen : ∀ (ds : List K) (ws : List Word),
      (∀ u ∈ ws, ValidWord u ∧ ptLe (evalWord u [0]) x) →
      (List.zipWith (fun c w => FieldK.mul c (FieldK.dot w rep.omega)) ds (ws.map (fwdVec rep))).foldr FieldK.add FieldK.zero = FieldK.zero := by
    intro ds ws
    induction ds generalizing ws with
    | nil => intro _; rfl
    | cons d ds' ih =>
      intro hws
      cases ws with
      | nil => rfl
      | cons u us' =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.foldr_cons]
        have ⟨hvu, hleu⟩ := hws u (List.mem_cons_self ..)
        have hnotPd : ¬ inPd u := by
          unfold inPd inPdStack
          exact ptLt_not_ptLe (by
            rcases hleu with hEq' | hlt'
            · rw [hEq']; exact hx
            · exact ptLt_trans hlt' hx)
        have hzu : FieldK.dot (fwdVec rep u) rep.omega = FieldK.zero := hsafe u hvu hnotPd
        rw [hzu, FieldK.mul_zero, FieldK.zero_add]
        exact ih us' (fun w hw => hws w (List.mem_cons_of_mem _ hw))
  exact hgen cs us hus

end MonotoneFlagCollapse

/-- Part 3B CROWN JEWEL (`theorem_signed_collapses_to_nonneg_on_Pd`):
    Resolving `OrderCuts/Automata.md §五`!
    For EVERY field `K` (including R, Q, C, F_2, F_p), EVERY `r`, and EVERY target set `W`
    of valid words: if an `r`-dimensional SIGNED matrix representation over `K` is safe
    outside `P_d` and nonzero on `W`, then there exists an `m`-state SAFE NFA with `m ≤ r`
    accepting `W` (and hence an `m`-dimensional non-negative 0-1 matrix representation)!
    Therefore `r_K(W) = r_+(W) = r_NFA(W)` on `P_d`! -/
theorem theorem_signed_collapses_to_nonneg_on_Pd
    (K : Type) [FieldK K] (r : Nat) (rep : LinearRep K r)
    (W : Word → Prop) (hW_valid : ∀ w, W w → ValidWord w)
    (hsafe : ∀ w, ValidWord w → ¬ inPd w → evalRep rep w = FieldK.zero)
    (hacc : ∀ w, W w → evalRep rep w ≠ FieldK.zero) :
    ∃ (m : Nat) (A : SafeNFA m),
      m ≤ r ∧ nfaSafe A ∧ (∀ w, W w → nfaAccepts A w) := by
  rcases exists_maximal_subChain rep with ⟨xs, hch, hmax⟩
  let m := xs.length
  have hm_le : m ≤ r := subChain_length_le rep xs hch
  -- Upper-set `S i x`: `ULe rep (xs.get i) ⊆ ULe rep x`
  let S : Fin m → Stack → Prop := fun i x =>
    ∀ v, ULe rep (xs.get i) v → ULe rep x v
  let A : SafeNFA m := {
    init := fun i => S i [0]
    accept := fun i => ∀ x, ValidStack x → S i x → inPdStack x
    trans := fun i a j => a.valid ∧ ∀ x, ValidStack x → S i x → S j (stepLetter a x)
  }
  refine ⟨m, A, hm_le, ?_, ?_⟩
  · -- Proof of `nfaSafe A` (4-line induction!)
    rintro w _ ⟨q0, qf, hinit, hrun, hfin⟩
    have hinv : ∀ {u : Word} {q q' : Fin m} {x : Stack},
        ValidStack x → S q x → nfaRun A q u q' →
        ValidStack (evalWord u x) ∧ S q' (evalWord u x) := by
      intro u
      induction u with
      | nil =>
        intro q q' x hx hSq hrun'
        subst hrun'
        exact ⟨hx, hSq⟩
      | cons a rest ih =>
        rintro q q' x hx hSq ⟨q1, ⟨ha, htr⟩, hrest⟩
        exact ih (stepLetter_valid ha hx) (htr x hx hSq) hrest
    have ⟨hv_end, hS_end⟩ := hinv (x := [0]) trivial hinit hrun
    exact hfin (evalWord w [0]) hv_end hS_end
  · -- Proof of `∀ w, W w → nfaAccepts A w` via the level trajectory!
    intro w hWw
    have hw_val : ValidWord w := hW_valid w hWw
    have hfw_nz : evalRep rep w ≠ FieldK.zero := hacc w hWw
    -- Helper: for ANY non-zero vector `v ∈ ULe rep x`, there exists a MINIMUM index `i : Fin m`
    -- such that `v ∈ ULe rep (xs.get i)`, AND for EVERY `y` with `v ∈ ULe rep y`, `S i y` holds!
    have hlevel : ∀ (v : Fin r → K),
        (∃ x, ULe rep x v) → (¬ ∀ k, v k = FieldK.zero) →
        ∃ i : Fin m, ULe rep (xs.get i) v ∧ (∀ y, ULe rep y v → S i y) := by
      intro v ⟨x0, hvx0⟩ hvnz
      -- First show ∃ i : Fin m, ULe rep (xs.get i) v
      have hex_i : ∃ i : Fin m, ULe rep (xs.get i) v := by
        rcases maximal_subChain_exhaustive rep hch hmax x0 with h0 | ⟨i, hi⟩
        · exact False.elim (hvnz (h0 v hvx0))
        · exact ⟨i, (hi v).mp hvx0⟩
      -- Pick MINIMUM such index `i` (well-ordering on Nat)!
      have hmin : ∀ (k : Nat), (∃ i : Fin m, i.val ≤ k ∧ ULe rep (xs.get i) v) →
          ∃ i : Fin m, ULe rep (xs.get i) v ∧ ∀ j : Fin m, j.val < i.val → ¬ ULe rep (xs.get j) v := by
        intro k
        induction k with
        | zero =>
          rintro ⟨i, hi0, hvi⟩
          exact ⟨i, hvi, fun j hj => by omega⟩
        | succ k' ih =>
          rintro ⟨i, hik, hvi⟩
          by_cases hex' : ∃ j : Fin m, j.val ≤ k' ∧ ULe rep (xs.get j) v
          · exact ih hex'
          · refine ⟨i, hvi, ?_⟩
            intro j hj hvj
            exact hex' ⟨j, by omega, hvj⟩
      rcases hex_i with ⟨i0, hi0⟩
      rcases hmin m ⟨i0, Nat.le_of_lt i0.isLt, hi0⟩ with ⟨i, hvi, himin⟩
      refine ⟨i, hvi, ?_⟩
      intro y hvy
      -- By exhaustiveness, ULe rep y is either {0} or ULe rep (xs.get j) for some j
      rcases maximal_subChain_exhaustive rep hch hmax y with hy0 | ⟨j, hj⟩
      · exact False.elim (hvnz (hy0 v hvy))
      · -- Since v ∈ ULe rep y = ULe rep (xs.get j), minimality of i forces i.val ≤ j.val!
        have hij : i.val ≤ j.val := by
          by_cases hlt : j.val < i.val
          · exact False.elim (himin j hlt ((hj v).mp hvy))
          · omega
        intro z hz
        exact (hj z).mpr (ULe_mono rep (subChain_get_mono rep hch hij) hz)
    -- Every prefix `u` of `w` has `fwdVec rep u ≠ 0` (since `evalRep rep (u ++ rest) ≠ 0`)
    have hpref_nz : ∀ (u rest : Word), u ++ rest = w → ¬ ∀ k, fwdVec rep u k = FieldK.zero := by
      intro u rest heq hall0
      apply hfw_nz
      rw [← heq, evalRep_split]
      unfold FieldK.dot
      apply Eq.trans (b := FieldK.sumFin r (fun _ => (FieldK.zero : K)))
      · apply FieldK.sumFin_ext; intro k; rw [hall0 k, FieldK.zero_mul]
      · exact FieldK.sumFin_zero r
    -- Build the accepting path by induction on the suffix `rest` with invariant `u ++ rest = w`!
    have hpath : ∀ (rest u : Word), u ++ rest = w →
        ∀ (i : Fin m), ULe rep (xs.get i) (fwdVec rep u) →
        ∃ qf, nfaRun A i rest qf ∧ A.accept qf := by
      intro rest
      induction rest with
      | nil =>
        intro u heq i hiu
        simp only [List.append_nil] at heq
        subst heq
        refine ⟨i, rfl, ?_⟩
        -- Prove A.accept i: ∀ x, ValidStack x → S i x → inPdStack x
        intro x _ hSix
        have hvx : ULe rep x (fwdVec rep u) := hSix (fwdVec rep u) hiu
        -- If ¬ inPdStack x, then x < [0], so dot (fwdVec rep u) omega = 0, contradiction!
        rcases ptLt_trichotomy x [0] with hlt | heqx | hgt
        · exfalso
          exact hfw_nz (ULe_lt_one_orth rep hlt hsafe hvx)
        · exact Or.inl heqx.symm
        · exact Or.inr hgt
      | cons a rest' ih =>
        intro u heq i hiu
        have hvu : ValidWord u := fun b hb => hw_val b (by rw [← heq]; exact List.mem_append_left _ hb)
        have ha : a.valid := hw_val a (by rw [← heq]; exact List.mem_append_right _ (List.mem_cons_self ..))
        have hu1_eq : (u ++ [a]) ++ rest' = w := by simpa [List.append_assoc] using heq
        have hvu1 : ValidWord (u ++ [a]) :=
          fun b hb => hw_val b (by rw [← hu1_eq]; exact List.mem_append_left _ hb)
        have hnz1 := hpref_nz (u ++ [a]) rest' hu1_eq
        rcases hlevel (fwdVec rep (u ++ [a])) ⟨evalWord (u ++ [a]) [0], ULe_mem rep hvu1 (Or.inl rfl)⟩ hnz1
          with ⟨j, hjv, hjS⟩
        -- Verify transition A.trans i a j!
        have htr : A.trans i a j := by
          refine ⟨ha, ?_⟩
          intro x hx hSix
          have hux : ULe rep x (fwdVec rep u) := hSix (fwdVec rep u) hiu
          have hstep : ULe rep (stepLetter a x) (fwdVec rep (u ++ [a])) := by
            rw [fwdVec_append]
            exact ULe_step rep hx ha hux
          exact hjS (stepLetter a x) hstep
        rcases ih (u ++ [a]) hu1_eq j hjv with ⟨qf, hrun', hfin⟩
        exact ⟨qf, ⟨j, htr, hrun'⟩, hfin⟩
    -- Start at prefix `[]`
    have hnz0 := hpref_nz [] w rfl
    have hnilValid : ValidWord [] := fun _ h => False.elim (List.not_mem_nil h)
    rcases hlevel (fwdVec rep []) ⟨[0], ULe_mem rep hnilValid (Or.inl rfl)⟩ hnz0
      with ⟨i0, hi0v, hi0S⟩
    have hinit : A.init i0 := hi0S [0] (ULe_mem rep hnilValid (Or.inl rfl))
    rcases hpath w [] rfl i0 hi0v with ⟨qf, hrun, hfin⟩
    exact ⟨i0, qf, hinit, hrun, hfin⟩


-- ============================================================================
-- SECTION 5C: EXPLICIT 4x4 CYCLIC SLACK-MATRIX SEPARATION (rank_K ≤ 3 < 4 ≤ rank_+)
-- ============================================================================

/-- Classic 4×4 cyclic slack matrix `M4 = [[1,1,0,0],[0,1,1,0],[0,0,1,1],[1,0,0,1]]`. -/
def M4Bool (i j : Fin 4) : Bool :=
  (i.val = j.val) || ((i.val + 1) % 4 = j.val)

def M4Entry (K : Type) [FieldK K] (i j : Fin 4) : K :=
  if M4Bool i j then FieldK.one else FieldK.zero

/-- `M4` violates the Ferrers property (rows 0,2 and cols 0,2 form an identity 2×2 submatrix),
    which is why `M4` CANNOT be a `P_d` separation indicator! -/
theorem theorem_M4_violates_ferrers :
    M4Bool 0 0 = true ∧ M4Bool 2 2 = true ∧ M4Bool 0 2 = false ∧ M4Bool 2 0 = false := by
  decide

/-- Explicit rank-3 signed factorization `M4 = U4 * V4` over EVERY field `K`! -/
def U4 (K : Type) [FieldK K] (i : Fin 4) (k : Fin 3) : K :=
  match i.val, k.val with
  | 0, 0 => FieldK.one
  | 1, 1 => FieldK.one
  | 2, 2 => FieldK.one
  | 3, 0 => FieldK.one
  | 3, 1 => FieldK.neg FieldK.one
  | 3, 2 => FieldK.one
  | _, _ => FieldK.zero

def V4 (K : Type) [FieldK K] (k : Fin 3) (j : Fin 4) : K :=
  match k.val, j.val with
  | 0, 0 => FieldK.one
  | 0, 1 => FieldK.one
  | 1, 1 => FieldK.one
  | 1, 2 => FieldK.one
  | 2, 2 => FieldK.one
  | 2, 3 => FieldK.one
  | _, _ => FieldK.zero

theorem M4_signed_rank_le_3 (K : Type) [FieldK K] (i j : Fin 4) :
    FieldK.sumFin 3 (fun k => FieldK.mul (U4 K i k) (V4 K k j)) = M4Entry K i j := by
  -- Exhaustive case split over Fin 4 × Fin 4 (16 cases, pure ring identities!)
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  have hi4 : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
  have hj4 : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl <;>
  rcases hj4 with rfl | rfl | rfl | rfl <;>
  simp [FieldK.sumFin, U4, V4, M4Entry, M4Bool,
        FieldK.mul_zero, FieldK.mul_one,
        FieldK.zero_add, FieldK.add_zero, FieldK.add_neg, FieldK.neg_add]

/-- Combinatorial rectangle-support bound: any monochromatic all-true rectangle `R × C`
    contained in the support of `M4Bool` covers at most 2 cells of `Fin 4 × Fin 4`! -/
theorem M4_rect_size_le_2 (R C : Fin 4 → Bool)
    (hsub : ∀ i j, R i = true → C j = true → M4Bool i j = true) :
    ((List.finRange 4).map (fun i =>
      ((List.finRange 4).map (fun j => if R i && C j then 1 else 0)).sum)).sum ≤ 2 := by
  -- Decide over all 2^4 × 2^4 = 256 Boolean pairs `(R, C)`!
  have hbit : ∀ (r0 r1 r2 r3 c0 c1 c2 c3 : Bool),
      let Rf : Fin 4 → Bool := fun i =>
        match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3
      let Cf : Fin 4 → Bool := fun j =>
        match j.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
      (∀ i j, Rf i = true → Cf j = true → M4Bool i j = true) →
      ((List.finRange 4).map (fun i =>
        ((List.finRange 4).map (fun j => if Rf i && Cf j then 1 else 0)).sum)).sum ≤ 2 := by
    decide
  have hReq : R = (fun i : Fin 4 =>
      match i.val with | 0 => R 0 | 1 => R 1 | 2 => R 2 | _ => R 3) := by
    funext ⟨iv, hiv⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  have hCeq : C = (fun j : Fin 4 =>
      match j.val with | 0 => C 0 | 1 => C 1 | 2 => C 2 | _ => C 3) := by
    funext ⟨jv, hjv⟩
    have : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  rw [hReq, hCeq] at hsub ⊢
  exact hbit (R 0) (R 1) (R 2) (R 3) (C 0) (C 1) (C 2) (C 3) hsub

section StrictSep4x4
open Classical

/-- Part 3C Main Separation Theorem (`theorem_strict_nonneg_gt_signed_rank_4x4`):
    Over EVERY ordered field `K` (including Q and R):
      1. `M4` has an explicit rank-3 signed factorization `M4 = U4 * V4`.
      2. NO rank-3 non-negative factorization `M4 = A * B` (`A ≥ 0, B ≥ 0`) exists!
    Thus `rank_K(M4) ≤ 3 < 4 ≤ rank_+(M4)`. -/
theorem theorem_strict_nonneg_gt_signed_rank_4x4 (K : Type) [OrderedFieldK K] :
    (∀ i j, FieldK.sumFin 3 (fun k => FieldK.mul (U4 K i k) (V4 K k j)) = M4Entry K i j) ∧
    (∀ (A : Fin 4 → Fin 3 → K) (B : Fin 3 → Fin 4 → K),
      (∀ i k, OrderedFieldK.le FieldK.zero (A i k)) →
      (∀ k j, OrderedFieldK.le FieldK.zero (B k j)) →
      ¬ (∀ i j, FieldK.sumFin 3 (fun k => FieldK.mul (A i k) (B k j)) = M4Entry K i j)) := by
  refine ⟨M4_signed_rank_le_3 K, ?_⟩
  intro A B hA hB hfac
  -- Extract support indicator rectangles for k = 0, 1, 2
  let R : Fin 3 → Fin 4 → Bool := fun k i => decide (OrderedFieldK.lt FieldK.zero (A i k))
  let C : Fin 3 → Fin 4 → Bool := fun k j => decide (OrderedFieldK.lt FieldK.zero (B k j))
  -- Each rectangle (R k, C k) is supported inside M4Bool!
  have hsub : ∀ k i j, R k i = true → C k j = true → M4Bool i j = true := by
    intro k i j hRi hCj
    have hAi : OrderedFieldK.lt FieldK.zero (A i k) := of_decide_eq_true hRi
    have hBj : OrderedFieldK.lt FieldK.zero (B k j) := of_decide_eq_true hCj
    have hprod : OrderedFieldK.lt FieldK.zero (FieldK.mul (A i k) (B k j)) :=
      OrderedFieldK.mul_pos hAi hBj
    have hsum_pos : OrderedFieldK.lt FieldK.zero (M4Entry K i j) := by
      rw [← hfac i j]
      exact OrderedFieldK.sumFin_pos_of_exists
        (fun t => OrderedFieldK.mul_nonneg (hA i t) (hB t j)) ⟨k, hprod⟩
    by_cases hm : M4Bool i j = true
    · exact hm
    · exfalso
      have hmf : M4Bool i j = false := Bool.eq_false_iff.mpr hm
      simp only [M4Entry, hmf, Bool.false_eq_true, ite_false] at hsum_pos
      exact hsum_pos.2 rfl
  -- Every 1-entry of M4Bool is covered by at least one k ∈ {0, 1, 2}!
  have hcov : ∀ i j, M4Bool i j = true →
      (R 0 i && C 0 j) || (R 1 i && C 1 j) || (R 2 i && C 2 j) = true := by
    intro i j hm
    have hsum_pos : OrderedFieldK.lt FieldK.zero
        (FieldK.sumFin 3 (fun k => FieldK.mul (A i k) (B k j))) := by
      rw [hfac i j]
      simp only [M4Entry, hm, ite_true]
      exact OrderedFieldK.zero_lt_one
    rcases OrderedFieldK.exists_pos_of_sumFin_pos
        (fun t => OrderedFieldK.mul_nonneg (hA i t) (hB t j)) hsum_pos with ⟨k, hk⟩
    have hAi : OrderedFieldK.lt FieldK.zero (A i k) := by
      refine ⟨hA i k, fun heq => hk.2 ?_⟩
      rw [← heq, FieldK.zero_mul]
    have hBj : OrderedFieldK.lt FieldK.zero (B k j) := by
      refine ⟨hB k j, fun heq => hk.2 ?_⟩
      rw [← heq, FieldK.mul_zero]
    have hRk : R k i = true := decide_eq_true hAi
    have hCk : C k j = true := decide_eq_true hBj
    rcases k with ⟨kv, hkv⟩
    have hk3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hk3 with rfl | rfl | rfl
    · have hk0 : (⟨0, hkv⟩ : Fin 3) = 0 := rfl
      rw [hk0] at hRk hCk; simp [hRk, hCk]
    · have hk1 : (⟨1, hkv⟩ : Fin 3) = 1 := rfl
      rw [hk1] at hRk hCk; simp [hRk, hCk]
    · have hk2 : (⟨2, hkv⟩ : Fin 3) = 2 := rfl
      rw [hk2] at hRk hCk; simp [hRk, hCk]
  -- Counting contradiction: sum over all 16 cells of (cov(i,j)) ≥ 8, while sum over k=0..2 of rect_size(k) ≤ 6!
  let cellCnt : (Fin 4 → Fin 4 → Nat) → Nat := fun f =>
    ((List.finRange 4).map (fun i => ((List.finRange 4).map (fun j => f i j)).sum)).sum
  have hbound_k : ∀ k : Fin 3,
      cellCnt (fun i j => if R k i && C k j then 1 else 0) ≤ 2 :=
    fun k => M4_rect_size_le_2 (R k) (C k) (hsub k)
  have hM4_8 : cellCnt (fun i j => if M4Bool i j then 1 else 0) = 8 := by decide
  have hcell_le : ∀ i j,
      (if M4Bool i j then 1 else 0) ≤
        (if R 0 i && C 0 j then 1 else 0) +
        (if R 1 i && C 1 j then 1 else 0) +
        (if R 2 i && C 2 j then 1 else 0) := by
    intro i j
    by_cases hm : M4Bool i j = true
    · have hc := hcov i j hm
      cases h0 : (R 0 i && C 0 j) <;>
      cases h1 : (R 1 i && C 1 j) <;>
      cases h2 : (R 2 i && C 2 j) <;>
      simp [hm, h0, h1, h2] at hc ⊢
    · have hmf : M4Bool i j = false := Bool.eq_false_iff.mpr hm
      simp [hmf]
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → Nat),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g h
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (List.mem_cons_self ..))
        (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
  have hsum_add : ∀ {α : Type} (l : List α) (f g : α → Nat),
      (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
    intro α l f g
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega
  have h8le : cellCnt (fun i j => if M4Bool i j then 1 else 0) ≤
      cellCnt (fun i j => if R 0 i && C 0 j then 1 else 0) +
      cellCnt (fun i j => if R 1 i && C 1 j then 1 else 0) +
      cellCnt (fun i j => if R 2 i && C 2 j then 1 else 0) := by
    have h1 : cellCnt (fun i j => if M4Bool i j then 1 else 0) ≤
        cellCnt (fun i j =>
          (if R 0 i && C 0 j then 1 else 0) +
          (if R 1 i && C 1 j then 1 else 0) +
          (if R 2 i && C 2 j then 1 else 0)) := by
      unfold cellCnt
      apply hsum_le
      intro i _
      apply hsum_le
      intro j _
      exact hcell_le i j
    have hsplit : ∀ (f1 f2 f3 : Fin 4 → Fin 4 → Nat),
        cellCnt (fun i j => f1 i j + f2 i j + f3 i j) = cellCnt f1 + cellCnt f2 + cellCnt f3 := by
      intro f1 f2 f3
      unfold cellCnt
      have hinner : ∀ i,
          ((List.finRange 4).map (fun j => f1 i j + f2 i j + f3 i j)).sum =
          ((List.finRange 4).map (fun j => f1 i j)).sum +
          ((List.finRange 4).map (fun j => f2 i j)).sum +
          ((List.finRange 4).map (fun j => f3 i j)).sum := by
        intro i
        rw [hsum_add (List.finRange 4) (fun j => f1 i j + f2 i j) (fun j => f3 i j),
            hsum_add (List.finRange 4) (fun j => f1 i j) (fun j => f2 i j)]
      have hmap : (List.finRange 4).map (fun i => ((List.finRange 4).map (fun j => f1 i j + f2 i j + f3 i j)).sum) =
          (List.finRange 4).map (fun i =>
            ((List.finRange 4).map (fun j => f1 i j)).sum +
            ((List.finRange 4).map (fun j => f2 i j)).sum +
            ((List.finRange 4).map (fun j => f3 i j)).sum) := by
        apply List.map_congr_left; intro i _; exact hinner i
      rw [hmap, hsum_add (List.finRange 4) (fun i => ((List.finRange 4).map (fun j => f1 i j)).sum +
            ((List.finRange 4).map (fun j => f2 i j)).sum),
            hsum_add (List.finRange 4)]
    rw [hsplit] at h1
    exact h1
  have hb0 := hbound_k 0
  have hb1 := hbound_k 1
  have hb2 := hbound_k 2
  omega

end StrictSep4x4

end AffineRunCutAutomata
