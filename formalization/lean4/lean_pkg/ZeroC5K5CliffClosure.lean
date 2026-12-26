/-!
# Sprint 64E Pillars 2B & 3 (22/22 Global Unfiltered Atlas Milestone!):
#   - Pillar 3: Universal Algebraic Dormant-vs-Active `e_m` Dichotomy Meta-Theorem (`∀ m : Nat`)
#   - Pillar 2B (22nd Atlas Family): `Asym_R4L6_zc4e1_zc5e3(4031)` (`62`c / `76` AST, `1,888` Unfiltered Words)
#   Exact Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` Over Every `[FieldK K]` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard Lean foundations.
* **Pillar 3 (Universal `e_m` Dichotomy Meta-Theorem)**:
  Generalizes Sprint 63E's `m = 2` (`1^3`) 3-factor schema to ARBITRARY `m : Nat`
  (`EmThreeFactorObsSchema m W B` using `List.replicate (m + 1) m1 ++ [m2, m3]`) and proves:
  1. `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field`: over EVERY `[FieldK K]`
     (characteristic `0` AND every finite characteristic `F_p`), `EmThreeFactorObsSchema m W B`
     unconditionally forces `4 <= r_K`!
  2. `theorem_universal_dormant_vs_active_em_dichotomy`: over EVERY `[OrderedFieldK K]`,
     BOTH halves of the dormant-vs-active `e_m` dichotomy hold universally:
     - **Side A (`DormantSideASchema W B`)**: ANY non-3-colorable conflict core + `3x3` triangular
       block + `M_3(Z)` exact representation + `NFA4` yields `r_K = 3 < 4 = r_+ = r_NFA`,
       invariant to arbitrary dormant syntactic `e_m` subterms;
     - **Side B (`ActiveEmSideBSchema m W B`)**: ANY active-`e_m` `1^(m+1)` 3-factor obstruction
       + `NFA4` yields `4 = r_K = r_+ = r_NFA` for EVERY `m : Nat`!
* **Pillar 2B (22nd Atlas Family — First Active-`e3` `1^4` Closure)**:
  `Asym_R4L6_zc4e1_zc5e3(4031)` (`62`c / `76` AST, zero Church numerals, exact geometric mirror
  of Atlas #21 `Asym_L6R4_zc4e1_zc5e3(2513)`), instantiating `ActiveEmSideBSchema 3` (`m = 3`,
  `stripped = [1, 1, 1, 1, 55, -49]`, `944` pos + `944` neg = `1,888` unfiltered words).
-/

namespace Track65EZeroC5K5Cliff

-- SECTION 1: EXACT TIMESTAMPED STACK SEMANTICS, FREE REDUCTION & INTERVAL DUALITY
-- ============================================================================

abbrev Stack := List Nat

def ValidStack : Stack → Prop
  | [] => False
  | [0] => True
  | [_ + 1] => False
  | 0 :: rest => ValidStack rest
  | (h + 1) :: t :: rest => t ≤ h + 1 ∧ ValidStack (t :: rest)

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

theorem ptLt_of_ptLt_of_ptLe {s1 s2 s3 : Stack} (h1 : ptLt s1 s2) (h2 : ptLe s2 s3) : ptLt s1 s3 := by
  rcases h2 with rfl | h2
  · exact h1
  · exact ptLt_trans h1 h2

theorem ptLt_not_ptLe {s1 s2 : Stack} (h : ptLt s1 s2) : ¬ ptLe s2 s1 := by
  intro hle
  rcases hle with rfl | h2
  · exact ptLt_irrefl _ h
  · exact ptLt_irrefl _ (ptLt_trans h h2)

theorem ptLt_of_not_ptLe {s1 s2 : Stack} (h : ¬ ptLe s1 s2) : ptLt s2 s1 := by
  rcases ptLt_trichotomy s1 s2 with hlt | heq | hgt
  · exact False.elim (h (Or.inr hlt))
  · exact False.elim (h (Or.inl heq))
  · exact hgt

theorem ptLt_append_left (p : Stack) {s1 s2 : Stack} (h : ptLt s1 s2) :
    ptLt (p ++ s1) (p ++ s2) := by
  induction p with
  | nil => exact h
  | cons a rest ih => exact Or.inr ⟨rfl, ih⟩

inductive Sign3 where
  | neg | zero | pos
  deriving DecidableEq, Repr

def stackCmp3 : Stack → Stack → Sign3
  | [], [] => .zero
  | [], _ :: _ => .neg
  | _ :: _, [] => .pos
  | a :: as, b :: bs =>
      match Nat.blt b a with
      | true => .neg
      | false =>
          match Nat.blt a b with
          | true => .pos
          | false => stackCmp3 as bs

theorem stackCmp3_eq_neg_of_ptLt : ∀ {s1 s2 : Stack}, ptLt s1 s2 → stackCmp3 s1 s2 = .neg
  | [], [], h => False.elim h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => False.elim h
  | a :: as, b :: bs, h => by
      rcases h with hba | ⟨rfl, h'⟩
      · have hblt : Nat.blt b a = true := Nat.blt_eq.mpr hba
        simp [stackCmp3, hblt]
      · have hblt : Nat.blt a a = false := by
          cases h0 : Nat.blt a a
          · rfl
          · exfalso; exact Nat.lt_irrefl a (Nat.blt_eq.mp h0)
        simp [stackCmp3, hblt, stackCmp3_eq_neg_of_ptLt h']

theorem stackCmp3_eq_pos_of_ptLt : ∀ {s1 s2 : Stack}, ptLt s2 s1 → stackCmp3 s1 s2 = .pos
  | [], [], h => False.elim h
  | [], _ :: _, h => False.elim h
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, h => by
      rcases h with hab | ⟨rfl, h'⟩
      · have h1 : Nat.blt b a = false := by
          cases h0 : Nat.blt b a
          · rfl
          · exfalso; exact Nat.lt_asymm hab (Nat.blt_eq.mp h0)
        have h2 : Nat.blt a b = true := Nat.blt_eq.mpr hab
        simp [stackCmp3, h1, h2]
      · have h1 : Nat.blt b b = false := by
          cases h0 : Nat.blt b b
          · rfl
          · exfalso; exact Nat.lt_irrefl b (Nat.blt_eq.mp h0)
        simp [stackCmp3, h1, stackCmp3_eq_pos_of_ptLt h']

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
            | cons u us => exact validStack_cons_pos he (Nat.zero_le _) hv.2
        · simp only [hlt, heq, ite_false]
          exact validStack_cons_pos he (Nat.zero_le e) hv
  | (h + 1) :: t :: rest, hv => by
      simp only [atomPos]
      by_cases hgt : e < h + 1
      · simp only [hgt, ite_true]; exact hv
      · simp only [hgt, ite_false]
        exact validStack_cons_pos he (by omega) hv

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
      simp [h1, h2]; exact hv
  | (h + 1) :: t :: rest, hv => by
      unfold atomNeg
      by_cases hgt : e < h + 1
      · simp [hgt]; exact hv
      · by_cases hlt : h + 1 < e
        · simp [hgt, hlt]; exact hv
        · simp [hgt, hlt]
          cases t with
          | zero =>
            cases rest with
            | nil => trivial
            | cons v vs =>
              by_cases hve : v ≤ e
              · simp [hve]; exact validStack_cons_pos he hve hv.2
              · simp [hve]; exact hv.2
          | succ u => exact hv.2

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
        · have hle : ¬ (t ≤ e) := by omega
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
            | nil => simp [atomPos, heq]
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

theorem ptLt_cons_same (a : Nat) {s1 s2 : Stack} (h : ptLt s1 s2) :
    ptLt (a :: s1) (a :: s2) := Or.inr ⟨rfl, h⟩

theorem validStack_pos_tail_le {e : Nat} (he : 1 ≤ e) {tail : Stack}
    (hv : ValidStack (e :: tail)) : ∃ v vs, tail = v :: vs ∧ v ≤ e := by
  cases e with
  | zero => omega
  | succ k =>
    cases tail with
    | nil => exact False.elim hv
    | cons v vs => exact ⟨v, vs, rfl, hv.1⟩

theorem atomPos_strictMono {e : Nat} (he : 1 ≤ e) {s1 s2 : Stack}
    (hv1 : ValidStack s1) (hv2 : ValidStack s2) (hlt : ptLt s1 s2) :
    ptLt (atomPos e s1) (atomPos e s2) := by
  cases s1 with
  | nil => exact False.elim hv1
  | cons a1 r1 =>
    cases s2 with
    | nil => exact False.elim hv2
    | cons a2 r2 =>
      cases a1 with
      | zero =>
        have ha2 : a2 = 0 := by rcases hlt with h | ⟨h, _⟩ <;> omega
        subst ha2
        have hrlt : ptLt r1 r2 := by
          rcases hlt with h | ⟨_, h⟩
          · omega
          · exact h
        cases r1 with
        | nil =>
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
            unfold atomPos
            by_cases ht1lt : t1 < e
            · have ht2lt : t2 < e := by
                rcases hrlt with h | ⟨rfl, _⟩ <;> omega
              simp [ht1lt, ht2lt]; exact hrlt
            · by_cases ht1eq : t1 = e
              · subst ht1eq
                by_cases ht2lt : t2 < t1
                · simp [ht1lt, ht2lt]; exact Or.inl ht2lt
                · have ht2eq : t2 = t1 := by rcases hrlt with h | ⟨h, _⟩ <;> omega
                  subst ht2eq
                  have htail_lt : ptLt tail1 tail2 := by
                    rcases hrlt with h | ⟨_, h⟩
                    · exact False.elim (Nat.lt_irrefl _ h)
                    · exact h
                  simp [ht1lt]
                  exact ptLt_cons_same t2 (ptLt_cons_same 0 htail_lt)
              · by_cases ht2lt : t2 < e
                · simp [ht1lt, ht1eq, ht2lt]; exact Or.inl ht2lt
                · by_cases ht2eq : t2 = e
                  · subst ht2eq
                    simp [ht1lt, ht1eq, ht2lt]
                    have ⟨v2, vs2, htail2, hv2le⟩ := validStack_pos_tail_le he hv2
                    subst htail2
                    exact ptLt_cons_same t2 (ptLt_cons_same 0 (Or.inl (by omega)))
                  · simp [ht1lt, ht1eq, ht2lt, ht2eq]
                    exact ptLt_cons_same e (ptLt_cons_same 0 hrlt)
      | succ h1 =>
        cases a2 with
        | zero =>
          cases r2 with
          | nil =>
            unfold atomPos
            by_cases heh1 : e < h1 + 1
            · simp [heh1]; exact Or.inl heh1
            · simp [heh1]
              exact ptLt_cons_same e (Or.inl (Nat.zero_lt_succ h1))
          | cons t2 tail2 =>
            unfold atomPos
            by_cases heh1 : e < h1 + 1
            · by_cases ht2lt : t2 < e
              · simp [heh1, ht2lt]; exact Or.inl (Nat.lt_trans ht2lt heh1)
              · by_cases ht2eq : t2 = e
                · subst ht2eq; simp [heh1, ht2lt]; exact Or.inl heh1
                · simp [heh1, ht2lt, ht2eq]; exact Or.inl heh1
            · by_cases ht2lt : t2 < e
              · simp [heh1, ht2lt]; exact Or.inl ht2lt
              · by_cases ht2eq : t2 = e
                · subst ht2eq; simp [heh1, ht2lt]
                  exact ptLt_cons_same t2 (Or.inl (Nat.zero_lt_succ h1))
                · simp [heh1, ht2lt, ht2eq]
                  exact ptLt_cons_same e (Or.inl (Nat.zero_lt_succ h1))
        | succ h2 =>
          unfold atomPos
          by_cases heh1 : e < h1 + 1
          · by_cases heh2 : e < h2 + 1
            · simp [heh1, heh2]; exact hlt
            · simp [heh1, heh2]; exact Or.inl heh1
          · have heh2 : ¬ (e < h2 + 1) := by
              rcases hlt with h | ⟨h, _⟩ <;> omega
            simp [heh1, heh2]
            exact ptLt_cons_same e hlt

theorem atomNeg_strictMono {e : Nat} (he : 1 ≤ e) {s1 s2 : Stack}
    (hv1 : ValidStack s1) (hv2 : ValidStack s2) (hlt : ptLt s1 s2) :
    ptLt (atomNeg e s1) (atomNeg e s2) := by
  have hvn1 := atomNeg_valid he hv1
  have hvn2 := atomNeg_valid he hv2
  rcases ptLt_trichotomy (atomNeg e s1) (atomNeg e s2) with h | heq | hgt
  · exact h
  · exfalso
    have := congrArg (atomPos e) heq
    rw [atomPos_atomNeg he hv1, atomPos_atomNeg he hv2] at this
    subst this; exact ptLt_irrefl _ hlt
  · exfalso
    have hpos := atomPos_strictMono he hvn2 hvn1 hgt
    rw [atomPos_atomNeg he hv2, atomPos_atomNeg he hv1] at hpos
    exact ptLt_irrefl _ (ptLt_trans hlt hpos)

inductive SignedLetter where
  | pos (e : Nat)
  | neg (e : Nat)
  deriving DecidableEq, Repr

def SignedLetter.valid : SignedLetter → Prop
  | .pos e => 1 ≤ e
  | .neg e => 1 ≤ e

def SignedLetter.inv : SignedLetter → SignedLetter
  | .pos e => .neg e
  | .neg e => .pos e

theorem SignedLetter.inv_inv : ∀ a : SignedLetter, a.inv.inv = a
  | .pos _ => rfl
  | .neg _ => rfl

theorem SignedLetter.inv_valid : ∀ {a : SignedLetter}, a.valid → a.inv.valid
  | .pos _, h => h
  | .neg _, h => h

abbrev Word := List SignedLetter

def ValidWord (w : Word) : Prop := ∀ a ∈ w, a.valid

def invWord (w : Word) : Word := (w.map SignedLetter.inv).reverse

def stepLetter : SignedLetter → Stack → Stack
  | .pos e, s => atomPos e s
  | .neg e, s => atomNeg e s

def evalWord : Word → Stack → Stack
  | [], s => s
  | a :: rest, s => evalWord rest (stepLetter a s)

def inPd (w : Word) : Prop := inPdStack (evalWord w [0])

theorem stepLetter_valid {a : SignedLetter} (ha : a.valid) {s : Stack} (hv : ValidStack s) :
    ValidStack (stepLetter a s) := by
  cases a with
  | pos e => exact atomPos_valid ha hv
  | neg e => exact atomNeg_valid ha hv

theorem stepLetter_inv_left {a : SignedLetter} (ha : a.valid) {s : Stack} (hv : ValidStack s) :
    stepLetter a.inv (stepLetter a s) = s := by
  cases a with
  | pos e => exact atomNeg_atomPos ha hv
  | neg e => exact atomPos_atomNeg ha hv

theorem stepLetter_inv_right {a : SignedLetter} (ha : a.valid) {s : Stack} (hv : ValidStack s) :
    stepLetter a (stepLetter a.inv s) = s := by
  cases a with
  | pos e => exact atomPos_atomNeg ha hv
  | neg e => exact atomNeg_atomPos ha hv

theorem stepLetter_strictMono {a : SignedLetter} (ha : a.valid) {s1 s2 : Stack}
    (hv1 : ValidStack s1) (hv2 : ValidStack s2) (hlt : ptLt s1 s2) :
    ptLt (stepLetter a s1) (stepLetter a s2) := by
  cases a with
  | pos e => exact atomPos_strictMono ha hv1 hv2 hlt
  | neg e => exact atomNeg_strictMono ha hv1 hv2 hlt

theorem stepLetter_mono {a : SignedLetter} (ha : a.valid) {s1 s2 : Stack}
    (hv1 : ValidStack s1) (hv2 : ValidStack s2) (hle : ptLe s1 s2) :
    ptLe (stepLetter a s1) (stepLetter a s2) := by
  rcases hle with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (stepLetter_strictMono ha hv1 hv2 hlt)

theorem evalWord_valid {w : Word} (hw : ValidWord w) :
    ∀ {s : Stack}, ValidStack s → ValidStack (evalWord w s) := by
  induction w with
  | nil => intro s hs; exact hs
  | cons a rest ih =>
    intro s hs
    exact ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      (stepLetter_valid (hw a (List.mem_cons_self ..)) hs)

theorem evalWord_append (u v : Word) :
    ∀ s : Stack, evalWord (u ++ v) s = evalWord v (evalWord u s) := by
  induction u with
  | nil => intro s; rfl
  | cons a rest ih =>
    intro s
    exact ih (stepLetter a s)

theorem validWord_append {u v : Word} (hu : ValidWord u) (hv : ValidWord v) :
    ValidWord (u ++ v) := by
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact hu a h1
  · exact hv a h2

theorem invWord_nil : invWord [] = [] := rfl

theorem invWord_cons (a : SignedLetter) (w : Word) :
    invWord (a :: w) = invWord w ++ [a.inv] := by
  simp [invWord]

theorem invWord_append (u v : Word) : invWord (u ++ v) = invWord v ++ invWord u := by
  simp [invWord, List.map_append, List.reverse_append]

theorem invWord_invWord (w : Word) : invWord (invWord w) = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rw [invWord_cons, invWord_append, ih]
    simp [invWord, SignedLetter.inv_inv]

theorem invWord_valid {w : Word} (hw : ValidWord w) : ValidWord (invWord w) := by
  intro a ha
  unfold invWord at ha
  rw [List.mem_reverse, List.mem_map] at ha
  rcases ha with ⟨b, hb, rfl⟩
  exact SignedLetter.inv_valid (hw b hb)

theorem evalWord_inv_left {w : Word} (hw : ValidWord w) :
    ∀ {s : Stack}, ValidStack s → evalWord (invWord w) (evalWord w s) = s := by
  induction w with
  | nil => intro s _; rfl
  | cons a rest ih =>
    intro s hs
    have ha := hw a (List.mem_cons_self ..)
    have hrest : ValidWord rest := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    rw [evalWord, invWord_cons, evalWord_append]
    rw [ih hrest (stepLetter_valid ha hs)]
    exact stepLetter_inv_left ha hs

theorem evalWord_inv_right {w : Word} (hw : ValidWord w) {s : Stack} (hs : ValidStack s) :
    evalWord w (evalWord (invWord w) s) = s := by
  have h := evalWord_inv_left (invWord_valid hw) hs
  rwa [invWord_invWord] at h

theorem evalWord_strictMono {w : Word} (hw : ValidWord w) :
    ∀ {s1 s2 : Stack}, ValidStack s1 → ValidStack s2 → ptLt s1 s2 →
      ptLt (evalWord w s1) (evalWord w s2) := by
  induction w with
  | nil => intro s1 s2 _ _ hlt; exact hlt
  | cons a rest ih =>
    intro s1 s2 hv1 hv2 hlt
    have ha := hw a (List.mem_cons_self ..)
    have hrest : ValidWord rest := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    exact ih hrest (stepLetter_valid ha hv1) (stepLetter_valid ha hv2)
      (stepLetter_strictMono ha hv1 hv2 hlt)

theorem evalWord_mono {w : Word} (hw : ValidWord w) {s1 s2 : Stack}
    (hv1 : ValidStack s1) (hv2 : ValidStack s2) (hle : ptLe s1 s2) :
    ptLe (evalWord w s1) (evalWord w s2) := by
  rcases hle with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (evalWord_strictMono hw hv1 hv2 hlt)

theorem theorem_Pd_interval_duality {u v : Word} (hu : ValidWord u) (hv : ValidWord v) :
    inPd (u ++ v) ↔ ptLe (evalWord (invWord v) [0]) (evalWord u [0]) := by
  have h0 : ValidStack [0] := trivial
  have hvu : ValidStack (evalWord u [0]) := evalWord_valid hu h0
  have hvi : ValidStack (evalWord (invWord v) [0]) := evalWord_valid (invWord_valid hv) h0
  constructor
  · intro hin
    have h1 : ptLe [0] (evalWord v (evalWord u [0])) := by
      simpa [inPd, inPdStack, evalWord_append] using hin
    have h2 := evalWord_mono (invWord_valid hv) h0 (evalWord_valid hv hvu) h1
    rwa [evalWord_inv_left hv hvu] at h2
  · intro hle
    have h1 := evalWord_mono hv hvi hvu hle
    rw [evalWord_inv_right hv h0] at h1
    simpa [inPd, inPdStack, evalWord_append] using h1


-- Computable pure-kernel checkers for concrete `P_d` witnesses:
def validLetterBool : SignedLetter → Bool
  | .pos e => Nat.blt 0 e
  | .neg e => Nat.blt 0 e

def validWordBool : Word → Bool
  | [] => true
  | a :: rest => match validLetterBool a with | true => validWordBool rest | false => false

theorem validWord_of_bool : ∀ {w : Word}, validWordBool w = true → ValidWord w
  | [], _ => fun _ h => False.elim (List.not_mem_nil h)
  | a :: rest, h => by
      intro x hx
      cases ha : validLetterBool a
      · simp [validWordBool, ha] at h
      · simp [validWordBool, ha] at h
        rcases List.mem_cons.mp hx with rfl | hmem
        · cases x with
          | pos e => exact Nat.le_of_ble_eq_true ha
          | neg e => exact Nat.le_of_ble_eq_true ha
        · exact validWord_of_bool h x hmem

def isInPdBool (w : Word) : Bool :=
  match evalWord w [0] with
  | 0 :: _ => true
  | _ => false

def isNotInPdBool (w : Word) : Bool :=
  match evalWord w [0] with
  | (_ + 1) :: _ => true
  | _ => false

theorem inPd_of_isInPdBool {w : Word} (h : isInPdBool w = true) : inPd w := by
  unfold isInPdBool at h
  unfold inPd inPdStack
  cases hs : evalWord w [0] with
  | nil => rw [hs] at h; cases h
  | cons a rest =>
    cases a with
    | zero =>
      cases rest with
      | nil => exact Or.inl rfl
      | cons b bs => exact Or.inr (Or.inr ⟨rfl, trivial⟩)
    | succ k => rw [hs] at h; cases h

theorem not_inPd_of_isNotInPdBool {w : Word} (h : isNotInPdBool w = true) : ¬ inPd w := by
  unfold isNotInPdBool at h
  unfold inPd inPdStack
  cases hs : evalWord w [0] with
  | nil => rw [hs] at h; cases h
  | cons a rest =>
    cases a with
    | zero => rw [hs] at h; cases h
    | succ k =>
      intro hle
      rcases hle with heq | hlt
      · cases heq
      · rcases hlt with hlt1 | ⟨heq1, _⟩
        · exact Nat.not_lt_zero _ hlt1
        · cases heq1

-- ============================================================================
-- SECTION 2: ARBITRARY-FIELD LINEAR ALGEBRA, NONNEG REPS, NFAs & RANK BOUNDS
-- ============================================================================

class FieldK (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

namespace FieldK

variable {K : Type} [FieldK K]

theorem add_zero (a : K) : add a zero = a := by rw [add_comm, zero_add]
theorem neg_add (a : K) : add (neg a) a = zero := by rw [add_comm, add_neg]
theorem mul_one (a : K) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem inv_mul_cancel {a : K} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by rw [mul_comm, mul_zero]

theorem eq_neg_of_add_eq_zero {a b : K} (h : add a b = zero) : a = neg b := by
  have h1 : add a b = add (neg b) b := by rw [h, neg_add]
  have h2 : add b a = add b (neg b) := by rw [add_comm b a, add_comm b (neg b)]; exact h1
  exact add_left_cancel h2

theorem neg_neg (a : K) : neg (neg a) = a := (eq_neg_of_add_eq_zero (add_neg a)).symm

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) :=
  eq_neg_of_add_eq_zero (by rw [← left_distrib, add_comm (neg b), add_neg, mul_zero])

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_eq_zero_iff {a b : K} (h : mul a b = zero) : a = zero ∨ b = zero := by
  by_cases ha : a = zero
  · exact Or.inl ha
  · right
    have h2 := congrArg (mul (inv a)) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h2
    exact h2

theorem mul_ne_zero {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := fun h => by
  rcases mul_eq_zero_iff h with h1 | h2
  · exact ha h1
  · exact hb h2

def sumFin : ∀ (n : Nat), (Fin n → K) → K
  | 0, _ => zero
  | n + 1, f => add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin n (fun i => f i.succ))

theorem sumFin_ext : ∀ (n : Nat) (f g : Fin n → K), (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [sumFin]
      rw [h ⟨0, Nat.zero_lt_succ n⟩, sumFin_ext n _ _ (fun i => h i.succ)]

theorem sumFin_zero : ∀ (n : Nat), sumFin n (fun _ => (zero : K)) = zero
  | 0 => rfl
  | n + 1 => by simp only [sumFin, zero_add, sumFin_zero n]

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → K),
    sumFin n (fun i => add (f i) (g i)) = add (sumFin n f) (sumFin n g)
  | 0, _, _ => (zero_add zero).symm
  | n + 1, f, g => by
      simp only [sumFin, sumFin_add n]
      rw [add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (g _), add_comm (g _), add_assoc]

theorem sumFin_mul_left : ∀ (n : Nat) (c : K) (f : Fin n → K),
    mul c (sumFin n f) = sumFin n (fun i => mul c (f i))
  | 0, c, _ => mul_zero c
  | n + 1, c, f => by simp only [sumFin, left_distrib, sumFin_mul_left n]

theorem sumFin_mul_right : ∀ (n : Nat) (f : Fin n → K) (c : K),
    mul (sumFin n f) c = sumFin n (fun i => mul (f i) c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by simp only [sumFin, right_distrib, sumFin_mul_right n]

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → K) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFin]; exact (sumFin_zero n).symm
  | succ m' ih =>
    simp only [sumFin, ih]
    exact (sumFin_add n _ _).symm

def dot {n : Nat} (u v : Fin n → K) : K := sumFin n (fun i => mul (u i) (v i))

def vecMat {r : Nat} (v : Fin r → K) (M : Fin r → Fin r → K) : Fin r → K :=
  fun j => sumFin r (fun i => mul (v i) (M i j))

def matVec {r : Nat} (M : Fin r → Fin r → K) (v : Fin r → K) : Fin r → K :=
  fun i => sumFin r (fun j => mul (M i j) (v j))

theorem dot_vecMat {r : Nat} (v : Fin r → K) (M : Fin r → Fin r → K) (w : Fin r → K) :
    dot (vecMat v M) w = dot v (matVec M w) := by
  unfold dot vecMat matVec
  have h1 : sumFin r (fun j => mul (sumFin r (fun i => mul (v i) (M i j))) (w j)) =
      sumFin r (fun j => sumFin r (fun i => mul (mul (v i) (M i j)) (w j))) :=
    sumFin_ext r _ _ (fun j => sumFin_mul_right r _ (w j))
  have h2 : sumFin r (fun i => mul (v i) (sumFin r (fun j => mul (M i j) (w j)))) =
      sumFin r (fun i => sumFin r (fun j => mul (v i) (mul (M i j) (w j)))) :=
    sumFin_ext r _ _ (fun i => sumFin_mul_left r (v i) _)
  rw [h1, h2, sumFin_swap]
  exact sumFin_ext r _ _ (fun i => sumFin_ext r _ _ (fun j => mul_assoc _ _ _))

def skipFin {r : Nat} (p : Fin (r + 1)) (k : Fin r) : Fin (r + 1) :=
  if _ : k.val < p.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

theorem sumFin_split_pivot : ∀ {r : Nat} (p : Fin (r + 1)) (f : Fin (r + 1) → K),
    sumFin (r + 1) f = add (f p) (sumFin r (fun k => f (skipFin p k)))
  | 0, ⟨0, _⟩, _ => rfl
  | r + 1, ⟨0, _⟩, f => by
      simp only [sumFin]
      exact congrArg (add (f ⟨0, Nat.zero_lt_succ (r + 1)⟩))
        (sumFin_ext (r + 1) _ _ (fun k => congrArg f (Fin.ext (by
          have hnot : ¬ (k.val < 0) := Nat.not_lt_zero _
          simp [skipFin, hnot, Fin.succ]))))
  | r + 1, ⟨q + 1, hq⟩, f => by
      let p' : Fin (r + 1) := ⟨q, by omega⟩
      have ih := sumFin_split_pivot p' (fun i => f i.succ)
      change add (f ⟨0, by omega⟩) (sumFin (r + 1) (fun i => f i.succ)) =
             add (f ⟨q + 1, hq⟩) (add (f (skipFin ⟨q + 1, hq⟩ ⟨0, by omega⟩))
               (sumFin r (fun k => f (skipFin ⟨q + 1, hq⟩ k.succ))))
      rw [ih]
      have h0 : skipFin ⟨q + 1, hq⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        simp [skipFin]
      have hsucc : ∀ k : Fin r, skipFin ⟨q + 1, hq⟩ k.succ = (skipFin p' k).succ := by
        intro k
        by_cases hk : k.val < q
        · have hk1 : k.val + 1 < q + 1 := by omega
          apply Fin.ext
          simp [skipFin, p', Fin.succ, hk, hk1]
        · have hk1 : ¬ (k.val + 1 < q + 1) := by omega
          apply Fin.ext
          simp [skipFin, p', Fin.succ, hk, hk1]
      rw [h0, sumFin_ext r _ _ (fun k => congrArg f (hsucc k))]
      have hp_eq : p'.succ = ⟨q + 1, hq⟩ := Fin.ext rfl
      rw [hp_eq, ← add_assoc, add_comm (f ⟨0, _⟩) (f ⟨q + 1, hq⟩), add_assoc]

theorem exists_nz_of_sumFin_ne_zero : ∀ {r : Nat} (f : Fin r → K),
    sumFin r f ≠ zero → ∃ p : Fin r, f p ≠ zero
  | 0, _, h => False.elim (h rfl)
  | r + 1, f, h => by
      by_cases h0 : f ⟨0, Nat.zero_lt_succ r⟩ = zero
      · have hrest : sumFin r (fun i => f i.succ) ≠ zero := by
          intro hr
          apply h
          change add (f ⟨0, Nat.zero_lt_succ r⟩) (sumFin r (fun i => f i.succ)) = zero
          rw [h0, hr, zero_add]
        rcases exists_nz_of_sumFin_ne_zero (fun i => f i.succ) hrest with ⟨p, hp⟩
        exact ⟨p.succ, hp⟩
      · exact ⟨⟨0, Nat.zero_lt_succ r⟩, h0⟩

theorem triangular_mxm_dim_ge : ∀ (r m : Nat) (x y : Fin m → Fin r → K),
    (∀ i : Fin m, dot (x i) (y i) ≠ zero) →
    (∀ i j : Fin m, i.val < j.val → dot (x i) (y j) = zero) →
    m ≤ r
  | 0, 0, _, _, _, _ => Nat.le_refl 0
  | 0, m + 1, x, y, hdiag, _ => False.elim (hdiag ⟨0, Nat.zero_lt_succ m⟩ rfl)
  | r + 1, 0, _, _, _, _ => Nat.zero_le (r + 1)
  | r + 1, m + 1, x, y, hdiag, hupper => by
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      have hlast_nz : dot (x last) (y last) ≠ zero := hdiag last
      rcases exists_nz_of_sumFin_ne_zero _ hlast_nz with ⟨p, hp_prod⟩
      have hyp_nz : y last p ≠ zero := fun hy0 =>
        hp_prod (by rw [hy0, mul_zero])
      let invYp : K := inv (y last p)
      let emb (i : Fin m) : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let x' (i : Fin m) (k : Fin r) : K := x (emb i) (skipFin p k)
      let y' (j : Fin m) (k : Fin r) : K :=
        add (y (emb j) (skipFin p k))
          (neg (mul (mul (y (emb j) p) invYp) (y last (skipFin p k))))
      have hdot_eq : ∀ i j : Fin m, dot (x' i) (y' j) = dot (x (emb i)) (y (emb j)) := by
        intro i j
        have hzero_last : dot (x (emb i)) (y last) = zero :=
          hupper (emb i) last i.isLt
        unfold dot at hzero_last
        rw [sumFin_split_pivot p] at hzero_last
        let Si : K := sumFin r (fun k => mul (x (emb i) (skipFin p k)) (y last (skipFin p k)))
        have hSi : Si = neg (mul (x (emb i) p) (y last p)) := by
          have h1 : add Si (mul (x (emb i) p) (y last p)) = zero := by
            rw [add_comm]; exact hzero_last
          exact eq_neg_of_add_eq_zero h1
        let c : K := mul (y (emb j) p) invYp
        have hterm : ∀ k : Fin r,
            mul (x' i k) (y' j k) =
            add (mul (x (emb i) (skipFin p k)) (y (emb j) (skipFin p k)))
              (mul (neg c) (mul (x (emb i) (skipFin p k)) (y last (skipFin p k)))) := by
          intro k
          dsimp only [x', y', c]
          rw [left_distrib, mul_neg, neg_mul]
          congr 1
          rw [mul_comm (x (emb i) (skipFin p k)), mul_assoc, mul_comm (y last (skipFin p k))]
        unfold dot
        rw [sumFin_ext r _ _ hterm, sumFin_add, ← sumFin_mul_left]
        change add (sumFin r (fun k => mul (x (emb i) (skipFin p k)) (y (emb j) (skipFin p k))))
                   (mul (neg c) Si) = _
        have hcancel : mul (neg c) Si = mul (x (emb i) p) (y (emb j) p) := by
          rw [hSi, neg_mul, mul_neg, neg_neg]
          dsimp only [c]
          rw [mul_comm (mul (y (emb j) p) invYp), mul_assoc (x (emb i) p),
              mul_comm (y last p), mul_assoc (y (emb j) p),
              inv_mul_cancel hyp_nz, mul_one]
        rw [hcancel, add_comm]
        exact (sumFin_split_pivot p (fun k => mul (x (emb i) k) (y (emb j) k))).symm
      have hih : m ≤ r := triangular_mxm_dim_ge r m x' y'
        (fun i => by rw [hdot_eq i i]; exact hdiag (emb i))
        (fun i j hij => by rw [hdot_eq i j]; exact hupper (emb i) (emb j) hij)
      exact Nat.succ_le_succ hih

end FieldK

class OrderedFieldK (K : Type) extends FieldK K where
  le : K → K → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add : ∀ {a b c d}, le a b → le c d → le (FieldK.add a c) (FieldK.add b d)
  mul_nonneg : ∀ {a b}, le FieldK.zero a → le FieldK.zero b → le FieldK.zero (FieldK.mul a b)
  zero_le_one : le FieldK.zero FieldK.one

namespace OrderedFieldK

variable {K : Type} [OrderedFieldK K]

theorem add_nonneg {a b : K} (ha : le FieldK.zero a) (hb : le FieldK.zero b) :
    le FieldK.zero (FieldK.add a b) := by
  have h := add_le_add ha hb
  rwa [FieldK.zero_add] at h

theorem eq_zero_of_add_eq_zero_nonneg {a b : K}
    (ha : le FieldK.zero a) (hb : le FieldK.zero b) (hab : FieldK.add a b = FieldK.zero) :
    a = FieldK.zero ∧ b = FieldK.zero := by
  have hale : le a FieldK.zero := by
    have h := add_le_add (le_refl a) hb
    rwa [FieldK.add_zero, hab] at h
  have hble : le b FieldK.zero := by
    have h := add_le_add ha (le_refl b)
    rwa [FieldK.zero_add, hab] at h
  exact ⟨le_antisymm hale ha, le_antisymm hble hb⟩

theorem sumFin_nonneg : ∀ (n : Nat) (f : Fin n → K),
    (∀ i, le FieldK.zero (f i)) → le FieldK.zero (FieldK.sumFin n f)
  | 0, _, _ => le_refl FieldK.zero
  | n + 1, _, hf => add_nonneg (hf ⟨0, Nat.zero_lt_succ n⟩) (sumFin_nonneg n _ (fun i => hf i.succ))

theorem sumFin_eq_zero_nonneg : ∀ (n : Nat) (f : Fin n → K),
    (∀ i, le FieldK.zero (f i)) → FieldK.sumFin n f = FieldK.zero → ∀ i, f i = FieldK.zero
  | 0, _, _, _, i => False.elim (Nat.not_lt_zero _ i.isLt)
  | n + 1, f, hf, hsum, i => by
      have h0 := hf ⟨0, Nat.zero_lt_succ n⟩
      have hrest := sumFin_nonneg n (fun j => f j.succ) (fun j => hf j.succ)
      have ⟨hz0, hzrest⟩ := eq_zero_of_add_eq_zero_nonneg h0 hrest hsum
      cases i with
      | mk val hlt =>
        cases val with
        | zero => exact hz0
        | succ k => exact sumFin_eq_zero_nonneg n (fun j => f j.succ) (fun j => hf j.succ) hzrest ⟨k, by omega⟩

theorem sumFin_ne_zero_of_witness {n : Nat} {f : Fin n → K}
    (hf : ∀ i, le FieldK.zero (f i)) {j : Fin n} (hj : f j ≠ FieldK.zero) :
    FieldK.sumFin n f ≠ FieldK.zero := fun hsum =>
  hj (sumFin_eq_zero_nonneg n f hf hsum j)

def natCast (K : Type) [FieldK K] : Nat → K
  | 0 => FieldK.zero
  | n + 1 => FieldK.add (natCast K n) FieldK.one

def intCast (K : Type) [FieldK K] : Int → K
  | .ofNat n => natCast K n
  | .negSucc n => FieldK.neg (natCast K (n + 1))

theorem natCast_nonneg : ∀ n : Nat, le FieldK.zero (natCast K n)
  | 0 => le_refl FieldK.zero
  | n + 1 => add_nonneg (natCast_nonneg n) zero_le_one

theorem natCast_succ_ne_zero (n : Nat) : natCast K (n + 1) ≠ FieldK.zero := by
  intro h
  have ⟨_, h1⟩ := eq_zero_of_add_eq_zero_nonneg (natCast_nonneg n) zero_le_one h
  exact FieldK.zero_ne_one h1.symm

theorem intCast_ne_zero_of_ne_zero {z : Int} (hz : z ≠ 0) : intCast K z ≠ FieldK.zero := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hz rfl)
    | succ k => exact natCast_succ_ne_zero k
  | negSucc k =>
    intro h
    have h1 : natCast K (k + 1) = FieldK.zero := by
      have h2 := congrArg FieldK.neg h
      unfold intCast at h2
      rw [FieldK.neg_neg] at h2
      have hneg0 : FieldK.neg (FieldK.zero : K) = FieldK.zero :=
        (FieldK.eq_neg_of_add_eq_zero (FieldK.zero_add (FieldK.zero : K))).symm
      rwa [hneg0] at h2
    exact natCast_succ_ne_zero k h1

theorem intCast_add_one (z : Int) : intCast K (z + 1) = FieldK.add (intCast K z) FieldK.one := by
  cases z with
  | ofNat n => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change FieldK.zero = FieldK.add (FieldK.neg (FieldK.add FieldK.zero FieldK.one)) FieldK.one
      rw [FieldK.zero_add, FieldK.neg_add]
    | succ k' =>
      change FieldK.neg (natCast K (k' + 1)) =
             FieldK.add (FieldK.neg (FieldK.add (natCast K (k' + 1)) FieldK.one)) FieldK.one
      have hsum : FieldK.add (FieldK.add (FieldK.neg (FieldK.add (natCast K (k' + 1)) FieldK.one)) FieldK.one)
                             (natCast K (k' + 1)) = FieldK.zero := by
        rw [FieldK.add_assoc, FieldK.add_comm FieldK.one (natCast K (k' + 1)), FieldK.neg_add]
      exact (FieldK.eq_neg_of_add_eq_zero hsum).symm

theorem intCast_sub_one (z : Int) : intCast K (z - 1) = FieldK.add (intCast K z) (FieldK.neg FieldK.one) := by
  have h := intCast_add_one (K := K) (z - 1)
  have hsub : (z - 1) + 1 = z := by omega
  rw [hsub] at h
  have h2 := congrArg (fun x => FieldK.add x (FieldK.neg FieldK.one)) h
  dsimp only at h2
  rw [FieldK.add_assoc, FieldK.add_neg, FieldK.add_zero] at h2
  exact h2.symm

end OrderedFieldK

structure LinearRep (K : Type) [FieldK K] (r : Nat) where
  alpha : Fin r → K
  mat : SignedLetter → Fin r → Fin r → K
  omega : Fin r → K

def fwdVec {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) : Word → (Fin r → K)
  | [] => rep.alpha
  | a :: rest => fwdVec { rep with alpha := FieldK.vecMat rep.alpha (rep.mat a) } rest

def bwdVec {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) : Word → (Fin r → K)
  | [] => rep.omega
  | a :: rest => FieldK.matVec (rep.mat a) (bwdVec rep rest)

def evalRep {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (w : Word) : K :=
  FieldK.dot (fwdVec rep w) rep.omega

theorem fwdVec_append {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (u v : Word) :
    fwdVec rep (u ++ v) = fwdVec { rep with alpha := fwdVec rep u } v := by
  induction u generalizing rep with
  | nil => rfl
  | cons a rest ih => exact ih { rep with alpha := FieldK.vecMat rep.alpha (rep.mat a) }

theorem evalRep_split {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (u v : Word) :
    evalRep rep (u ++ v) = FieldK.dot (fwdVec rep u) (bwdVec rep v) := by
  unfold evalRep
  rw [fwdVec_append]
  have haux : ∀ (w : Word) (vec : Fin r → K),
      FieldK.dot (fwdVec { rep with alpha := vec } w) rep.omega =
      FieldK.dot vec (bwdVec rep w) := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro vec
      change FieldK.dot (fwdVec { rep with alpha := FieldK.vecMat vec (rep.mat a) } rest) rep.omega = _
      rw [ih, bwdVec, FieldK.dot_vecMat]
  exact haux v (fwdVec rep u)

structure NonNegLinearRep (K : Type) [OrderedFieldK K] (r : Nat) where
  rep : LinearRep K r
  alpha_nonneg : ∀ i, OrderedFieldK.le FieldK.zero (rep.alpha i)
  mat_nonneg : ∀ a i j, OrderedFieldK.le FieldK.zero (rep.mat a i j)
  omega_nonneg : ∀ i, OrderedFieldK.le FieldK.zero (rep.omega i)

theorem fwdVec_nonneg {K : Type} [OrderedFieldK K] {r : Nat} (nn : NonNegLinearRep K r) :
    ∀ (w : Word) (i : Fin r), OrderedFieldK.le FieldK.zero (fwdVec nn.rep w i) := by
  have haux : ∀ (w : Word) (vec : Fin r → K),
      (∀ i, OrderedFieldK.le FieldK.zero (vec i)) →
      ∀ i, OrderedFieldK.le FieldK.zero (fwdVec { nn.rep with alpha := vec } w i) := by
    intro w
    induction w with
    | nil => intro vec hv i; exact hv i
    | cons a rest ih =>
      intro vec hv i
      apply ih (FieldK.vecMat vec (nn.rep.mat a))
      intro j
      exact OrderedFieldK.sumFin_nonneg r _ (fun k => OrderedFieldK.mul_nonneg (hv k) (nn.mat_nonneg a k j))
  intro w i
  exact haux w nn.rep.alpha nn.alpha_nonneg i

theorem bwdVec_nonneg {K : Type} [OrderedFieldK K] {r : Nat} (nn : NonNegLinearRep K r) :
    ∀ (w : Word) (i : Fin r), OrderedFieldK.le FieldK.zero (bwdVec nn.rep w i) := by
  intro w
  induction w with
  | nil => exact nn.omega_nonneg
  | cons a rest ih =>
    intro i
    exact OrderedFieldK.sumFin_nonneg r _ (fun j => OrderedFieldK.mul_nonneg (nn.mat_nonneg a i j) (ih j))

structure PromiseSafeNFA (r : Nat) where
  init : Fin r → Prop
  accept : Fin r → Prop
  trans : Fin r → SignedLetter → Fin r → Prop

def nfaRun {r : Nat} (A : PromiseSafeNFA r) : Fin r → Word → Fin r → Prop
  | q, [], q' => q = q'
  | q, a :: rest, q' => ∃ q1, A.trans q a q1 ∧ nfaRun A q1 rest q'

def nfaAccepts {r : Nat} (A : PromiseSafeNFA r) (w : Word) : Prop :=
  ∃ q0 qf, A.init q0 ∧ nfaRun A q0 w qf ∧ A.accept qf

def SignedPromiseCertifies {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (W_pos B_neg : Word → Prop) : Prop :=
  (∀ w, W_pos w → evalRep rep w ≠ FieldK.zero) ∧
  (∀ w, B_neg w → evalRep rep w = FieldK.zero)

def NonNegPromiseCertifies {K : Type} [OrderedFieldK K] {r : Nat}
    (nn : NonNegLinearRep K r) (W_pos B_neg : Word → Prop) : Prop :=
  SignedPromiseCertifies nn.rep W_pos B_neg

def NFAPromiseCertifies {r : Nat}
    (A : PromiseSafeNFA r) (W_pos B_neg : Word → Prop) : Prop :=
  (∀ w, W_pos w → nfaAccepts A w) ∧
  (∀ w, B_neg w → ¬ nfaAccepts A w)

theorem nfaRun_append {r : Nat} (A : PromiseSafeNFA r) (q0 qf : Fin r) (u v : Word) :
    nfaRun A q0 (u ++ v) qf ↔ ∃ qm, nfaRun A q0 u qm ∧ nfaRun A qm v qf := by
  induction u generalizing q0 with
  | nil =>
    constructor
    · intro h; exact ⟨q0, rfl, h⟩
    · rintro ⟨qm, rfl, h⟩; exact h
  | cons a rest ih =>
    constructor
    · rintro ⟨q1, ht, hr⟩
      rcases (ih q1).mp hr with ⟨qm, hr1, hr2⟩
      exact ⟨qm, ⟨q1, ht, hr1⟩, hr2⟩
    · rintro ⟨qm, ⟨q1, ht, hr1⟩, hr2⟩
      exact ⟨q1, ht, (ih q1).mpr ⟨qm, hr1, hr2⟩⟩

section NFAToNonNeg
open Classical

noncomputable def nfaToNonNeg (K : Type) [OrderedFieldK K] {r : Nat} (A : PromiseSafeNFA r) :
    NonNegLinearRep K r where
  rep := {
    alpha := fun q => if A.init q then FieldK.one else FieldK.zero
    mat := fun a q1 q2 => if A.trans q1 a q2 then FieldK.one else FieldK.zero
    omega := fun q => if A.accept q then FieldK.one else FieldK.zero
  }
  alpha_nonneg := fun q => by by_cases h : A.init q <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]
  mat_nonneg := fun a q1 q2 => by by_cases h : A.trans q1 a q2 <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]
  omega_nonneg := fun q => by by_cases h : A.accept q <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]

theorem theorem_nfa_compiles_to_nonneg (K : Type) [OrderedFieldK K] {r : Nat}
    (A : PromiseSafeNFA r) (W_pos B_neg : Word → Prop)
    (hcert : NFAPromiseCertifies A W_pos B_neg) :
    NonNegPromiseCertifies (nfaToNonNeg K A) W_pos B_neg := by
  let nn := nfaToNonNeg K A
  have hbwd_iff : ∀ (w : Word) (q : Fin r),
      bwdVec nn.rep w q ≠ FieldK.zero ↔ ∃ qf, nfaRun A q w qf ∧ A.accept qf := by
    intro w
    induction w with
    | nil =>
      intro q
      change (if A.accept q then (FieldK.one : K) else FieldK.zero) ≠ FieldK.zero ↔ ∃ qf, q = qf ∧ A.accept qf
      by_cases h : A.accept q
      · simp [h, FieldK.zero_ne_one.symm]
      · simp [h]
    | cons a rest ih =>
      intro q
      change FieldK.sumFin r (fun q1 => FieldK.mul (nn.rep.mat a q q1) (bwdVec nn.rep rest q1)) ≠ FieldK.zero ↔
             ∃ qf, (∃ q1, A.trans q a q1 ∧ nfaRun A q1 rest qf) ∧ A.accept qf
      have hnn_terms : ∀ q1, OrderedFieldK.le FieldK.zero (FieldK.mul (nn.rep.mat a q q1) (bwdVec nn.rep rest q1)) :=
        fun q1 => OrderedFieldK.mul_nonneg (nn.mat_nonneg a q q1) (bwdVec_nonneg nn rest q1)
      constructor
      · intro hnz
        rcases FieldK.exists_nz_of_sumFin_ne_zero _ hnz with ⟨q1, hq1⟩
        have ht : A.trans q a q1 := by
          by_cases h : A.trans q a q1
          · exact h
          · exfalso
            apply hq1
            change FieldK.mul (if A.trans q a q1 then FieldK.one else FieldK.zero) _ = FieldK.zero
            rw [if_neg h, FieldK.zero_mul]
        have hb1 : bwdVec nn.rep rest q1 ≠ FieldK.zero := fun hb0 => hq1 (by rw [hb0, FieldK.mul_zero])
        rcases (ih q1).mp hb1 with ⟨qf, hrun, hacc⟩
        exact ⟨qf, ⟨q1, ht, hrun⟩, hacc⟩
      · rintro ⟨qf, ⟨q1, ht, hrun⟩, hacc⟩
        have hb1 : bwdVec nn.rep rest q1 ≠ FieldK.zero := (ih q1).mpr ⟨qf, hrun, hacc⟩
        have hterm_nz : FieldK.mul (nn.rep.mat a q q1) (bwdVec nn.rep rest q1) ≠ FieldK.zero := by
          change FieldK.mul (if A.trans q a q1 then FieldK.one else FieldK.zero) (bwdVec nn.rep rest q1) ≠ FieldK.zero
          rw [if_pos ht, FieldK.one_mul]
          exact hb1
        exact OrderedFieldK.sumFin_ne_zero_of_witness hnn_terms hterm_nz
  have heval_iff : ∀ w : Word, evalRep nn.rep w ≠ FieldK.zero ↔ nfaAccepts A w := by
    intro w
    have hsplit := evalRep_split nn.rep [] w
    simp only [List.nil_append, fwdVec] at hsplit
    rw [hsplit]
    unfold FieldK.dot nfaAccepts
    have hnn_terms : ∀ q0, OrderedFieldK.le FieldK.zero (FieldK.mul (nn.rep.alpha q0) (bwdVec nn.rep w q0)) :=
      fun q0 => OrderedFieldK.mul_nonneg (nn.alpha_nonneg q0) (bwdVec_nonneg nn w q0)
    constructor
    · intro hnz
      rcases FieldK.exists_nz_of_sumFin_ne_zero _ hnz with ⟨q0, hq0⟩
      have hi : A.init q0 := by
        by_cases h : A.init q0
        · exact h
        · exfalso
          apply hq0
          change FieldK.mul (if A.init q0 then FieldK.one else FieldK.zero) _ = FieldK.zero
          rw [if_neg h, FieldK.zero_mul]
      have hb0 : bwdVec nn.rep w q0 ≠ FieldK.zero := fun hb => hq0 (by rw [hb, FieldK.mul_zero])
      rcases (hbwd_iff w q0).mp hb0 with ⟨qf, hrun, hacc⟩
      exact ⟨q0, qf, hi, hrun, hacc⟩
    · rintro ⟨q0, qf, hi, hrun, hacc⟩
      have hb0 : bwdVec nn.rep w q0 ≠ FieldK.zero := (hbwd_iff w q0).mpr ⟨qf, hrun, hacc⟩
      have hterm_nz : FieldK.mul (nn.rep.alpha q0) (bwdVec nn.rep w q0) ≠ FieldK.zero := by
        change FieldK.mul (if A.init q0 then FieldK.one else FieldK.zero) (bwdVec nn.rep w q0) ≠ FieldK.zero
        rw [if_pos hi, FieldK.one_mul]
        exact hb0
      exact OrderedFieldK.sumFin_ne_zero_of_witness hnn_terms hterm_nz
  constructor
  · intro w hw; exact (heval_iff w).mpr (hcert.1 w hw)
  · intro w hw
    by_cases hz : evalRep nn.rep w = FieldK.zero
    · exact hz
    · exact False.elim (hcert.2 w hw ((heval_iff w).mp hz))

end NFAToNonNeg

-- ============================================================================
-- SECTION 2A (NEW IN 53E): UNIVERSAL `r_+ = r_NFA` SUPPORT EQUIVALENCE OVER EVERY `[OrderedFieldK K]`
-- ============================================================================

def nonNegToNFA {K : Type} [OrderedFieldK K] {r : Nat} (nn : NonNegLinearRep K r) :
    PromiseSafeNFA r where
  init := fun q => nn.rep.alpha q ≠ FieldK.zero
  accept := fun q => nn.rep.omega q ≠ FieldK.zero
  trans := fun q1 a q2 => nn.rep.mat a q1 q2 ≠ FieldK.zero

theorem theorem_nonneg_support_to_nfa (K : Type) [OrderedFieldK K] {r : Nat}
    (nn : NonNegLinearRep K r) (W_pos B_neg : Word → Prop)
    (hcert : NonNegPromiseCertifies nn W_pos B_neg) :
    NFAPromiseCertifies (nonNegToNFA nn) W_pos B_neg := by
  let A := nonNegToNFA nn
  have hbwd_iff : ∀ (w : Word) (q : Fin r),
      bwdVec nn.rep w q ≠ FieldK.zero ↔ ∃ qf, nfaRun A q w qf ∧ A.accept qf := by
    intro w
    induction w with
    | nil =>
      intro q
      constructor
      · intro h; exact ⟨q, rfl, h⟩
      · rintro ⟨qf, rfl, h⟩; exact h
    | cons a rest ih =>
      intro q
      change FieldK.sumFin r (fun q1 => FieldK.mul (nn.rep.mat a q q1) (bwdVec nn.rep rest q1)) ≠ FieldK.zero ↔
             ∃ qf, (∃ q1, nn.rep.mat a q q1 ≠ FieldK.zero ∧ nfaRun A q1 rest qf) ∧ A.accept qf
      have hnn_terms : ∀ q1, OrderedFieldK.le FieldK.zero (FieldK.mul (nn.rep.mat a q q1) (bwdVec nn.rep rest q1)) :=
        fun q1 => OrderedFieldK.mul_nonneg (nn.mat_nonneg a q q1) (bwdVec_nonneg nn rest q1)
      constructor
      · intro hnz
        rcases FieldK.exists_nz_of_sumFin_ne_zero _ hnz with ⟨q1, hq1⟩
        have ht : nn.rep.mat a q q1 ≠ FieldK.zero := fun h0 => hq1 (by rw [h0, FieldK.zero_mul])
        have hb1 : bwdVec nn.rep rest q1 ≠ FieldK.zero := fun h0 => hq1 (by rw [h0, FieldK.mul_zero])
        rcases (ih q1).mp hb1 with ⟨qf, hrun, hacc⟩
        exact ⟨qf, ⟨q1, ht, hrun⟩, hacc⟩
      · rintro ⟨qf, ⟨q1, ht, hrun⟩, hacc⟩
        have hb1 : bwdVec nn.rep rest q1 ≠ FieldK.zero := (ih q1).mpr ⟨qf, hrun, hacc⟩
        exact OrderedFieldK.sumFin_ne_zero_of_witness hnn_terms (FieldK.mul_ne_zero ht hb1)
  have heval_iff : ∀ w : Word, evalRep nn.rep w ≠ FieldK.zero ↔ nfaAccepts A w := by
    intro w
    have hsplit := evalRep_split nn.rep [] w
    simp only [List.nil_append, fwdVec] at hsplit
    rw [hsplit]
    unfold FieldK.dot nfaAccepts
    have hnn_terms : ∀ q0, OrderedFieldK.le FieldK.zero (FieldK.mul (nn.rep.alpha q0) (bwdVec nn.rep w q0)) :=
      fun q0 => OrderedFieldK.mul_nonneg (nn.alpha_nonneg q0) (bwdVec_nonneg nn w q0)
    constructor
    · intro hnz
      rcases FieldK.exists_nz_of_sumFin_ne_zero _ hnz with ⟨q0, hq0⟩
      have hi : nn.rep.alpha q0 ≠ FieldK.zero := fun h0 => hq0 (by rw [h0, FieldK.zero_mul])
      have hb0 : bwdVec nn.rep w q0 ≠ FieldK.zero := fun h0 => hq0 (by rw [h0, FieldK.mul_zero])
      rcases (hbwd_iff w q0).mp hb0 with ⟨qf, hrun, hacc⟩
      exact ⟨q0, qf, hi, hrun, hacc⟩
    · rintro ⟨q0, qf, hi, hrun, hacc⟩
      have hb0 : bwdVec nn.rep w q0 ≠ FieldK.zero := (hbwd_iff w q0).mpr ⟨qf, hrun, hacc⟩
      exact OrderedFieldK.sumFin_ne_zero_of_witness hnn_terms (FieldK.mul_ne_zero hi hb0)
  constructor
  · intro w hw; exact (heval_iff w).mp (hcert.1 w hw)
  · intro w hw hacc; exact ((heval_iff w).mpr hacc) (hcert.2 w hw)

/-- `[机证]` UNIVERSAL `r_+ = r_NFA` EQUIVALENCE OVER EVERY `[OrderedFieldK K]`:
    An `r`-dimensional nonnegative linear representation certifies `(W_pos, B_neg)`
    IF AND ONLY IF an `r`-state `PromiseSafeNFA` certifies `(W_pos, B_neg)`! -/
theorem theorem_nonneg_iff_nfa (K : Type) [OrderedFieldK K] (r : Nat) (W_pos B_neg : Word → Prop) :
    (∃ nn : NonNegLinearRep K r, NonNegPromiseCertifies nn W_pos B_neg) ↔
    (∃ A : PromiseSafeNFA r, NFAPromiseCertifies A W_pos B_neg) :=
  ⟨fun ⟨nn, h⟩ => ⟨nonNegToNFA nn, theorem_nonneg_support_to_nfa K nn W_pos B_neg h⟩,
   fun ⟨A, h⟩ => ⟨nfaToNonNeg K A, theorem_nfa_compiles_to_nonneg K A W_pos B_neg h⟩⟩

theorem fin_inj_le : ∀ {r m : Nat} (f : Fin m → Fin r), (∀ i j, f i = f j → i = j) → m ≤ r
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, m + 1, f, _ => False.elim (Nat.not_lt_zero _ (f ⟨0, Nat.zero_lt_succ m⟩).isLt)
  | r + 1, 0, _, _ => Nat.zero_le (r + 1)
  | r + 1, m + 1, f, hinj => by
      let p : Fin (r + 1) := f ⟨m, Nat.lt_succ_self m⟩
      let g (i : Fin m) : Fin r :=
        let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hy : y.val < p.val then ⟨y.val, by omega⟩ else ⟨y.val - 1, by
          have hne : y ≠ p := fun heq => by
            have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ heq
            have : i.val = m := congrArg Fin.val this
            omega
          have hvalne : y.val ≠ p.val := fun h => hne (Fin.ext h)
          omega⟩
      have hginj : ∀ i j : Fin m, g i = g j → i = j := by
        intro i j hij
        let yi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let yj := f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        have hnei : yi.val ≠ p.val := fun h => by
          have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ (Fin.ext h)
          have : i.val = m := congrArg Fin.val this; omega
        have hnej : yj.val ≠ p.val := fun h => by
          have := hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ (Fin.ext h)
          have : j.val = m := congrArg Fin.val this; omega
        have hval : (g i).val = (g j).val := congrArg Fin.val hij
        have hy_eq : yi = yj := by
          apply Fin.ext
          dsimp only [g] at hval
          by_cases h1 : yi.val < p.val <;> by_cases h2 : yj.val < p.val <;> simp [yi, yj, h1, h2] at hval <;> omega
        have hEq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hy_eq
        have hval2 : i.val = j.val := congrArg (@Fin.val (m + 1)) hEq
        exact Fin.ext hval2
      exact Nat.succ_le_succ (fin_inj_le g hginj)

theorem theorem_triangular_Km_rank_ge_m (K : Type) [FieldK K] (m : Nat)
    (W_pos B_neg : Word → Prop) (u v : Fin m → Word)
    (hdiag : ∀ i : Fin m, W_pos (u i ++ v i))
    (hupper : ∀ i j : Fin m, i.val < j.val → B_neg (u i ++ v j)) :
    (∀ r : Nat, r < m → ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_pos B_neg) ∧
    (∀ r : Nat, r < m → ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_pos B_neg) := by
  constructor
  · intro r hrm rep ⟨hpos, hneg⟩
    have hle : m ≤ r := FieldK.triangular_mxm_dim_ge r m
      (fun i => fwdVec rep (u i)) (fun j => bwdVec rep (v j))
      (fun i => by rw [← evalRep_split]; exact hpos _ (hdiag i))
      (fun i j hij => by rw [← evalRep_split]; exact hneg _ (hupper i j hij))
    omega
  · intro r hrm A ⟨hpos, hneg⟩
    have hex : ∀ i : Fin m, ∃ q : Fin r,
        (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) q) ∧ (∃ qf, nfaRun A q (v i) qf ∧ A.accept qf) := by
      intro i
      rcases hpos _ (hdiag i) with ⟨q0, qf, hi, hr, ha⟩
      rcases (nfaRun_append A q0 qf (u i) (v i)).mp hr with ⟨qm, hru, hrv⟩
      exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
    let q : Fin m → Fin r := fun i => Classical.choose (hex i)
    have hq_spec : ∀ i : Fin m,
        (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) (q i)) ∧ (∃ qf, nfaRun A (q i) (v i) qf ∧ A.accept qf) :=
      fun i => Classical.choose_spec (hex i)
    have hinj : ∀ i j : Fin m, q i = q j → i = j := by
      intro i j heq
      by_cases hlt : i.val < j.val
      · exfalso
        rcases (hq_spec i).1 with ⟨s0, hs0, hru⟩
        rcases (hq_spec j).2 with ⟨sf, hrv, hsf⟩
        rw [← heq] at hrv
        exact hneg _ (hupper i j hlt) ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u i) (v j)).mpr ⟨q i, hru, hrv⟩, hsf⟩
      · by_cases hgt : j.val < i.val
        · exfalso
          rcases (hq_spec j).1 with ⟨s0, hs0, hru⟩
          rcases (hq_spec i).2 with ⟨sf, hrv, hsf⟩
          rw [heq] at hrv
          exact hneg _ (hupper j i hgt) ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u j) (v i)).mpr ⟨q j, hru, hrv⟩, hsf⟩
        · exact Fin.ext (by omega)
    have hle : m ≤ r := fin_inj_le q hinj
    omega

theorem theorem_c5_nonneg_and_nfa_ge_3 (K : Type) [OrderedFieldK K]
    (W_pos B_neg : Word → Prop) (u v : Fin 5 → Word)
    (hdiag : ∀ i : Fin 5, W_pos (u i ++ v i))
    (h01 : B_neg (u 0 ++ v 1) ∨ B_neg (u 1 ++ v 0))
    (h12 : B_neg (u 1 ++ v 2) ∨ B_neg (u 2 ++ v 1))
    (h23 : B_neg (u 2 ++ v 3) ∨ B_neg (u 3 ++ v 2))
    (h34 : B_neg (u 3 ++ v 4) ∨ B_neg (u 4 ++ v 3))
    (h40 : B_neg (u 4 ++ v 0) ∨ B_neg (u 0 ++ v 4)) :
    (∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W_pos B_neg) ∧
    (∀ A : PromiseSafeNFA 2, ¬ NFAPromiseCertifies A W_pos B_neg) := by
  have hnn : ∀ nn : NonNegLinearRep K 2, ¬ NonNegPromiseCertifies nn W_pos B_neg := by
    intro nn ⟨hpos, hneg⟩
    have hex : ∀ i : Fin 5, ∃ c : Fin 2,
        fwdVec nn.rep (u i) c ≠ FieldK.zero ∧ bwdVec nn.rep (v i) c ≠ FieldK.zero := by
      intro i
      have hnz : FieldK.dot (fwdVec nn.rep (u i)) (bwdVec nn.rep (v i)) ≠ FieldK.zero := by
        rw [← evalRep_split]; exact hpos _ (hdiag i)
      rcases FieldK.exists_nz_of_sumFin_ne_zero _ hnz with ⟨c, hc⟩
      exact ⟨c, fun h0 => hc (by rw [h0, FieldK.zero_mul]), fun h0 => hc (by rw [h0, FieldK.mul_zero])⟩
    let col : Fin 5 → Fin 2 := fun i => Classical.choose (hex i)
    have hspec : ∀ i : Fin 5, fwdVec nn.rep (u i) (col i) ≠ FieldK.zero ∧ bwdVec nn.rep (v i) (col i) ≠ FieldK.zero :=
      fun i => Classical.choose_spec (hex i)
    have hneq_dir : ∀ {i j : Fin 5}, B_neg (u i ++ v j) → col i ≠ col j := by
      intro i j hb heq
      have hdot : FieldK.dot (fwdVec nn.rep (u i)) (bwdVec nn.rep (v j)) = FieldK.zero := by
        rw [← evalRep_split]; exact hneg _ hb
      have hterm0 := OrderedFieldK.sumFin_eq_zero_nonneg 2
        (fun c => FieldK.mul (fwdVec nn.rep (u i) c) (bwdVec nn.rep (v j) c))
        (fun c => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn (u i) c) (bwdVec_nonneg nn (v j) c))
        hdot (col i)
      have hmul_nz : FieldK.mul (fwdVec nn.rep (u i) (col i)) (bwdVec nn.rep (v j) (col i)) ≠ FieldK.zero := by
        rw [heq]
        exact FieldK.mul_ne_zero (by rw [← heq]; exact (hspec i).1) (hspec j).2
      exact hmul_nz hterm0
    have hneq : ∀ {i j : Fin 5}, (B_neg (u i ++ v j) ∨ B_neg (u j ++ v i)) → (col i).val ≠ (col j).val := by
      intro i j h heq
      rcases h with h1 | h2
      · exact hneq_dir h1 (Fin.ext heq)
      · exact hneq_dir h2 (Fin.ext heq.symm)
    have n01 := hneq h01
    have n12 := hneq h12
    have n23 := hneq h23
    have n34 := hneq h34
    have n40 := hneq h40
    have b0 := (col 0).isLt; have b1 := (col 1).isLt; have b2 := (col 2).isLt
    have b3 := (col 3).isLt; have b4 := (col 4).isLt
    omega
  refine ⟨hnn, fun A hA => hnn (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W_pos B_neg hA)⟩

def checkAllFin : ∀ (n : Nat), (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => if f ⟨0, Nat.zero_lt_succ n⟩ then checkAllFin n (fun i => f i.succ) else false

theorem checkAllFin_true : ∀ {n : Nat} {f : Fin n → Bool}, checkAllFin n f = true → ∀ i : Fin n, f i = true
  | 0, _, _, i => False.elim (Nat.not_lt_zero _ i.isLt)
  | n + 1, f, h, i => by
      unfold checkAllFin at h
      cases h0 : f ⟨0, Nat.zero_lt_succ n⟩
      · rw [h0] at h; simp at h
      · rw [h0] at h; simp only [ite_true] at h
        cases i with
        | mk val hlt =>
          cases val with
          | zero => exact h0
          | succ k => exact checkAllFin_true (n := n) (f := fun j => f j.succ) h ⟨k, by omega⟩

def checkTriangularKm (m : Nat) (u v : Fin m → Word) : Bool :=
  checkAllFin m (fun i =>
    validWordBool (u i ++ v i) && isInPdBool (u i ++ v i) &&
    checkAllFin m (fun j =>
      if i.val < j.val then validWordBool (u i ++ v j) && isNotInPdBool (u i ++ v j)
      else true))

def WposTri {m : Nat} (u v : Fin m → Word) (w : Word) : Prop :=
  ∃ i : Fin m, w = u i ++ v i

def BnegTri {m : Nat} (u v : Fin m → Word) (w : Word) : Prop :=
  ∃ i j : Fin m, i.val < j.val ∧ w = u i ++ v j

theorem certify_triangular_Km (K : Type) [OrderedFieldK K] {m : Nat} (u v : Fin m → Word)
    (hcheck : checkTriangularKm m u v = true) :
    (∀ w, WposTri u v w → ValidWord w ∧ inPd w) ∧
    (∀ w, BnegTri u v w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < m, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep (WposTri u v) (BnegTri u v)) ∧
    (∀ r < m, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn (WposTri u v) (BnegTri u v)) ∧
    (∀ r < m, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A (WposTri u v) (BnegTri u v)) := by
  have hrow := checkAllFin_true hcheck
  have htri := theorem_triangular_Km_rank_ge_m K m (WposTri u v) (BnegTri u v) u v
    (fun i => ⟨i, rfl⟩) (fun i j hij => ⟨i, j, hij, rfl⟩)
  refine ⟨?_, ?_, htri.1, fun r hr nn hnn => htri.1 r hr nn.rep hnn, htri.2⟩
  · rintro w ⟨i, rfl⟩
    have hi := hrow i
    simp only [Bool.and_eq_true] at hi
    exact ⟨validWord_of_bool hi.1.1, inPd_of_isInPdBool hi.1.2⟩
  · rintro w ⟨i, j, hij, rfl⟩
    have hi := hrow i
    simp only [Bool.and_eq_true] at hi
    have hij_b := checkAllFin_true hi.2 j
    simp only [hij, ite_true, Bool.and_eq_true] at hij_b
    exact ⟨validWord_of_bool hij_b.1, not_inPd_of_isNotInPdBool hij_b.2⟩


inductive UTerm where
  | var (idx : Nat)
  | lam (body : UTerm)
  | app (fn arg : UTerm)
  deriving DecidableEq, Repr

def UTerm.isClosed : UTerm → Nat → Bool
  | .var i, d => Nat.blt i d
  | .lam b, d => b.isClosed (d + 1)
  | .app f a, d => match f.isClosed d with | true => a.isClosed d | false => false

def utChurch2 : UTerm :=
  .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))

def utDriverR : Nat → UTerm
  | 0 => .lam (.var 0)
  | n + 1 =>
      let rec go : Nat → UTerm
        | 0 => .var 0
        | k + 1 => .app (.var 0) (go k)
      .lam (go (n + 1))

def utB3 : UTerm :=
  .lam (.lam (.lam
    (.app (.app utChurch2
      (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.var 0))))
                  (.app (.var 1) (.var 0)))))
      (.var 0))))

/-- Universal Graph-Coloring Lower Bound for Non-Negative Promise Rank (`r_+ >= chi(E)`):
    If `n` positive words `u i ++ v i` have conflict edges `E i j -> B_neg (u i ++ v j)`,
    then any `NonNegLinearRep K r` certifying `(W_pos, B_neg)` induces a proper `r`-coloring! -/
theorem theorem_nonneg_promise_ge_chromatic (K : Type) [OrderedFieldK K]
    {r n : Nat} (nn : NonNegLinearRep K r)
    (W_pos B_neg : Word → Prop)
    (u v : Fin n → Word) (E : Fin n → Fin n → Prop)
    (hcert : NonNegPromiseCertifies nn W_pos B_neg)
    (hdiag : ∀ i, W_pos (u i ++ v i))
    (hedge : ∀ i j, E i j → B_neg (u i ++ v j)) :
    ∃ c : Fin n → Fin r, ∀ i j, E i j → c i ≠ c j := by
  have hex : ∀ i : Fin n, ∃ q : Fin r,
      fwdVec nn.rep (u i) q ≠ FieldK.zero ∧ bwdVec nn.rep (v i) q ≠ FieldK.zero := by
    intro i
    have hnz : FieldK.dot (fwdVec nn.rep (u i)) (bwdVec nn.rep (v i)) ≠ FieldK.zero := by
      rw [← evalRep_split]; exact hcert.1 _ (hdiag i)
    rcases FieldK.exists_nz_of_sumFin_ne_zero _ hnz with ⟨q, hq⟩
    exact ⟨q, fun h0 => hq (by rw [h0, FieldK.zero_mul]), fun h0 => hq (by rw [h0, FieldK.mul_zero])⟩
  let c : Fin n → Fin r := fun i => Classical.choose (hex i)
  have hc : ∀ i : Fin n, fwdVec nn.rep (u i) (c i) ≠ FieldK.zero ∧ bwdVec nn.rep (v i) (c i) ≠ FieldK.zero :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨c, ?_⟩
  intro i j hij heq
  have hzero : FieldK.dot (fwdVec nn.rep (u i)) (bwdVec nn.rep (v j)) = FieldK.zero := by
    rw [← evalRep_split]; exact hcert.2 _ (hedge i j hij)
  have hterm0 := OrderedFieldK.sumFin_eq_zero_nonneg r
    (fun q => FieldK.mul (fwdVec nn.rep (u i) q) (bwdVec nn.rep (v j) q))
    (fun q => OrderedFieldK.mul_nonneg (fwdVec_nonneg nn (u i) q) (bwdVec_nonneg nn (v j) q))
    hzero (c i)
  have hmul_nz : FieldK.mul (fwdVec nn.rep (u i) (c i)) (bwdVec nn.rep (v j) (c i)) ≠ FieldK.zero := by
    rw [heq]
    exact FieldK.mul_ne_zero (by rw [← heq]; exact (hc i).1) (hc j).2
  exact hmul_nz hterm0

-- ============================================================================
-- SECTION 3: EXACT RING-HOMOMORPHISM LEMMAS FOR `intCast` & STRICT KERNEL EVAL
-- ============================================================================

namespace OrderedFieldK

variable {K : Type} [OrderedFieldK K]

theorem intCast_zero : intCast K (Int.ofNat 0) = FieldK.zero := rfl

theorem intCast_one : intCast K (Int.ofNat 1) = FieldK.one := FieldK.zero_add FieldK.one

theorem intCast_add_nat (a : Int) (n : Nat) :
    intCast K (Int.add a (Int.ofNat n)) = FieldK.add (intCast K a) (natCast K n) := by
  induction n with
  | zero =>
    have h0 : Int.add a (Int.ofNat 0) = a := Int.add_zero a
    rw [h0]
    exact (FieldK.add_zero _).symm
  | succ m ih =>
    have h1 : Int.add a (Int.ofNat (m + 1)) = Int.add a (Int.ofNat m) + 1 := by
      change a + ((m + 1 : Nat) : Int) = (a + (m : Int)) + 1; omega
    rw [h1, intCast_add_one, ih]
    exact FieldK.add_assoc _ _ _

theorem intCast_neg (a : Int) : intCast K (Int.neg a) = FieldK.neg (intCast K a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      change FieldK.zero = FieldK.neg FieldK.zero
      exact FieldK.eq_neg_of_add_eq_zero (FieldK.zero_add FieldK.zero)
    | succ k => rfl
  | negSucc k =>
    change natCast K (k + 1) = FieldK.neg (FieldK.neg (natCast K (k + 1)))
    exact (FieldK.neg_neg _).symm

theorem intCast_add (a b : Int) :
    intCast K (Int.add a b) = FieldK.add (intCast K a) (intCast K b) := by
  cases b with
  | ofNat n => exact intCast_add_nat a n
  | negSucc n =>
    have hsum : FieldK.add (intCast K (Int.add a (Int.negSucc n))) (natCast K (n + 1)) = intCast K a := by
      rw [← intCast_add_nat]
      have heq : Int.add (Int.add a (Int.negSucc n)) (Int.ofNat (n + 1)) = a := by
        change (a + Int.negSucc n) + ((n + 1 : Nat) : Int) = a; omega
      rw [heq]
    have h2 := congrArg (fun x => FieldK.add x (FieldK.neg (natCast K (n + 1)))) hsum
    dsimp only at h2
    rw [FieldK.add_assoc, FieldK.add_neg, FieldK.add_zero] at h2
    exact h2

theorem intCast_mul_nat (a : Int) (n : Nat) :
    intCast K (Int.mul a (Int.ofNat n)) = FieldK.mul (intCast K a) (natCast K n) := by
  induction n with
  | zero =>
    have h0 : Int.mul a (Int.ofNat 0) = Int.ofNat 0 := Int.mul_zero a
    rw [h0]
    exact (FieldK.mul_zero _).symm
  | succ m ih =>
    have h1 : Int.mul a (Int.ofNat (m + 1)) = Int.add (Int.mul a (Int.ofNat m)) a := by
      change a * (Int.ofNat m + 1) = a * Int.ofNat m + a
      rw [Int.mul_add, Int.mul_one]
    rw [h1, intCast_add, ih]
    change FieldK.add (FieldK.mul (intCast K a) (natCast K m)) (intCast K a) =
           FieldK.mul (intCast K a) (FieldK.add (natCast K m) FieldK.one)
    rw [FieldK.left_distrib, FieldK.mul_one]

theorem intCast_mul (a b : Int) :
    intCast K (Int.mul a b) = FieldK.mul (intCast K a) (intCast K b) := by
  cases b with
  | ofNat n => exact intCast_mul_nat a n
  | negSucc n =>
    have h1 : Int.mul a (Int.negSucc n) = Int.neg (Int.mul a (Int.ofNat (n + 1))) := by
      change a * (-(Int.ofNat (n + 1))) = -(a * Int.ofNat (n + 1))
      exact Int.mul_neg a (Int.ofNat (n + 1))
    rw [h1, intCast_neg, intCast_mul_nat]
    exact (FieldK.mul_neg _ _).symm

end OrderedFieldK

/-- Strict GMP numeral forcing for `Nat` inside the kernel evaluator (prevents call-by-name thunk blowup). -/
def withStrictNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem withStrictNat_eq {α : Type} (n : Nat) (k : Nat → α) : withStrictNat n k = k n := by
  cases n <;> rfl

/-- Strict GMP numeral forcing for `Int` inside the kernel evaluator. -/
def withStrictInt {α : Type} (x : Int) (k : Int → α) : α :=
  match x with
  | Int.ofNat n => withStrictNat n (fun n' => k (Int.ofNat n'))
  | Int.negSucc n => withStrictNat n (fun n' => k (Int.negSucc n'))

theorem withStrictInt_eq {α : Type} (x : Int) (k : Int → α) : withStrictInt x k = k x := by
  cases x with
  | ofNat n => exact withStrictNat_eq n (fun n' => k (Int.ofNat n'))
  | negSucc n => exact withStrictNat_eq n (fun n' => k (Int.negSucc n'))

def intNeZero : Int → Bool
  | Int.ofNat 0 => false
  | _ => true

def intEqZero : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem intNeZero_true {z : Int} (h : intNeZero z = true) : z ≠ 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => cases h
    | succ _ => intro heq; cases heq
  | negSucc _ => intro heq; cases heq

theorem intEqZero_true {z : Int} (h : intEqZero z = true) : z = 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

-- Compact `Nat` encoding of valid signed letters (eliminates `Int` elaboration overhead):
--   `.pos e` (e >= 1) <-> `2 * e`
--   `.neg e` (e >= 1) <-> `2 * e - 1`
def encLetter : SignedLetter → Nat
  | .pos e => Nat.mul 2 e
  | .neg e => Nat.sub (Nat.mul 2 e) 1

def decLetter (k : Nat) : SignedLetter :=
  if Nat.beq (Nat.mod k 2) 0 then .pos (Nat.div k 2)
  else .neg (Nat.add (Nat.div k 2) 1)

def invNat (k : Nat) : Nat :=
  if Nat.beq k 0 then 0
  else if Nat.beq (Nat.mod k 2) 0 then Nat.sub k 1
  else Nat.add k 1

def decWord (ns : List Nat) : Word := ns.map decLetter
def invWordNat (ns : List Nat) : List Nat := (ns.reverse).map invNat

theorem encLetter_decLetter {k : Nat} (hk : 1 ≤ k) : encLetter (decLetter k) = k := by
  unfold decLetter
  by_cases h0 : k % 2 = 0
  · have hb : Nat.beq (Nat.mod k 2) 0 = true := Nat.beq_eq.mpr h0
    rw [hb, if_pos rfl]
    change 2 * (k / 2) = k; omega
  · have hb : Nat.beq (Nat.mod k 2) 0 = false := by
      cases h : Nat.beq (Nat.mod k 2) 0
      · rfl
      · exfalso; exact h0 (Nat.beq_eq.mp h)
    rw [hb, if_neg (by decide)]
    change 2 * (k / 2 + 1) - 1 = k; omega

theorem decLetter_valid {k : Nat} (hk : 1 ≤ k) : (decLetter k).valid := by
  unfold decLetter
  by_cases h0 : k % 2 = 0
  · have hb : Nat.beq (Nat.mod k 2) 0 = true := Nat.beq_eq.mpr h0
    rw [hb, if_pos rfl]
    change 1 ≤ k / 2; omega
  · have hb : Nat.beq (Nat.mod k 2) 0 = false := by
      cases h : Nat.beq (Nat.mod k 2) 0
      · rfl
      · exfalso; exact h0 (Nat.beq_eq.mp h)
    rw [hb, if_neg (by decide)]
    change 1 ≤ k / 2 + 1; omega

theorem decLetter_invNat {k : Nat} (hk : 1 ≤ k) : decLetter (invNat k) = (decLetter k).inv := by
  have hk0 : Nat.beq k 0 = false := by
    cases h : Nat.beq k 0
    · rfl
    · exfalso; have := Nat.beq_eq.mp h; omega
  unfold invNat
  rw [hk0, if_neg (by decide)]
  by_cases h0 : k % 2 = 0
  · have hb : Nat.beq (Nat.mod k 2) 0 = true := Nat.beq_eq.mpr h0
    have hm : (k - 1) % 2 = 1 := by omega
    have hb2 : Nat.beq (Nat.mod (Nat.sub k 1) 2) 0 = false := by
      change Nat.beq ((k - 1) % 2) 0 = false; rw [hm]; rfl
    rw [hb, if_pos rfl]
    unfold decLetter
    rw [hb, if_pos rfl, hb2, if_neg (by decide)]
    change SignedLetter.neg ((k - 1) / 2 + 1) = SignedLetter.neg (k / 2)
    congr 1; omega
  · have hb : Nat.beq (Nat.mod k 2) 0 = false := by
      cases h : Nat.beq (Nat.mod k 2) 0
      · rfl
      · exfalso; exact h0 (Nat.beq_eq.mp h)
    have hm : (k + 1) % 2 = 0 := by omega
    have hb2 : Nat.beq (Nat.mod (Nat.add k 1) 2) 0 = true := by
      change Nat.beq ((k + 1) % 2) 0 = true; rw [hm]; rfl
    rw [hb, if_neg (by decide)]
    unfold decLetter
    rw [hb2, if_pos rfl, hb, if_neg (by decide)]
    change SignedLetter.pos ((k + 1) / 2) = SignedLetter.pos (k / 2 + 1)
    congr 1; omega

theorem invNat_ge_one {k : Nat} (hk : 1 ≤ k) : 1 ≤ invNat k := by
  unfold invNat
  have hk0 : Nat.beq k 0 = false := by
    cases h : Nat.beq k 0
    · rfl
    · exfalso; have := Nat.beq_eq.mp h; omega
  rw [hk0, if_neg (by decide)]
  by_cases h0 : k % 2 = 0
  · have hb : Nat.beq (Nat.mod k 2) 0 = true := Nat.beq_eq.mpr h0
    rw [hb, if_pos rfl]; change 1 ≤ k - 1; omega
  · have hb : Nat.beq (Nat.mod k 2) 0 = false := by
      cases h : Nat.beq (Nat.mod k 2) 0
      · rfl
      · exfalso; exact h0 (Nat.beq_eq.mp h)
    rw [hb, if_neg (by decide)]; change 1 ≤ k + 1; omega

theorem decWord_valid {ns : List Nat} (h : ns.all (fun k => Nat.ble 1 k) = true) :
    ValidWord (decWord ns) := by
  intro a ha
  unfold decWord at ha
  rcases List.mem_map.mp ha with ⟨k, hk_mem, rfl⟩
  have hble : Nat.ble 1 k = true := List.all_eq_true.mp h k hk_mem
  exact decLetter_valid (Nat.le_of_ble_eq_true hble)

theorem decWord_invWordNat {ns : List Nat} (h : ns.all (fun k => Nat.ble 1 k) = true) :
    decWord (invWordNat ns) = invWord (decWord ns) := by
  unfold decWord invWordNat invWord
  rw [List.map_map, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk_mem
  have hble : Nat.ble 1 k = true := List.all_eq_true.mp h k hk_mem
  exact decLetter_invNat (Nat.le_of_ble_eq_true hble)

theorem invWordNat_ge_one {ns : List Nat} (h : ns.all (fun k => Nat.ble 1 k) = true) :
    (invWordNat ns).all (fun k => Nat.ble 1 k) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  unfold invWordNat at hk
  rcases List.mem_map.mp hk with ⟨m, hm_rev, rfl⟩
  have hm : m ∈ ns := List.mem_reverse.mp hm_rev
  have hble : Nat.ble 1 m = true := List.all_eq_true.mp h m hm
  exact Nat.ble_eq.mpr (invNat_ge_one (Nat.le_of_ble_eq_true hble))

/-- Fast one-pass `P_d` certificate: `stackCmp3 [0] (evalWord w [0]) = .neg` simultaneously proves
    BOTH `inPd w` AND `¬ inPd (invWord w)` by `theorem_Pd_interval_duality`! -/
def isStrictPdBool (w : Word) : Bool :=
  match stackCmp3 [0] (evalWord w [0]) with
  | .neg => true
  | _ => false

theorem ptLt_of_stackCmp3_neg : ∀ {s1 s2 : Stack}, stackCmp3 s1 s2 = .neg → ptLt s1 s2 := by
  intro s1 s2 h
  rcases ptLt_trichotomy s1 s2 with hlt | heq | hgt
  · exact hlt
  · subst heq
    have h0 : ∀ s : Stack, stackCmp3 s s = .zero := by
      intro s
      induction s with
      | nil => rfl
      | cons a as ih =>
        have hblt : Nat.blt a a = false := by
          cases h1 : Nat.blt a a
          · rfl
          · exfalso; exact Nat.lt_irrefl a (Nat.blt_eq.mp h1)
        simp [stackCmp3, hblt, ih]
    rw [h0] at h; cases h
  · rw [stackCmp3_eq_pos_of_ptLt hgt] at h; cases h

theorem inPd_and_inv_not_inPd_of_strict {w : Word} (hw : ValidWord w)
    (hs : isStrictPdBool w = true) : inPd w ∧ ¬ inPd (invWord w) := by
  unfold isStrictPdBool at hs
  cases hc : stackCmp3 [0] (evalWord w [0]) with
  | neg =>
    have hlt : ptLt [0] (evalWord w [0]) := ptLt_of_stackCmp3_neg hc
    refine ⟨Or.inr hlt, ?_⟩
    intro hinv
    have hdual : inPd ([] ++ invWord w) ↔ ptLe (evalWord (invWord (invWord w)) [0]) (evalWord [] [0]) :=
      theorem_Pd_interval_duality (fun _ h => by cases h) (invWord_valid hw)
    rw [List.nil_append, invWord_invWord] at hdual
    exact ptLt_not_ptLe hlt (hdual.mp hinv)
  | zero => rw [hc] at hs; cases hs
  | pos => rw [hc] at hs; cases hs

def checkPdNatWord (ns : List Nat) : Bool :=
  ns.all (fun k => Nat.ble 1 k) && isStrictPdBool (decWord ns)

theorem pd_of_checkPdNatWord {ns : List Nat} (h : checkPdNatWord ns = true) :
    ns.all (fun k => Nat.ble 1 k) = true ∧
    ValidWord (decWord ns) ∧ inPd (decWord ns) ∧
    ValidWord (invWord (decWord ns)) ∧ ¬ inPd (invWord (decWord ns)) := by
  unfold checkPdNatWord at h
  simp only [Bool.and_eq_true] at h
  have hv : ValidWord (decWord ns) := decWord_valid h.1
  have hpd := inPd_and_inv_not_inPd_of_strict hv h.2
  exact ⟨h.1, hv, hpd.1, invWord_valid hv, hpd.2⟩


def vec3 {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

theorem FieldK.dot3_eq {K : Type} [FieldK K] (u v : Fin 3 → K) :
    FieldK.dot u v = FieldK.add (FieldK.mul (u 0) (v 0))
      (FieldK.add (FieldK.mul (u 1) (v 1)) (FieldK.mul (u 2) (v 2))) := by
  change FieldK.add (FieldK.mul (u 0) (v 0))
    (FieldK.add (FieldK.mul (u 1) (v 1))
      (FieldK.add (FieldK.mul (u 2) (v 2)) FieldK.zero)) = _
  rw [FieldK.add_zero]

theorem FieldK.vecMat3_eq {K : Type} [FieldK K] (v : Fin 3 → K) (M : Fin 3 → Fin 3 → K) (j : Fin 3) :
    FieldK.vecMat v M j =
      FieldK.add (FieldK.mul (v 0) (M 0 j))
        (FieldK.add (FieldK.mul (v 1) (M 1 j)) (FieldK.mul (v 2) (M 2 j))) := by
  change FieldK.add (FieldK.mul (v 0) (M 0 j))
    (FieldK.add (FieldK.mul (v 1) (M 1 j))
      (FieldK.add (FieldK.mul (v 2) (M 2 j)) FieldK.zero)) = _
  rw [FieldK.add_zero]


-- 4B. General 3x3 Integer Matrix WFA `intMat3Rep K opFn` (with fast identity/zero branches!)
inductive Mat3Op where
  | id
  | zero
  | mat (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Int)

def mat3OpEntry (K : Type) [OrderedFieldK K] (op : Mat3Op) (i j : Fin 3) : K :=
  match op with
  | .id => if i.val == j.val then FieldK.one else FieldK.zero
  | .zero => FieldK.zero
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    match i.val, j.val with
    | 0, 0 => OrderedFieldK.intCast K a0
    | 0, 1 => OrderedFieldK.intCast K a1
    | 0, 2 => OrderedFieldK.intCast K a2
    | 1, 0 => OrderedFieldK.intCast K a3
    | 1, 1 => OrderedFieldK.intCast K a4
    | 1, 2 => OrderedFieldK.intCast K a5
    | 2, 0 => OrderedFieldK.intCast K a6
    | 2, 1 => OrderedFieldK.intCast K a7
    | 2, 2 => OrderedFieldK.intCast K a8
    | _, _ => FieldK.zero

def intMat3Rep (K : Type) [OrderedFieldK K] (opFn : SignedLetter → Mat3Op) : LinearRep K 3 where
  alpha := vec3 FieldK.one FieldK.zero FieldK.zero
  mat := fun a => mat3OpEntry K (opFn a)
  omega := vec3 FieldK.zero FieldK.zero FieldK.one

def evalMat3Aux (opFn : SignedLetter → Mat3Op) : Int → Int → Int → Word → Int
  | _, _, v2, [] => v2
  | v0, v1, v2, a :: rest =>
    match opFn a with
    | .id => evalMat3Aux opFn v0 v1 v2 rest
    | .zero => Int.ofNat 0
    | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
      withStrictInt (Int.add (Int.add (Int.mul v0 a0) (Int.mul v1 a3)) (Int.mul v2 a6)) fun u0 =>
      withStrictInt (Int.add (Int.add (Int.mul v0 a1) (Int.mul v1 a4)) (Int.mul v2 a7)) fun u1 =>
      withStrictInt (Int.add (Int.add (Int.mul v0 a2) (Int.mul v1 a5)) (Int.mul v2 a8)) fun u2 =>
      evalMat3Aux opFn u0 u1 u2 rest

def evalMat3Int (opFn : SignedLetter → Mat3Op) (w : Word) : Int :=
  evalMat3Aux opFn (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) w

theorem intMat3Rep_fwd_zero (K : Type) [OrderedFieldK K] (opFn : SignedLetter → Mat3Op) (w : Word) :
    fwdVec { intMat3Rep K opFn with alpha := vec3 FieldK.zero FieldK.zero FieldK.zero } w =
    vec3 FieldK.zero FieldK.zero FieldK.zero := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    have hz : FieldK.vecMat (vec3 (FieldK.zero : K) FieldK.zero FieldK.zero) ((intMat3Rep K opFn).mat a) =
        vec3 FieldK.zero FieldK.zero FieldK.zero := by
      funext j
      rw [FieldK.vecMat3_eq]
      simp only [vec3, FieldK.zero_mul, FieldK.add_zero]
      have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases hj with h0 | h1 | h2
      · have : j = 0 := Fin.ext h0; subst this; rfl
      · have : j = 1 := Fin.ext h1; subst this; rfl
      · have : j = 2 := Fin.ext h2; subst this; rfl
    change fwdVec { intMat3Rep K opFn with
      alpha := FieldK.vecMat (vec3 FieldK.zero FieldK.zero FieldK.zero) ((intMat3Rep K opFn).mat a) } rest = _
    rw [hz]
    exact ih

theorem intMat3Rep_fwd (K : Type) [OrderedFieldK K] (opFn : SignedLetter → Mat3Op) (w : Word) :
    ∀ (v0 v1 v2 : Int),
      fwdVec { intMat3Rep K opFn with
        alpha := vec3 (OrderedFieldK.intCast K v0) (OrderedFieldK.intCast K v1) (OrderedFieldK.intCast K v2) } w 2 =
      OrderedFieldK.intCast K (evalMat3Aux opFn v0 v1 v2 w) := by
  induction w with
  | nil => intro v0 v1 v2; rfl
  | cons a rest ih =>
    intro v0 v1 v2
    change fwdVec { intMat3Rep K opFn with
      alpha := FieldK.vecMat (vec3 (OrderedFieldK.intCast K v0) (OrderedFieldK.intCast K v1) (OrderedFieldK.intCast K v2))
                             (mat3OpEntry K (opFn a)) } rest 2 = _
    unfold evalMat3Aux
    cases hop : opFn a with
    | id =>
      have hid : FieldK.vecMat (vec3 (OrderedFieldK.intCast K v0) (OrderedFieldK.intCast K v1) (OrderedFieldK.intCast K v2))
          (mat3OpEntry K .id) =
          vec3 (OrderedFieldK.intCast K v0) (OrderedFieldK.intCast K v1) (OrderedFieldK.intCast K v2) := by
        funext j
        have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj with h0 | h1 | h2
        · have : j = 0 := Fin.ext h0; subst this
          rw [FieldK.vecMat3_eq]; simp [vec3, mat3OpEntry, FieldK.mul_one, FieldK.mul_zero, FieldK.add_zero]
        · have : j = 1 := Fin.ext h1; subst this
          rw [FieldK.vecMat3_eq]; simp [vec3, mat3OpEntry, FieldK.mul_one, FieldK.mul_zero, FieldK.zero_add, FieldK.add_zero]
        · have : j = 2 := Fin.ext h2; subst this
          rw [FieldK.vecMat3_eq]; simp [vec3, mat3OpEntry, FieldK.mul_one, FieldK.mul_zero, FieldK.zero_add]
      rw [hid]; exact ih v0 v1 v2
    | zero =>
      have hz : FieldK.vecMat (vec3 (OrderedFieldK.intCast K v0) (OrderedFieldK.intCast K v1) (OrderedFieldK.intCast K v2))
          (mat3OpEntry K .zero) = vec3 FieldK.zero FieldK.zero FieldK.zero := by
        funext j
        rw [FieldK.vecMat3_eq]
        simp only [mat3OpEntry, FieldK.mul_zero, FieldK.add_zero]
        have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj with h0 | h1 | h2
        · have : j = 0 := Fin.ext h0; subst this; rfl
        · have : j = 1 := Fin.ext h1; subst this; rfl
        · have : j = 2 := Fin.ext h2; subst this; rfl
      rw [hz, intMat3Rep_fwd_zero]; rfl
    | mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
      have hm : FieldK.vecMat (vec3 (OrderedFieldK.intCast K v0) (OrderedFieldK.intCast K v1) (OrderedFieldK.intCast K v2))
          (mat3OpEntry K (.mat a0 a1 a2 a3 a4 a5 a6 a7 a8)) =
          vec3
            (OrderedFieldK.intCast K (Int.add (Int.add (Int.mul v0 a0) (Int.mul v1 a3)) (Int.mul v2 a6)))
            (OrderedFieldK.intCast K (Int.add (Int.add (Int.mul v0 a1) (Int.mul v1 a4)) (Int.mul v2 a7)))
            (OrderedFieldK.intCast K (Int.add (Int.add (Int.mul v0 a2) (Int.mul v1 a5)) (Int.mul v2 a8))) := by
        funext j
        have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj with h0 | h1 | h2
        · have : j = 0 := Fin.ext h0; subst this
          rw [FieldK.vecMat3_eq]
          simp only [vec3, mat3OpEntry]
          rw [OrderedFieldK.intCast_add, OrderedFieldK.intCast_add,
              OrderedFieldK.intCast_mul, OrderedFieldK.intCast_mul, OrderedFieldK.intCast_mul, FieldK.add_assoc]
        · have : j = 1 := Fin.ext h1; subst this
          rw [FieldK.vecMat3_eq]
          simp only [vec3, mat3OpEntry]
          rw [OrderedFieldK.intCast_add, OrderedFieldK.intCast_add,
              OrderedFieldK.intCast_mul, OrderedFieldK.intCast_mul, OrderedFieldK.intCast_mul, FieldK.add_assoc]
        · have : j = 2 := Fin.ext h2; subst this
          rw [FieldK.vecMat3_eq]
          simp only [vec3, mat3OpEntry]
          rw [OrderedFieldK.intCast_add, OrderedFieldK.intCast_add,
              OrderedFieldK.intCast_mul, OrderedFieldK.intCast_mul, OrderedFieldK.intCast_mul, FieldK.add_assoc]
      rw [hm]
      dsimp only
      rw [withStrictInt_eq, withStrictInt_eq, withStrictInt_eq]
      exact ih _ _ _

theorem intMat3Rep_eval (K : Type) [OrderedFieldK K] (opFn : SignedLetter → Mat3Op) (w : Word) :
    evalRep (intMat3Rep K opFn) w = OrderedFieldK.intCast K (evalMat3Int opFn w) := by
  unfold evalRep
  rw [FieldK.dot3_eq]
  simp only [intMat3Rep, vec3, FieldK.mul_zero, FieldK.mul_one, FieldK.zero_add]
  have h1 : (vec3 (FieldK.one : K) FieldK.zero FieldK.zero) =
      vec3 (OrderedFieldK.intCast K (Int.ofNat 1)) (OrderedFieldK.intCast K (Int.ofNat 0)) (OrderedFieldK.intCast K (Int.ofNat 0)) := by
    funext j
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj with h0 | h1 | h2
    · have : j = 0 := Fin.ext h0; subst this; exact OrderedFieldK.intCast_one.symm
    · have : j = 1 := Fin.ext h1; subst this; rfl
    · have : j = 2 := Fin.ext h2; subst this; rfl
  change fwdVec { intMat3Rep K opFn with alpha := vec3 FieldK.one FieldK.zero FieldK.zero } w 2 = _
  rw [h1]
  exact intMat3Rep_fwd K opFn w (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)

def evalMat3AuxNat (f : Nat → Mat3Op) : Int → Int → Int → List Nat → Int
  | _, _, v2, [] => v2
  | v0, v1, v2, k :: rest =>
    match f k with
    | .id => evalMat3AuxNat f v0 v1 v2 rest
    | .zero => Int.ofNat 0
    | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
      withStrictInt (Int.add (Int.add (Int.mul v0 a0) (Int.mul v1 a3)) (Int.mul v2 a6)) fun u0 =>
      withStrictInt (Int.add (Int.add (Int.mul v0 a1) (Int.mul v1 a4)) (Int.mul v2 a7)) fun u1 =>
      withStrictInt (Int.add (Int.add (Int.mul v0 a2) (Int.mul v1 a5)) (Int.mul v2 a8)) fun u2 =>
      evalMat3AuxNat f u0 u1 u2 rest

def evalMat3Nat (f : Nat → Mat3Op) (ns : List Nat) : Int :=
  evalMat3AuxNat f (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) ns

theorem evalMat3Aux_decWord (f : Nat → Mat3Op) (ns : List Nat)
    (h : ns.all (fun k => Nat.ble 1 k) = true) :
    ∀ v0 v1 v2,
      evalMat3Aux (fun l => f (encLetter l)) v0 v1 v2 (decWord ns) =
      evalMat3AuxNat f v0 v1 v2 ns := by
  induction ns with
  | nil => intro v0 v1 v2; rfl
  | cons k rest ih =>
    intro v0 v1 v2
    have hcons : Nat.ble 1 k = true ∧ rest.all (fun m => Nat.ble 1 m) = true := by
      simpa [List.all, Bool.and_eq_true] using h
    have hk : encLetter (decLetter k) = k := encLetter_decLetter (Nat.le_of_ble_eq_true hcons.1)
    unfold decWord
    simp only [List.map_cons, evalMat3Aux, evalMat3AuxNat, hk]
    cases f k with
    | id => exact ih hcons.2 v0 v1 v2
    | zero => rfl
    | mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
      dsimp only
      rw [withStrictInt_eq, withStrictInt_eq, withStrictInt_eq,
          withStrictInt_eq, withStrictInt_eq, withStrictInt_eq]
      exact ih hcons.2 _ _ _

theorem intMat3Rep_eval_decWord (K : Type) [OrderedFieldK K]
    (f : Nat → Mat3Op) (ns : List Nat) (h : ns.all (fun k => Nat.ble 1 k) = true) :
    evalRep (intMat3Rep K (fun l => f (encLetter l))) (decWord ns) =
    OrderedFieldK.intCast K (evalMat3Nat f ns) := by
  rw [intMat3Rep_eval]
  exact congrArg (OrderedFieldK.intCast K) (evalMat3Aux_decWord f ns h 1 0 0)


-- ============================================================================


-- ============================================================================
-- SECTION 4C: PARAMETERIZED PURE-KERNEL 4-STATE NFA EVALUATOR & SOUNDNESS
-- ============================================================================

structure Mask4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving DecidableEq, Repr

def m4_0 : Mask4 := ⟨false, false, false, false⟩
def m4_1 : Mask4 := ⟨true, false, false, false⟩
def m4_2 : Mask4 := ⟨false, true, false, false⟩
def m4_3 : Mask4 := ⟨true, true, false, false⟩
def m4_4 : Mask4 := ⟨false, false, true, false⟩
def m4_5 : Mask4 := ⟨true, false, true, false⟩
def m4_6 : Mask4 := ⟨false, true, true, false⟩
def m4_7 : Mask4 := ⟨true, true, true, false⟩
def m4_8 : Mask4 := ⟨false, false, false, true⟩
def m4_9 : Mask4 := ⟨true, false, false, true⟩
def m4_10 : Mask4 := ⟨false, true, false, true⟩
def m4_11 : Mask4 := ⟨true, true, false, true⟩
def m4_12 : Mask4 := ⟨false, false, true, true⟩
def m4_13 : Mask4 := ⟨true, false, true, true⟩
def m4_14 : Mask4 := ⟨false, true, true, true⟩
def m4_15 : Mask4 := ⟨true, true, true, true⟩

def Mask4.get (m : Mask4) : Fin 4 → Bool
  | ⟨0, _⟩ => m.b0
  | ⟨1, _⟩ => m.b1
  | ⟨2, _⟩ => m.b2
  | ⟨3, _⟩ => m.b3

def Mask4.hit (acc m : Mask4) : Bool :=
  (acc.b0 && m.b0) || (acc.b1 && m.b1) || (acc.b2 && m.b2) || (acc.b3 && m.b3)

def Mask4.isZero (m : Mask4) : Bool :=
  match m with
  | ⟨false, false, false, false⟩ => true
  | _ => false

theorem Mask4.eq_m4_0_of_isZero {m : Mask4} (h : m.isZero = true) : m = m4_0 := by
  rcases m with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> first | rfl | cases h

inductive Nfa4Op where
  | id
  | zero
  | full
  | mat (r0 r1 r2 r3 : Mask4)

def nfa4OpTrans (op : Nfa4Op) (q1 q2 : Fin 4) : Bool :=
  match op with
  | .id => Nat.beq q1.val q2.val
  | .zero => false
  | .full => true
  | .mat r0 r1 r2 r3 =>
    match q1.val with
    | 0 => r0.get q2
    | 1 => r1.get q2
    | 2 => r2.get q2
    | _ => r3.get q2

def nfa4OfOp (acc : Mask4) (opFn : SignedLetter → Nfa4Op) : PromiseSafeNFA 4 where
  init := fun q => q.val = 0
  accept := fun q => acc.get q = true
  trans := fun q1 a q2 => nfa4OpTrans (opFn a) q1 q2 = true

def stepMask4 (op : Nfa4Op) (s : Mask4) : Mask4 :=
  match op with
  | .id => s
  | .zero => m4_0
  | .full => if s.b0 || s.b1 || s.b2 || s.b3 then m4_15 else m4_0
  | .mat r0 r1 r2 r3 =>
    ⟨(s.b0 && r0.b0) || (s.b1 && r1.b0) || (s.b2 && r2.b0) || (s.b3 && r3.b0),
     (s.b0 && r0.b1) || (s.b1 && r1.b1) || (s.b2 && r2.b1) || (s.b3 && r3.b1),
     (s.b0 && r0.b2) || (s.b1 && r1.b2) || (s.b2 && r2.b2) || (s.b3 && r3.b2),
     (s.b0 && r0.b3) || (s.b1 && r1.b3) || (s.b2 && r2.b3) || (s.b3 && r3.b3)⟩

theorem stepMask4_m4_0 (op : Nfa4Op) : stepMask4 op m4_0 = m4_0 := by
  cases op <;> rfl

theorem m4_0_get (q : Fin 4) : m4_0.get q = false := by
  rcases q with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem m4_15_get (q : Fin 4) : m4_15.get q = true := by
  rcases q with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem m4_1_get_iff (q : Fin 4) : m4_1.get q = true ↔ q.val = 0 := by
  rcases q with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp [m4_1, Mask4.get]

theorem Mask4.hit_iff (acc m : Mask4) :
    acc.hit m = true ↔ ∃ q : Fin 4, m.get q = true ∧ acc.get q = true := by
  unfold Mask4.hit
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨a0, h0⟩ | ⟨a1, h1⟩) | ⟨a2, h2⟩) | ⟨a3, h3⟩
    · exact ⟨⟨0, by decide⟩, h0, a0⟩
    · exact ⟨⟨1, by decide⟩, h1, a1⟩
    · exact ⟨⟨2, by decide⟩, h2, a2⟩
    · exact ⟨⟨3, by decide⟩, h3, a3⟩
  · rintro ⟨⟨v, hv⟩, hget, hacc⟩
    have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · simp [Mask4.get] at hget hacc; simp [hget, hacc]
    · simp [Mask4.get] at hget hacc; simp [hget, hacc]
    · simp [Mask4.get] at hget hacc; simp [hget, hacc]
    · simp [Mask4.get] at hget hacc; simp [hget, hacc]

theorem stepMask4_mat_get (r0 r1 r2 r3 s : Mask4) (q2 : Fin 4) :
    (stepMask4 (.mat r0 r1 r2 r3) s).get q2 =
      ((s.b0 && r0.get q2) || (s.b1 && r1.get q2) || (s.b2 && r2.get q2) || (s.b3 && r3.get q2)) := by
  rcases q2 with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem stepMask4_get (op : Nfa4Op) (s : Mask4) (q2 : Fin 4) :
    (stepMask4 op s).get q2 = true ↔ ∃ q1 : Fin 4, s.get q1 = true ∧ nfa4OpTrans op q1 q2 = true := by
  cases op with
  | id =>
    constructor
    · intro h; exact ⟨q2, h, Nat.beq_eq.mpr rfl⟩
    · rintro ⟨q1, hs, hbeq⟩
      have heq : q1 = q2 := Fin.ext (Nat.beq_eq.mp hbeq)
      subst heq; exact hs
  | zero =>
    constructor
    · intro h; rw [stepMask4, m4_0_get] at h; cases h
    · rintro ⟨_, _, h⟩; cases h
  | full =>
    unfold stepMask4 nfa4OpTrans
    by_cases hany : (s.b0 || s.b1 || s.b2 || s.b3) = true
    · rw [if_pos hany, m4_15_get]
      constructor
      · intro _
        simp only [Bool.or_eq_true] at hany
        rcases hany with ((h0 | h1) | h2) | h3
        · exact ⟨⟨0, by decide⟩, h0, rfl⟩
        · exact ⟨⟨1, by decide⟩, h1, rfl⟩
        · exact ⟨⟨2, by decide⟩, h2, rfl⟩
        · exact ⟨⟨3, by decide⟩, h3, rfl⟩
      · intro _; rfl
    · rw [if_neg hany, m4_0_get]
      constructor
      · intro h; cases h
      · rintro ⟨⟨v, hv⟩, hs, _⟩
        exfalso; apply hany
        have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
        rcases h with rfl | rfl | rfl | rfl
        · simp [Mask4.get] at hs; simp [hs]
        · simp [Mask4.get] at hs; simp [hs]
        · simp [Mask4.get] at hs; simp [hs]
        · simp [Mask4.get] at hs; simp [hs]
  | mat r0 r1 r2 r3 =>
    rw [stepMask4_mat_get]
    constructor
    · intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((⟨h0, g0⟩ | ⟨h1, g1⟩) | ⟨h2, g2⟩) | ⟨h3, g3⟩
      · exact ⟨⟨0, by decide⟩, h0, by simpa [nfa4OpTrans] using g0⟩
      · exact ⟨⟨1, by decide⟩, h1, by simpa [nfa4OpTrans] using g1⟩
      · exact ⟨⟨2, by decide⟩, h2, by simpa [nfa4OpTrans] using g2⟩
      · exact ⟨⟨3, by decide⟩, h3, by simpa [nfa4OpTrans] using g3⟩
    · rintro ⟨⟨v, hv⟩, hs, ht⟩
      have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl
      · simp [Mask4.get] at hs; simp [nfa4OpTrans] at ht; simp [hs, ht]
      · simp [Mask4.get] at hs; simp [nfa4OpTrans] at ht; simp [hs, ht]
      · simp [Mask4.get] at hs; simp [nfa4OpTrans] at ht; simp [hs, ht]
      · simp [Mask4.get] at hs; simp [nfa4OpTrans] at ht; simp [hs, ht]

def evalNfa4Aux (opFn : SignedLetter → Nfa4Op) : Mask4 → Word → Mask4
  | s, [] => s
  | s, a :: rest =>
    match opFn a with
    | .id => evalNfa4Aux opFn s rest
    | .zero => m4_0
    | op => evalNfa4Aux opFn (stepMask4 op s) rest

theorem evalNfa4Aux_m4_0 (opFn : SignedLetter → Nfa4Op) (w : Word) :
    evalNfa4Aux opFn m4_0 w = m4_0 := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    unfold evalNfa4Aux
    cases opFn a with
    | id => exact ih
    | zero => rfl
    | full => change evalNfa4Aux opFn (stepMask4 .full m4_0) rest = m4_0; rw [stepMask4_m4_0]; exact ih
    | mat r0 r1 r2 r3 =>
      change evalNfa4Aux opFn (stepMask4 (.mat r0 r1 r2 r3) m4_0) rest = m4_0
      rw [stepMask4_m4_0]; exact ih

theorem evalNfa4Aux_cons (opFn : SignedLetter → Nfa4Op) (s : Mask4) (a : SignedLetter) (rest : Word) :
    evalNfa4Aux opFn s (a :: rest) = evalNfa4Aux opFn (stepMask4 (opFn a) s) rest := by
  conv => lhs; unfold evalNfa4Aux
  cases opFn a with
  | id => rfl
  | zero => exact (evalNfa4Aux_m4_0 opFn rest).symm
  | full => rfl
  | mat _ _ _ _ => rfl

theorem evalNfa4Aux_get (acc : Mask4) (opFn : SignedLetter → Nfa4Op) (w : Word) :
    ∀ (s : Mask4) (qf : Fin 4),
      (evalNfa4Aux opFn s w).get qf = true ↔
      ∃ q0 : Fin 4, s.get q0 = true ∧ nfaRun (nfa4OfOp acc opFn) q0 w qf := by
  induction w with
  | nil =>
    intro s qf
    constructor
    · intro h; exact ⟨qf, h, rfl⟩
    · rintro ⟨q0, h, rfl⟩; exact h
  | cons a rest ih =>
    intro s qf
    rw [evalNfa4Aux_cons, ih]
    constructor
    · rintro ⟨q1, hst, hrun⟩
      rcases (stepMask4_get (opFn a) s q1).mp hst with ⟨q0, hs0, ht⟩
      exact ⟨q0, hs0, ⟨q1, ht, hrun⟩⟩
    · rintro ⟨q0, hs0, ⟨q1, ht, hrun⟩⟩
      exact ⟨q1, (stepMask4_get (opFn a) s q1).mpr ⟨q0, hs0, ht⟩, hrun⟩

def evalNfa4Bool (acc : Mask4) (opFn : SignedLetter → Nfa4Op) (w : Word) : Bool :=
  acc.hit (evalNfa4Aux opFn m4_1 w)

theorem evalNfa4Bool_iff (acc : Mask4) (opFn : SignedLetter → Nfa4Op) (w : Word) :
    evalNfa4Bool acc opFn w = true ↔ nfaAccepts (nfa4OfOp acc opFn) w := by
  unfold evalNfa4Bool nfaAccepts
  rw [Mask4.hit_iff]
  constructor
  · rintro ⟨qf, hget, hacc⟩
    rcases (evalNfa4Aux_get acc opFn w m4_1 qf).mp hget with ⟨q0, h0, hrun⟩
    exact ⟨q0, qf, (m4_1_get_iff q0).mp h0, hrun, hacc⟩
  · rintro ⟨q0, qf, hi, hrun, hacc⟩
    exact ⟨qf, (evalNfa4Aux_get acc opFn w m4_1 qf).mpr ⟨q0, (m4_1_get_iff q0).mpr hi, hrun⟩, hacc⟩

def evalNfa4AuxNat (f : Nat → Nfa4Op) : Mask4 → List Nat → Mask4
  | s, [] => s
  | s, k :: rest =>
    match f k with
    | .id => evalNfa4AuxNat f s rest
    | .zero => m4_0
    | op => evalNfa4AuxNat f (stepMask4 op s) rest

def evalNfa4Nat (acc : Mask4) (f : Nat → Nfa4Op) (ns : List Nat) : Bool :=
  acc.hit (evalNfa4AuxNat f m4_1 ns)

theorem evalNfa4AuxNat_m4_0 (f : Nat → Nfa4Op) : ∀ ns, evalNfa4AuxNat f m4_0 ns = m4_0
  | [] => rfl
  | k :: rest => by
      unfold evalNfa4AuxNat
      cases f k with
      | id => exact evalNfa4AuxNat_m4_0 f rest
      | zero => rfl
      | full => change evalNfa4AuxNat f (stepMask4 .full m4_0) rest = m4_0; rw [stepMask4_m4_0]; exact evalNfa4AuxNat_m4_0 f rest
      | mat _ _ _ _ => change evalNfa4AuxNat f (stepMask4 (.mat _ _ _ _) m4_0) rest = m4_0; rw [stepMask4_m4_0]; exact evalNfa4AuxNat_m4_0 f rest

theorem evalNfa4AuxNat_cons (fN : Nat → Nfa4Op) (m4 : Mask4) (k : Nat) (rest : List Nat) :
    evalNfa4AuxNat fN m4 (k :: rest) = evalNfa4AuxNat fN (stepMask4 (fN k) m4) rest := by
  conv => lhs; unfold evalNfa4AuxNat
  cases fN k with
  | id => rfl
  | zero => exact (evalNfa4AuxNat_m4_0 fN rest).symm
  | full => rfl
  | mat _ _ _ _ => rfl

theorem evalNfa4Aux_decWord (f : Nat → Nfa4Op) (ns : List Nat)
    (h : ns.all (fun k => Nat.ble 1 k) = true) :
    ∀ s : Mask4, evalNfa4Aux (fun l => f (encLetter l)) s (decWord ns) = evalNfa4AuxNat f s ns := by
  induction ns with
  | nil => intro _; rfl
  | cons k rest ih =>
    intro s
    have hcons : Nat.ble 1 k = true ∧ rest.all (fun m => Nat.ble 1 m) = true := by
      simpa [List.all, Bool.and_eq_true] using h
    have hk : encLetter (decLetter k) = k := encLetter_decLetter (Nat.le_of_ble_eq_true hcons.1)
    unfold decWord
    simp only [List.map_cons, evalNfa4Aux, evalNfa4AuxNat, hk]
    cases f k with
    | id => exact ih hcons.2 s
    | zero => rfl
    | full => exact ih hcons.2 (stepMask4 .full s)
    | mat r0 r1 r2 r3 => exact ih hcons.2 (stepMask4 (.mat r0 r1 r2 r3) s)

theorem evalNfa4Nat_iff (acc : Mask4) (f : Nat → Nfa4Op) (ns : List Nat)
    (h : ns.all (fun k => Nat.ble 1 k) = true) :
    evalNfa4Nat acc f ns = true ↔ nfaAccepts (nfa4OfOp acc (fun l => f (encLetter l))) (decWord ns) := by
  rw [← evalNfa4Bool_iff]
  unfold evalNfa4Bool evalNfa4Nat
  rw [evalNfa4Aux_decWord f ns h m4_1]


-- SECTION 5: CLOSED UTLC TERMS (`utNestLK4D5E1`, `utNestLK4D5E2`, `utMut9`) & `H_7`
-- ============================================================================

def utDriverL : Nat → UTerm
  | 0 => .lam (.var 0)
  | n + 1 =>
      let rec go : Nat → UTerm
        | 0 => .var 0
        | k + 1 => .app (go k) (.var 0)
      .lam (go n)

def utB4End1 : UTerm :=
  .lam (.lam (.lam (.lam
    (.app (.app utChurch2
      (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0)))))
                  (.app (.var 1) (.var 0)))))
      (.var 1)))))

def utB4End2 : UTerm :=
  .lam (.lam (.lam (.lam
    (.app (.app utChurch2
      (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0)))))
                  (.app (.var 1) (.var 0)))))
      (.var 2)))))

def utNestLK4D5E1 : UTerm := .app (utDriverL 5) utB4End1
def utNestLK4D5E2 : UTerm := .app (utDriverL 5) utB4End2

def utDrvMixL3R4 : UTerm :=
  .lam (.app (.app (.app (.var 0) (.var 0)) (.var 0))
             (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0)))))

def utDkeep1 : UTerm := .lam (.app (.lam (.app (.var 1) (.var 0))) (.var 0))

def utB3Dkeep1 : UTerm :=
  .lam (.lam (.lam (.app utDkeep1 (.lam (.app (.var 1) (.app (.var 2) (.app (.var 3) (.var 0))))))))

def utMut9_MixL3R4_Dkeep1 : UTerm := .app utDrvMixL3R4 utB3Dkeep1

theorem utNestLK4D5E1_isClosed : utNestLK4D5E1.isClosed 0 = true := rfl
theorem utNestLK4D5E2_isClosed : utNestLK4D5E2.isClosed 0 = true := rfl
theorem utMut9_isClosed : utMut9_MixL3R4_Dkeep1.isClosed 0 = true := rfl


def UTerm.astSize : UTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

def utDrvL5R2 : UTerm :=
  .lam (.app
    (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0))
    (.app (.var 0) (.var 0)))

def utDrvH7jK1 : UTerm :=
  .lam (.app
    (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0))
    (.app (.var 0) (.app (.app (.var 0) (.var 0)) (.var 0))))


def utCplH7jK1N4E1 : UTerm := .app utDrvH7jK1 utB4End1
theorem utCplH7jK1N4E1_isClosed : utCplH7jK1N4E1.isClosed 0 = true := rfl
theorem utNestLK4D5E1_astSize : utNestLK4D5E1.astSize = 39 := rfl
theorem utCplH7jK1N4E1_astSize : utCplH7jK1N4E1.astSize = 47 := rfl


-- Fast polymorphic O(1) octal lookup tables (instant elaboration, zero nested match/ite!)
structure T8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

structure T64 (α : Type) where
  c0 : T8 α
  c1 : T8 α
  c2 : T8 α
  c3 : T8 α
  c4 : T8 α
  c5 : T8 α
  c6 : T8 α
  c7 : T8 α

structure T512 (α : Type) where
  c0 : T64 α
  c1 : T64 α
  c2 : T64 α
  c3 : T64 α
  c4 : T64 α
  c5 : T64 α
  c6 : T64 α
  c7 : T64 α

structure T1024 (α : Type) where
  lo : T512 α
  hi : T512 α

def getT8 {α : Type} (t : T8 α) (k : Nat) : α :=
  match k with
  | 0 => t.a0 | 1 => t.a1 | 2 => t.a2 | 3 => t.a3
  | 4 => t.a4 | 5 => t.a5 | 6 => t.a6 | _ => t.a7

def getT64 {α : Type} (t : T64 α) (k : Nat) : α :=
  withStrictNat (Nat.mod k 8) fun r =>
  match Nat.div k 8 with
  | 0 => getT8 t.c0 r | 1 => getT8 t.c1 r | 2 => getT8 t.c2 r | 3 => getT8 t.c3 r
  | 4 => getT8 t.c4 r | 5 => getT8 t.c5 r | 6 => getT8 t.c6 r | _ => getT8 t.c7 r

def getT512 {α : Type} (t : T512 α) (d : α) (k : Nat) : α :=
  match Nat.blt k 512 with
  | false => d
  | true =>
      withStrictNat (Nat.mod k 64) fun r =>
      match Nat.div k 64 with
      | 0 => getT64 t.c0 r | 1 => getT64 t.c1 r | 2 => getT64 t.c2 r | 3 => getT64 t.c3 r
      | 4 => getT64 t.c4 r | 5 => getT64 t.c5 r | 6 => getT64 t.c6 r | _ => getT64 t.c7 r

def getT1024 {α : Type} (t : T1024 α) (d : α) (k : Nat) : α :=
  match Nat.blt k 512 with
  | true => getT512 t.lo d k
  | false => withStrictNat (Nat.sub k 512) fun k' => getT512 t.hi d k'


-- Fast GMP-packed word unpacker (base 1024, 8-letter chunks with FULL strict GMP forcing!)
def B80_55 : Nat := 1208925819614629174706176

def unpack55WordAcc : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 8, n, acc =>
      withStrictNat (Nat.mod n B80_55) fun c =>
      withStrictNat (Nat.div n B80_55) fun n' =>
      withStrictNat (Nat.mod c 1024) fun a0 =>
      withStrictNat (Nat.div c 1024) fun c1 =>
      withStrictNat (Nat.mod c1 1024) fun a1 =>
      withStrictNat (Nat.div c1 1024) fun c2 =>
      withStrictNat (Nat.mod c2 1024) fun a2 =>
      withStrictNat (Nat.div c2 1024) fun c3 =>
      withStrictNat (Nat.mod c3 1024) fun a3 =>
      withStrictNat (Nat.div c3 1024) fun c4 =>
      withStrictNat (Nat.mod c4 1024) fun a4 =>
      withStrictNat (Nat.div c4 1024) fun c5 =>
      withStrictNat (Nat.mod c5 1024) fun a5 =>
      withStrictNat (Nat.div c5 1024) fun c6 =>
      withStrictNat (Nat.mod c6 1024) fun a6 =>
      withStrictNat (Nat.div c6 1024) fun a7 =>
        unpack55WordAcc k n' (a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: acc)
  | k + 1, n, acc =>
      withStrictNat (Nat.mod n 1024) fun a0 =>
      withStrictNat (Nat.div n 1024) fun n' =>
        unpack55WordAcc k n' (a0 :: acc)

def unpack55Word (v : Nat) : List Nat :=
  unpack55WordAcc (Nat.mod v 512) (Nat.div v 512) []

-- Fast Nat.blt stack evaluator + single-pass joint word checker (1x unpack, 1x forward, 1x inverse!)
def fastAtomPos (e : Nat) : Stack → Stack
  | [] => []
  | [0] => [e, 0]
  | 0 :: t :: tail =>
      match Nat.blt t e with
      | true => t :: tail
      | false => match Nat.beq t e with | true => e :: 0 :: tail | false => e :: 0 :: t :: tail
  | (h + 1) :: rest =>
      match Nat.blt e (h + 1) with | true => (h + 1) :: rest | false => e :: (h + 1) :: rest

def fastAtomNeg (e : Nat) : Stack → Stack
  | [] => []
  | h :: rest =>
      match Nat.blt e h with
      | true => h :: rest
      | false =>
          match Nat.blt h e with
          | true => 0 :: h :: rest
          | false =>
              match rest with
              | [] => [e]
              | [0] => [0]
              | 0 :: v :: tail => match Nat.ble v e with | true => 0 :: e :: v :: tail | false => 0 :: v :: tail
              | (u + 1) :: tail => (u + 1) :: tail

theorem fastAtomPos_eq (e : Nat) : ∀ s, fastAtomPos e s = atomPos e s
  | [] => rfl
  | [0] => rfl
  | 0 :: t :: tail => by
      simp only [fastAtomPos, atomPos]
      by_cases h1 : t < e
      · rw [Nat.blt_eq.mpr h1, if_pos h1]
      · have hb1 : Nat.blt t e = false := by cases h : Nat.blt t e; rfl; exact False.elim (h1 (Nat.blt_eq.mp h))
        rw [hb1, if_neg h1]
        by_cases h2 : t = e
        · rw [Nat.beq_eq.mpr h2, if_pos h2]
        · have hb2 : Nat.beq t e = false := by cases h : Nat.beq t e; rfl; exact False.elim (h2 (Nat.beq_eq.mp h))
          rw [hb2, if_neg h2]
  | (h + 1) :: rest => by
      simp only [fastAtomPos, atomPos]
      by_cases h1 : e < h + 1
      · rw [Nat.blt_eq.mpr h1, if_pos h1]
      · have hb1 : Nat.blt e (h + 1) = false := by cases h0 : Nat.blt e (h + 1); rfl; exact False.elim (h1 (Nat.blt_eq.mp h0))
        rw [hb1, if_neg h1]

theorem fastAtomNeg_eq (e : Nat) : ∀ s, fastAtomNeg e s = atomNeg e s
  | [] => rfl
  | h :: rest => by
      simp only [fastAtomNeg, atomNeg]
      by_cases h1 : e < h
      · rw [Nat.blt_eq.mpr h1, if_pos h1]
      · have hb1 : Nat.blt e h = false := by cases h0 : Nat.blt e h; rfl; exact False.elim (h1 (Nat.blt_eq.mp h0))
        rw [hb1, if_neg h1]
        by_cases h2 : h < e
        · rw [Nat.blt_eq.mpr h2, if_pos h2]
        · have hb2 : Nat.blt h e = false := by cases h0 : Nat.blt h e; rfl; exact False.elim (h2 (Nat.blt_eq.mp h0))
          rw [hb2, if_neg h2]
          cases rest with
          | nil => rfl
          | cons t tail =>
              cases t with
              | succ _ => rfl
              | zero =>
                  cases tail with
                  | nil => rfl
                  | cons v vs =>
                      dsimp only
                      by_cases h3 : v ≤ e
                      · rw [Nat.ble_eq.mpr h3, if_pos h3]
                      · have hb3 : Nat.ble v e = false := by cases h0 : Nat.ble v e; rfl; exact False.elim (h3 (Nat.ble_eq.mp h0))
                        rw [hb3, if_neg h3]

def fastStep55 (k : Nat) (s : Stack) : Stack :=
  match Nat.beq (Nat.mod k 2) 0 with
  | true => withStrictNat (Nat.div k 2) fun e => fastAtomPos e s
  | false => withStrictNat (Nat.add (Nat.div k 2) 1) fun e => fastAtomNeg e s

theorem fastStep55_eq (k : Nat) (s : Stack) : fastStep55 k s = stepLetter (decLetter k) s := by
  unfold fastStep55 decLetter
  cases h : Nat.beq (Nat.mod k 2) 0 with
  | true => simp [withStrictNat_eq, stepLetter, fastAtomPos_eq]
  | false => simp [withStrictNat_eq, stepLetter, fastAtomNeg_eq]

def stepMat3Opt (op : Mat3Op) (st : Option (Int × Int × Int)) : Option (Int × Int × Int) :=
  match st with
  | none => none
  | some (v0, v1, v2) =>
      match op with
      | .id => some (v0, v1, v2)
      | .zero => none
      | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
          withStrictInt (Int.add (Int.add (Int.mul v0 a0) (Int.mul v1 a3)) (Int.mul v2 a6)) fun u0 =>
          withStrictInt (Int.add (Int.add (Int.mul v0 a1) (Int.mul v1 a4)) (Int.mul v2 a7)) fun u1 =>
          withStrictInt (Int.add (Int.add (Int.mul v0 a2) (Int.mul v1 a5)) (Int.mul v2 a8)) fun u2 =>
          some (u0, u1, u2)

def optMatVal : Option (Int × Int × Int) → Int
  | none => Int.ofNat 0
  | some (_, _, v2) => v2


def invNatStrict (k : Nat) : Nat :=
  match Nat.beq k 0 with
  | true => 0
  | false => match Nat.beq (Nat.mod k 2) 0 with | true => Nat.sub k 1 | false => Nat.add k 1

theorem invNatStrict_eq (k : Nat) : invNatStrict k = invNat k := by
  unfold invNatStrict invNat
  cases Nat.beq k 0
  · cases Nat.beq (Nat.mod k 2) 0 <;> rfl
  · rfl



-- Unified single-lookup (Mat3Op x Nfa4Op) evaluator with short-circuiting reverse pass!
def jointFwdPair (fP : Nat → Mat3Op × Nfa4Op) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → List Nat →
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × List Nat)
  | [], ok, stk, mst, m4, inv => (ok, stk, mst, m4, inv)
  | k :: rest, ok, stk, mst, m4, inv =>
      let ok' := if ok then Nat.ble 1 k else false
      let stk' := fastStep55 k stk
      match fP k with
      | (opM, opN) =>
          let mst' := stepMat3Opt opM mst
          let m4' := stepMask4 opN m4
          withStrictNat (invNatStrict k) fun ik =>
            jointFwdPair fP rest ok' stk' mst' m4' (ik :: inv)

def jointRevPair (fP : Nat → Mat3Op × Nfa4Op) :
    List Nat → Option (Int × Int × Int) → Mask4 → (Option (Int × Int × Int) × Mask4)
  | [], mst, m4 => (mst, m4)
  | k :: rest, none, m4 =>
      if m4.isZero then (none, m4_0)
      else jointRevPair fP rest none (stepMask4 (fP k).2 m4)
  | k :: rest, some v, m4 =>
      match fP k with
      | (opM, opN) =>
          let mst' := stepMat3Opt opM (some v)
          let m4' := if m4.isZero then m4_0 else stepMask4 opN m4
          jointRevPair fP rest mst' m4'

def checkJointPair (acc : Mask4) (fP : Nat → Mat3Op × Nfa4Op) (v : Nat) : Bool :=
  match jointFwdPair fP (unpack55Word v) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 [] with
  | (ok, stk, mst, m4, inv) =>
      if ok then
        match stackCmp3 [0] stk with
        | .neg =>
            if intNeZero (optMatVal mst) then
              if acc.hit m4 then
                match jointRevPair fP inv (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 with
                | (mstI, m4I) => intEqZero (optMatVal mstI) && !(acc.hit m4I)
              else false
            else false
        | _ => false
      else false

theorem jointFwdPair_spec (fP : Nat → Mat3Op × Nfa4Op) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int)) (m4 : Mask4) (inv : List Nat),
      let r := jointFwdPair fP ns ok stk mst m4 inv
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      optMatVal r.2.2.1 = (match mst with | none => Int.ofNat 0 | some (v0, v1, v2) => evalMat3AuxNat (fun k => (fP k).1) v0 v1 v2 ns) ∧
      r.2.2.2.1 = evalNfa4AuxNat (fun k => (fP k).2) m4 ns ∧
      r.2.2.2.2 = (ns.reverse).map invNat ++ inv
  | [], ok, stk, mst, m4, inv => by
      cases mst with
      | none => simp [jointFwdPair, optMatVal, decWord, evalWord, evalNfa4AuxNat]
      | some v => rcases v with ⟨v0, v1, v2⟩; simp [jointFwdPair, optMatVal, decWord, evalWord, evalMat3AuxNat, evalNfa4AuxNat]
  | k :: rest, ok, stk, mst, m4, inv => by
      simp only [jointFwdPair, withStrictNat_eq, invNatStrict_eq]
      cases hp : fP k with
      | mk opM opN =>
        dsimp only
        have ih := jointFwdPair_spec fP rest (if ok then Nat.ble 1 k else false) (fastStep55 k stk)
          (stepMat3Opt opM mst) (stepMask4 opN m4) (invNat k :: inv)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [ih.1]; cases ok <;> simp [List.all]
        · rw [ih.2.1, fastStep55_eq]; rfl
        · rw [ih.2.2.1]
          cases mst with
          | none => rfl
          | some v =>
              rcases v with ⟨v0, v1, v2⟩
              cases opM with
              | id => simp only [stepMat3Opt, evalMat3AuxNat, hp]
              | zero => simp only [stepMat3Opt, evalMat3AuxNat, hp]
              | mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
                  simp only [stepMat3Opt, evalMat3AuxNat, hp, withStrictInt_eq]
        · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, hp]
        · rw [ih.2.2.2.2]; simp [List.reverse_cons, List.append_assoc]

theorem jointRevPair_spec (fP : Nat → Mat3Op × Nfa4Op) :
    ∀ (ns : List Nat) (mst : Option (Int × Int × Int)) (m4 : Mask4),
      let r := jointRevPair fP ns mst m4
      optMatVal r.1 = (match mst with | none => Int.ofNat 0 | some (v0, v1, v2) => evalMat3AuxNat (fun k => (fP k).1) v0 v1 v2 ns) ∧
      r.2 = evalNfa4AuxNat (fun k => (fP k).2) m4 ns
  | [], mst, m4 => by
      cases mst with
      | none => simp [jointRevPair, optMatVal, evalNfa4AuxNat]
      | some v => rcases v with ⟨v0, v1, v2⟩; simp [jointRevPair, optMatVal, evalMat3AuxNat, evalNfa4AuxNat]
  | k :: rest, none, m4 => by
      simp only [jointRevPair]
      cases hz : m4.isZero with
      | true =>
          have hm0 : m4 = m4_0 := Mask4.eq_m4_0_of_isZero hz
          subst hm0; simp only [ite_true]
          exact ⟨rfl, (evalNfa4AuxNat_m4_0 (fun k => (fP k).2) (k :: rest)).symm⟩
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          have ih := jointRevPair_spec fP rest none (stepMask4 (fP k).2 m4)
          exact ⟨ih.1, by rw [evalNfa4AuxNat_cons]; exact ih.2⟩
  | k :: rest, some (v0, v1, v2), m4 => by
      simp only [jointRevPair]
      cases hp : fP k with
      | mk opM opN =>
        dsimp only
        cases hz : m4.isZero with
        | true =>
            have hm0 : m4 = m4_0 := Mask4.eq_m4_0_of_isZero hz
            subst hm0; simp only [ite_true]
            have ih := jointRevPair_spec fP rest (stepMat3Opt opM (some (v0, v1, v2))) m4_0
            refine ⟨?_, ?_⟩
            · rw [ih.1]
              cases opM with
              | id => simp only [stepMat3Opt, evalMat3AuxNat, hp]
              | zero => simp only [stepMat3Opt, evalMat3AuxNat, hp]
              | mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
                  simp only [stepMat3Opt, evalMat3AuxNat, hp, withStrictInt_eq]
            · rw [ih.2, evalNfa4AuxNat_m4_0, evalNfa4AuxNat_m4_0]
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            have ih := jointRevPair_spec fP rest (stepMat3Opt opM (some (v0, v1, v2))) (stepMask4 opN m4)
            refine ⟨?_, ?_⟩
            · rw [ih.1]
              cases opM with
              | id => simp only [stepMat3Opt, evalMat3AuxNat, hp]
              | zero => simp only [stepMat3Opt, evalMat3AuxNat, hp]
              | mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
                  simp only [stepMat3Opt, evalMat3AuxNat, hp, withStrictInt_eq]
            · rw [ih.2, evalNfa4AuxNat_cons, hp]

theorem checkJointPair_sound (acc : Mask4) (fP : Nat → Mat3Op × Nfa4Op) {v : Nat}
    (h : checkJointPair acc fP v = true) :
    checkPdNatWord (unpack55Word v) = true ∧
    intNeZero (evalMat3Nat (fun k => (fP k).1) (unpack55Word v)) = true ∧
    intEqZero (evalMat3Nat (fun k => (fP k).1) (invWordNat (unpack55Word v))) = true ∧
    evalNfa4Nat acc (fun k => (fP k).2) (unpack55Word v) = true ∧
    evalNfa4Nat acc (fun k => (fP k).2) (invWordNat (unpack55Word v)) = false := by
  unfold checkJointPair at h
  have hf := jointFwdPair_spec fP (unpack55Word v) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 []
  rcases heq : jointFwdPair fP (unpack55Word v) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 [] with ⟨ok, stk, mst, m4, inv⟩
  rw [heq] at h hf; dsimp only at hf
  rcases hf with ⟨hok, hstk, hmst, hm4, hinv⟩
  rw [Bool.true_and] at hok; rw [List.append_nil] at hinv
  cases ok with
  | false => cases h
  | true =>
      simp only [ite_true] at h
      cases hcmp : stackCmp3 [0] stk with
      | zero => rw [hcmp] at h; cases h
      | pos => rw [hcmp] at h; cases h
      | neg =>
          rw [hcmp] at h
          cases hnz : intNeZero (optMatVal mst) with
          | false => rw [hnz] at h; cases h
          | true =>
              rw [hnz] at h; simp only [ite_true] at h
              cases hacc : acc.hit m4 with
              | false => rw [hacc] at h; cases h
              | true =>
                  rw [hacc] at h; simp only [ite_true] at h
                  have hr := jointRevPair_spec fP inv (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1
                  rcases heqr : jointRevPair fP inv (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 with ⟨mstI, m4I⟩
                  rw [heqr] at h hr; dsimp only at hr
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  · unfold checkPdNatWord isStrictPdBool; rw [← hok, ← hstk, hcmp]; rfl
                  · unfold evalMat3Nat; rw [← hmst]; exact hnz
                  · unfold evalMat3Nat invWordNat; rw [← hinv, ← hr.1]; exact h.1
                  · unfold evalNfa4Nat; rw [← hm4]; exact hacc
                  · unfold evalNfa4Nat invWordNat; rw [← hinv, ← hr.2]; exact h.2

def jointFwdNfa4 (fN : Nat → Nfa4Op) :
    List Nat → Bool → Stack → Mask4 → List Nat → (Bool × Stack × Mask4 × List Nat)
  | [], ok, stk, m4, inv => (ok, stk, m4, inv)
  | k :: rest, ok, stk, m4, inv =>
      let ok' := if ok then Nat.ble 1 k else false
      let stk' := fastStep55 k stk
      let m4' := stepMask4 (fN k) m4
      withStrictNat (invNatStrict k) fun ik =>
        jointFwdNfa4 fN rest ok' stk' m4' (ik :: inv)

def checkJointNfa4Only (acc : Mask4) (fN : Nat → Nfa4Op) (v : Nat) : Bool :=
  match jointFwdNfa4 fN (unpack55Word v) true [0] m4_1 [] with
  | (ok, stk, m4, inv) =>
      if ok then
        match stackCmp3 [0] stk with
        | .neg =>
            if acc.hit m4 then !(evalNfa4Nat acc fN inv)
            else false
        | _ => false
      else false

theorem jointFwdNfa4_spec (fN : Nat → Nfa4Op) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4) (inv : List Nat),
      let r := jointFwdNfa4 fN ns ok stk m4 inv
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalNfa4AuxNat fN m4 ns ∧
      r.2.2.2 = (ns.reverse).map invNat ++ inv
  | [], ok, stk, m4, inv => by
      simp [jointFwdNfa4, decWord, evalWord, evalNfa4AuxNat]
  | k :: rest, ok, stk, m4, inv => by
      simp only [jointFwdNfa4, withStrictNat_eq, invNatStrict_eq]
      have ih := jointFwdNfa4_spec fN rest (if ok then Nat.ble 1 k else false) (fastStep55 k stk)
        (stepMask4 (fN k) m4) (invNat k :: inv)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1]; cases ok <;> simp [List.all]
      · rw [ih.2.1, fastStep55_eq]; rfl
      · rw [ih.2.2.1, evalNfa4AuxNat_cons]
      · rw [ih.2.2.2]; simp [List.reverse_cons, List.append_assoc]

theorem checkJointNfa4Only_sound (acc : Mask4) (fN : Nat → Nfa4Op) {v : Nat}
    (h : checkJointNfa4Only acc fN v = true) :
    checkPdNatWord (unpack55Word v) = true ∧
    evalNfa4Nat acc fN (unpack55Word v) = true ∧
    evalNfa4Nat acc fN (invWordNat (unpack55Word v)) = false := by
  unfold checkJointNfa4Only at h
  have hf := jointFwdNfa4_spec fN (unpack55Word v) true [0] m4_1 []
  rcases heq : jointFwdNfa4 fN (unpack55Word v) true [0] m4_1 [] with ⟨ok, stk, m4, inv⟩
  rw [heq] at h hf; dsimp only at hf
  rcases hf with ⟨hok, hstk, hm4, hinv⟩
  rw [Bool.true_and] at hok; rw [List.append_nil] at hinv
  cases ok with
  | false => cases h
  | true =>
      simp only [ite_true] at h
      cases hcmp : stackCmp3 [0] stk with
      | zero => rw [hcmp] at h; cases h
      | pos => rw [hcmp] at h; cases h
      | neg =>
          rw [hcmp] at h
          cases hacc : acc.hit m4 with
          | false => rw [hacc] at h; cases h
          | true =>
              rw [hacc] at h; simp only [ite_true, Bool.not_eq_true'] at h
              refine ⟨?_, ?_, ?_⟩
              · unfold checkPdNatWord isStrictPdBool; rw [← hok, ← hstk, hcmp]; rfl
              · unfold evalNfa4Nat; rw [← hm4]; exact hacc
              · unfold invWordNat; rw [← hinv]; exact h


namespace FieldK

variable {K : Type} [FieldK K]

def stdBasis {r : Nat} (p : Fin r) : Fin r → K :=
  fun k => if k.val == p.val then one else zero

theorem skipFin_val_ne {r : Nat} (p : Fin (r + 1)) (k : Fin r) :
    (skipFin p k).val ≠ p.val := by
  unfold skipFin
  by_cases h : k.val < p.val
  · simp [h]; omega
  · simp [h]; omega

theorem dot_stdBasis : ∀ {r : Nat} (p : Fin r) (z : Fin r → K),
    dot (stdBasis p) z = z p
  | 0, p, _ => False.elim (Nat.not_lt_zero _ p.isLt)
  | r + 1, p, z => by
      unfold dot
      rw [sumFin_split_pivot p]
      have hp : mul (stdBasis p p) (z p) = z p := by
        unfold stdBasis
        simp only [beq_self_eq_true, ite_true, one_mul]
      have hrest : sumFin r (fun k => mul (stdBasis p (skipFin p k)) (z (skipFin p k))) = zero := by
        have hzero : ∀ k : Fin r, mul (stdBasis p (skipFin p k)) (z (skipFin p k)) = zero := by
          intro k
          have hne : (skipFin p k).val ≠ p.val := skipFin_val_ne p k
          have hbf : ((skipFin p k).val == p.val) = false := beq_false_of_ne hne
          unfold stdBasis
          rw [hbf]
          simp only [Bool.false_eq_true, ite_false, zero_mul]
        rw [sumFin_ext r _ _ hzero, sumFin_zero]
      rw [hp, hrest, add_zero]

theorem dot_eq_zero_of_right_zero {r : Nat} (x z : Fin r → K)
    (hz : ∀ p : Fin r, z p = zero) : dot x z = zero := by
  unfold dot
  rw [sumFin_ext r _ (fun _ => zero) (fun p => by rw [hz p, mul_zero]), sumFin_zero]

theorem matVec_zero {r : Nat} (M : Fin r → Fin r → K) (z : Fin r → K)
    (hz : ∀ p : Fin r, z p = zero) : ∀ p : Fin r, matVec M z p = zero := by
  intro p
  unfold matVec
  rw [sumFin_ext r _ (fun _ => zero) (fun j => by rw [hz j, mul_zero]), sumFin_zero]

/-- `[机证]` GENERAL RIGHT-ANNIHILATOR LEMMA OVER EVERY `[FieldK K]`:
    If `(x_i, y_j)` is an `r × r` triangular block in `K^r` and `z ∈ K^r` is
    right-orthogonal to all `r` rows `x_0, ..., x_{r-1}`, then `z = 0`!
    (Proven in 15 lines with ZERO determinants by extending to an `(r+1) × (r+1)`
    triangular block via `stdBasis p` and invoking `triangular_mxm_dim_ge`!) -/
theorem triangular_right_annihilator_zero {r : Nat}
    (x y : Fin r → Fin r → K) (z : Fin r → K)
    (hdiag : ∀ i : Fin r, dot (x i) (y i) ≠ zero)
    (hupper : ∀ i j : Fin r, i.val < j.val → dot (x i) (y j) = zero)
    (hann : ∀ i : Fin r, dot (x i) z = zero) :
    ∀ p : Fin r, z p = zero := by
  intro p
  by_cases hzp : z p = zero
  · exact hzp
  · exfalso
    let x' : Fin (r + 1) → Fin r → K :=
      fun i => if hi : i.val < r then x ⟨i.val, hi⟩ else stdBasis p
    let y' : Fin (r + 1) → Fin r → K :=
      fun j => if hj : j.val < r then y ⟨j.val, hj⟩ else z
    have hdiag' : ∀ i : Fin (r + 1), dot (x' i) (y' i) ≠ zero := by
      intro i
      by_cases hi : i.val < r
      · simp only [x', y', dif_pos hi]; exact hdiag ⟨i.val, hi⟩
      · simp only [x', y', dif_neg hi, dot_stdBasis]; exact hzp
    have hupper' : ∀ i j : Fin (r + 1), i.val < j.val → dot (x' i) (y' j) = zero := by
      intro i j hij
      have hi : i.val < r := by omega
      by_cases hj : j.val < r
      · simp only [x', y', dif_pos hi, dif_pos hj]; exact hupper ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · simp only [x', y', dif_pos hi, dif_neg hj]; exact hann ⟨i.val, hi⟩
    have hle : r + 1 ≤ r := triangular_mxm_dim_ge r (r + 1) x' y' hdiag' hupper'
    omega

end FieldK

def matVecWord {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) :
    Word → (Fin r → K) → (Fin r → K)
  | [], v => v
  | a :: rest, v => FieldK.matVec (rep.mat a) (matVecWord rep rest v)

def vecMatWord {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) :
    (Fin r → K) → Word → (Fin r → K)
  | x, [] => x
  | x, a :: rest => vecMatWord rep (FieldK.vecMat x (rep.mat a)) rest

theorem bwdVec_append {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (m v : Word) :
    bwdVec rep (m ++ v) = matVecWord rep m (bwdVec rep v) := by
  induction m with
  | nil => rfl
  | cons a rest ih =>
    change FieldK.matVec (rep.mat a) (bwdVec rep (rest ++ v)) =
           FieldK.matVec (rep.mat a) (matVecWord rep rest (bwdVec rep v))
    rw [ih]

theorem fwdVec_eq_vecMatWord {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) :
    ∀ (m : Word) (vec : Fin r → K),
      fwdVec { rep with alpha := vec } m = vecMatWord rep vec m
  | [], _ => rfl
  | a :: rest, vec => fwdVec_eq_vecMatWord rep rest (FieldK.vecMat vec (rep.mat a))

theorem fwdVec_append_vecMatWord {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) (u m : Word) :
    fwdVec rep (u ++ m) = vecMatWord rep (fwdVec rep u) m := by
  rw [fwdVec_append, fwdVec_eq_vecMatWord]

theorem dot_vecMatWord {K : Type} [FieldK K] {r : Nat} (rep : LinearRep K r) :
    ∀ (m : Word) (x y : Fin r → K),
      FieldK.dot (vecMatWord rep x m) y = FieldK.dot x (matVecWord rep m y)
  | [], _, _ => rfl
  | a :: rest, x, y => by
      change FieldK.dot (vecMatWord rep (FieldK.vecMat x (rep.mat a)) rest) y =
             FieldK.dot x (FieldK.matVec (rep.mat a) (matVecWord rep rest y))
      rw [dot_vecMatWord rep rest, FieldK.dot_vecMat]

/-- `[机证]` FACTOR RIGHT-INJECTIVITY FROM AN `r × r` TRIANGULAR WITNESS OVER EVERY `[FieldK K]`:
    If `m` appears as a middle factor of an `r × r` triangular block `((u_i ++ m) ++ v_j)` in `(W, B)`,
    then in EVERY `r`-dimensional representation `rep` certifying `(W, B)`, the word operator
    `matVecWord rep m` has trivial right kernel (`ker(M(m)) = {0}`, hence `M(m) ∈ GL_r(K)`)! -/
theorem theorem_triangular_factor_right_injective {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (W B : Word → Prop) (hcert : SignedPromiseCertifies rep W B)
    (m : Word) (u v : Fin r → Word)
    (hdiag : ∀ i : Fin r, W ((u i ++ m) ++ v i))
    (hupper : ∀ i j : Fin r, i.val < j.val → B ((u i ++ m) ++ v j)) :
    ∀ z : Fin r → K, (∀ p : Fin r, matVecWord rep m z p = FieldK.zero) →
      ∀ p : Fin r, z p = FieldK.zero := by
  intro z hmz
  apply FieldK.triangular_right_annihilator_zero
    (fun i => fwdVec rep (u i ++ m)) (fun j => bwdVec rep (v j)) z
  · intro i; rw [← evalRep_split]; exact hcert.1 _ (hdiag i)
  · intro i j hij; rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij)
  · intro i
    rw [fwdVec_append_vecMatWord, dot_vecMatWord]
    exact FieldK.dot_eq_zero_of_right_zero _ _ hmz



/-- `[机证]` GENERAL 3-FACTOR SEMIGROUP-INVERTIBILITY OBSTRUCTION (`r_K > r`) OVER EVERY `[FieldK K]`:
    If `m1, m2, m3` each appear as middle factors of `r × r` triangular blocks, they are FORCED
    right-injective; peeling `m1, m1, m1, m2, m3` off the annihilated suffix
    `m1 ++ m1 ++ m1 ++ m2 ++ m3 ++ tail` forces `bwdVec rep tail = 0`, contradicting `pre ++ tail ∈ W`! -/
theorem theorem_semigroup_invertibility_rank_gt_3factors (K : Type) [FieldK K] {r : Nat}
    (W B : Word → Prop)
    (u v : Fin r → Word)
    (hdiag : ∀ i : Fin r, W (u i ++ v i))
    (hupper : ∀ i j : Fin r, i.val < j.val → B (u i ++ v j))
    (m1 m2 m3 pre tail : Word)
    (hann : ∀ i : Fin r, B (u i ++ (m1 ++ (m1 ++ (m1 ++ (m2 ++ (m3 ++ tail)))))))
    (hpre : W (pre ++ tail))
    (u1 v1 : Fin r → Word)
    (hdiag1 : ∀ i : Fin r, W ((u1 i ++ m1) ++ v1 i))
    (hupper1 : ∀ i j : Fin r, i.val < j.val → B ((u1 i ++ m1) ++ v1 j))
    (u2 v2 : Fin r → Word)
    (hdiag2 : ∀ i : Fin r, W ((u2 i ++ m2) ++ v2 i))
    (hupper2 : ∀ i j : Fin r, i.val < j.val → B ((u2 i ++ m2) ++ v2 j))
    (u3 v3 : Fin r → Word)
    (hdiag3 : ∀ i : Fin r, W ((u3 i ++ m3) ++ v3 i))
    (hupper3 : ∀ i j : Fin r, i.val < j.val → B ((u3 i ++ m3) ++ v3 j)) :
    ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
  intro rep hcert
  have hb0 : ∀ p : Fin r, bwdVec rep (m1 ++ (m1 ++ (m1 ++ (m2 ++ (m3 ++ tail))))) p = FieldK.zero :=
    FieldK.triangular_right_annihilator_zero
      (fun i => fwdVec rep (u i)) (fun j => bwdVec rep (v j))
      (bwdVec rep (m1 ++ (m1 ++ (m1 ++ (m2 ++ (m3 ++ tail))))))
      (fun i => by rw [← evalRep_split]; exact hcert.1 _ (hdiag i))
      (fun i j hij => by rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij))
      (fun i => by rw [← evalRep_split]; exact hcert.2 _ (hann i))
  have hinj1 := theorem_triangular_factor_right_injective rep W B hcert m1 u1 v1 hdiag1 hupper1
  have hinj2 := theorem_triangular_factor_right_injective rep W B hcert m2 u2 v2 hdiag2 hupper2
  have hinj3 := theorem_triangular_factor_right_injective rep W B hcert m3 u3 v3 hdiag3 hupper3
  rw [bwdVec_append] at hb0
  have hb1 := hinj1 _ hb0
  rw [bwdVec_append] at hb1
  have hb2 := hinj1 _ hb1
  rw [bwdVec_append] at hb2
  have hb3 := hinj1 _ hb2
  rw [bwdVec_append] at hb3
  have hb4 := hinj2 _ hb3
  rw [bwdVec_append] at hb4
  have htail0 := hinj3 _ hb4
  have hzero : evalRep rep (pre ++ tail) = FieldK.zero := by
    rw [evalRep_split]
    exact FieldK.dot_eq_zero_of_right_zero _ _ htail0
  exact hcert.1 _ hpre hzero



-- ============================================================================
-- SECTION 6 (PILLAR 3): UNIVERSAL PARAMETRIC `e2` 3-FACTOR `obs15` RANK-4 THEOREM
--   Over EVERY `[FieldK K]` (char 0 AND finite characteristic!), ANY promise
--   language `(W, B)` containing an abstract `e2`-induced 3-factor non-invertibility
--   schema UNCONDITIONALLY forces `r_K >= 4` (and `r_+ >= 4`, `r_NFA >= 4`)!
-- ============================================================================

/-- Universal peeling lemma for an arbitrary list of right-injective middle factors `fs`:
    if every factor `m ∈ fs` has a `3 × 3` triangular block witnessing right-injectivity,
    then `bwdVec rep (fs.flatten ++ tail) = 0` forces `bwdVec rep tail = 0`! -/
theorem theorem_factor_list_peel_zero {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (W B : Word → Prop) (hcert : SignedPromiseCertifies rep W B)
    (fs : List Word) (tail : Word)
    (hfactors : ∀ m ∈ fs, ∃ (um vm : Fin r → Word),
      (∀ i : Fin r, W ((um i ++ m) ++ vm i)) ∧
      (∀ i j : Fin r, i.val < j.val → B ((um i ++ m) ++ vm j)))
    (hzero : ∀ p : Fin r, bwdVec rep (fs.flatten ++ tail) p = FieldK.zero) :
    ∀ p : Fin r, bwdVec rep tail p = FieldK.zero := by
  induction fs with
  | nil => exact hzero
  | cons m rest ih =>
    have hm := hfactors m (List.mem_cons_self ..)
    rcases hm with ⟨um, vm, hdm, hum⟩
    have hinj := theorem_triangular_factor_right_injective rep W B hcert m um vm hdm hum
    have hzero' : ∀ p : Fin r, matVecWord rep m (bwdVec rep (rest.flatten ++ tail)) p = FieldK.zero := by
      intro p
      have hp := hzero p
      simpa [List.flatten, List.append_assoc, bwdVec_append] using hp
    exact ih (fun m' hm' => hfactors m' (List.mem_cons_of_mem _ hm')) (hinj _ hzero')

/-- `[机证]` GENERAL PARAMETRIC `obs` FACTOR-LIST OBSTRUCTION (`r_K >= r + 1`) OVER EVERY `[FieldK K]`:
    For ANY dimension `r`, ANY promise language `(W, B)`, ANY base `r × r` triangular block `(u, v)`,
    and ANY factor list `fs` whose factors each possess an `r × r` triangular invertibility witness,
    if `u_i ++ (fs.flatten ++ tail) ∈ B` for all `i : Fin r` while `pre ++ tail ∈ W`, then
    NO `r'`-dimensional representation with `r' ≤ r` over ANY field `K` can certify `(W, B)`! -/
theorem theorem_general_factor_list_obs_forces_rK_gt_r (K : Type) [FieldK K] (r : Nat)
    (W B : Word → Prop)
    (u v : Fin r → Word)
    (hdiag : ∀ i : Fin r, W (u i ++ v i))
    (hupper : ∀ i j : Fin r, i.val < j.val → B (u i ++ v j))
    (fs : List Word) (pre tail : Word)
    (hann : ∀ i : Fin r, B (u i ++ (fs.flatten ++ tail)))
    (hpre : W (pre ++ tail))
    (hfactors : ∀ m ∈ fs, ∃ (um vm : Fin r → Word),
      (∀ i : Fin r, W ((um i ++ m) ++ vm i)) ∧
      (∀ i j : Fin r, i.val < j.val → B ((um i ++ m) ++ vm j))) :
    ∀ r' < r + 1, ∀ rep : LinearRep K r', ¬ SignedPromiseCertifies rep W B := by
  intro r' hr' rep hcert
  by_cases hlt : r' < r
  · exact (theorem_triangular_Km_rank_ge_m K r W B u v hdiag hupper).1 r' hlt rep hcert
  · have heq : r = r' := by omega
    rcases heq with rfl
    have hb0 : ∀ p : Fin r, bwdVec rep (fs.flatten ++ tail) p = FieldK.zero :=
      FieldK.triangular_right_annihilator_zero
        (fun i => fwdVec rep (u i)) (fun j => bwdVec rep (v j))
        (bwdVec rep (fs.flatten ++ tail))
        (fun i => by rw [← evalRep_split]; exact hcert.1 _ (hdiag i))
        (fun i j hij => by rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij))
        (fun i => by rw [← evalRep_split]; exact hcert.2 _ (hann i))
    have htail0 := theorem_factor_list_peel_zero rep W B hcert fs tail hfactors hb0
    have hzero : evalRep rep (pre ++ tail) = FieldK.zero := by
      rw [evalRep_split]
      exact FieldK.dot_eq_zero_of_right_zero _ _ htail0
    exact hcert.1 _ hpre hzero


-- ============================================================================
-- SECTION 6 (PILLAR 3): UNIVERSAL ALGEBRAIC DORMANT-VS-ACTIVE `e_m` DICHOTOMY
--   Over EVERY `[FieldK K]` and EVERY `m : Nat` (`1^(m+1)` factor-peeling schema!)
-- ============================================================================

theorem mem_replicate_eq {α : Type} (x : α) : ∀ (n : Nat) (y : α), y ∈ List.replicate n x → y = x
  | 0, _, h => by cases h
  | n + 1, y, h => by
      cases h with
      | head => rfl
      | tail _ hrest => exact mem_replicate_eq x n y hrest

/-- Universal parametric `e_m`-induced 3-factor `1^(m+1)` non-invertibility schema
    for ARBITRARY `m : Nat` (instantiates `m = 2` -> `1^3` of Atlas #20, `m = 3` -> `1^4` of Atlas #22,
    and every higher `m >= 4` uniformly!). -/
structure EmThreeFactorObsSchema (m : Nat) (W B : Word → Prop) where
  u : Fin 3 → Word
  v : Fin 3 → Word
  hdiag : ∀ i : Fin 3, W (u i ++ v i)
  hupper : ∀ i j : Fin 3, i.val < j.val → B (u i ++ v j)
  m1 : Word
  m2 : Word
  m3 : Word
  pre : Word
  tail : Word
  hann : ∀ i : Fin 3, B (u i ++ ((List.replicate (m + 1) m1 ++ [m2, m3]).flatten ++ tail))
  hpre : W (pre ++ tail)
  p1 : Fin 3 → Word
  q1 : Fin 3 → Word
  hdiag1 : ∀ i : Fin 3, W ((p1 i ++ m1) ++ q1 i)
  hupper1 : ∀ i j : Fin 3, i.val < j.val → B ((p1 i ++ m1) ++ q1 j)
  p2 : Fin 3 → Word
  q2 : Fin 3 → Word
  hdiag2 : ∀ i : Fin 3, W ((p2 i ++ m2) ++ q2 i)
  hupper2 : ∀ i j : Fin 3, i.val < j.val → B ((p2 i ++ m2) ++ q2 j)
  p3 : Fin 3 → Word
  q3 : Fin 3 → Word
  hdiag3 : ∀ i : Fin 3, W ((p3 i ++ m3) ++ q3 i)
  hupper3 : ∀ i j : Fin 3, i.val < j.val → B ((p3 i ++ m3) ++ q3 j)

/-- `[机证]` PILLAR 3 UNIVERSAL `e_m` (`∀ m : Nat`) 3-FACTOR RANK-4 THEOREM OVER EVERY `[FieldK K]`:
    For EVERY `m : Nat` and EVERY field `[FieldK K]` (characteristic `0` AND every finite characteristic!),
    ANY promise language `(W, B)` containing an `EmThreeFactorObsSchema m W B`
    UNCONDITIONALLY forces `r_K >= 4`! -/
theorem theorem_general_em_3factor_obs_forces_rK_ge_4_every_field
    (K : Type) [FieldK K] (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    ∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
  have hfs : ∀ f ∈ (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]),
      ∃ (um vm : Fin 3 → Word),
        (∀ i : Fin 3, W ((um i ++ f) ++ vm i)) ∧
        (∀ i j : Fin 3, i.val < j.val → B ((um i ++ f) ++ vm j)) := by
    intro f hf
    rcases List.mem_append.mp hf with hrep | htail
    · have heq : f = S.m1 := mem_replicate_eq S.m1 (m + 1) f hrep
      subst heq; exact ⟨S.p1, S.q1, S.hdiag1, S.hupper1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
      rcases htail with rfl | rfl
      · exact ⟨S.p2, S.q2, S.hdiag2, S.hupper2⟩
      · exact ⟨S.p3, S.q3, S.hdiag3, S.hupper3⟩
  exact theorem_general_factor_list_obs_forces_rK_gt_r K 3 W B S.u S.v S.hdiag S.hupper
    (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]) S.pre S.tail S.hann S.hpre hfs

/-- Corollary over EVERY `[OrderedFieldK K]`: `EmThreeFactorObsSchema m W B` forces `4 <= r_K <= r_+ <= r_NFA`. -/
theorem theorem_general_em_3factor_obs_forces_all_ranks_ge_4
    (K : Type) [OrderedFieldK K] (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  have h4 := theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K m W B S
  exact ⟨h4,
    fun r hr nn hcert => h4 r hr nn.rep hcert,
    fun r hr A hA => h4 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

/-- Abstract schema for ANY Side-A dormant-`e_m` onset promise language `(W, B)`:
    a non-3-colorable conflict graph + a `3 x 3` triangular block + an exact dim-3 `M_3(Z)`
    integer-matrix representation + a certifying `PromiseSafeNFA 4`. -/
structure DormantSideASchema (W B : Word → Prop) where
  n : Nat
  uG : Fin n → Word
  vG : Fin n → Word
  Edge : Fin n → Fin n → Prop
  hnot3 : ∀ c : Fin n → Fin 3, (∀ i j, Edge i j → c i ≠ c j) → False
  hdiagG : ∀ i : Fin n, W (uG i ++ vG i)
  hedgeG : ∀ i j : Fin n, Edge i j → B (uG i ++ vG j)
  u3 : Fin 3 → Word
  v3 : Fin 3 → Word
  hdiag3 : ∀ i : Fin 3, W (u3 i ++ v3 i)
  hupper3 : ∀ i j : Fin 3, i.val < j.val → B (u3 i ++ v3 j)
  opM : SignedLetter → Mat3Op
  hW_M : ∀ w, W w → evalMat3Int opM w ≠ Int.ofNat 0
  hB_M : ∀ w, B w → evalMat3Int opM w = Int.ofNat 0
  A4 : PromiseSafeNFA 4
  hA4 : NFAPromiseCertifies A4 W B

/-- Abstract schema for ANY Side-B active-`e_m` (`1^(m+1)`) promise language `(W, B)`:
    an `EmThreeFactorObsSchema m W B` + a certifying `PromiseSafeNFA 4`. -/
structure ActiveEmSideBSchema (m : Nat) (W B : Word → Prop) where
  obs : EmThreeFactorObsSchema m W B
  A4 : PromiseSafeNFA 4
  hA4 : NFAPromiseCertifies A4 W B

/-- `[机证]` PILLAR 3 CROWN META-THEOREM — UNIVERSAL DORMANT-VS-ACTIVE `e_m` DICHOTOMY:
    Over EVERY `[OrderedFieldK K]`:
    1. **Side A (Dormant `e_m` Invariance)**: ANY `(W, B)` satisfying `DormantSideASchema W B`
       satisfies exact separation `r_K = 3 < 4 = r_+ = r_NFA` (invariant to dormant syntactic `e_m` subterms!).
    2. **Side B (Active `e_m` Rank-4 Collapse)**: For EVERY `m : Nat`, ANY `(W, B)` satisfying
       `ActiveEmSideBSchema m W B` satisfies exact collapse `4 = r_K = r_+ = r_NFA` (with `4 <= r_K`
       holding over EVERY finite-characteristic `[FieldK K]` as well!). -/
theorem theorem_universal_dormant_vs_active_em_dichotomy (K : Type) [OrderedFieldK K] :
    (∀ (W B : Word → Prop) (DA : DormantSideASchema W B),
      (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
      SignedPromiseCertifies (intMat3Rep K DA.opM) W B ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      NonNegPromiseCertifies (nfaToNonNeg K DA.A4) W B ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) ∧
      NFAPromiseCertifies DA.A4 W B) ∧
    (∀ (m : Nat) (W B : Word → Prop) (AB : ActiveEmSideBSchema m W B),
      (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
      SignedPromiseCertifies (nfaToNonNeg K AB.A4).rep W B ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      NonNegPromiseCertifies (nfaToNonNeg K AB.A4) W B ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) ∧
      NFAPromiseCertifies AB.A4 W B) := by
  constructor
  · intro W B DA
    have hrk3 := (theorem_triangular_Km_rank_ge_m K 3 W B DA.u3 DA.v3 DA.hdiag3 DA.hupper3).1
    have hrep3 : SignedPromiseCertifies (intMat3Rep K DA.opM) W B := by
      constructor
      · intro w hw
        rw [intMat3Rep_eval]
        exact OrderedFieldK.intCast_ne_zero_of_ne_zero (DA.hW_M w hw)
      · intro w hw
        rw [intMat3Rep_eval, DA.hB_M w hw]; rfl
    have hnn4 : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
      intro r hr nn hcert
      rcases theorem_nonneg_promise_ge_chromatic K nn W B DA.uG DA.vG DA.Edge hcert DA.hdiagG DA.hedgeG with ⟨c, hc⟩
      exact DA.hnot3 (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
        (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
    have hnfa4 : ∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B :=
      fun r hr A hA => hnn4 r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)
    exact ⟨hrk3, hrep3, hnn4, theorem_nfa_compiles_to_nonneg K DA.A4 W B DA.hA4, hnfa4, DA.hA4⟩
  · intro m W B AB
    have hall := theorem_general_em_3factor_obs_forces_all_ranks_ge_4 K m W B AB.obs
    have hnn := theorem_nfa_compiles_to_nonneg K AB.A4 W B AB.hA4
    exact ⟨hall.1, hnn, hall.2.1, hnn, hall.2.2, AB.hA4⟩


-- ============================================================================

-- ============================================================================
-- SECTION 7: 12-BIT WORD UNPACKER (`radix = 4096`) + `T4096` + `invKill` ACCELERATOR
-- ============================================================================

-- 12-bit GMP word unpacker (`radix = 4096`, `B96_65 = 4096^8`, length field `< 1024`)
def B96_65 : Nat := 79228162514264337593543950336

def unpack72WordAcc : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 8, n, acc =>
      withStrictNat (Nat.mod n B96_65) fun c =>
      withStrictNat (Nat.div n B96_65) fun n' =>
      withStrictNat (Nat.mod c 4096) fun a0 =>
      withStrictNat (Nat.div c 4096) fun c1 =>
      withStrictNat (Nat.mod c1 4096) fun a1 =>
      withStrictNat (Nat.div c1 4096) fun c2 =>
      withStrictNat (Nat.mod c2 4096) fun a2 =>
      withStrictNat (Nat.div c2 4096) fun c3 =>
      withStrictNat (Nat.mod c3 4096) fun a3 =>
      withStrictNat (Nat.div c3 4096) fun c4 =>
      withStrictNat (Nat.mod c4 4096) fun a4 =>
      withStrictNat (Nat.div c4 4096) fun c5 =>
      withStrictNat (Nat.mod c5 4096) fun a5 =>
      withStrictNat (Nat.div c5 4096) fun c6 =>
      withStrictNat (Nat.mod c6 4096) fun a6 =>
      withStrictNat (Nat.div c6 4096) fun a7 =>
        unpack72WordAcc k n' (a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: acc)
  | k + 1, n, acc =>
      withStrictNat (Nat.mod n 4096) fun a0 =>
      withStrictNat (Nat.div n 4096) fun n' =>
        unpack72WordAcc k n' (a0 :: acc)

def unpack72Word (v : Nat) : List Nat :=
  unpack72WordAcc (Nat.mod v 1024) (Nat.div v 1024) []

def Nfa4Op.isZeroOp : Nfa4Op → Bool
  | .zero => true
  | _ => false

theorem Nfa4Op.eq_zero_of_isZeroOp {op : Nfa4Op} (h : op.isZeroOp = true) : op = .zero := by
  cases op <;> first | rfl | cases h

theorem evalNfa4AuxNat_m4_0_of_mem (f : Nat → Nfa4Op) :
    ∀ (ns : List Nat) (m : Mask4), (∃ k ∈ ns, f k = .zero) → evalNfa4AuxNat f m ns = m4_0
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | a :: rest, m, ⟨k, hmem, hfz⟩ => by
      rw [evalNfa4AuxNat_cons]
      cases hmem with
      | head => rw [hfz]; exact evalNfa4AuxNat_m4_0 f rest
      | tail _ hrest => exact evalNfa4AuxNat_m4_0_of_mem f rest _ ⟨k, hrest, hfz⟩

theorem hit_m4_0 (acc : Mask4) : acc.hit m4_0 = false := by
  rcases acc with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

def okStep64 (k : Nat) (ok : Bool) : Bool :=
  match k with | 0 => false | _ => ok

theorem okStep64_eq (k : Nat) (ok : Bool) : okStep64 k ok = (if ok then Nat.ble 1 k else false) := by
  cases k with
  | zero => cases ok <;> rfl
  | succ n => cases ok with
    | false => rfl
    | true =>
      have hb : Nat.ble 1 (n + 1) = true := Nat.ble_eq.mpr (Nat.succ_le_succ (Nat.zero_le n))
      simp [okStep64, hb]

def fastStep64 (k : Nat) (s : Stack) : Stack :=
  match k with
  | 1 => fastAtomNeg 1 s
  | 2 => fastAtomPos 1 s
  | _ => fastStep55 k s

theorem fastStep64_eq (k : Nat) (s : Stack) : fastStep64 k s = stepLetter (decLetter k) s := by
  cases k with
  | zero => exact fastStep55_eq 0 s
  | succ k1 => cases k1 with
    | zero => simp [fastStep64, decLetter, stepLetter, fastAtomNeg_eq]
    | succ k2 => cases k2 with
      | zero => simp [fastStep64, decLetter, stepLetter, fastAtomPos_eq]
      | succ _ => unfold fastStep64; exact fastStep55_eq _ s

def invNatFast64 (k : Nat) : Nat :=
  match k with
  | 1 => 2
  | 2 => 1
  | _ => invNatStrict k

theorem invNatFast64_eq (k : Nat) : invNatFast64 k = invNat k := by
  cases k with
  | zero => rfl
  | succ k1 => cases k1 with
    | zero => rfl
    | succ k2 => cases k2 with
      | zero => rfl
      | succ _ => unfold invNatFast64; exact invNatStrict_eq _

structure Nfa4Entry where
  nfaOp : Nfa4Op
  invKill : Bool

structure T2048 (α : Type) where
  lo : T1024 α
  hi : T1024 α

def getT2048 {α : Type} (t : T2048 α) (d : α) (k : Nat) : α :=
  match Nat.blt k 1024 with
  | true => getT1024 t.lo d k
  | false => withStrictNat (Nat.sub k 1024) fun k' => getT1024 t.hi d k'

structure T4096 (α : Type) where
  lo : T2048 α
  hi : T2048 α

def getT4096 {α : Type} (t : T4096 α) (d : α) (k : Nat) : α :=
  match Nat.blt k 2048 with
  | true => getT2048 t.lo d k
  | false => withStrictNat (Nat.sub k 2048) fun k' => getT2048 t.hi d k'

def checkNfaInvKillEntry (fE : Nat → Nfa4Entry) (k : Nat) : Bool :=
  if (fE k).invKill then (fE (invNat k)).nfaOp.isZeroOp else true

def checkNfaInvKillPow2 (fE : Nat → Nfa4Entry) : Nat → Nat → Bool
  | 0, lo => checkNfaInvKillEntry fE lo
  | d + 1, lo => checkNfaInvKillPow2 fE d lo && checkNfaInvKillPow2 fE d (lo + 2 ^ d)

theorem checkNfaInvKillPow2_sound (fE : Nat → Nfa4Entry) :
    ∀ (d lo : Nat), checkNfaInvKillPow2 fE d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → checkNfaInvKillEntry fE k = true
  | 0, lo, h, k, h1, h2 => by
      have heq : k = lo := by omega
      subst heq; exact h
  | d + 1, lo, h, k, h1, h2 => by
      simp only [checkNfaInvKillPow2, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        change 2 ^ d * 2 = 2 ^ d + 2 ^ d; omega
      by_cases hlt : k < lo + 2 ^ d
      · exact checkNfaInvKillPow2_sound fE d lo h.1 k h1 hlt
      · exact checkNfaInvKillPow2_sound fE d (lo + 2 ^ d) h.2 k (by omega) (by omega)

theorem getT512_ge {α : Type} (t : T512 α) (d : α) {k : Nat} (hk : 512 ≤ k) :
    getT512 t d k = d := by
  unfold getT512
  have hblt : Nat.blt k 512 = false := by
    cases hb : Nat.blt k 512
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  rw [hblt]

theorem getT1024_ge {α : Type} (t : T1024 α) (d : α) {k : Nat} (hk : 1024 ≤ k) :
    getT1024 t d k = d := by
  unfold getT1024
  have hblt : Nat.blt k 512 = false := by
    cases hb : Nat.blt k 512
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  rw [hblt, withStrictNat_eq]
  exact getT512_ge t.hi d (by change 512 ≤ k - 512; omega)

theorem getT2048_ge {α : Type} (t : T2048 α) (d : α) {k : Nat} (hk : 2048 ≤ k) :
    getT2048 t d k = d := by
  unfold getT2048
  have hblt : Nat.blt k 1024 = false := by
    cases hb : Nat.blt k 1024
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  rw [hblt, withStrictNat_eq]
  exact getT1024_ge t.hi d (by change 1024 ≤ k - 1024; omega)

theorem getT4096_ge {α : Type} (t : T4096 α) (d : α) {k : Nat} (hk : 4096 ≤ k) :
    getT4096 t d k = d := by
  unfold getT4096
  have hblt : Nat.blt k 2048 = false := by
    cases hb : Nat.blt k 2048
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  rw [hblt, withStrictNat_eq]
  exact getT2048_ge t.hi d (by change 2048 ≤ k - 2048; omega)

def jointFwdNfa4Killed (fE : Nat → Nfa4Entry) :
    List Nat → Bool → Stack → Mask4 → Bool → List Nat →
    (Bool × Stack × Mask4 × Bool × List Nat)
  | [], ok, stk, m4, rk, inv => (ok, stk, m4, rk, inv)
  | k :: rest, ok, stk, m4, rk, inv =>
      let ok' := okStep64 k ok
      let stk' := fastStep64 k stk
      match fE k with
      | ⟨opN, ikill⟩ =>
          let m4' := stepMask4 opN m4
          match rk with
          | true => jointFwdNfa4Killed fE rest ok' stk' m4' true []
          | false =>
              match ikill with
              | true => jointFwdNfa4Killed fE rest ok' stk' m4' true []
              | false =>
                  withStrictNat (invNatFast64 k) fun ik =>
                    jointFwdNfa4Killed fE rest ok' stk' m4' false (ik :: inv)

def checkJointNfa4Killed (acc : Mask4) (fE : Nat → Nfa4Entry) (v : Nat) : Bool :=
  match jointFwdNfa4Killed fE (unpack72Word v) true [0] m4_1 false [] with
  | (ok, stk, m4, rk, inv) =>
      if ok then
        match stackCmp3 [0] stk with
        | .neg =>
            if acc.hit m4 then
              if rk then true
              else !(evalNfa4Nat acc (fun k => (fE k).nfaOp) inv)
            else false
        | _ => false
      else false

theorem jointFwdNfa4Killed_spec (fE : Nat → Nfa4Entry) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4) (rk : Bool) (inv : List Nat),
      let r := jointFwdNfa4Killed fE ns ok stk m4 rk inv
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4 ns ∧
      (r.2.2.2.1 = true → rk = true ∨ ∃ k ∈ ns, (fE k).invKill = true) ∧
      (r.2.2.2.1 = false → rk = false ∧ r.2.2.2.2 = (ns.reverse).map invNat ++ inv)
  | [], ok, stk, m4, rk, inv => by
      simp [jointFwdNfa4Killed, decWord, evalWord, evalNfa4AuxNat]
  | k :: rest, ok, stk, m4, rk, inv => by
      unfold jointFwdNfa4Killed
      cases he : fE k with
      | mk opN ikill =>
        dsimp only
        have hfkN : (fE k).nfaOp = opN := by rw [he]
        have hfkI : (fE k).invKill = ikill := by rw [he]
        cases rk with
        | true =>
          have ih := jointFwdNfa4Killed_spec fE rest (okStep64 k ok) (fastStep64 k stk) (stepMask4 opN m4) true []
          refine ⟨?_, ?_, ?_, fun _ => Or.inl rfl, fun hf => absurd (ih.2.2.2.2 hf).1 (by decide)⟩
          · rw [ih.1, okStep64_eq]; cases ok <;> simp [List.all]
          · rw [ih.2.1, fastStep64_eq]; rfl
          · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfkN]
        | false =>
          cases ikill with
          | true =>
            have ih := jointFwdNfa4Killed_spec fE rest (okStep64 k ok) (fastStep64 k stk) (stepMask4 opN m4) true []
            refine ⟨?_, ?_, ?_, fun _ => Or.inr ⟨k, List.Mem.head _, hfkI⟩, fun hf => absurd (ih.2.2.2.2 hf).1 (by decide)⟩
            · rw [ih.1, okStep64_eq]; cases ok <;> simp [List.all]
            · rw [ih.2.1, fastStep64_eq]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfkN]
          | false =>
            simp only [withStrictNat_eq, invNatFast64_eq]
            have ih := jointFwdNfa4Killed_spec fE rest (okStep64 k ok) (fastStep64 k stk) (stepMask4 opN m4) false (invNat k :: inv)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1, okStep64_eq]; cases ok <;> simp [List.all]
            · rw [ih.2.1, fastStep64_eq]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfkN]
            · intro ht; rcases ih.2.2.2.1 ht with hbad | ⟨k', hmem, hk'⟩
              · cases hbad
              · exact Or.inr ⟨k', List.Mem.tail _ hmem, hk'⟩
            · intro hf; exact ⟨trivial, by rw [(ih.2.2.2.2 hf).2]; simp [List.reverse_cons, List.append_assoc]⟩

theorem checkJointNfa4Killed_sound (acc : Mask4) (fE : Nat → Nfa4Entry)
    (hkill : ∀ k : Nat, (fE k).invKill = true → (fE (invNat k)).nfaOp = .zero)
    {v : Nat} (h : checkJointNfa4Killed acc fE v = true) :
    checkPdNatWord (unpack72Word v) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (unpack72Word v) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (invWordNat (unpack72Word v)) = false := by
  unfold checkJointNfa4Killed at h
  have hf := jointFwdNfa4Killed_spec fE (unpack72Word v) true [0] m4_1 false []
  rcases heq : jointFwdNfa4Killed fE (unpack72Word v) true [0] m4_1 false [] with ⟨ok, stk, m4, rk, inv⟩
  rw [heq] at h hf; dsimp only at hf
  rcases hf with ⟨hok, hstk, hm4, hrkt, hrkf⟩
  rw [Bool.true_and] at hok
  cases ok with
  | false => cases h
  | true =>
      simp only [ite_true] at h
      cases hcmp : stackCmp3 [0] stk with
      | zero => rw [hcmp] at h; cases h
      | pos => rw [hcmp] at h; cases h
      | neg =>
          rw [hcmp] at h
          cases hacc : acc.hit m4 with
          | false => rw [hacc] at h; cases h
          | true =>
              rw [hacc] at h; simp only [ite_true] at h
              cases rk with
              | true =>
                rcases hrkt rfl with hbad | ⟨k, hmem, hik⟩
                · cases hbad
                · have hkz := hkill k hik
                  have hmemInv : invNat k ∈ invWordNat (unpack72Word v) := by
                    unfold invWordNat
                    exact List.mem_map_of_mem (List.mem_reverse.mpr hmem)
                  have hn0 : evalNfa4AuxNat (fun j => (fE j).nfaOp) m4_1 (invWordNat (unpack72Word v)) = m4_0 :=
                    evalNfa4AuxNat_m4_0_of_mem _ _ _ ⟨invNat k, hmemInv, hkz⟩
                  refine ⟨?_, ?_, ?_⟩
                  · unfold checkPdNatWord isStrictPdBool; rw [← hok, ← hstk, hcmp]; rfl
                  · unfold evalNfa4Nat; rw [← hm4]; exact hacc
                  · unfold evalNfa4Nat; rw [hn0]; exact hit_m4_0 acc
              | false =>
                simp only [Bool.false_eq_true, ite_false, Bool.not_eq_true'] at h
                have hinv := (hrkf rfl).2; rw [List.append_nil] at hinv
                refine ⟨?_, ?_, ?_⟩
                · unfold checkPdNatWord isStrictPdBool; rw [← hok, ← hstk, hcmp]; rfl
                · unfold evalNfa4Nat; rw [← hm4]; exact hacc
                · unfold invWordNat; rw [← hinv]; exact h


-- ============================================================================

-- ============================================================================

-- SECTION 9 (PILLAR 3): SINGLE-WORD `4 -> 5` RANK PHASE-TRANSITION CLIFF (`ZeroC_k5_d6_e1`)
--   `W = 828` (`1,656` unfiltered words): EXACT `4 = r_K = r_+ = r_NFA` (sub-`K_4` + certified `NFA4`)
--   `W = 829` (`1,658` unfiltered words, +1 word `W[828]`): upper-triangular `K_5` `(0,39,653,1875,2111)`
--     UNCONDITIONALLY FORCES `5 <= r_K` over EVERY `[FieldK K]` AND `5 <= r_+ <= r_NFA`!
-- ============================================================================

def utZc5E1Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.var 0)))))) (.app (.var 1) (.var 0))))))))))
def utLeftChain6 (idx : Nat) : UTerm := .app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)
def utZeroC5D6E1 : UTerm := .app (.lam (utLeftChain6 0)) utZc5E1Body

theorem utZeroC5D6E1_isClosed : utZeroC5D6E1.isClosed 0 = true := rfl
theorem utZeroC5D6E1_astSize : utZeroC5D6E1.astSize = 41 := rfl

private def zc5_d8 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def zc5_d64 : T64 Nfa4Entry := T64.mk zc5_d8 zc5_d8 zc5_d8 zc5_d8 zc5_d8 zc5_d8 zc5_d8 zc5_d8
private def zc5_d512 : T512 Nfa4Entry := T512.mk zc5_d64 zc5_d64 zc5_d64 zc5_d64 zc5_d64 zc5_d64 zc5_d64 zc5_d64
private def zc5_8_0_0_0 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨(.mat m4_1 m4_1 m4_0 m4_1), false⟩
private def zc5_8_0_0_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_0 m4_2 m4_8), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_12 m4_4 m4_0), false⟩ ⟨(.mat m4_4 m4_3 m4_0 m4_8), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def zc5_8_0_0_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_8_0_0_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_8_0_0_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_14 m4_5 m4_3 m4_4), false⟩ ⟨(.mat m4_2 m4_4 m4_1 m4_11), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def zc5_64_0_0 : T64 Nfa4Entry := T64.mk zc5_8_0_0_0 zc5_8_0_0_1 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_6 zc5_8_0_0_7
private def zc5_8_0_1_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨(.mat m4_8 m4_4 m4_2 m4_15), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def zc5_8_0_1_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_8 m4_11 m4_1 m4_6), false⟩ ⟨(.mat m4_2 m4_1 m4_8 m4_3), false⟩ ⟨(.mat m4_8 m4_7 m4_4 m4_1), false⟩ ⟨(.mat m4_2 m4_5 m4_6 m4_15), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_10 m4_1 m4_8 m4_12), false⟩
private def zc5_8_0_1_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_8 m4_3 m4_2 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_8_0_1_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_0 m4_1 m4_1), false⟩ ⟨(.mat m4_0 m4_9 m4_0 m4_1), false⟩ ⟨.full, true⟩
private def zc5_8_0_1_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_13 m4_4 m4_14 m4_6), false⟩ ⟨(.mat m4_0 m4_12 m4_2 m4_3), false⟩ ⟨(.mat m4_5 m4_8 m4_4 m4_1), false⟩ ⟨(.mat m4_3 m4_8 m4_2 m4_8), false⟩ ⟨.full, true⟩
private def zc5_8_0_1_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_15 m4_6 m4_4 m4_1), false⟩ ⟨(.mat m4_8 m4_2 m4_9 m4_12), false⟩ ⟨(.mat m4_4 m4_10 m4_9 m4_0), false⟩ ⟨(.mat m4_0 m4_9 m4_0 m4_12), false⟩ ⟨.full, true⟩
private def zc5_8_0_1_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_4 m4_5 m4_4 m4_0), false⟩ ⟨(.mat m4_4 m4_10 m4_0 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_8 m4_2 m4_14 m4_5), false⟩
private def zc5_8_0_1_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_10 m4_2 m4_5 m4_0), false⟩ ⟨.id, false⟩ ⟨(.mat m4_1 m4_8 m4_4 m4_12), false⟩ ⟨(.mat m4_9 m4_8 m4_4 m4_4), false⟩ ⟨(.mat m4_0 m4_9 m4_5 m4_4), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_64_0_1 : T64 Nfa4Entry := T64.mk zc5_8_0_1_0 zc5_8_0_1_1 zc5_8_0_1_2 zc5_8_0_1_3 zc5_8_0_1_4 zc5_8_0_1_5 zc5_8_0_1_6 zc5_8_0_1_7
private def zc5_8_0_2_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_12 m4_9 m4_14 m4_9), false⟩ ⟨(.mat m4_11 m4_4 m4_2 m4_12), false⟩ ⟨(.mat m4_2 m4_2 m4_2 m4_1), false⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_5 m4_10 m4_6 m4_12), false⟩
private def zc5_8_0_2_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_5 m4_1 m4_2 m4_6), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_3 m4_13 m4_4), false⟩ ⟨(.mat m4_0 m4_4 m4_1 m4_6), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_4 m4_0 m4_0), false⟩
private def zc5_8_0_2_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_2 m4_0 m4_0 m4_3), false⟩ ⟨(.mat m4_1 m4_4 m4_1 m4_0), false⟩ ⟨(.mat m4_0 m4_13 m4_0 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_5 m4_4 m4_0), false⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_8), false⟩ ⟨(.mat m4_4 m4_12 m4_2 m4_5), false⟩
private def zc5_8_0_2_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_5 m4_1 m4_8 m4_10), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_0 m4_4 m4_0), false⟩ ⟨(.mat m4_0 m4_6 m4_3 m4_8), false⟩ ⟨(.mat m4_0 m4_0 m4_4 m4_9), false⟩
private def zc5_8_0_2_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_8 m4_5 m4_4), false⟩ ⟨(.mat m4_4 m4_4 m4_5 m4_5), false⟩ ⟨(.mat m4_0 m4_10 m4_2 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_8_0_2_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_5 m4_4 m4_6 m4_14), false⟩ ⟨(.mat m4_1 m4_0 m4_2 m4_4), false⟩ ⟨.full, false⟩ ⟨(.mat m4_13 m4_5 m4_11 m4_2), false⟩ ⟨(.mat m4_12 m4_5 m4_0 m4_12), false⟩ ⟨(.mat m4_5 m4_2 m4_5 m4_13), false⟩ ⟨(.mat m4_2 m4_10 m4_0 m4_12), false⟩
private def zc5_8_0_2_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_3 m4_4 m4_0 m4_11), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_6 m4_3 m4_6), false⟩
private def zc5_8_0_2_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_6 m4_14 m4_6 m4_6), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_64_0_2 : T64 Nfa4Entry := T64.mk zc5_8_0_2_0 zc5_8_0_2_1 zc5_8_0_2_2 zc5_8_0_2_3 zc5_8_0_2_4 zc5_8_0_2_5 zc5_8_0_2_6 zc5_8_0_2_7
private def zc5_8_0_3_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_4 m4_2 m4_6 m4_4), false⟩ ⟨(.mat m4_12 m4_6 m4_11 m4_0), false⟩ ⟨(.mat m4_4 m4_4 m4_2 m4_10), false⟩ ⟨(.mat m4_12 m4_3 m4_4 m4_7), false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_2), false⟩ ⟨.full, true⟩
private def zc5_8_0_3_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_4 m4_0 m4_6), false⟩
private def zc5_8_0_3_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_4 m4_8 m4_3), false⟩ ⟨(.mat m4_10 m4_0 m4_6 m4_6), false⟩ ⟨(.mat m4_0 m4_8 m4_4 m4_1), false⟩ ⟨.full, false⟩ ⟨(.mat m4_4 m4_1 m4_0 m4_14), false⟩ ⟨(.mat m4_15 m4_6 m4_6 m4_2), false⟩ ⟨(.mat m4_4 m4_4 m4_2 m4_8), false⟩ ⟨(.mat m4_2 m4_1 m4_0 m4_2), false⟩
private def zc5_8_0_3_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_6 m4_0 m4_0), false⟩ ⟨(.mat m4_2 m4_2 m4_10 m4_2), false⟩ ⟨(.mat m4_2 m4_6 m4_2 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_8_0_3_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_14 m4_12 m4_0 m4_0), false⟩ ⟨(.mat m4_0 m4_12 m4_0 m4_4), false⟩ ⟨(.mat m4_5 m4_0 m4_4 m4_10), false⟩ ⟨(.mat m4_4 m4_6 m4_0 m4_9), false⟩ ⟨(.mat m4_11 m4_8 m4_12 m4_0), false⟩ ⟨(.mat m4_5 m4_0 m4_1 m4_9), false⟩ ⟨.full, false⟩
private def zc5_8_0_3_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_1 m4_0 m4_0), false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_9 m4_3 m4_0), false⟩ ⟨.full, false⟩ ⟨(.mat m4_5 m4_2 m4_7 m4_9), false⟩ ⟨(.mat m4_0 m4_1 m4_14 m4_5), false⟩ ⟨(.mat m4_14 m4_1 m4_5 m4_13), false⟩ ⟨(.mat m4_15 m4_9 m4_13 m4_5), false⟩
private def zc5_8_0_3_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_9 m4_12 m4_10), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_10 m4_12 m4_8), false⟩ ⟨(.mat m4_5 m4_15 m4_0 m4_4), false⟩ ⟨(.mat m4_6 m4_0 m4_0 m4_8), false⟩
private def zc5_8_0_3_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_8 m4_12 m4_8 m4_10), false⟩ ⟨(.mat m4_9 m4_9 m4_6 m4_0), false⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_8), false⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_5), false⟩ ⟨(.mat m4_0 m4_2 m4_0 m4_8), false⟩ ⟨.full, false⟩ ⟨(.mat m4_9 m4_14 m4_0 m4_1), false⟩ ⟨.full, true⟩
private def zc5_64_0_3 : T64 Nfa4Entry := T64.mk zc5_8_0_3_0 zc5_8_0_3_1 zc5_8_0_3_2 zc5_8_0_3_3 zc5_8_0_3_4 zc5_8_0_3_5 zc5_8_0_3_6 zc5_8_0_3_7
private def zc5_8_0_4_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_4 m4_0 m4_12 m4_14), false⟩ ⟨(.mat m4_4 m4_4 m4_0 m4_6), false⟩ ⟨(.mat m4_6 m4_10 m4_11 m4_6), false⟩ ⟨(.mat m4_4 m4_3 m4_12 m4_4), false⟩ ⟨(.mat m4_2 m4_6 m4_4 m4_4), false⟩ ⟨(.mat m4_0 m4_2 m4_5 m4_8), false⟩ ⟨.full, true⟩
private def zc5_8_0_4_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_1 m4_6 m4_5 m4_12), false⟩ ⟨(.mat m4_4 m4_5 m4_6 m4_7), false⟩
private def zc5_8_0_4_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_0 m4_0 m4_14), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_12 m4_15 m4_9 m4_12), false⟩ ⟨(.mat m4_7 m4_0 m4_0 m4_15), false⟩ ⟨(.mat m4_15 m4_12 m4_13 m4_12), false⟩ ⟨(.mat m4_1 m4_7 m4_1 m4_9), false⟩ ⟨.full, true⟩
private def zc5_8_0_4_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_4 m4_1 m4_6 m4_11), false⟩
private def zc5_8_0_4_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_0 m4_15 m4_13), false⟩ ⟨(.mat m4_9 m4_13 m4_0 m4_14), false⟩ ⟨(.mat m4_0 m4_4 m4_1 m4_11), false⟩ ⟨.full, false⟩ ⟨(.mat m4_11 m4_4 m4_10 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_9 m4_6 m4_6 m4_7), false⟩
private def zc5_8_0_4_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_0 m4_0 m4_13), false⟩ ⟨(.mat m4_2 m4_0 m4_14 m4_10), false⟩ ⟨(.mat m4_4 m4_0 m4_0 m4_9), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_10 m4_13 m4_13 m4_6), false⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_8), false⟩ ⟨(.mat m4_3 m4_4 m4_0 m4_3), false⟩
private def zc5_8_0_4_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_8 m4_1 m4_0), false⟩ ⟨(.mat m4_3 m4_0 m4_3 m4_2), false⟩ ⟨(.mat m4_3 m4_13 m4_4 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_8_0_4_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_4 m4_12 m4_8), false⟩
private def zc5_64_0_4 : T64 Nfa4Entry := T64.mk zc5_8_0_4_0 zc5_8_0_4_1 zc5_8_0_4_2 zc5_8_0_4_3 zc5_8_0_4_4 zc5_8_0_4_5 zc5_8_0_4_6 zc5_8_0_4_7
private def zc5_8_0_5_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_1 m4_8 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_15 m4_4 m4_4 m4_8), false⟩ ⟨(.mat m4_5 m4_0 m4_3 m4_0), false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_0 m4_7 m4_0), false⟩ ⟨.full, true⟩
private def zc5_8_0_5_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_2 m4_6 m4_2 m4_8), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_13 m4_9 m4_9 m4_12), false⟩
private def zc5_8_0_5_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_14 m4_15 m4_4 m4_15), false⟩ ⟨(.mat m4_12 m4_9 m4_6 m4_11), false⟩ ⟨(.mat m4_0 m4_0 m4_8 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_8_0_5_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_7 m4_10 m4_1), false⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_14), false⟩ ⟨.full, true⟩
private def zc5_8_0_5_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_0 m4_8 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), false⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_1), false⟩ ⟨.full, false⟩
private def zc5_8_0_5_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_2 m4_8 m4_9 m4_14), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_3 m4_6 m4_3 m4_3), false⟩ ⟨(.mat m4_4 m4_5 m4_0 m4_4), false⟩ ⟨.full, true⟩
private def zc5_8_0_5_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_0 m4_4 m4_14 m4_0), false⟩ ⟨(.mat m4_0 m4_5 m4_5 m4_15), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_64_0_5 : T64 Nfa4Entry := T64.mk zc5_8_0_5_0 zc5_8_0_5_1 zc5_8_0_5_2 zc5_8_0_5_3 zc5_8_0_5_4 zc5_8_0_5_5 zc5_8_0_5_6 zc5_8_0_0_2
private def zc5_8_0_6_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_3 m4_9 m4_4 m4_2), false⟩ ⟨(.mat m4_3 m4_4 m4_15 m4_5), false⟩ ⟨(.mat m4_6 m4_6 m4_1 m4_10), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_8_0_6_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_3 m4_13 m4_8 m4_5), false⟩ ⟨(.mat m4_4 m4_4 m4_12 m4_4), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_8_0_6_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_2 m4_1 m4_2), false⟩ ⟨.full, true⟩
private def zc5_8_0_6_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_14 m4_15 m4_12 m4_10), false⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩
private def zc5_8_0_6_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_7 m4_10 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def zc5_64_0_6 : T64 Nfa4Entry := T64.mk zc5_8_0_6_0 zc5_8_0_6_1 zc5_8_0_0_2 zc5_8_0_6_3 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_6_6 zc5_8_0_6_7
private def zc5_64_0_7 : T64 Nfa4Entry := T64.mk zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2
private def zc5_512_0 : T512 Nfa4Entry := T512.mk zc5_64_0_0 zc5_64_0_1 zc5_64_0_2 zc5_64_0_3 zc5_64_0_4 zc5_64_0_5 zc5_64_0_6 zc5_64_0_7
private def zc5_8_1_0_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def zc5_8_1_0_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def zc5_64_1_0 : T64 Nfa4Entry := T64.mk zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_0_0_2 zc5_8_1_0_4 zc5_8_0_0_2 zc5_8_1_0_6 zc5_8_0_0_2
private def zc5_8_1_1_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def zc5_64_1_1 : T64 Nfa4Entry := T64.mk zc5_8_1_1_0 zc5_d8 zc5_d8 zc5_d8 zc5_d8 zc5_d8 zc5_d8 zc5_d8
private def zc5_512_1 : T512 Nfa4Entry := T512.mk zc5_64_1_0 zc5_64_1_1 zc5_d64 zc5_d64 zc5_d64 zc5_d64 zc5_d64 zc5_d64
private def zc5Tbl : T1024 Nfa4Entry := T1024.mk zc5_512_0 zc5_512_1
def zc5Nfa4EntryNat (k : Nat) : Nfa4Entry :=
  match k with
  | 0 => ⟨.id, false⟩
  | 1 => ⟨.id, false⟩
  | 2 => ⟨.id, false⟩
  | _ => getT1024 zc5Tbl ⟨.id, false⟩ k
def zc5Nfa4OpNat (k : Nat) : Nfa4Op := (zc5Nfa4EntryNat k).nfaOp
def zc5NFA4_828 : PromiseSafeNFA 4 := nfa4OfOp m4_7 (fun l => zc5Nfa4OpNat (encLetter l))

theorem zc5Nfa4EntryNat_invKill_sound : ∀ k : Nat, (zc5Nfa4EntryNat k).invKill = true →
    (zc5Nfa4EntryNat (invNat k)).nfaOp = .zero := by
  have hlo : checkNfaInvKillPow2 zc5Nfa4EntryNat 10 0 = true := Eq.refl true
  intro k hk
  by_cases hlt : k < 1024
  · have hc := checkNfaInvKillPow2_sound zc5Nfa4EntryNat 10 0 hlo k (Nat.zero_le k) (by omega)
    unfold checkNfaInvKillEntry at hc
    rw [hk] at hc; simp only [ite_true] at hc
    exact Nfa4Op.eq_zero_of_isZeroOp hc
  · have hge : 1024 ≤ k := by omega
    have heq : zc5Nfa4EntryNat k = getT1024 zc5Tbl ⟨.id, false⟩ k := by
      cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
    rw [heq, getT1024_ge zc5Tbl ⟨.id, false⟩ hge] at hk; cases hk

def zc5Chunk_0 : List Nat := [
  4372529256418249322880764231106088425939615273662887656744807362391386969046049697036615513555974410977840638732258902528072483864848084024431466260111165751025734011859820701245796836995484776904941915726538301104098376651550893038305475463942025107120429243745301258640108630450446880332467710615116749597350294994048732513633147495538958118404526855909607242546991617774415881452978488905174058119358598880012558446468562007919394250789940629446972541842021628353294296805730744920103475367793649852194844238205724738937034820026069426310126376535586199933261622782915031637335803068126606193287554626430181533049114182383617136893842718859275123478657599370699407709211583594111825879321922921999371432045522156910135749017655598065660298049268149962948505152126285946395589331651838965052748567118069342192329899034490955574324423756562067620420033828637142789370312428338536234618102,
  126292243551850383171048852398606760139246888526742252209577490523183753857918205460858840446315745956306173617572487620030861372788714959171331716025804147063135402549878632039027785998541699116276126546563043044880000793764407963105589751921054296844037786668601199792181682101718201166439667332972569303065801591427778219822974917115578216211918317871385019136095415552143103943459627185554892194731213622213970759637576635470402581289865882814109345536723573235185053416773658985062443448083782474177193002024576717012658620543789096690639332000938981245118608093601653968727867334343439380266477524059724713130,
  1199216554410591421971184344073586647871471372536123044790756462522584789881420670862987396719822359214869463812777661114033198436571311949506361033108814043441712799780836394888660498126978348306804010698993187053647779848441117595840309573346740527082984396793455185233715209539027046622776038293339794271417485926611432632566460313708264790138783330205311524028455335941001858209437138539168903633242363770143199646556202155136543176141422522896728010295083537791056525267316303761649102995487861997906935096559121655229284913372075281533527657624,
  11387242034242412628833602613468456325803856874297226802543702257948088550750940889624862126640857297306206659858317379955644186129321891275020027623635781034490621327729283396592887469420784508676401956301851171755835837225027783667426392972204436327600199773150664256778731530740716863903948361702709745295351097625682042365306082786374664498655515655256691311313703919812924695545951894211713320359250548132521824702373238876370684531385614048642482621833424850163440825755662027910,
  11686741890400365950240982131456208831350828447587817586424979704502093497050698422717594867751401903750682987914538524444062231353414076792801872157312144335584767319155562569868665884166497608386219402721949640582924794620419438457043526114086181005102454591811152172079813136362209866108564330115261842641048381281440952157160528741565723287895854537804270485254215342794904754852339951773173924636181199123599366735842933256346079390757985465514879724869390995558916737408888011078983529387803606874833262857737002999665757228726289183907540493578849046801780255741698661733394397922424309753949024521941606668869636793684181246662299591325479940029352561048491188150398219797455243627734558020992515274545937197738032364983991283023365512482324078673419964559682180694123334331552319863468293772930795305714514551293000473076423462120,
  1400666705194961818844858417009337747744590543348804152117800904880027269030594441150614204708858818665341404146609328262981921207114277417726301403413874323137697120011647122559398043471881186024352363097289776744632453299249496257361699324898015731711898059276266906442428922594172288098334141189427602858951641630373055641066576778340235761595055400614370313577970629737523271116173570459572748207091346984735771333638301882308937222275418063227255095776879432481463044072326952540911915754636275431662149076153637746160314554964794161128048659920869347442353604048502086320178988204340679214275531634613710981156235442923116102761570779390016769818698771986835138264886446336289872989620129857620062391892636660517283804714644799580912225486,
  1400666705194961818844858417009337747744590543348804152117800904880027269030594441150614204708858818665341404146609328262981921207114277417726301403413874323137697120011647122559398043471881186024352363097289776744632453299249496257361699324898015731711898059276266906442428922594172288098334141189427602858951641630373055641066576778340235761595055400614370313577970629737523271116173570459572748207091346984735771333638301882308937222275418063227255095776879432481463044072326952540911915754636275431662136068585758429982124565359694443688267429413372682816406349186913980629931259400181900281534045135229015941655977233833329759677585635662392055221634362947716750670022045676749363494642678341244832270453071402741242672374122223124915162318,
  17678899279568474546394190693560384233316090646517669007877057420221389742990981264376722648049078370302213670023079440973174461190529166488408729346786472235611319977722476029715819938086026334760170645075084603721104201625206219002239919547642741335986610677596896648880425672691909341598358778800359906803600713183777512884632288958545789366564954553708946808803152700132944756793320112600256855221221795362493647216984865554130798035105482074080942455479007693954232595349299024308114942596839195307704897673271253057474069951556358575871822656374156495009073608803418439195558607096186395753887713492200748403247235844765232733554904606370045917840422118708124112991784288818695399291132145152846886887158189254,
  126292243551850383171048852398606760139246888526742252209577490523183753857918205460858840446315745956306173617572487620030861372788714959171331716025804147063135402549878632039027785998541699116276126546563043044880000793764407963105589751921054296844037786668601199792181682101718201165571766468860657316844789542455844111579987425890810002329437014877687474392956370483477414983653877142360218332122366488345531620992726337898503521817400140613354138455945833590955797231404857655427276110377152247086911334251377282350815933312984206092565263289269176011961703335135076327033230907346496303018611245973713718442,
  7527604314795159290495449384830133554849984564731202265849729422547634408585757812975595948166310695128964112116022024668639500789750211190803034428880384362104536244510193166177433644900395854359665803763294097428160024296313343917895387738405819376392184637438906229980156250950653511186568588835000869261896607737734044146875511329899945624888509006570702657719467867332386036758805141542613411006410274685121547872526718767165529218517694842362182702779439103067037027998756034311521121481483998923511629029978050640578528997285542991735189453356042608704084257552745298553281333939692818515413717486760,
  4260473057969217925626102705483993085481183959101906113176049052815463031187131801815858015746293248325503614714733035963259043797439219702196022910000694106548710010221645015916147833627154759585658659512401396953879179171289735314456702293913446625407685521978398149391528636256629089811315269749025090745905018724978083219714043886965214893794688236512806825944279850486157622026222013356852048225224059581323538308717595888137707820709307394308432284689753465560262021455663007315051386837672549007136549516758104736244568539794580,
  11387242034242412628833604673061594564030074582961195920923732775122869450580162199849135873351894294685808588967691736079145545436937141915245276612199151108300726408779832291615827614826712310393345578054888078200993028383934201655302431388205195449116808446920675556183573937941025631253855876618367781986944650779656951962726235449240143542536151204319614493162257046264378373741705849068315683718458603524477132408766955829273688973013479376196275893733325954831063047401562453126,
  26058060604571151038758636726007877129737616227914170682066544587004344970185911605897309729990808061347565945208083963972073121064603163518375246062183677036111280935512297141930426292865854695097580742079451885010253768597028791287557186,
  1553181445871064128801740802916702399061368403694789071995274694299278237008433714040836492678872762595155199476142086769354058318450430490022368032966854751512029232995477740536724332873220093768717340770519582626313032379238724672,
  442893632198706999722496394569523574184339578887166548986690516398179894611129427385800229668606226001387208589882229380541099699496065853669148980724282647439503306359183426126126605262594612054665244000453361832305627894152356111976476980800263053467493885664615454313112388451166460242902140067899830769505212760967441282645007830410592515758355127200683552993576049098927782936545001833864332501661566989786438428988533,
  108128328173512451104125096330450091353598530001749645748703739355024388332795270357861384196437066894869923972139216157365697386087398420590666063110607581801510998872799503597295282353860284356025363870009982504681612749319441225136596506628295995224086198242521550615212151416124642985797545355170548847654075470538936948414269091462764832180001635753996230802920236268006521079358429669351583910587237818966175429748,
  69647064797341476915081622050151354321183635368174182195263847195484633477165006899744963431469593323736670005709320065448307016829506514133957714243925080264730532944414210762447182105652,
  17225836497749793358967247406033707515640628339745466391843077270647666973528516154273035458870987139499788411082335963625505375704598760649224536848203943541875623371981871715363440503098740417370216803455560563703985644929105637620153254974367478396993646887982294553127571531767759125122120854757284626358016629164039072494751114350161525653617308410434292836,
  14748339640725845287447852096641742575352062077867060323323737067860538765042090731942133027062641286298246110324986171023810025064644756894553246260007203974846352430,
  9749477952155474743725215618744193325498725597131450231451149928001308209317541221259956903031145248067536392587588053053607366517373551469131197910001911479755871481162261931123992640463726849194711589672299025916497465510894872705063757696769968063741793167082230649301499488942984006736,
  1743058849307049488054674610167153462262149872902687727862649533033866001705352727686630402748483559541687712566635784658282451092747430589642009885592668829933993253597491002609183372490789295342746368837277371423069760001754653526851345909236273841318780655753968428840253185619022,
  2064532261001268080833477716450719928457579324625413237788594563133370814098830549824703616904910071694385546177739611148676987005836279361212704958336894439059863150497648444888690750085015569366875010822634053500062503382067100074326619682899106267896516711739831370,
  8347264420746981792788715216675331867416953554944605002316832856673423236375408402907072148506,
  157164307472599579066783648175222962018599069340170098185325558506330659898496324958274677836912836313417556513481445532395897500342182583196238047349802,
  1918655858827851419635168727573544893366501641229,
  486956166411284808435490535519241
]
def zc5Chunk_1 : List Nat := [
  4372529256418249322880764231106088425939615273662887656744807362391386969046049697036615513555974410977840712242163362815647021036873299676661765914727766954999360344572786084698010258003495133335323022887633044237834276969331155004401569719188758855867626082521803905876773592389334596504822558326270021726861302076223657279809550483100297450844068712956824158583462862191309514747823894074832532134578389641300696222468463319242288503549525930283206352601353104953202785318112125990790004708535836191132192172780985988487647145546579667508874732339450319974330869451428171401992321298796854282851146048310282392301261288517613085573612573240299611465994511628137512618694619722544900881337791455125639015250596199656099609093274100878645038621296024678361942486129554041941880826633053331286498305298196671697448082760202912597756143538387123288530552722645085821819172881619289804639478,
  126292243551850383171048852398606760139246888526742252209577490523183753857918205460858840446315745956306173617572487620030861372788714959171331716025804147063135402549878632039027785998541699116276126546563043044880000793764407963105589751921054296844037786668601199792181682101718201166439667332972569303065801591427778219822974917115578216211918317871385019136142848736758078097954445796445041145981471502717878402889464036539855281048731630328024972601995613981989930103917534349647635404953807584847413786013661836835115850858809507222265432927347824984378063536812043111814330659759680491260268241245154839722,
  1199216554410591421971183755343730552581933659156013192884639925745117072238558576209823935958802313070035300399484616548236186450904299255150202155673320839952581512829311046698066289697180573920211656223852837718246336149727054703263499022148582045703251366463557968854142897788630743011847069416608674335269441676094947802520098849826358698831895854383525989314804982575247155503970662662013363146256470331705799242269232452153733672665589536621998902866917901781217149084624098631032001971087135661773271849586380123669405362826231878130474159256,
  11387242034242412628833602613468456325803856874297226802543702257948088550750940889624862126599249548200055570406683079003147829177771382863333566184863843786705344624644518913807824126453558129124425473075003851720540975235464928699816475581550586836549383577654471699637828510843197999668723131424563939570595444230661474204144401262103848386592742049187538258426630899360783293609382163925061850540335802235117916144627651917235644032039468781816617789768286693178256530025050279046,
  11686741890400365950240982131456208831350828447587817586424979704502093497050698422717594867751401903750682987914538524444062231353414076792801872157312144335584767319155562569868665884166497608386219402721949640582924794620419438457043526114086181005102454591811152172079813136362209866108564330115261842641048381281440952157160528741565723287895854537804270485254215342794904754852339951773173924636181199123599366735842933256346079389351790678907240434611429916085139916451961809408614117418275995050824490666508772450427606582944506276803494026403431877883047695800784322187332444959426966221564242564567008169646608263487921105918148824904866219607857408971654106130780638791521249115464906024233701385991389303794556782702278882399478276935442712627205195608058650110462385732622716324131554459887865286883862918330292547316824935656,
  1400666705194961818844858417009337747744590543348804152117800904880027269030594441150614204708858818665341404146609328262981921207114277417726301403413874323137697120011647122559398043471881186024352363097289776744632453299249496257361699324898015731711898059276266906442428922594172288098334141189427602858951641630373055641066576778340235761595055400614370313577970629737523271116173570459572748207091346984735771333638301882308937222275418063227255095776879432481463044072326952540911915754636275431662149076153637748427975171695823145438207467340447884690583984434024026020753271471636923443675037471031129627169918434550592338749305280510083589304117203745108277055134941000392031408947949256056846761375295234540688860649295006847574478030,
  1400666705194961818844857548427139841657750078311111156904806461587773561113273782829406399563199627203730913091853343903658018097791445360848150817156753681890787847416450317070499958442873281505458599941789182740268816612114786122405739106104374269078848202431789218504086443633268738313833997837849031203816431563869841311368389440493984012079742389797533807423171734458439955125092660564061169367766122551739938517403494817185670928113923110492590990119362809931370074370222340989810757721188974175059983679673487346845558373038109763058314288576085838750801700912434392409807697960622592832361116127778784732965023901620818244963646286124002320342807337778423474854503593117930630811800541069453650644677870426452164172174738038484522503374,
  17678899279568474546394190693560384233316090646517669007877057420221389742990981264376722648049078370302213670023079440973174461190529166488408729346786472235611319977722476029715819938086026334760170645075084603721104201625206219002239919547642741335986610677596896648880425672691909341598358778800359906803600713183777512884632288958545789366586042658631279186752174903405113497620552082736400789099388854178992530228224404175272784057162838903541401424476691818812399192215921787293449206906016721019882250594401762860111343109247278333655575802123874754947275867386840595331667953769728128064692147510955995842222845123010314371481891542325597558480076318842591677800273771488756046363214405910988054944666356934,
  126292243551850383171048826293131316127499962107764756088553215817930694029288531907515140904325973092806255648145268858446388699496024846179010340786927921776952944506291013833241833534516904027860763000315839614592826767998880428592359446002036922337113597509604817216785052925548644467632529463350231487266601628415040458773611622059504455239276272457427830840752748442445345422542300717534629349911902223873081707064834362415920833441302255902906954486188819408181262567116267799210428093634377255359913415282672189178059185110716133418573004276156856622005986987832910278860300457074658455014111872538042698922,
  2744234078705536676994638503712555142500623645089337901394329341102320297926243494916641863642917380085258263385430105122348324972930425683438125209454192742221788658940288563164750798613950287285189344861134959304287326930344475658619171960308851496350854623790284188788959008778325426825169988476734548,
  4260473057969217925626102705483993085481183959101906113176049052815463031187131801815858015746293248325503614714733035963259043797439219702196022910000694106548710010221645015916147833627154759585658659512401396953879179171289735314456702293913446625407685521978398149391528636256629089811315269749025090745905019222004539952360323350008371121809192186351095311821924194764897453860336156927788031566112366699066977444165713257641965254832115786433180798984256977929545777619102546909396185432131729390397496933506679364121737362934932,
  34156167625455585416488406670645616048860285058825677269896248537630934933986615644126262781504842020779743573690349477819332838749690623824134755747167290160731197459748963992376338373052797430405191897787192932516089648156278544405028693923123315800790107799591544059460571422232128361405174956443395290572012584929585538856995243351181199573687726607693566913085644175734681829322508337066495191822911601998864597540065271464826685844836294089100324836305311477227799953424718498950,
  26058060604571151038758636726007877129737616227914170682066544587004344970185911605897309729990808061347565945208083963972073121064603163518375246062183677036111280935512297141930426292865854695097580742079451885010253768597028791262383170,
  143727200945651608582613581018962696450725323011386159130520737010649265234335424027637278561954881969380714593475327063688738583604239036951053996251945682127703814143384584569927182456228768771900433159276941426489715522070192271435202205717423237456998156703875861659106874915111814011110810201916529290777464083133362732473313353545257824533007472322447514462631072673403027451280428247515871187269028486087804499445561004655307352510858980650563669118,
  510621592967619869334925173143086624041253113485175031190880870974503144463903075436950818387915529387431970229188416545997435783547991512913828535578945116944725224943299963545065820530905066609596363616014141902778310632083623150258251394989358337934971454803911739485473046425800520753131368382063901090394424048113064403357051278811061723231191133268588326833721062780222446764587680309900161662731906706180298529756133605709959980387450,
  384148990567867269533497614100453606681445500017371035622284095119358413852642200443964184728144990971687433862684145039887482963782422836087955073518493654576175121031532837204258452236033376075681601376106084949052629802786907098819695201672923330655950627279789454578245708775736869472555967303985370907197467347567092901033570115927794174363774783922491052754290691593051220138264552001205446621131888,
  81346712916366258842991081739932594315628217505324601977955637263944839445748486192235179716447761250732373792359230607886862079297397330275807216956431626726511618242564828183547069541245280890548900027969198398412136234125636632045235248833860638056635860612488916271504022374565601181249542655326428054612698275934540069253967360525689513426893328485203751191207217385869970257002,
  1026739865407335362372829851470931131809550260730757441123988903661559740071971069023127728699596279418942312354043827219981389021850638434430302016094374329451108487132192998915219721884957423786333800545808990732733063697972574600442853635895301258212113560005852853063479289936783470364888664343359119836133340510323790997210924895712138983453563053154,
  61198464972589313085125898346407055270001109393856182809013986283028540141797195528476329284286823857362819740422945051915646163866847989982385876325180159178094867201488819661834707103384952971992336730767017584738768803697514631887383749500597759318935717532523976576104395069505449233285439678682321497373874728158050204243908459888978463558752,
  9749477952155474743725215618744193325498707680336636315522942938722419572407616710513849031307111255936672160009452496485056146434065594142971619643859915196571924606664425735494906976841325187324094322974894117372385179472262643777577289293069016805792143153090787229848300616802484892752,
  186150216951838757458692443779582154423334861659696873120861615219387147942517503986280157507188266157449468955673724048717356820678577190,
  7334692003984131079738083217203552267653703199192041629532193394188406948681910612551972466039665021122521957074054949816417757112092627953404306702853767913054607953773883525942845374192613296908671610277373721587190770002234430344595564871564996664390,
  2349546058427444146388008652955027151067470823734941221778162601848214573274369909178645473978248559836793886,
  2287041679266252017504064834432544914577724839039293848113819818628408537166197856397406981514546151642826684306513132940685281942455659492391,
  319720211447963790188401432928749915010528064525
]
def zc5Chunk_2 : List Nat := [
  4372529256418249322880764231106088425939615273662887656744807362391386969046049697036615513555974410977840638732258902528072483864848084024431466260111165751025734011859820701245796836995484776904941915726538301104098376651550893038305485280212162537138930412297993655017924085335603924947101442397492271834580870300477292586347679099305733418616657261615588877905089231183841047270233472009467695469649357615547527730401895683083104191137652449305340928234646095919518242244562392278054746461267338397958953868817031514666897649730411567749266260354461676026244812223019726497204972099530130336765711494170874842295914786470331045241422920357318942590413635677557768588519251043504577279106153173404684432169443769607228883593831031355162927394258159624360769883117569590442497966413229428018889357821604634204378862313543458861469740608126126655654407781855127641288052876961019290717430,
  126292243551850383171048852398606760139246888526742252209577490523183753857918205460858840446315745956306173617572487620030861372788714959171331716025804147063135402549878632039027785998541699116276126546563043044880000793764407963105589751921054296844037786668601199792181682101718201165571766468860657316844789542455844111579987425890810002329437014877687474391249676375171933396439432418996223679404287044335960657319548859311113777651124158492849038811927198277937034429147472117616471984884104834857721467765129417053225756953462807293556498826305686918526376472145818537879928234623079902889566875869360688298,
  1199216554410591421971183755343730552581933659156013192884639925745117072238558576209823935958802313070035300399484616548324132351408589303572849773963688836073879621634585954907657241400155718214025590405899853748348929654689006206409489621421652664246412968606285432746964133701327646292939406354578962726017640801996678077445727573523554280511230354675712358014529339091083588334084202262416143475729836994831190563046975747169185554107270226025366240208730742195357136121092413811862697269612001217763054963550733386591465894798178204503433546904,
  40455610538865061545385540238166029706338279232313006494131385400624540703132143916632098406584954045980415341577961514936437350420236175542652480123681715423433296776813618750806439940156921313240779826211496454068657330464823119920563651765505771806918941510694717864746141351684489843092234047348891313936230782712929546042605235069800836841244271075329051040055279017231003397032748285239929719313262092763609207911063366949717842731152991145543556161778837920681090,
  1814092317485903870863344341566737018835265160085546080140624420539476982151401574917685122145694663411317329149845064121273595624752503072625903868662719261268561193767311019833335895162811523477056961870706187269447897573528094191221846989681022787410075751080146095928119721157410262278770456897973571470493243339082236867843441431705086843145034990662435246222394621460725707526500697196672325226747216104502672008604028022,
  31235911300618252602752849391903705343048976558936199124982744775522768500064108030749090309430554805888311554263363205117155135395815109202545731527330740119835832750543279092547466131652462140413268664254987710062501927065272121853518650032158425051570582465888764137709485697885011554953219117143818297749425652407539809003658648965973885513820181088972814269679215115852556477584826939159540643257939555170928650013608369882066401599445567360210063104692727619420244219082437552943488626128332008849155112756739942337517603687608557570111276519932287455289219832299801055455760041664966398780633575529542807278724436471839178732082268576226139281173724351355830100684697687653655769317504541248980140214895924121699391095325699389995707942451921878990042562579965203613352713758182618,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439585874889343473139711049480422556083838349994554784773872428059551418908499803415678086629056870768997139856748726405662484542216620267862848014400023523291569312518959525214090711942018689763101370594241248798686564704129603308307890943160936976943549407983415963560002324387425009577916488879574340871497211291023255813227258066989204700388666606180974582587681686677186944861633308755779664292722557508418989677374837487566346071631446685541906302493338469496140188719620948645452063880487132426680262208834277426634035926231855697384141604554452234473913488547322553131172047274882455443047187298807784879428123108576458,
  13300125588408928191764368941716050030539828416362704817763225314713060235398673550544612303853111672658967247334286342160247490744846934626857276066304251225468300166736310675644749068325107996768262062117278599925751119935555483856022484760651316567246261871944482925756237261350063115646708678726752703383052128100287141661460279183342505288723221102373631199002564466421224849018089233427676177033820194774143824014900294924794059042085988378174784152528487022576526921049966573594831536061325775837236772582790420172989850743172910983293689536791026785797295611660429769092620610299424307284117801987708205312975423830102040812314056872841850815129591968415195699637282409660,
  596398257995668323697614285750397485686433109288494048912692588308057459365007375967200202339223511498232206354945952103169392868292388104019336868471517863682675404120559074774954032253585707409599106305734610114312644557238784630989934106904840261881377122645620379746463508080167383280581029082309783375825801577627232872318070002956324363376728808167582235662920719353102172431786746994527232214048197911988502790663374241351728443188490203661441529623739289728886672834617868630556173031693987562366431903514847482497449802726935669138806708552255604456824201642179333158635812884245582477976429878006996389391267587506204009565360,
  2744234078705536676994638503712555142500623645089337901394329341102320297926243494916641863642917380085258263385430105122348324972930425683438125209454192742221788658940288563164750798613950287285189344861134959304287326930344475658619171960308851496350854623790284188788959008778325426806311165020353620,
  2064532260385512370807442923495236904417652337287884884939208378376764985248932562131763235461040393851742510096436852297177994947854600849819150347977553357658317436044781278483275428901753863467457662589628308114795187894510425289882471893726313313274828512825445450,
  106733816236323434654755353967119212315455984297147119492431910891089633896345413881799684980341450348549194636878055389887743271626794680776886365248302848163667657798341815946806118693814846769620253134504662184546993871594371973867924378691,
  26058060604571151038758636726007877129737616227914170682066544587004344970185911605897309729990808061347565945208083963972073121064603163518375246062183677036111280935512297141930426292865854695097580742079451885010253768571133093388235842,
  143727200945651608582613581018962696450725323011386159130520737010649265234335424027637278561954881969380714593475327063688738583604239036951053996251945682127703814143384584569927182456098758789321272665783237395526257836542026544767893375448644840864711722749700989731066011054898651014202570587200584255457868678949822835949559063091502314104752656288601808900303503341252080014531706487959803102596653457512706459005901589120773014958229503099088669822,
  1531615527704702254925645046366213173770698838812344485037463466515052224677688457716687277556845756030997677240990737635270249820109969669606649725317081977356948133781909020829622502886477331160307341069570050409886979506350705196784270836100412527849716777130302977505647441587294693557734647417165375025137051337285852669482543048147324635498811745739946470024306113754483178917974562026560612219016224358894548480821990682119119799585914,
  384148990682441373790280618613702722663758987902776596952466457151677209887490057139326909292637377093231852144966171535185849767082030613165352603358834746554149744248173222637089984871924645883753493456471054882317127191376814087216156729700904719174328740023457033527602329041305281761916400007902051473314280459170090366316304633831727907405273969197449884229857247557629188340052156278134399811193968,
  81346712916366258842991081739932594315628217505324601977955637263944839445748486192235179716447761250732373792359230607886862079297397330275807216956431626726511618242564828183547069541245280890548900027969198398412136234125636632045235066211569979417020485734878737133704456755172410648517670032564399200435070434896348210219694487916390189674575261957765157187226780343538538261610,
  1026739865407335362372829851470931131809550260730757441123988903661559740071971069023127728699596279418942312354043827219981389021850638434430302016094374329451108487132192998915219721884957423786333800545808990732733063697972574600442853635895301258202034708645194504236293829393879721486873431925716686312141035317597967445736013322571504060765921762402,
  61198464954336605213453194828452224085568745478786448159678021137067343366057472146739241690024567573046668695306266143154180439383789151894264566238504498378871770725531120104404580584040972785580751759424204876239576993161171137174936713785084941708424988206553132930052539719297609810844991979043373313935264793755802772404987572763564875990112,
  3123082398247860431056094529639140994700139304480234502276421355179101778542927316775212838292867697320381235976222225752820276453792097304054824,
  186150216951838757458692443779582154423334861659696873120861615219387147942517507120999784475814953099228948924288661996846637067790199846,
  2708842176825255700659071499533924425826042158000882382051518874059360648134570568600322549277745800754193172261493223031245859,
  2349546058427444146388008106579401212581167495505963883596646203643365806407240818911779227844844063159370782,
  762471288862141922728798371730371433027539410919829022660564817761942886670108151604459365833153331370715837306733636961485249460585021774887,
  1918655858827851419634675348852457437954834435085
]
def zc5Chunk_3 : List Nat := [
  4372529256418249322880764231106088425939615273662887656744807362391386969046049697036615513555974410977840712242163362815647021036873299676661765914727766954999360344572786084698010258003495133335323022887633044237834276969331155004401569719188758855867626082521803905876773592389334596504822558326270021726861302076223657279809550483100297450844068712956824158583462862191309514747823894074832532134578389641300696222468463319242288503549525930283206352601223126352609380460425664843017965265649909490133826711406654084776186031306764926602342744005698403783645720506263714359453003746556780739042115804584367380996685804748802152317883030632208237365448378871026083632483053293899469911021164855662431505094000853811832092340959619043553723586058289748514936524465537637646017542039478246756498249628209830387783529706401738828996020084254419882666114529932108221138599753090202029001974,
  126292243551850383171048852398606760139246888526742252209577490523183753857918205460858840446777204136255003813865539768750549655083714951121021226328536688044938004498406194979919736518697287686744708704147053100791115853962561742059592812460239803152284803130391872474301827843058719802330956502135675960093913166318911690255320324429044842269755345718037401307159021705765866736148566220120945529289478542029716853117996552093702449918126734535271882409958032899828738726613547919850447798053856217789386782979971476379881900094891691446994696979657631463254422966161531267131616473070796747366473415286115536042,
  1199216554410591421971184344073586647871471372536123044790756462522584789881420670862987396719822359214869463812777661114033198436571311949506361033108814043441712799780836394888660498126978348306804010698993187053647779847599124220151733346274847882491071703852810945178757186806229117456589577013150026312002270338880371190501588813763632256414761103020777911838691547735808915644215435056500982183841232286361069106203728997911351794927667162526556255936310673408802248550231056894188887432334852003990214846744569151199373126704760507017700838552,
  40455610538865061545385540238166029706338279232313006494131385400624540703132143916632098406584954045980415341577961514936437350420236175542652480123681715423433296776813618750806439940156921313240779826211496454068657330464823119920563651765505771806918941510694717864746141351684489843092234047348891313936230782712929546042605234976879048787677502340093407666347958294844642678012107691574306161220345255331072162931645854761032240554297832238062444696795959917546626,
  1814092317485903870863344341566737018835265160085546080140624420539476982151401574917685122145694663411317329149845064121140557115675527985067332144342320868566443002400998623508542497018442087190668269566105525523589558075169074375692008590643495736201740497832104811018504180255579796183112193133539859596803956359124782033212156437024642271447254854718295354935378544850740168866225491493658269507842917400871577557695204470,
  1861805397308960712120107164894341467488850409413452913453773062098648953925510410356489742968943922566911094824261624743904656327632281172128515367118384663107265910554549868368789272278100109560180696825010705700794112700724924939370269468110799420912712562518919708408913040452219195920866275681820545594877055105051970120431291252653166246316592440167294977257995133924415115671213981459113572773957321577503065434414980772644176248239609498172278030291591118950185449469169239104829977049754392630124515167930116335437119700874090456328750879110460177134080257271965809037943360973518041833503971039384966187489627134756971342558185299770628114698163485839482195451426519818319376855399224862641344930268159265503210320075957526830544023896588416635400265293285841218735967448,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439585874889343473139711049480422556083838349994554784773872428059551418908499803415678086629056870768997139856748726405662484542216620267862848014400023523291569312518959525214090711942018689763101370594241248798686564704129603308307890943160936976943549407983415963560002324387425009577916488879574340871497211291023255813227258067588073737017219349666850637087387758757152837714561711296866251901372680453397422685229304072751054765865804605549692350347145648842697102788865651123635242449808742828004887592176212626316301050583349565844362572619313010093152796881489199734825687688846924019969779215614623618995536839838922,
  1026739865407335362372830143292880745197449444427335785205617308801815473192223037952194153649501889355491856629721526072381199235345129950516602121495099710304380023732357524115112473589334778839854514284006743344003855412816758820275226999217927729694908708704479331480461211744264691338736836943135393342240134673517552751478975822687081014464192973922,
  126292243551850383171048826293131316127499962107764756088553215817930694029288531907515140904325973092806255648145268858446388699496024846179010340786927921776952944506291013833241833534516904027860763000315839614592826767998880428592359446002036922337113597509604817216785052925548644467632529463350231487266601628415040458773611622059504455239276272457427830840752748442445345422542300717534629349911902223873081707064834362415920833441302255902906954486188819408181262567116267799210428093634377255359912242444818479616913464531301007084456265174167446812053245724891902947479157951382112601864926387513505877162,
  2744234078705536676994638503712555142500623645089337901394329341102320297926243494916641863652944514196571291457315134550580283313073347583453972584353868148199973720459013401174619852493501973620475455967425983265047876560579857136406488622066513900764362279510933585700740828801563592464048178931436628,
  2064532260385512370807442923495236904417652337287884884939208378376764985248932562131763235461040393851742510096436852297177994947854600849819150347977553357658317436044781278483275428901753863467457662589628308114795187894510425289882471893726313313254562314485511242,
  106733816236323434654755353967119212315455984297147119492431910891089633896345413881799684980341450348549194636878055389887743271626794680776886365248302848163667657798341815946806118693814846769574636960228316968824573335263920561569721986115,
  26058060604571151038758636726007877129737616227914170682066544587004344970185911605897309729990808061347565945208083963970378834792287131142639663027092751503131422339310676133561496034855528428697601488361628387991859732082760976401706050,
  143727200945651608582613491890772789996653396965734433603488964047472497730356887433735412813464583049019643701336064941111325284625275226107738681938305908779723695909558757101484645800582025418156312881985435676136552006931814828873883648617539935651343573677714053936309945098742398677691714258619870276668970868895120589091947853556187492258793836411496184394931332178693163755206564378526836769192770769627968424912778921307366806744284811994326895742,
  1531615527704702254925645046366213173770698838812344485037463466515052224677688457716687277556845756030997677240990737635270249820109969669606649725317081977356948133781909020829622502886477331160307341069570050409886979506350705196784270836100412527849716777130302977505647441587294693557734647417165374932215263294549824926906332719668184319921371743267888202045466052421252203261302000662868190030230646026334616516275297035118944253381754,
  19603905941797241559096658729704330670513106669179324132576861030825464595819814166072887498419292255208185328409671583481194057845317870404246144555107251222806916834721965932809922401829566110039551032,
  81346712916366258842991081739932594315628217505324601977955637263944839445748486192235179716447761250732373792359230607886862079297397330275807216956431626726511618242564828183547069541245280890548900027969198398412136234125636632045235066211569979417020485734878737133704456755172410648517670032564399200435070434896348210219694487916390189674575261957765157187226780343538513087594,
  250668912452962734954304286017340309854489581481109291662041174577427838462287860119637408715024500305521303302838762915455735459099437767872327507045060199099949855782668481664113903352444636126477440247499841600633305955642340586937141962734801012317318421635361613839525290351588498074366727886399901455122331155212574820912046112118439517471947873,
  61198464972589313085125898346407055270001221859400001807768982644991918588155134867695310850437885730753507399119049841834398895119720586961408185527275671996074861108372630922774203723749888878549491521344703772813820401060034039286319381644837855412187006812027583956579549929819559909592851398311043754337104848568444061572434684170238773169248,
  29243674815535819583782695744490129741593758494325955621214395406189580523748942792726091611183287923813423788827082835337919832332182115961573619242809201497207817045670361631050490969490677937090742326559230709003634518802560848690805880204203721662530981657029720831763750069683118681168,
  103894403535547822001855052123496142760905691769937480124494020187800689525276252134445531993693914482651393273034287511691121641383307897969463304916252185653587316130442270558249716044858788578629288682547401918585872825997689232389972204067617166453250791143518016914310220,
  11095417556276247349899562595837494563131946427186354413691642027909337440622078144755799853560535953120240545041640981457499335716,
  208907197430727815509962625190580877179594263660572265525887607051077114803755336247343122208149085708330657610160222868233258571288613856271145165669815786636104344129232759992700073161780,
  3039999827607648556440291943589994875650068907734923940037949881298548103567749760026706755925664760931796389901153002487712922977323357784239582536699422913051600898343345335345,
  487392037395057161950890022669321,
  7090181064285382300678
]
def zc5Chunk_4 : List Nat := [
  4372529256418249322880764231106088425939615273662887656744807362391386969046049697036615513555974410977840638732258902528072483864848084024431466260111165751025734011859820701245796836995484776904941915726538301104098376651550893038305485280212162537138930412297993655017924085335603924947101442397492271834580870300477292586347679099305733418616657261615588877905089231183841047270233472009467695469649357615547527730401895683083104191137652449305340928234516117318924837386875931130282707018381411696960588407442699610955436535490596826842734272020709759835559663277855269454665654547290056792956681250444959830991339302701520111985693377749227568489867502920446339602307684614859146308789526573941476922012848423762961366841516549520071612359020424694513763921453553186146634681819654343488889302151617792894714309259742285092709617153993423249789969589142150040607479748431931515079926,
  126292243551850383171048852398606760139246888526742252209577490523183753857918205460858840446777204136255003813865539768750549655083714951121021226328536688044938004498406194979919736518697287686744708704147053100791115853962561742059592812460239803152284803130391872474301827843058719802330956502135675960093913166318911690255320324429044842269755345718037401307111588521150892581653747609230796578039220661525809209866109151024249750159260987021356255344685992153023862039469672555265255841183831107119165998990886356557424669779871280915368596053248787723994967522951142124045153147654555636372682698100685409450,
  1199216554410591421971183755343730552581933659156013192884639925745117072238558576209823935958802313070035300399484616548324132351408589303572849773963688836073879621634585954907657241400155718214025590405899853748348929654689006206409489621421652664246412968606285432746964133701327646292939406354578962726017640801996678077445727573523554280511230354675712358014529339091083588334084202262416143475729836994831190563052514317335188201798779390823675687464020137800928441450819702639745064117136830720414783369708174704498922265451816032943581695128,
  40455610538865061545385540238166029706338279232313006494131385400624540703132143916632098406584954045980415341577961514933806940328928809516879557672243132844559723811881679334653874211479971831225329442262514849807167977764709874387829278619912938540513611425224449466199675761209844610985373838304677853307538424785992234304853449856215697010187394162252766523502330301576263699641214832838859563835662547944246581307210175681779084816639122509285869265625578981035138,
  1814092317485903870863344341566737018835265160085546080140624420539476982151401574917685122145694663411317329149845064121273595624752503072625903868662719261268561193767311019833335895162811523477056961847922137805352869816750074761146847223969340148616113168070983357254543780129700775775885310743003690251380545496237898631090667829382892128696425485172163776158214731408940086222898934436812782113966571600436008607394303094,
  1861805397308960712120107164894341467488850409413452913453773062098648953925510410356489742968943922566911094824261624743904656327632281172128515367118384663107265910554549868368789272278100109560180696825010705700794112700724924939370269468110799420912712562518919708408913040452219195920866275681820545594877055105051970120431291252653166246316592440167294977257995133924415115671213981459113572773957321577503065434414980772644176248239609498172278030291591118950185449469169239104829977049754392630124515167930116335437119700874090456328750879110460177134080257271965809037943360973518041833503971039384966187489627134756971342558185299770535192910135642080604525961535229426063161681382007105071185417514870602587495461179565456407105100851041762640482253424138567259068042456,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439669533018399686300068015540283098798200962746774694234708464406308823655760824051244921648027113483698025004587852532733265872724117387978980528833511829104638864131938138151930383033183971221309637727550198729304179027197275603356308340564808835539096717970089455031909193997409996471125148358596759072139497150080518348682734666224299359175595057340508737066514620742005492653597703803932899069173397445127321596250986269390554699228263429207747752242392611683727340051772542919580114959155346702207517860833293680411405238079251310709075099105631418296131079936564645505332815710779017071479701075875129170893946388221130,
  1026739865407335362372830143292880745197449444427335785205617308801815473192223037952194153649501889355491856629721526072381199235345129950516602121495099710304380023732357524115112473589334778839854514284006743344003855412816758820275224280479494307406073453866401636820969299812447457616115101357248872627207675766787938157059330524764222574140992785506,
  126292243551850383171048901346362273958566038639161362353850334063636932779467153637463705650262191538840954751863434849232042254076169603364972281571255844971914461425570592846977166880351304911713868015855880988572558569336006975754304402273025510446715148410246707947437597113812337507930796661112976329274617896589570997936729751184668357740693922218872243469392154709620443951755391058275479259259120413060785953817824440585211696706950999457289588949075608873299273482460152550631182900121134069006689860069368689785375190504001378148769170311631307457612711158929628698338545908354511865923439244862568795306,
  2744234078705536676994638503712555142500623645089337901394329341102320297926243494916641863642917380085258263385430105122348324972930425683438125209454218897379931048853823796033806064619847312396237036764257503317567093078508842344669306350721380138907437318530904999322943578672179599156200042735340628,
  15136240906693790503861474141759376071905604547327979271857204432363774710778859689652317518405983271955614645737661518333413247794309278020988172126996543921196886507596032817320821576398719241493290097081300721184463351592971787892084673427626433299539435679223316552151399179178313405325407197367631139955430416714839134318498537907458935700329362216501966681882422833238332091535043762242618833659923760270467882137348346710566800226972450039755151737915335479531057792570501860080640103926571260632176401194323807376,
  15136240906693790503861474141759376071905604547327979271857204432363774710778859689652317518405983271955614645737661518333413247794309278020988172126996543921196886507596032817320821576398719241493290097081300721184463351592971787892084673427626433299539435679223316552151399179178313405325407197367631139955430416714839134318498537907458935700329362216501966681882422833238332091535043762242618833329799252798770063680668455671501595633874541420910539222445616888261659231494122975489646255397738719666928260246210088080,
  7232849832675390435341553170058006644019379033901846057760688367103383965200724758289986835144620415640860376313996551705577194483835116433307896918697048168552728274341872451012405807422255976453970511771044873464184437120559131042365586391188458755853728545133532305656346259488985765219291450357758165663889906586899258058892673652975180944758912076069657471835449452284331373403786627375549495502185288441834974569127215083717953692548987300787635775212620928,
  8566808756926751648343413584874438643256032286032106495111522915808707340380959953888381291238342705310561877568725642032106237687186910278066318150657767580731135362956449812739172327545651360547640906168750482782289660417561387833430291279577388292451383446887945829207477930197212544751800200602363342265824940377788267041402468349561412671721044649266925388557818599691198868159892628772031259024370384518655901228388072619845706630470523958396,
  510621592967619869334925173143086624037714882425961206118599019942816246310108640377344677601268289933289344957322380804862463567762409858403832523657112596018660787244166867651799516704614275671476507980815508426692103856320949648451371103015504834128568901936329660831520152485195176736485028675930298526667707305789199434309415241776974117034035460834408983053438441352515209716327134022593116907474965253568248664976268402739313853336698,
  19603905941797241559096646572919531462813997581223275811749393047938818760680137459867060524105751310453473541484521960053363509956994445264745693966708292493464990715641262563884305943343670529145973816,
  81346712916366258842991081739932594315628217505324601977955637263944839445748486192235179716447761250732373792359230607886862079297397330275807216956431626726511618242564828183547069541245280890548900027969198398412136234125636632045235066211569979417020485734878737133704456755172410648517670032564399200435070434896348210219694487916390189674575261957765157187226754870053104006250,
  250668912452962734954304286017340309854489581481109291662041174577427838462287860119637408715024500305521303302838762915439437051335701827527369386321434513115066946898316074114745479976691280771481680013101475414616347622619301484062054181190954111372165917594139199675418489334269340088234245170892690175906242296135560515656456741304806025726569569,
  61198464972589313085125898346407055270001109393856182809013986283028540141797195528476329284286823857362819740422945051915646163866847989982385876325180159178094867201488834501658832342959235982191087340405659253108709993418823757651041031483452758359691765076626156612488059562136439493777346310348871175278692968032688799986939031371543107079264,
  9749477952155474743725215618744193325498725597131450231451149928001308209317541221259956903031145248067536392587588053053607366517373551469131197910001911479755871481162261931123992640463726849194711589672299025916497465510894872705063757696769968063741793167082230649301465008258320184400,
  103894403535547822001855052123496142760905621906623095260664496941379228629461347540278707452839369991485170135188848076303428883918592319309843287707938946685742880922270942716366124972158911394726103235298666434389160344983217194702116935562698613986164516077024192443694156,
  11095417556276247349899555715341133814147187593504256906911664116969179981470294188747266113747405122126519989085466310098095713316,
  208907197430727815509962625190580877179594123181887036152167355825029537873700898234024857652527749684187583698501069094030938336386732340803456499581067859098074838701262220709304830274612,
  1013498183137766556615564537615515620666913561625719557037227111759651945829782748299249986148600254658890916492365626447858764017732409244138501544358109678545533339337595536433,
  487114651759980626086765921315849,
  7088451118906677963782
]
def zc5Chunk_5 : List Nat := [
  4372529256418249322880764231106088425939615273662887656744807362391386969046049697036615513555974410977840638732258902528072483864848084024431466260111165751025734011859820701245796836995484776904941915726538301104098376651550893038305475463942025107120429243745301258640108630450446880332467710615116749597350294994048732513633147495538958118404526855909607242546991617774415881452978488905174058119358598880012558446468562007919394250789940629446972541841891649752700891948044283772331435924907723151196478776831392835225573705786254685403594388201834283742576473837750574594796485515886532649478524382704266521744538698614806203638113176251183749378111466613587978723000017165466394909005296322536163921888926811065868232265341116230568983014030415033101499190462269542099726047058263880522748511448082500882665345980689781805564300302429364214555595635924165188689739299809448458980598,
  126292243551850383171048852398606760139246888526742252209577490523183753857918205460858840446315745956306173617572487620030861372788714959171331716025804147063135402549878632039027785998541699116276126546563043044880000793764407963105589751921054296844037786668601199792181682101718201165571766468860657316844789542455844111579987425890810002329437014877687474391202243190556959241944613808106074728154029163832053014067661458241661077892258410978933411746655157531132157742003596753031280028014079724187500683776044297230768526638442396761930397899896843179266921028935429394793464909206838791895776158683930561706,
  1199216554410591421971184344073586647871471372536123044790756462522584789881420670862987396719822359214869463812777661114033198436571311949506361033108814043441712799780836394888660498126978348306804010698993187053647779847599124220151733346274847882491071703852810945178757186806229117456589577013150026312002270338846215792470973217190354707668586046805126419462124222290749770807642314097400690684561907292130846591292998922904592691863590220012710230363601557950994172106577659937199908101498414281171427945179777017466443355150366017181861285016,
  40455610538865061545385540238166029706338279232313006494131385400624540703132143916632098406584954045980415341577961514933806940328928809516879557672243132844559723811881679334653874211479971831225329442262514849807167977764709874387829278619912938540513611425224449466199675761209844610985373838304677853307538424785992234304853449763293908956620625427017123149795009579189902980620574239173236005742745710511709536327792663493093482639783963601804757800642700977900674,
  1814092317485903870863344341566737018835265160085546080140624420539476982151401574917685122145694663411317329149845064121140557115675527985067332144342320868566443002400998623508542497018442087190668269566105525523589558075169074375692008590643495736183932708889187982326767951252734391261022247003135596208709436028728032476934733274933301356532301931178630666832924380871892121904866572155807841008024456355300813727267294326,
  1364771373487866659720771746532072373697806145683485433866462877844070783681526836174008210138288382669152834968057843318662384427030868963956220927084422650465627026405972217885641116428723654214737991043646167265726735424114219416627184671773364330458447708601676717401007237204580172375496009134628928040970198608575114289328629062090093256476193467806980543037567470391919470128108932204,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439669533018399686300068015540283098798200962746774694234708464406308823655760824051244921648027113483698025004587852532733265872724117387978980528833511829104638864131938138151930383033183971221309637727550198729304179027197275603356308340564808835539096717970089455031909193997409996471125148358596759072139497150080518348682734666224416302943731857329472977655169123001736007375888843894255313946659952829416534868618063206784553066659887295957785226904468394512206155899265705912313867432475255218206440288913912446784774207634738155806118869171249057379109271604074711574573208872607213585675480499974419341358157141118154,
  3743652540246202991118936256437744749017995816474967973463828659180222093434693294469933161650700342848074080977035359103639711513244708515632151074413016989979401564731790476340342031159692607069153993944250347660231575843990550462014296020852463636117551002615594929049940594101501967120063280063249464238416012978130973737865283477929651083259828422133192548850730634550725280813502297938639536661057165958297343617473736465179736909799439543503758766843902966266304322021531513259044961508449369379998832108606744728452801859404814160520230293890194647487348629302374312534817641738205070590335808616290190221027983901763783526157500544963748883793967289274031711648287592606678023527206080,
  772433223392229460660747497687469190128389207835477100775467733476159931633512771144890387692966482378502041302084914013426688621223363450878374485305518184066130946868657349957742424230251633251914869233787268087117202329169459034958285560290120844733933844412888652277383178562887524373532546459423331100100457925720,
  337549451723754354336358243512042525165501648499040652886556158829209277773269627267354916179191285243735390452252895957944763184124990172763289682281785728405205034087727717661455785179660577871963771702513508056281781713963199557908747010741974439412617006876678412775583646238577736596812012936068589608728890413786342158394139840765409770632244165524394583616390426982054394895394355883273631965070646973791162744184453261437609278049908960065277096867869633392303807485998406280379853743836800755891775076550891420035692391545158930397875999440672779443113116,
  1012483586481019792183294435955248337723940261210303984702554424715224143106162392402127678446343074783111767652902201040686612652355112815287277445932470649011450306178426564315181101889703633150141561562281655405051834862292758507002401956388672629044270556675109736448754728341654622085931111877417822596337291489561808674287380858791838515827314950310267562197392652739218491885071755758103190221919238356287657719307982474854460247637130159634082092378224084944585333156045557834497039591455949006282415471277176985052920812264009522468408683744829457343450268,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625472200477495034310183406098045939895788983196346437865699930508759400332536887082064069676323736831024211874516084057764016086747229273476462292038,
  26058060604571151038758623933357364235838157390104529544422174658445680270381678687011776598164785205649858984801445879697370017968800327882462577180758466902726174224467886900318725374909406274207357138214082279116713417326722856614104130,
  510621592967619869334925173143086624041254051863860910786117505059243651382803789957308019344625916721064388597921437741313279351404030909874383965360822281820567416090528875032953321976795188227225364910956877095787279491334408859019650240016630055806909439629790461574600352570654100729700483012860547957348167280755695200170332121970795402024637132647356874718020533375380833223820017850349814696895472664341870097339197535290367041080442,
  510621592967619869334925173143086624037714882425961206118599019942816246310108640377344677601268289933289344957322380804862463567762409858403832523657112596018660787244166867651799516704614275671476507980815508426692103856320949648451371103015504834128568901936329660831520152485195176736485028675930298433745919263053171691733204913297833801456595458362350715074598380019284234059654572658900694718689386921008316700429574755739138307132538,
  19603905941797241559096658729704330670513106669179324132576861030825464595819814166072887498419292255208185328409671583481194057845317870404246144555107251222806916834721965932809922401829566110014377016,
  285274377409910689444174331288440308279141124064034726071649653470747065087486613863044294680283816054116837453470675732841395916261795652160743259520782903168683941981318143848474172436247605,
  250668912452962734954304286017340309854489581481109291662041174577427838462287860119637408715024500305521303302838762915439437051335701827527369386321434513115066946898316074114745479976691280771481680013101475414616347622443301942527881551758014909867389724844804203325894267251993503677919896999363089384162178853089383760939678747723117776310017121,
  61198464954336605213453194828452224085568745478786448159678021137067343374581997099520851737066528394902661939169619852402206311361255328986174166582381472928483141332596697781920283197434394719600019534448602396146569243760571763312471081972171608854343194542188526202610905090818726483867162353360129244180219446555025332260663756768339300856928,
  9749477952155474743725215618744193325498707680336636315522942938722419572407616710513849031307111255936672160009452496485056146434065594142971619643859915196571924606664428099615284631579847531650811116341861783586548979005864367828823171796605532237626255019114138702873637765761904686160,
  34637103681786650866048715680080481595477428403496312481916951952603185593622261326842550854476404424771148145323664568641701203394850777318691818287284119576539863349617085685579783104741575702670927191463686604025786641297539150859079476052109100918634230364582402647860300,
  11095417556276247349899562595837494563131946427186354413691642027909337440622078144755799853560535953120240545041640981457474161700,
  69647064818114016370342114138176022607064695294752565548831279292174531672296102806610146885123790026510565361631036883429536404607745450025611128020440632019284140248858372618018755720244,
  742187457912023573349680650290526092688005603508018259354228998784737977714184382617699221669301883637823840481076668383171787621991959782516606358874667345432756150562286640,
  22310273776234842225539059798540337480360972
]
def zc5Chunk_6 : List Nat := [
  31235911300618252602752849391903705343048976558936199124982744775522768500064108030749090309430554805888311554263363205117155135395815109202545731527330740119835832750543279092547466131652462140413268664254987710062501927065272121853518550539694962486512673717869777128923883052695328817404633313939097931815756223447487123383276140201682221295613887750079798955558947890469429683037822792087376949623479108125920967065612112187551834806626885432995332842463240525248825366757954004587463383215027037438504910253196828932467372808881961935330319163310480151921313347166771217260731510664046022550496189784791028162273178948310473472922198862913857648629101454543468585007486799622611305630571772529846832702326723411825101277422654513916314414496505375317374392887975703346734190966082778,
  2118832249194001078143451324254992495091119199307475080356987512577433808915583900596284919405894010844494331032987896916709939137802378521232611429084400365085254449905543338966319658852743627086969383992684860341252237552765105332246719446127004162792547469719579817981292308999896609530901467010448864243328060814937280521659618141042984958992516029830915700872147552371030161643120681467971221013733603912278967727678970403716757448599672719464359400756524747517043747772050349318104577294230128782314346476388840504591776100444969641765896129736399231714636142282662049314248887174815397705574712909680841524244384940,
  1594032217131282951196840566836960942641140743397988311443280024973961716682408558087823510994191933315649062702666067788281698767189653930331283378694786658761313841040487308435750358063927337821811928763623205307409195093543478538724078556554985302692251540514028331778414324813296145098456986239595336276565138530269213913062405171891033952887739884935405212956191861239448554640624567369480356963040989974004637139471315269593090399359229995505936947254238620235000150459194420832082649840013514354658868138151676942952050391945319046906162786535734789684661382298867136722022436002,
  191046219252764353035069139613757169020316671246742279853218710432319792600715933725387999656893562925633106466893024424862680640022549605496687037142302609821283701077855264632236081593672145028348138778371666594674047490163388308840280710024177053441378301010227511596186529565065906278709500979245571662693386068802780302119249264994934331531742424292765582450833427677937312748197383953370277454811852194203658167808423967833924943795701225233436204966661533906900654892812879570835344520,
  143727200945651608582613491890772789996653396965734433603488964047472497730356887433735412813464583049019643701336064941111325284625275226107738681938305908779723695909558757101484645800456142736601649773228859299742754607392077596941232017740386232098328029587263594972912966050151557461210618354349179903675674442905275358419290154433755325658601057826395448897649843963268983865474730284625986476870294463860239989531378293604277654888121337665690799230,
  2474763856806528851510963500543655194180429360284654376582886242130762621158211731324184373695895407572595332555933826106305180450118920427691166682517386561829186758242823589983426701503223630909227233632782118470456926089461916288070720702402014008498528207118053441928144937220220368054416841256532187377673225631673361021704361559824969625943347799833990533929053234160120174843573977590750850782954692563202157549894019760312768674407152040974439538616118711309954037206040575098030919283294954701009532231031372739618643328928277142228701184151367512682870670711768293931278577804094709603004151865281370544087478712628528058067205512546650726652746762922814104508985589915435416386856640963449803660363152528644792456215711207080798449975814774683490290209050903385469198977271971368593045841526472438743829730,
  17225836497749793358967247851120969514543383430900097483964729349971487776436240922277087233248857366193516720877050480614512268525980457030073691260402457298505444998067387215770993840523542153980268146767533326258679480775111805210238341158034267302977131899666445444085594730675739118490863465988036292835618861641525903603886336851782772635100604315033668708,
  3647712764402425599900078465250267033908888428138878831844211884562214814101576632232716783110292458230415698240376702094209570369795282422672162448309747751264759381568235026712434482421540899252892704871213578948174073920284018713979189513455129197498750361334593665755445068527387325509515014018731083321212484742983950534533542320278622,
  35548106312493581992245571956062167029764241533785703713458334702733603678048096654844296117974729031219018482056214804522035249992037921697370245513898790964317607949113706723872411766035442472942250530542398048894301670129214395083906938281348939910261358148461123200248232728839758997294140253903237837856544945921893308783162669731694008470061758136252395953338354334732156730037974660421700569502969380496958200086733237885850113557727021216064704518693383843806614442668855052844474745321336105109249528317645510820787783795282766782456531920051353086353950532671392303438199851166148953818728082050956593943975108649421998,
  448680181193063216834988933164652120182346797517778635026077094954477911090113076534031660241368798673736541053744392828600150058284407229379069027736325651624841974188908617342794300319755104110453313891736825222206758999651587336778650206226948098169200651423165960694892705404077003205356340983848163802167351890158720106903354959838899164525317232208351119282947360062013131231301502520956058627415671921591389021311047559650470467214321680885479495417337314591359069615508170617821110241464530102976347723604506324529277286863411468033302972450105405967385257095126530637343900116160494994197670,
  4260473057969217925626102705483993085481183959101906113176049052815463031187131801815858015746293248325503614714733035963259043797439220835116630764936652862909967045901987431834172908902550071088963937647973018823673532969033152464430843504691598866600624766581763395064419248603034705927023647126805840850686434946703919343322552295493255838106584526069636410060980705998317905802154968437576835607802904051946607817560626351372660705832220681076121533402710957457071674974386591877596311337439158495825623161417153563306247728401556,
  7334692001796527345929074654034838347689814729647696669229647093774691005481729753980471412905616524297665073449212699676029813222335748942556008905522302733595732774349557910111153878085425801128497783239923113843278477056614080342224799492235204103238,
  26058060604571151038758631339628713944203121166295683469832009494894930150474954560986251215903674401501268221894056491671812322174510420111544522765698937539957924267173294908888212571732140324603182851618241447466936849429668105851982914,
  510621592967619869334925173143086624041254051863860910786117505059243651382803789957308019344625916721064388597921437741313279351404030909874383965360822281820567416090528875032953321976795188227225364910956877095787279491334408859019650240016630055806909439629790461574600352570654100729700483012860547957348167280755365075662860424152338722133598067442763776809401688762865363505228748451788738318010881670493341264798232287149418927361146,
  22601764734587983239933103365426394143452757324772960739141485745484216560848780704557961037565079741502713894822740595962344174645312132685558021019273803256250708946003284958182896976501507556612579407269225331035513917,
  19603905941797241559096646572919531462813997581223275811749393047938818760680137459867060524105751310453473541484521960053363509956994445264745693966708292493464990715641262563884305943343670529120799800,
  285274377409910689444174154383938460709963657154341865851156661635305772661815535100570712880373340310375694265305675217727017442768475233820873748725109799029669240053645081408966593784042549,
  250668912452962734954304286017340309854489581481109291662041174577427838427371405913043933962340628779199154975974466122359523079716000366158907663312914425359858772891775467947641162072231824529738759206601543173077307363988156977868540779663707921237708751694041632481495202690243009785221087146161657093878844595223768155770829098039561732055405665,
  61198464954336605213453196409719828048932951357486222874956387407406622630063853741962586359366786461299329576764629055015064794979126563952127395610611619142479771220406047461079146787128111566118600003261649601682267010375546918235665546505697237897969658799712372395093810359708283910735721631530922530552881305289693870088352279920387033150560,
  9749477952155474743725215618744193325498707680336636315522942938722419572407616710513849031307111255936672160009452496485056146434065594142971619643859915196571924606664425735494906976841325187324094322974894117372385179472262643777577289293069016805792143153090787229848326793975360924752,
  34637103681786650866048715680080481595477364750254296820923169302099678547817577760219794780408304489813077111682035878761553769443770513244983603029893669132988252835987552556727865150704728348965528242124853561231208868086157678436703022116935572106037906149517406727773260,
  11095417556276247349899555715341133814147187593504256906911664116969179981470294188747266113747405122126519989085466310098070539300,
  69647064818114016370342114138176022607064567303061537439079953592515873914906887787684452989387057438995329951458838388289696650930276188525807101239417190107746216629322290112734968163380,
  247436079867618788236221810941287993326883648474110677102655413123153961664599275162182390222383041683366987803193513014681799705157578195360241323969463536582523986769140784,
  78056692248038034713965193586120584719367180
]
def zc5Chunk_7 : List Nat := [
  31235911300618252602752849391903705343048976558936199124982744775522768500064108030749090309430554805888311029132776127158624484321387254478111273695822536205763831794378542666909165718400661345231150557621015796439133414184844848782567082766640369115145522576409970332823662150194938501158484174679127063070994849230199464253625329625573573938767643419780678733633429468643449319429879688014126160284892114582828483689726791116788217896996053449348424705447966316363690931573613813495732777764176058722326366971440325096417543742381314347089045475441136482760333025449059137929741985568849732846140404412322778685445010163347989966841904927275691177448620173144444884540316779227184916575816403895991820015784187146113341058471559452457253036257288078424308351950027113235251774535765210,
  126292243551850383171048852398606760139246888526742252209577490523183753857918205460858840446777204136255003813865539768750549655083714951121021226328536688044938004498406194979919736518697287686744708704147053100791115853962561742059592812460239803152284803130391872474301827843058719803393163529422606139933320748141006413265882199427389489774861952418068072037280293899019005636548400502059208794360544554841943343326386066045324117499977428381188916440258114766964989146649222474886596232587369122928385501327123767012693985108411154931255184406155344560086732618238649128878429981091322237518783494926234553514,
  1594032217131282951196841555329085124520780664475864065283803442715028044887550278353518789821300606214772520468417564983277522546215857111593950165938243457437781598531989197778420992345944528728936936244393865039930275665220314424804330043465444981946013245027170631894985839787639803355562887016415369432232423186454815058520235818486950175068099788558380223047997842704011530534009511786037129835269852795311895749187224174808127475345420050087581945555536437255389634133135342458271352260660499650815861554359281442395707576347274441747569025829939450002374530517791735398904368290,
  191046219252764353035069258085442406313631237850875802687182089740017629160993521685641263840369324033888813430695644835595155938507960261772751109646643944410030172481978800073764720504022211520627207405547705338032668007650753147006858525458185101603671117900623330679906360753920941056950054168273148376390910057887145494229553366700730498966970524004750199874102686765563012687813565230906652498668263086592659050966353568542295400406055401384602369436919002404652912943623879968528796808,
  143727200945651608582613547595893972432333216065431544746150886100501644692022834735177911581954098373671588540886393019735864021496123757261701401542242874729103927288435270408004359713094355330971792948003091198465957023791905497615778973153051306283734204682584657252615607334626181490709852717303150083219897188445701323331091854140957252323095159855476164068319100658146856417884132602836965287184357890760898879406519627994782504405019662560127880318,
  108128328173512451104125032071710526251633423562305900466732622515634264970591210050970368403900071699023421981334372381879619710799663132714538129839155738083354404256785676519184911717818765884164959747015855804258420378787048587766562217865756597823982455864474518202557258826403476602537329193282667520925765279826139555014860890376760165450801376133133591313082986789586867250638123381027163496283593195325275245684,
  17225836497749793358967247851120969514543383430900097483964729349971487776436240922277087233248857366193516720877050480614512268525980457030073691260402457298505444998067387215770993840507960338650609258882341619945010900563338041221744984329166314477416457369347809086527101425311973599857577817718327070357053279098263956171136502659371131185129630686081191012,
  217420623564864730829005104973501944622622669499652681914113643084432810382977047818995643823961948058335673598226624659485989674341766435283539097791018540702648215889464070276027837832520129279858145126597128384669953125207373844969338420832064535157052279695221834277507222531066097512928585195776135492016411981520482929372826716,
  596398257995668323697614285750397485686433109288494048912692588308057459365007375967200202339223511498232206354945952103169392868292388104019336868471517863682675404120559074774954032253585707409599106305734610114312644557238784630989934106904840261881377122645620379746463508080167383280581029082309783375825801577627232872318070002956324363376728808167582235662920719353102172431786746994527232214048197911988502790663374241351728443188490203661441529623739289728886672834617868630556173031693987562366431903514517357989978104908478989247767643347662506548205357029663863440044543485684506099091838884158467556850302339365255895846064,
  448680181193063216834988933164652120182346797517778635026077094954477911090113076534031660241368798673736541053744392828600150058284407229379069027736325651624841974188908617342794300319755104110453313891736825222206758999651587336778650206226948098169200651423165960694892705404077003205356340983848163802167351890158720106903354959838899164525317232208351119282947360062013131231301502520956058627415671921591389021311047559650470467214321680885479495417337314498437281561941401882585466867757209380589987004583865730863653728770494630600765927470687893778699654918271371729862788651177616991063206,
  4260473057969217925626102705483993085481183959101906113176049052815463031187131801815858015746293248325503614714733035963259043797439220835116630764936652862909967045901987431834172908902550071088963937647973018823673532969033152464430843504691598866600624766581763395064419248603034705927023647126805840850686435443730376075968831758536412066121088475907924895938625050277057737636269112008512818948691211169690046953008743720876918139955029073200870047697214469826355431137826131471941109931898338879086570578165728191183416551541908,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625595509545697670073162033360859007535545379224826336145706229288555372447127152573473642891503683465902872228201064379398497804066647078401273246790,
  26058060604571151038758623933357364235838157390104529544422174658445680270381678687011776598164785205649858984801445879695833339721269873423576110306068115824966634585348127678621588290516062894893366726941915847117962963692481373123120194,
  510621592967619869334925173143086624041253113485175031190880870974503144463903075436950818387915529387431970229188416545997435783547991512913828535578945116944725224943300087364096862945321454622145472583270687425762875955114804491615284775088516926187452529840554526462046157406407615253007618678203222053336326036215264470103829777462266219764209247444230697483243662696430647687906064223622892800086324184461522232375323188796791472524410,
  22601764734587983239933103365426394143452757324772960739141485745484216560848780704557961037482495341030228875404894450466294923076208658895082306596550257403753191945659313067687971239112377134278610767367639093228069949,
  19603905941797241559096644547283543667183204967914562196256756536510438742911534153020183789266288124414553864084779911956809406053704391939217620308555004643065025047346118576909916138829975625138179128,
  69647064797341476915081623849716872138462188492195978044836341179381607687374661587657298505928666028837118518913739192588231424868602454140806459843941138468916978022782749963006389754932,
  866863668190100441948254361350651437964853025316727101243171156180215059302187101901995356791562302350940380776380416863598784500743586044846538123783373880565026691590202673561135547048157275868823668509762609022495667202837791414595134538245457323634115120226261796554343702036894386895346453564223304540132403297419642113215005600116639173874680620012996936391986278,
  12959279038292847619047542933096756211468563063396990483247305518746407794347625472606962423644308981912518701625279858333352705460510862155073241415786054839386395160525760966330732457563476261121392603976109835741640956851770197559249943284317157546524724101638969786559200746328542959958435310781900112200305124194237025370,
  11240382786377878228970043958134464856793321784827055144915724875234554540587337092257102573924631968111676147678265649070694806057103804437581955506079268304276623857438806231287539998686045332240409788070663356180679977924845060931934506904661368537315414835830489826673543356522127854390597603483636339797,
  2064532261001268080833477716450719928457579324625413237788594563133370814098830549824703616904910071694385546177739611148676987005836279910201306046817463302517153097189744333105737124435601557798966949363683080136518717887337784334812764964566815909974346249069931594,
  11095417556276247349899562595837494563131946427186354413691642027909337440622078144755799853560535953120240545041624655908808176676,
  208907197430727815509962625190580877179594123181887036152167355825029537873700898234024857652527749684187583698501069094030938336386732340803456499581067859098074838701262220709304805100596,
  742187457912023573349680650290526092688005104427471665048327607738903345597595156256520204083414248274364353003211182247976787836260585396542866830248882547131738500572105776,
  434959831041339294674909709383334888598418444
]
def zc5Chunk_8 : List Nat := [
  31235911300618252602752849391903705343048976558936199124982744775522768500064108030749090309430554805888311029132776127158624484321387254478111273695822536205763831794378542666909165718400661345231150557621015796439133414184844848782567012642434140969921958821659387935399016905792275452654290934423512253267762824637076317040628580949481948451268657703419724340746122095045109530590501582968632533412657684626107706666039664518896729186191476060960233522390223546195931111662668033183493475962934808869731251812437407051123701562249058578246959466488274780015516520042026829967210117221566517013528535298467295603381130689842304901985430325098762474279639137059001586776555655863351329276352340267520849611126190798972682734802605957575542137804442548402460374574112987051508972883283162,
  126292243551850383171048852398606760139246888526742252209577490523183753857918205460858840446777204136255003813865539768750549655083714951121021226328536688044938004498406194979919736518697287686744708704147053100791115853962561742059592812460239803152284803130391872474301827843058719803393163529422606139933320748141006413265882199427389489774861952418068072037327727083633979791043219112949357745610802435345850986578273467114776817258843175895104543505530155513769865833793097839471788189457394233598606285316208886835151215423431565462881285332564188299346188061449038271964893306507563348512574212111664680106,
  1594032217131282951196841555329085124520780664475864065283803442715028044887550278353518789821300606214772520468417564983277522546215857111593950165938243457437781598531989197778420992345944528728936936244393865039930275665220314424804330043465444981946013245027170631894985839787639803355562887016415369432232423186454815058520235818486950175068099788558380223048494869160744176813472554942265144339219691083797773393531502914639961589488990986070922833862654180694525082250504846715705475069052624399330156057871650726151871015886868786546163485010322710949791279092419612567727508642,
  191046219252764353035069139613757169020316671246742279853218710432319792600715933725387999656893562925633106466893024424862680640022549605496687037142302609821283701077855264632236081593672145028348138778371666594674047490163388308840280710024177053441378301010227511596186529565065906278709500979245571662693386068802780302119249264994934331531742424292858504238876163705679888958525863093685854894814324252471637007869757198809581616357064917655624990544994093838865201586459879746381548680,
  143727200945651608582613547595893972432333216065431544746150886100501644692022834735177911581954098373671586124579447937334581400687050335899166359944626044832484450406598091677464630584564532603391315172889795976477677761263951911145291969808479781830362631293749308227906400036634559566382269715740548461387802594877348752683452878446007869645150456663044856676799869193130371313595103935165489729746304132946327322379764017022151177777691981430562753662,
  108128328173512451104125073979585893819048555698132836131071927262403424196946401998880786052421146832423101552300233754115460204662215046210753760473625121719815970987155051182157686578674804521440142192937736098204312237447995155609883356797604561898688677233503401283265487165273349369935919170781105467217508727222420997556393604669875971513574278810539286271727367088465181040362865104563741796621967993121330433140,
  17225836497749793358967237169025885442559140772095984775578141137090659598156618221279479563239564304364899530246059472436226613537012100331716645081167695288619696487997831783885668020944101429687148819472215433616023628408756077419494926399452805400309279740573624056477195027446419246643805765666266824932937599195231165810669800078036350978984813756585872484,
  2816411144000587483541305708567823182944713309958467575802029629577436428618297402686885768859887384588980124642444084508867463040347570682353693787264776962303814706292775719446086746254070606145586182153689367062450754850480808791708947408843918488647302632285831550018477320648614432772034858792413581128991724159392688595057431004404349198791638360916555392990383271886312854586224955750448312331691466756816018791526035986588934012822250783747132696849679051832641089256733222600807175883274463209528602281706820666479784887005471247623963346310946606410046745956708399563954955833539783293887242912290002629845896470267121239216722058727401019324501174,
  167871185779606549950915915284623097356838781235126708495737888191785599530375247616629765932832469905951000361936005726617543902402980039292104797872583885701110246511293349140939031923893273369514947452540646013730348510772099820626088019702537233750167952982331451042370929008399551754602740159819141775657543973050909920579214740843997362576360354468498971491042862568286203589109722385386741652925195248853977702519444142952047578021719860819985185328472724516338057472532635984449672618559897801571264753742697556124971092360684516552997644176777678195428522284110139839941602305513622932626268122995938872067657214415055550762948316350522592436,
  337549451723754354336358077799319991876020694320197640204063105470375281095860459602019446873198057092871289096196729295980123081303148129594066719631318310408132217299015786547099959341183946482897359794610607228066978437585587967760517877647391252743609773389019424185488560609253764041088396844462060713032901346666305365639378504564077355604899351449730476990276422091358379386670846468542831164754979420148686726632383210641811387147542892779972413470985831820186318513625680154356010036041775151701501234955072893149296507530654080676762075994767821516049564,
  20119515164122244974157697718513545370610842771875597913975744414206334392275219202204693476217433851687049749264303075161664069285839776942594754942750858738167921585252659754233333783163713726354395100405952109839988991668592969794373740811743409220283278022643862340982782971150885203433934911770080252923993780506217867617740386655752834540571558816540809643922357155140445688984226301324644040435535970366732410067405470259135563143250993554237761818624760797285951296888555298621524777441031173517403150057257990621254040819535021336132937764875275418,
  15136240906693790503861474141759376071905604547327979271857204432363774710778859689652317518405983271955614645737661518332303214471392617441305019871905423748392897619917736090823926467927615062647970241375765317458813731991264656592671448781628672721749653349681223736539709508582504007200785001644960679410773466743882940052214774047598350611214196870747637562629030379617411278440050221629353769734404674574780363243139195159672611567755369633887503808757620118275226394543923732366140253312483660946184109471406492816,
  2411342295340601297937961830983521324773924304980814844020091617144616883843955744236374079207944617399725511854893412181999468699835882108080980501100620978019296712045157891177575186593019973351121949488301856983789871982222471718579001627076005141304595812144319255604254318496018004969722478391077542765660762269598182918847190079164744967273848905526635845570199705715017074741125736510042206575954328364569146063183715900673177375614332962111179471980606592,
  8566808756926751648343418675976299868942207300580146679252250468808742609794946589248262395727609747807653348612054643432143552316787385720719003149883338387906294684786551454101211741207393307288675819280505610407025585509979037079300928877060546331650655148395114422059230884428934888922393321277146834680354325078604144461448264561783876186768528000871625182534443112392041217220601322723744143361421192483031617764512373983384310563875334945916,
  124663474808428897061726004137432573639775633237031723178044690702536965681095970672300348032787433204070163568380590644609581272784572800313996826040244330260651889119038145609392311034898831794312239773673438819895241608025025212946786611977471916829558510773305777505232462428352370303714378464710557637518497358641975109197196669178684072131039126174375545918971808753211996427257869839688008273151607626928245928771369940556129565817,
  1152259456287087542105520892258262082797748980769579810570723987348141347776415248746168846157025360913746810105974195044340891913364277487726873953854664564949968823976228927312830051591594577597271670659717103879618497523590553914102078707988625968617349370633237827176147309451414353764165235916372320474771425423847312263047281075925766566268618744365802269880119796801294877241904033329909797234936944,
  19603905941797241559096648599051086085199709620904368158594194595198530805831807874547643687858871773675821247110941306790152772604141503327279129170243365094962167161236821839490896647664800958240525368,
  61198464954336605213453196409719828048932951357486222874956387407406622630063853741962586359366786461299329576764629055015064794979126563952127395610611619142479771220406047461079146787128111566118600003261649601682267010375546918235665546505697237897969658799712372395093810359708283910735721631530922530552881305289693870088352305253134953876576,
  772433223392229460660747338020208729070243169327998872220108631583766319411005729835004002948976330106526022704358692044551594675145842442460364615636787403185121129559724469135530626912466703861846713083369521553252591880644215296413351754122317847074194898235073735243824755358924386452432544071400523647098954984536,
  46040607906735600419692186353503715464010656493500683604458672704715041873116911664615696983032117419890608271709133725891938212916330312991948801203397937329327308642056471599932177158911906080278167359107572362219068417357520304771309118214338683083929056845740241754949031775259063672156867389200212437240918,
  2064532260385512370807442923495236904417652337287884884939208378376764985248932562131763235461040393851742510096436852297329399753010080542880211985858759494166450847808664298847306621334354323707101044580284281357032877482235908296734933103365823369276996364716223562,
  11095417556276247349899555715341133814147187593504256906911664116969179981470294188747266113747405122126519989085450406761869620260,
  69647064818114016370342114138176022607064567303061537439079953592515873914906887787684452989387057438995329951458838388289696650930276188525807101239417190107746216629322290112734942989364,
  247436079867618788236221810941287993326883193756279188729791775331946275837349303783996578649560609047580790159268951769496768559016701475619751353603054120738655600424217648,
  434959831041339294268599626675130672563096588
]
def zc5Chunk_9 : List Nat := [
  110972249347505611903673794466527487889774435434915622850056117895802858689699576983475655380838988509555437195657719436893395557799495097975337575699861408359938101828759970073119097827419464313422084377497550425855461995227312497140351669993531279174755177669112681112086958993001715637950297734057114494914039432766824633835836177951905984868080405671298415976554172382291218500816216342337435235612474743301477104002806833421967248473115203339375769471623735023669846517654171010878970816241295382350325275557469256967070428283483047392755615586898906950959207032653435316267715569917967354785924528449422942217813329044950658186753392536630349883921079953080454026287009143535096783260011483528753917129186613814760432201052516114985623988353910486555336537695510858966,
  2118832249194001078143451324254992495091119199307475080356987512577433808915583900596284919405894010844494331032987896916865326093967675223496215399494907595673697650637529868200231743127403723319796013166493117285589648973490424529073025797137943248872590989140092714336374296945705307835522368370933524476061929405068880916930954909873428249992759315214596774677882844180671551324013441784919946968138233130637870818832884922029900240362907782413784584646015395861304189528551305189632796670394115327174670325604982721606058244579318156071675396437751750860361121423487698572374810491134749935568782473243391930614680748,
  1594032217131282951196841514141916353141647914934607327222857839096246746132486419370706911270004284815960288435936052449192105798537920098043456133455601446691956408893149557833998211750192925101207061186445958359062812905734714163577393524542921684476431145887492046576449132726070828669668756936299527342414780085209595826749873599901509321671645640159483105496482276523791444504011198173948525495501869303183340553294683401364545762511741144428615919265015904420536810883659607811933687670134863163202188983584330718460280492210190300834156124143478110922090923072358958564414327970,
  71478876734411205170821195613582817090481541627066611313381818429229051935752149026069183432981645774573983520268561153577348491626525530423126986026160822218886416099620677894335769939957638538667637407349928829521740573526194384163408453445396035858605207535617619326810999228094043369507804947752827372784357119151591758560588665103868676472311406591883287716324763384799732983720218967502477296730731148283282821872219160565454199101691258082651722817069955911980497879120403681469914556209905619871896437044382570758377361633504657411222,
  1814092317485903870863344341566737018835265160085546080140624420539476982151401574917685122145694663411317329149845064121140557115675527985067332144342320868566443002400998623508542497018442087190668269543321476059494530318391054945617008824931923088931439880774674796304311282793298555716333697064362792260899595424090123360342861868271588551326185714053361335583173247836149147740059536364054805556228990975243113239513402486,
  1364771373487866659720771746532072373697806145683485433866462877844070783681526836174008210138288382669152834968057843318662384427030868963956220927084422650465627026405972217885641116428723654214737991043646167265726735424114219416627184671773364330458447708601676717070882729732882353918816118095563723447872289989730501773858910470820694695399814583215986694508734929426671329179995212908,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439669533018399686300068015540283098798200962746774694234708464406308823655760824051244921648027113483698025004587852532733265872724117387978980528833511829104638864131938138151930383033183971221309637727550198729304179027197275603356308340564808835539096717970089455031909193997409996471125148358596759072139497150080518347312877883899031745827117456302402107846282335307597060370741172285125532012501808449640867330903486404525579500912791056100500327988191781018239506126891830030744319225277668414236817853391329746398103088206214062215629446264906238016027392191341193241000587076082157038154720586295313824835907564342474,
  3743652540246202991118936256437744749017995816474967973463828659180222093434693294469933161650700342848074080977035359103639711513244708515632151074413016989979401564731790476340342031159692607069153993944250347660231575843990550462014296020852463636117551002615594929049940594101501967120063280063249464238416012978130973737865283477929651083259828422133192548850730634550725280813502297938639536661057165958297343617473736465179736909799439543503758766843902966266304322021531513259044961508449369379998832108606744728452801859404814160520230293890194647394426841248807543799581998364497749867949447897269549627362360343670866688724963499984331371605281687097176552740806481141695145524071616,
  35548106312493581992245571956062167029764241533785703713458334702733603678048096654844296117974729031219018482056214804522035249992037921697370245513898790964317607949113706723872411766035442472942250530542398048894301670129214395083906938281348939910261358148461123200248232728839758997294140253903237837856544945921893308783162669731694008470061758136252395953338354334732156730037974660421700569502969380496958200086733237876064307118139300724287577699853618353185239658518598479207195897855988722861463127319986489336915767657491773084291098208524913749005290541015946371680888862143989588876858909749703393166665911097101486,
  1345821528423289482002644011109770519647810362791115884817328760101423670937062605874444527158308975268842108977787934537661370569498901821352052664460114126460163963265829714796145544448592567855170986293221397001936732177838388534226389507633893804458414691112689079706732382755557736356995160432337045299220774841637902401064029003347589465838265436027381042762576095201136726661160564084178140684756484342730553787816185568157666667943934777253783601560281401550455336360400737691075795720720030901106869334666871463310997330738232078792043110068105669729813470812625175290120745470783529919974566,
  4260473057969217925626102705483993085481183959101906113176049052815463031187131801815858015746293248325503614714733035963259043797439219702196022910000694106548710010221645015916147833627154759585658659512401396953879179171289735314456702293913446625452121769525320950697817171892520696785805442423120759348557437452960775020023229009468787094237088298458678908866201283505746938402759656321389204638403263404144038390831262615365642501617404738340423693003618398512763836988791929645007307813432423847196048660821099416811705745804436,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625472200477495034310183406098045939895788983196346437865699930508759400332536887082064069676323736831024211874516084057764016086747229273476437118022,
  165706180767191292089899138562928340456420476882503075771437328878133404222610438589605268110636014821441619845684788540226080592211468929821352890753756962779163243376822098676578427182200718531288229541021982414545971964019324538171384940334322097611101467146664443952374479528822494194229597292991351889023566775426398845778403271822610164854794147021597229368668297629692509853946188363891497774143624752825084322958238129347936613674588143129895265064745413180660388995,
  1531615527704702254925645046366213173774565181988433425943813593917533074951729345129786376866537491649338820034535171035916598185848062955153715974296066445337099621550331837013345872476718681335081705626355347873544770265636596372850174670283956475180064815302582516647761475566579555759814733925535580982595168225855009497710192587319842502206620813460306611747568843074015612531309704858984357594000204375933334646513199099702192086453370,
  1531615527704702254925645046366213173774565181988433425943813593917533074951729345129786376866537491649338820034535171035916598185848062955153715974296066445337099621550331699780586500445801897657655245263169339957952317306707392251240763659792740782585448647640301957125401976368912085590655621382290257021778296985787219644403162544799902953217215607995159433900179070439424665995468285671352908569292693691677910852190404145706726215126138,
  1152259456287087542105520892258262082797748980769579810570723987348141347776415248746168846157025360913746810105974195044340891913364277374226095472683710019756556139159687352861082322911561875317647235456842604602398428058265940190226203508323853913048357538642216916714604715482625350204120452439597541141810058908332519500736243799648770257958713399732526852855307077501560365251460330058140802913143920,
  68680015581076594716639571920529728102549849794481981430692910393961748348260834738383820423902592713460136062262904348632150406441943488968974082033855320200714834878426036409204144651386849601128532615711844241762067559854146253480088919897309178891413184421230018397179709368589915860491142293355491182509434374621360152835703628053725612683489956299169169130777916048119879379946577924559221870,
  61198464954336605213453194828452224085568745478786448159678021137067343374581997099520851737066528394902661939169619852406185414819198673796954957774672900170886195259440547281277808435655428741815781310424766015779615711826743307357700674495801028397782817782070706503790354089743285662687189425390600941191975379690570024636730007841415897820256,
  38871511264440496860784583922806896182058054702142681048151584882765236687466836682084409828635899469373186797602537839629474558527355214282056821087424567424150658952747693635517514902761271998174878857708701883937657389247977338224394271183222363158736220869000483425286931242175973361896888610771639221743012352840930692186,
  138099349784825509107067574358065429087929143115805673384864815214494973145849797954568882160269399250592843287878514869955027383972379985538472963049791264011277539417310823368163599157503364714718691736857156834710952372318072572067992884615048414441517204331284027235184629792199135233440643670130288073116758,
  6192589016887415766826573140829571650066575731240049150950175988703939828302767721221152906524606718867032784340536667351821801804403231843313076459019607050508401065347078692156336789724806114823721456259359587072958785523150883910019785021517778474040233020574665802,
  90114030417861297127478947234770336218448584713624574228745419367681313135876083415076615442006830109560291520618726897400073384115286634817502293430437669310899234047204353441430965754622682504468269417111290197833423524908006713813225869984566502884848711,
  2349546058427444146388007681620581038194846827442209919899323685254634415888718670668068697200075087171040286,
  558359784977112308960953328718883035785577353281077599637163041657326303019091273534523188846324744053424483473269807846846992661732338726,
  91382881387457913755807988934821222319558661133,
  7086144853547518297094
]
def zc5Chunk_10 : List Nat := [
  110972249347505611903673794466527487889774435434915622850056117895802858689699576983475655380838988509555437195657719436893395557799495097975337575699861408359938101828759970073119097827419464313422084377497550425855461995227312497140351669993531279174755177669112681112086958993001715637950297734057114494914039432766824633835836177951905984868080405671298415976554172382291218500816216342337435235612474743301477104002806833421967248473115203339375769471623735023669846517654171010878970816241295382350325275557469256967070428283483047392755615586898906950959207032653435316267715569917967354785924528449422942217813329044950658186753299614842322040162202283590562735894752928361079565502441324016000628466270898955864040130629077191940077334358992474686189263735842933974,
  2118832249194001078143451324254992495091119199307475080356987512577433808915583900596284919405894010844494331032987896916709939137802378521232611429084400365085254449905543338966319658852743627086969383992684860341252237552765105332246719446127004162813346696492880849612873062373905092945256152295874660433761178022988275384855709938806477783316017882188992220567326109563799624826030331127692059152941044484778056200031534616658440990870247254291890392471017428861156938416254068041243128457316397960249912540349593675806112894411588246120770225976938846347670467989030815577474731577092924358048751715014270998535998636,
  1594032217131282951196841514141916353141647914934607327222857839096246746132486419370706911270004284815960288435936052449192105798537920098043456133455601446691956408893149557833998211750192925101207061186445958359062812905734714163577393524542921684476431145887492046576449132726070828669668756936299527342414780085209595826749873599901509321672336039673462680752931230325482499640900242401834090247473534649438492047328974163661720093269493398117879825546770260705285757661864337236530511488815162132610265919020361733057386191458661849473662399749206719023353740565537821862634982562,
  15136240906693790503861475706141581561217436034685963850046120711361038671452587163831836286595185431847889062769348328176450697491505421877499770190562707148610490699500732190559569571742056015533536920990728887852368717500988380314909416148994438001975643310458060165766149915893242374923189046457501433263732985713130456717556094918144770135475548812152331017538613168756248247453330251671511901655962538664988926297191715158194787900300686169522899378102964879592335648883057182715750955765447528904747315769362091152,
  73358867801248355231824338914119947996530091805875893099620330416728203599592134437165608004418935830748020167013385627814040114145617329117539422752056986078256088483614562685814143474709968971337306628089212212366586018117124785999439149082990653494021371404957793255787661609318110446301331777385431181004090400815864291677724304659237123891111188719098841152309185988405315980216799702769446527883951304550481716287898835483349925421951669254203585012881064169662284725980798794691551616993495854576680310019568108316994326829972602884342090598316056072872277117899501719759712097008036144272722347025127299156513791525651164027031909948369558484550584311208235442901209008540961327448933155748421029838917247674111165703039185704291143407113960898212852472070396767451039184870284418342425658160720836705596120101204394747445930467572400353161887805902756243266507535234247965580599903653112,
  1364771373487866659720771746532072373697806145683485433866462877844070783681526836174008210138288382669152834968057843318573647454696682317833793441817567824821746247085235381533109650229146118897807248762044151521731348962645008636059119765762746437685973463275991308038850544625850803593607396490871952752259065274574571083383726018714269775317890144183996152035877565978594355475472452716,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439585874889343473139711049480422556083838349994554784773872428059551418908499803415678086629056870768997139856748726405662484542216620267862848014400023523291569312518959525214090711942018689763101370594241248798686564704129603308307890943160936976943549407983415963560002324387425009577916488879574340871497211291023255814597114849314472313737144207219081211807913972111595377144489840274587031349394146503905443942722337352431321269946919058649153726747539300161628022644501661534287859614364810714650962216276241360647338076104892945877587257395177414754017176292546005395504275909579315476372167788387600225486161932455114,
  11229130224122698985307808622613829685969296859171284911670746905805669794190809395468448523233719387414364481337041850362795662435902169391771407282785620099361071196524881945800437473107679743632660772077068658852032418758632039996295275776113602948960349909936824692285895251430851258780983512013527651701557532273328651990876337100881634444218739656496520067514349509661139040680184261819316345564933383881758974148854893855910372879589156009816656546865962833168670137118726704694506166427664748960620580425194855582711610586809966641801655476374243378307966622292529729635739999223412600150594600007353259139443865884502122439826422220784774352189715310155548131979798951542853684602866880,
  35548106312493581992245571956062167029764241533785703713458334702733603678048096654844296117974729031219017884430047995040976576107286697865685037879438272934119427449736540006098391548012835229015297073467648632187404904200958289563055959094227109032615872495644981650610711059595884762048463348113675403233314299396838011212272087104399270234937939198253550651317616352338698943418493092337723280314997711088167097955045997186199207014034314017938604702081673153146532927373878655010475416788296947826782247978365871163701893374260983664155426587260373427265189909667189883205357376490320331335184934402571370384381032735444142,
  1345821528423289482002644011109770519647810362791115884817328760101423670937062605874444527158308975268842108977787934537661370569498901821352052664460114126460163963265829714796145544448592567855170986293221397001936732177838388534226389507633893804458414691112689079706732382755557736356995160432337045299220774841637902401064029003347589465838265436027381042762576129356534757276757137361726886859812699994222930355141630627302503241064893877545282880885275631772970247090475744450178859797662544747132442043782329271387440984135189067771373946505828488516715035604758908219892299865273365759528102,
  4260473057969217925626102705483993085481183959101906113176049052815463031187131801815858015746293248325503614714733035963259043797439219702196022910000694106548710010221645015916147833627154759585658659512401396953879179171289735314456702293913446625452121769525320950697817171892520696785805442423120759348557437949987231752669508472511943322251592248296967394743845627784486770236873799892325187979291570521887477526279379984869899935740213130465172207298121910882047593152231469239352106407891604230456996077569674044688874568944788,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625472200477495034310183406098045939895788983196346437865699930508759400332536887082064069673189017204055585187574304577794917450942565662230491180102,
  40455610538865061545385520377344659958615779492233441221212873482487301756427197315611247897511614951447231932600793292992070159736985511660265196814188574135077378449450480829370619301102652821328544425593195012238602359118851679792367927837546569335625853129163974771965225217229422567971445882313686512572122380300863894793397804316702959633870503803694617824260468775245100361027572346352701287276606507884740145759540401265679533209708170149741490276569868281056386,
  8566808756926751648343415355692735537938297664706766395384056505677179025113140724901084568167800405923950871199285153074901851049593143733437016903420379922614551345716169075077148545311902956351707292863049978931152792969893994162829724453066842651532108908054649988663797560660549990108535590471088584748235948343497781177392254110441065592060629083139807917924379720621532668620258698143218318616830950756783272353686307082000572972975519698044,
  124663474808428897061725926831050872617285237153295114623492160401783000857990700080530678551270724060458624118018278998091500218829415247863890809103872271672751745252119869295553832890373470735323512143349951406450267829023671043009821606095318395709202500393264138681224400791648259397360382726799628904930795257355032183715993136132040129039102534432705220949105839822604304472914265770989459401234786266557870858063514935490758892665,
  384148990567867269533497614100453606681445500017371035622284095119358413852642200443964184728144990971687433862684145039887482963782422836087955073518493654576175121031532837204258452236033376075681601376106084949052629802786907098819695201672923330655950627279789454578245708775736869475195901725014870784027747345061465165335342454620585902763464083634714641670202999984817107273792643578032514335761520,
  68680015581076594716639571920529728102549849794481981430692910393961748348260834738383820423902592713460136062262904348632150406441943489000858718655473108875192269281696241531680010249824844297326277498351039559470382879561574785771369927541396188294735999253836779483003107056142429474815745810000856446000461288802024290366769461855897332547646441641230718596701605449835907146388464469612170350,
  61198464954336605213453194828452224085568745478786448159678021137067343374581997099520851737066528394902661939169619852402206311361255328986174166582381472928483141332596697781920283197434394719600019534448602396146569243803540401382337446579822781096720194725131640545756467122624350607479063762424973187477109935579970829017689634107618658624608,
  38871511264440496860784583922806896182058028563173500160571559117264245999714410682027498338797554729772258991524292433857542161518399548805840023129325782642815721108180820111822386160516796992237264279698388850445333948367891602234642426206404906574298720213275248859453653422277164649187104529357107652743605633089775078490,
  46040607906735600419692186353503715464010656493500683604458672704715041873116911664615696983032117419890608271709133725891938212916330300749093891431421261954405028738713325300441401531914916052176599052545580981762917658135629267786897844497254822561025162359365708511184459092946443478716285116084888958667862,
  2064532261001268080833477716450719928457579324625413237788594563133370814098830549824703616904910071694385546177739611148676987005836279910201306046817463302517153097189744333105737124435601557798966949363683080136518717887337784334812764964566815909974346249044757578,
  30042898448319000902607188857665750088309568303890602514563864142595714861801105869012879220898467926517849936175329074448047133131131412085979624634164258932536949537312383954205683031404646430731619320630606382277891940427620783663773399378505068452422727,
  2349546058427444146388007195953249396642409566283974903504573382593836591523229663869495702313309669066542110,
  186150217007358867853710539973235213141489113994098882485489457461411837565944372950307462361609700041678671217464266836300109731588140070,
  1918655858827851419635168727573534619529834935309,
  1732268217474286597
]
def zc5Chunk_11 : List Nat := [
  110972249347505611903673794466527487889774435434915622850056117895802858689699576983475655380433507929208447195963758673117947336063007753538395899774866862633205197177820631593878961177554876615317512921415156512681300364043913160407444038580241238879712143493524664153010051084339218505714247922796937340756230210785522776590873196816818429674578968465994057446743984614688892118203096961290293403954595213484718664886765852469254202666685743357471588392471136954220225405402617572251243161029188902447206973219286289666760883380080888404931029032247985292619703075352220732218282870463097893915927581416916537256973986326485268440459469168813929459036595061123023791173996815552507905223995506865420748794759074727923722398795611888853083173667640115309218939882379939030,
  2118832249194001078143451324254992495091119199307475080356987512577433808915583900596284919405894010844494331032987896916865326093967675223496215399494907595673697650637529868200231743127403723319796013166493117285589648973490424529073025797137943248872590989140092714336374296945705307835522368370933524476061929405068861495837449658778236059788745102681780349215670681384036633348224229172118307500918043910021836331414108075022857310068478392224321176944596548598600304935356452633006275133980826030450653799394200945788696841541575847514654675508899423303614302678712349267781162998397734578800165292319558692893625516,
  1594032217131282951196841514141916353141647914934607327222857839096246746132486419370706911270004284815960288435936052449192105798537920098043456133455601446691956408893149557833998211750192925101207061186445958359062812905734714163577393524542921684476431145887492046576449132726070828669668756936299527342414780085209595826749873596240204456205600252581428315559896020181852710259632526699930799193140404556345109982661805002008361653410498367906741751154139689269674334483919858531807043583428459241538759567885029489495515213276040049234352456161289986047318801120347284866011761826,
  15136240906693790503861474141759376071905604547327979271857204432363774710778859689652317518405983271955614645737661518332303214471392617441305019871905423748392897619917736090823926467927615062647970241375765317458813731991264656592671448781628672721601070512491825011728931032055575034724691048671694451879683951474877501711280043778660005098693042284672321585691542094023485450077363763819645441409098079544306007457762657993044034226338896260782091527027999795376921041632129054821638419832806854718485435836297907344,
  8566808756926751648343418675976299868942207300580146679252250468808742610988244085658019008650307029776747642969517158239551321914761743609404649273799298249886268533886404105635179168274217851699486143151699336988074724693568871337082428185563086143028904786248880872266850072751533510793073703290672025983011250045077976436601036217230567815223148806252183687385296177898594805249851170069131758503679390646930020803475974142191525708862618340476,
  1364771373487866659720771746532072373697806145683485433866462877844070783681526836174008210138288382669152834968057843318573647454696682317833793441817567824821746247085235381533109650229146118897807248762044151521731348962645008636059119765762746437685973463275991308368975052097548622050287287529937157345356973893419183598853444609983668336394269028774990000564710106943842496423586172012,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439585874889343473139711049480422556083838349994554784773872428059551418908499803415678086629056870768997139856748726405662484542216620267862848014400023523291569312518959525214090711942018689763101370594241248798686564704129603308307890943160936976943549407983415963560002324387425009577916488879574340871497211291023255814597114849314589257505281007208045452396568474371325891866780980364909446226880701888194657215089414289825319637378542925399191201409615082990106838491994824527021612087684719230649884644356860127020707045660379790974631027460795053836995367960056071464744669071407511990567947212486890395950372685352138,
  11229130224122698985307808622613829685969296859171284911670746905805669794190809395468448523233719387414364481337041850362795662435902169391771407282785620099361071196524881945800437473107679743632660772077068658852032418758632039996295275776113602948960349909936824692285895251430851258780983512013527651701557532273328651990876337100881634444218739656496520067514349509661139040680184261819316345564933383881758974148854893855910372879589156009816656546865962833168672404779343435723490476586472168539157828655575241104651311161093233938045884875880079795726612635975521357111975986957913720217414085425785017412582656132996786541984841548604172788974084792814122155384854886193060951265119424,
  35548106312493581992245571956062167029764241533785703713458334702733603678048096654844296117974729031219017884430047995040976576107286697865685037879438272934119427449736540006098391548012835229015297073467648632187404904200958289563055959094227109032615872495644981650610711059595884762048463348113675403233314299396838011212272087104399270234937939198253550651317616352338698943418493092337723280314997711088167097955045997176413400574446593526161477883241907662525158143223622081373196569322949565578995846980706849679829877236469989965989992875733934089916529918011743951448046387468160966393315762101318169607071835183123630,
  26743422817770434429346858235435581722262718402091821967183036675449382208526106948023601895518199284268640659970610760873870928971437740151918117271405365794807895382443100902030975381642157176842468028745731486727372393742469903049944707762801017039039797700766269699703113813895462297582421822929327011238771775196072456305819852621849920996900387843976498899275670353066227900048643236332075144783063625350586237844400632132624737064389396644754941316478081010809433675824889420342843466169013568202493015862816790673685162935265803776978030551282442803239889388413695139908688765337472164,
  71478876734411205170821195613582817090481541627066611313381818429229051935752149026069183432981645774573983520268561153577348491626525530423126986026160822218886416099620677894335769939957638538667637407349928829521740573526194384163408613914525456802136182387023195661250051718248589343564480301160914023207552306208654969150296300285091879935183700790606761669200991789653173413882985143714252106918441037802730347829741694548510428999090761639705896162264532065369934549830295250428606029507371577702220347268986419064353506211603471666326,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625472200477495034310183406098045939895788983196346437865699930508759400332536887082064069676323736831024211874516084057764016086747209851703027315782,
  40455610538865061545385531875714926869243280488892352483261066620638038140285751608790348659823245806016020470137887827203632957082878156694666233094178945991006651215044457684711530073779472297677790415288569925426262686528155404826998276448809105862085319127603624011810175666216429246638085276609216769781144232281835655707617986284816934779002477300194636076335033600999147913561081143528197698765533386920186602284726105797836087322897495881322086197447610639809666,
  8566808756926751648343418897328537491007168472491869874627634108701304509302104951598482046243839381300253545849044743996187364077820720490876078382250409253102768310510193381901215461260038240239438716035680261679313619844897426892508586582438338089544812153554700062404921748649446058904201571753703216389606188107677612648605092631335928908758281246004840351522310377534406273066491035902360755215656746191154623704827474542330086039109832281212,
  124663474808428897061725952599848613869665098386856936782482902427395733322382740514892569163462036608310167083971975852544737442070518500017890137728250991823945534207685982620418487135785150987091871398487273529916314771542878503719544452223153241379362718843253241919793036659547214950850111060878968924927699093583182274267779635708445357043247045412715057579398558600536964784554710759304264773044719924754219716905009512003752359033,
  384148990682441373790280618613702722663758987902776596952466457151677209887490057139326909292637377093231852144966171535185849767082030715316053267161981264646512362498928328910477193244659021195472070664398428917401543886018195849707135754720469644753923368215839213471526568185785110078782357083062761323597710849367210369827819311574849802340013011230830969409572638848218277167921276186875264227085424,
  68680015581076594716639571920529728102549849794481981430692910393961748348260834738383820423902592713460136062262904348632150406441943489000858718655473108875192269281696241531680010249824844297326277498351039559470382879561574785771369927541396188294735999253836779483003107056139336417323457773613084957041815264978964101026466317490816237873785392251942588366278575500769202524942361180504067182,
  61198464954336605213453196409719828048932951357486222874956387407406622630063853741962586359366786461299329576764629055015064794979126563952127395610611619142479771220406047461079146787128111566118600003261649601682267010375546918235665546505697237897969658799712372395093810359708283910735721631530922530552881305289693870088352305253134979050592,
  12959279038292847619047542933096756211468586878902251874291295662274745122880426267569808820678811446869916326546248450973451438143975127386992242813378917444200941666727118882479156985147749846309947087269907206887237344002580957732226128666694267056102815420894563148960286658833103210496418256066205366309157922532715662426,
  46040607893003789225861298862905241271198995792329604565222702523633359828868377731653611358181284292463193468776519904120209432079976883503791727102970804777754466781244672889922551088062129189983836998487322300570002050371856498987899618647267862672303366938294545073664318282484876514499204377173022256139350,
  2064532260385512370807442923495236904417652337287884884939208378376764985248932562131763235461040393851742510096436852297329399753010080542880211985858759494166450847808664298847306621334354323707101044580284281357032877482235908296734933103365823369276996364691049546,
  30042898439358576008925489782926697872137481132636965557164634496101134358453165072304010907261405283523236140847975217873018114958687227668709412477019351996808121443735789199815286284637904081422326920150725074302068642023891273081752778720195396006995015,
  34190395067379637423262577527502159328939841761053102089489747380934341576193672818307367520300059,
  497535730644880640076918162627857371987737584540543214397089662146635676043857983704088,
  487590156170184401528114345161737,
  1731564358191864837
]
def zc5Chunk_12 : List Nat := [
  110972249347505611903673794466527487889774435434915622850056117895802858689699576983475655380433507929208447195963758673117947336063007753538395899774866862633205197177820631593878961177554876615317512921415156512681300364043913160407444038580241238879712143493524664153010051084339218505714247922796937340756230210785522776590873196816818429674578968465994057446743984614688892118203096961290293403954595213484718664886765852469254202666685743357471588392471136954220225405402617572251243161029188902447206973219286289666760883380080888404931029032247985292619703075352220732218282870463097893915927581416916537256973986326485268440459562090601957302795472730612915081566253030726525122981565666378174037457674789586820114469219050811898629827662558127178366213842047864022,
  2118832249194001078143451324254992495091119199307475080356987512577433808915583900596284919405894010844494331032987896916709939137802378521232611429084400365085254449905543338966319658852743627086969383992684860341252237552765105332246719446127004162813346696492880849612873062373905092945256152295874660433761178022988255963762204687711285593112003669656175795105113946767164706850241118514890419685720855264162021712612757769651398060575817864102426984769598581598453053823059215484616606920903108663525896014138811899988751491373845937563749505048086518790923649244255466272881084084355909001280134534090437760814943404,
  1594032217131282951196841514141916353141647914934607327222857839096246746132486419370706911270004284815960288435936052449192105798537920098043456133455601446691956408893149557833998211750192925101207061186445958359062812904615512996346691636369663136283054990736739303666133596686269830165767844046823584173267829926470308427763774185079510179388527832721596800381972233811678848914643786529970110608884343691133916805628047629929135790614116110007871801609377412059138931271755384075705790012585841385029803171570579194367009186553875813967271946790193937290105455446746498660466429090,
  15136240906693790503861474141759376071905604547327979271857204432363774710778859689652317518405983271955614645737661518332303214471392617441305019871905423748392897619917736090823926467927615062647970241375765317458813731991264656592671448781628672721601070512491825011728931032055575034724691048671694451879683951474877501711280043778660005098693042284672321585691542094023485450077363763819645441078973572072608189001082766953978829633240987641937479011558281204107522480555750170230644571303974313753237294888184188048,
  8566808756926751648343418675976299868942207300580146679252250468808742610988244085658019008650307029776747642969517158238994310911729860732973070077387621125271400056699358185548898351210653308531033823616164341651932969862409647934725052672061305099385550387119795752755451955592827631810713648802679953192192155814768840207017439109811547131203501556158268953496481599269117193678242272629682531645192049996803955366764795672097855932884129418364,
  110972249347505611903673837476631490438511992061940009203778091794171867008537674567490204749640460167343085695759154840940514584042565892465622148938082734531597251329097143910455064313298470351706784774363679033565170329852397736273423997647213901335758719594414216781193795231116962189726011495698722934417549079957721836592632010737250222802898824184251457215713531340228786634889978789459786617091800412913297203373762822758686772665981097911857519765013653802922449210789962863401248528337489114333290665232279550172975638816080657024355838188055292834745351761019563438072251585650151827244105541738020074202245887886697221962140289656632466432660138249967670437896508668466741279015733678446116028401333222963215957186236633863325038770245895272513065134882562247894,
  83486241411862481763652449327173102353993950464804628319735116147736171238940472240070562434925594022186617011173567491547055130454719736994690670106942244447984768881999555018134385437862369045842398997175551118758882440632703126261429169598409129698851505495130764471054693404247728876393674509809978101211867163466761249638454642391373588930893319951425170595998128244563496198218331845973493798745398508737219503721536371459414988431112773297576205172315992645013495970280163111390748515195121312161908407074599190802713949230997716710344899644811657356234400785961885894629705680598944718379089069454733137276042222609074365176830257192246965821426807674188451655531935773286889313229227936321741832106422812131141878352973955861708,
  11229130224122698985307808622613829685969296859171284911670746905805669794190809395468448523233719387414364481337041850362795662435902169391771407282785620099361071196524881945800437473107679743632660772077068658852032418758632039996295275776113602948960349909936824692285895251430851258780983512013527651701557532273328651990876337100881634444218739656496520067514349509661139040680184261819316345564933383881758974148854893855910372879589156009816656546852955265289353958928737099594788726646434241463955954477939993994605920339081162483022722734887743993612927122034320639849396915238268872525880002942944220021056271020101462899316927243333257976959593870590290355938666611020277228605803712,
  35548106312493581992245571956062167029764241533785703713458334702733603678048096654844296117974729031219017884430047995040976576107286697865685037879438272934119427449736540006098391548012835229015297073467648632187404904200958289563055879289200321548067159810401223882822007422457181410824121778148995839108574484445287756461982131180544159613652754316781892517937751762077281430612182182438806976725658469003158813793804789341255756320466003246609598015436020271761729141069581642055802213008738989898984624884912115732719591746810910896240406987700797550829609794935114016863470619844990578553988352611196947069763197100625070,
  26743422817770434429346858235435581722262718402091821967183036675449382208526106948023601895518199284268640659970610760873870928971437740151918117271405365794807895382443100902030975381642157176842468028745731486727372393742469903049944707762801017039039797700766269699703113813895462297582421822929327011238771775196072456305819852621849920996900387843976498899275670353066227900048643236332075144783063625350586237844400632132624737064389396644754941316385159222766697648082313210014364325853436128200020957594837950612351931959609131215614338129093657224907329456449148446261688589791268004,
  71478876734411205170821195613582817090481541627066611313381818429229051935752149026069183432981645774573983520268561153577348491626525530423126986026160822218886416099620677894335769939957638538667637407349928829521740573526194384163408453445396035858605207535617619326810999228094043369507804947752827372784357119151614542610052760131625454491741481591648999338781421067467640710890384918881959376949326833707331626750801465547108294824471672932191953770658014119988990638085038975096267920133276949707314485249228130679387408222037949287574,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625472200477495034310183406098045939895788983196346437865699930508759400332536887082064069673189017204055585187574304577794917450942565662230466006086,
  2411342295340601297937960896406782381930706091103271983388185595196179889939946020096959516194307138106090694568289110001913514470137254801633399883431262441145926211571792994360552435158128873770601565166730862023330383880831199970339623098293523322654446849491271200410028032799646571901601086949953487379135935771381895500573832169181943368047614121705220581743974336938418453005248687853497812610566217672874800342296128149430982897993319326607443720916700288,
  143727200945651608582613491890772789996653396965734433603488964047472497730356887433735412813464583049019643701336064941111325284625275226107738681938305908779723695909558757101484645800456142736601649773228859299742754607392077596941232017740386232098328029587263594972912966050151557461210618354349184853042281385862085787259195066324424079547152925128511888350042942021106277614729752116658713584371511737836868166965486818747331757124626972449550896254,
  124663474808428897061725952599848613869665098386856936782482902427395733322382740514892569163006529772947184257465013564959651750234733516341393695339304883659772375134370332003561601141069973456725809944043678520989933170933423770864752826775201945755973398749798859418759968645060383601956985268264838568832857706625388491751827258828280661824644044408138873493982496104646517451491995420822987024579390738860594907730290087459121659001,
  384148990682441373790280618613702722663758987902776596952466457151677209887490057139326909292637377093231852144966171535185849767082030613165352603358834746554149744248173222637089984871924645883753493456471054882317127191376814087216156729700904719178335370135325901479467370313530823874831895650508950930382544938256461670245507617047178153542521073155268495829297381215499761508939399584410567725550704,
  4093647931878363771238301510842426306171609319367920090473655339435794071481184181671578638259998420494804825118867703368533272371727567729723972197587627163197488241483780410760140124887843327843955876855423929310488840449993130689820468184148285961531254769594574860801028284970553393006983615907962077921768107199332069677249317835517392916584566693088648240280699298968694933119704239212,
  61198464972589313085125898346407055270001221859400001807768982644991918588155134867695310850437885730753507399119049841834398895119720586961408185527275671996074861108372651945858365790937523401311267622163096319467489121077341016626378986058320517749622312266156295069087954364236200573568241814103451101022172277096960204644663170822107134168160,
  61198464954336605213453158459294504618807553598344330138936233030799839121117920446406939885404925065745727615670757417505237944286776398185582497579445143602397992623301916324456570425184642453290032061350438968868734170135255114503722974613316550009198020725245362572517330007179030540067549095623037823092683546213158945143561574067223174067296,
  29243674815535819583782695744490129741593758494325955621214395406189580523748942792726091611183287923813423788827082835337919832332182115961573619242809201497207817045670361631050490969490677937090742326559230709003634518802560848690805880204203721662530981657029720831763750069683093507152,
  103894403535547822001855052123496142760905621906623095260664496941379228629461347540278707452839369991485170135188848076303428883918592319309843287707938946685742880922270933407427019437430281588386344276952509023472382376960470824268177666042602857254916350118739816934136908,
  90114030417861297127478947234770336218448584713624574228745419367681313135876083415076615442006830109560291520618726897400073384115286625941018313458787616056011743312514464608650811090865397602335415201329186510887504324468947966793536348228276123339152455,
  208907197430727815509962625190580877179594263660572265525887607051077114803755336247343122208149085708330657610160222868233258571288613856271145165669815786636104344129232786451347925904436,
  12451839293880928487179435800944619010631249368174696503716670329705234523251847196455211153220653844627697601722440083122367110650540934721037772328912294447133084597189097111424050,
  487233532701187049475912874593289,
  1731001236397798405
]
def zc5Chunk_13 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977719955243113022351881867653780231707089775180520121976571274487925131559439819519285540630188178530789620197044223306209644484317255646889006837191698023138859096185945492742893702858127545683364266651494818189065483782747647533107479834577166594361503340856216921944175961965551517893073618390136310069413553786348341683611211870204058273915872980248843307797575317391985002896443673825144700659958175225624733552154764395096330510916255740518079928848327124736125766036372152661286345971336474416467255170297175306927664514923857659881190505731119052544755483654130225436951091180326654397321995430066084889112038941594212828188749675336207657659317371276500,
  47251538107704960338268921027459657127419259550991061822914190323717479171003107047327154449225001182786989056358580601157873741316621193264839031821035213472796745305218930105313260395357318344678614539724652335897248452820746923058150432591568014322854506888032881737505317096125778111355784149644042795732855746409018316087940854244405629469660812900113253494337559485757145731399135220584429006417162421461803698411857160938909875383311929697695430720266916962013109739207381086852041571020629360067384064926494222278609273212056552193411759329697012577993992740854763144694145259068903190260623881490058602849910157260307449041202762963419315070853534166551736,
  1199216554410591421971184344073586647871471372536123044790756462522584789881420670862987396719822359214869463812777661114033198436571311949506361033108814043441712799780836394888660498126978348306804010698993187053647779848441117595840309573346740527082984396793455185233715209539027046622776038293339794271417485926577277234535844717134987241392608273989660031651888010495942713372864017580068612133963038775912977131645472080129784073077345580382881984722374422333248448823662906804660123664651424275088148194994329521496355141817680791697688104088,
  15136240906693790503861475706141581561217436034685963850046120711361038671452587163831836286539879246894398225261269636502945284684195602943466188776981441087464309244925990758478733647771361107562833757869294471211388406269881673761856197102597046102084394150152518394338650869957902808582108242526343162278122460747987460352070566945385452175463546641642204027907440792113759525832847073669153767443875802714278342509424174962292068063006093687401657447254531637703135701785085190574303978075267360754492476010621045904,
  8566808756926751648343418675976299868942207300580146679252250468808742610988244085658019008650307029776747642969517158238994310911729860732973070077387621125271400056699358185548898351210653308531033823616164341651932969856394724110004788700599889139184175736538204196273447625001136675238487095054851623427883650032189109515884719165001317081200892865836172515733926372975702550582137966900988540302086179578158349090109769915090356722273475366012,
  110972249347505611903673837476631490438511992061940009203778091794171866993080004030574547716848796462373166516745222469612098531838998713503218405673300676394300592871491772247861682272324854787278848002141829631520004081950968860915150961512739354970653228881046236789776971965905445026692035775300509950015648309999602859322451142397631850049228892599699883363742580861286897888955863985361438186568922089398425492926616002111486503732821655007541428957276917307446643777302145602920642362633486534208634826130062493518209210210653793537757528691163094706152866477297990242758509241241616957213736130680482254261662514424153562084773914015630143626020990815728518062182539214046083776200118883991657671059149793766873808887191603984836140449743444650388249132671323606230,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439585874889343473139711049480422556083838349994554784773872428059551418908499803415678086629056870768997139856748726405662484542216609096432276350191325276799843577805441224828227095388989121306537276578656861988709047415164389752827500637226898667301247751468468525836663030421619727389285335246159874170203938285147254731217517176398530820688476258059060474279079672628443254435411227675731440199335766854402887340911576253601736245249487230490573819474722650708022189436427861755666057020369268889981035143083332271507764015503999934447953032053492111528704360495858910566192288476424224503068679914925470367236222760258762,
  17678899279568474546394190693560384233316090646517669007877057420221389742990981264376722648049078370302213670023079440973174461190529166488408729346786472235611319977722476029715819938086026334760170645075084603721104201625206219002239919547642741335986610677596896648880425672691909341598358778800359906803600713183777512884632288958545789366586042658631279186752174903405113497620552082736400789099388854178992511141977338669886129663341652522259150799453483313995016600412128940415351043981334810923759596011938650886439016609234029040046684026819881995787009538560702295738961996425795723780648454510530158651059004577702585011163836126694395366756405885256250826180604774926930271060582994755815951095591603398,
  126292243551850383171048901346362273958566038639161362353850334063636932761875513351979175951110998455288778765218718568623093330881809879193719722068762846606050019153976324950682698586161239734096654877550397944077285210184496974592817185490985927334716982374194216624122757135949319298335477513699997943794599957683235409205666178692178646709628646648720938223745038114623714836566869414393494608196266643627590587262510749465975049083181725766390646424900150726981961431285325514732719251648902866970473338160858875086210172647462824028144073991544654491615747550955555798746204943629916637261421082285373918378,
  163569097441764871894993756253119134922254558945303431603771224884388004153668978531521082735251678721482192749652780889769344638005143087892656289938932509843622064620047180777615330387729085251158129830634562929792285794196873841948787964144789723787217879258491578357391447377039044069537352786,
  71478876734411205170821195613582817090481541627066611313381818429229051935752149026069183432981645774573983520268561153577348491626525530423126986026160822218886416099620677894335769939957638538667637407349928829521740573526194384163408453445396035858605207535617619326810999228094043369507804947752827372784357119151614542610052760131625454491741481591648999338781398684066270541627813063356317668071389093831242850068374960860240179476250924669487211576323466170733143416475555222354511071833180915890592235216858927194735380232922770443414,
  7334692001796527345929074654034838347689814729647696669229647093774691005481729753980471412905616524297665073449212699675491915300023751633130865272312182972521261476276710590423403704469343237333083829517577740783434549223721977603966848468979525368902,
  2411342295340601297937961830983521324773924304980814844020091617144616883843955744236374079207944617399725511854893412181999468699835882108080980501100620978019296712045157891177575186593019973351121949488301856983789871982222471718579001627076005141304595812144319255604254318496018004969722478391077542765660762269598182918847190079164744967276725251984843712322303659953112308688257987284357790984361707424706843982728611472733428860279316978940224918169597056,
  379194688933365265820737647678584866367420417779273276130938678208685377760934521297128372388990946075465267425287805439032281298781209094426234457382578359627387267181072051490343092778724599267262685201122831276883571533792319,
  30435418654401586196710450228865374423773347958259698041514817066049063886986320964917077156442244434587442277436667637844136052925921093826659381357481525942541965116952672267918044686254597606033261663494491899388486720709234671129586575189812479694716433294264105836238394147546965406180268179860975985722289394199700954393846843061202166047616974163665904765373976746389647565248503378830080144812404205793028791203947739393586296,
  108128328173512451104125096330450091353598530001749645748703739355024388332795270357861384196437066894869923972139216157358666918822281702555944575372139318222534986904097516144073878237938137708658506836048184041090241185171709078451775203107191492181840452187869160066602040783458513163806383171664030871165912029426568953946450555561901132310758645194846082246712012477181622066004896474563748582225206543116522792052,
  1183750470465256641080356810415579738264615552984827110455890029900835935342889369236002381024413061833654867367884380958072969857479205298382214820830562998894078215991677447056467011359115900362093610757822067517887339527560775508133487180666844046357285684784418924461654609887078917073065499041096279532161414438478949339672727166387945927572656041117204260009976237159,
  17225836497749793358967247406033707515640628339745466391843077270647666973528516154273035458870987139499788411082335963625505375704598760649224536848203943541875623371981871715363440503098740417370216803455560563703985644929105637620153254974367478396993646887982294553127571531767759125122120854757284626358016629164039072494751114350161525653596760737117647972,
  12959279038292847619047542933096756211468563063396990483247305518746407794347625472606962423644308981912518701625279858333352705460510862155073241415786054839386395160525764108785723841849974442680584867032046566043783408382122842234807852276298835915425450368580733180140171924762615257389134732625500160719330933319885917274,
  11240382786377878228970043958134464856793321784827055144915724875234554540587337092257102573924631968111676147678265649070694806057103804437581955506079268304276623857438806231287539998696212941159424892418746203257416173750842693983012875945978831069801520750525856343188805091909216459630305479780819534933,
  186150216951838757458692535166071137663679850992194944584614252502708539041383126062930308884763322595387432205479189195998675511380282406,
  2708842176825255700659072829382365128020753778287252419753556787366812045240412787285899814520428809852272857176710228610298915,
  69647064818114016370342114138176022607064695294752565548831279292174531672296102806610146885123790026510565361631036883429536404607745450025611128020440632019284140248858396543391818066996,
  12451839293880928487179435800944619010631249368174696503716670327695732201364658987021395797328579401207201091357095501409850505406248894149080833719774667389763643273268077736758322,
  486956166411284810687290391145481,
  1730578886451825669
]
def zc5Chunk_14 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977831155970329528406709428031282024418978446118840235920257387546976029366721537169179411787730037464272269972698570174151441410434982910936815371166044706578193230402612489131305907650510956357584550950693300479338623284885106450395958788221719837685802082034605654041503364744957918410163107736784389560206444749759569186538783547290658609333204884113746713270742870830539803819639879459621446091941098971613671038273455867645459297024406775749097242490372229924773048947793898751387104085107223525875736604052724255840218595141878794376176839274074597012365884368254230664835354065108962846701259644761549938432269826682444146179490516009344825495578698845396,
  167871185779606549950915850221896137552720149254465870696127613833061001153376200403272314943034424527372161514368595325644532878856840020413483225510453143200210357841974694741650418014915689791353176602705879123227398002612583144072111079326973007071230739600168398952208624284550349229036951239878415497238173717116368273517650483490981898155376496002112671488784657172076900421327106289526453486258358195804739001555754566209818322626168553340837420321016124453945430116048368410763256674084418617199786146423666008340591581049332661837258516223908683571469025842945885152804362715700038688147656289001820000620025269168323031458015078680732110004,
  337549451723754354336358243512042525165501648499040652886556158829209277820287942615034165052821648687590839680036734330763896680784446374560248609471146881745983450434229455046042498517697609025165186814160882605411273040881981877857071508877787562667169193549608133610650180522879024174004258037064579232874407780846475383953023076734296375658018494891376801433864784667336805987722794904240809713359952135022203870018489388101436393542637509393745437814751085866569623934522030263473012787476660545294038738253317008299120995748990634717091330479992256828804252,
  15136240906693790503861475706141581561217436034685963850046120711361038671452587163831836286595185431847889062769348328176450697491505421877499770190562707148610490699500732190559569571742056015533536920990728887852165730910034285696639331237471402691080076612983610535547428492396056422019364524076544781348786020596202056653968387094359136231540881264089915134180748375099761168959726058120042228643634429778661866125348821808390661410336867243777864266647932329313223939793880037372505693266681616282281141800324304016,
  30435418654401586196710449442464251990764293866860678432048283315256549780472440451923500179455242537247086584420391226897888692501090245945521847921353136178930286824191867742808807293905523222930348990017887931671490963102999925159090921715556583191034096054213196937137020628766282729371549095334017337593395377256487667322786098492436315620246903738869289902813503146844214312878371356087248931057234086022568507754403271479921784,
  108128328173512451104125073979585893819048555698132836131071927262403424196946401998880786052421146832423101552300233754115460204662215046210753760473625121719815970987155051182157686578674804521440142192937736098204312237447995155609883356797604561898688677233503401283265487165273349369935919170781105467217507554384567287995247884090460845179457539708549876461774625825524173708981722598871195943472782508096793611380,
  17678899279568474546394182014480871443409837474144942605640031182226215527932053365863795672476345347513158234078465803032048109182678112087581999753924585362573562528595423003730856518101354446573847763288804973574625075728565765237352221879270536022951965462128396715135744330266371986189189830249557825027137446445219961909096505130446640630783808152022598584269191294141972586695693847076640347379133494700833995381739167151156242636634680078428925150581365447783905611763929505715584624867933089932233082124589914240309879004966414366284496984989002241430070918897080003277456293393387894785069606537931663583154979317732286130590616040407507541074760423840308779020550295248330208809236016863597441921918700742,
  3647712764402425599900077051486859597855506881403407917504948673354323171610740095040466096622693567317427802217763260719382145446660243034965332637237815346422471674413735567313030065354654168415032487781234726323178579265883893105100598955762451274109366007558868673253926156831132313234853876396373320097854633688312413173858153533541470,
  35548106312493581992245571956062167029764241533785703713458334702733603678048096654844296117974729031219017884430047995040976576107286697865685037879438272934119427449736540006098391548012835229015297073467648632187404904200958289563055879289200321548067159810401223882822007422457181410824121778148995839108574484445287756461982131180544159613652754316781892517937751762077281430612182182438806976725658469003158813793804789351041562760053723738386724834275785762383103925219838215693081060474086372146771025882571137216591607884601904594405840699227236888178269786590559948620781608867149943495857524912450147847072394652945582,
  163569097441764871894993756253119134922254558945303431603771224884388004153668978531521082735251678721482192749652780889758709430704946290688674634045656873432550927613578060747028638684026355222970130816482397645653381175355541625200801841007131262820754745009699988355527888201049876631421717586,
  4260473056698513339210819166022965601969472124613305064894387751941827247635179155177283970289819082109783241070843929835468082734434209150349385248204228334033953343025157521281148238474299260429186449744422659274023894389468402285207240540540490453341398711526292890846196946896084493034591511771548729311653315100035567285048254789559847165382510080216321322262145707100100501807250672819226435504444784375417928632909265327993844764913160823619625425319400365441378053237419182252432433025607786941663534556174704184506982618162324,
  15136240906693790503861474141759376071905604547327979271857204432363774710778859689652317518405983271955614645737661518332303214471392617441305019871905423748392897619917736090823926467927615062647970241375765317458813731991264656592671448781628672721749653349681223736539709508582504007200785001644960679410773466743882940052214774047598350611214196870747637562629030379617411278440050221629353769404280167103082544786459304120607406974657461015042891293287901527005827833467544847775146404783651119980935968523292773520,
  1553181445871064128801740802916702399061368403694789071995274694299278237008433714040836492684547919382180641176135273227997086041563648153543749628612185130482161639998379820863428321609780087205566353542790199424836893234436254784,
  8566808756926751648343415355692735537938297664706766395384056505677179025113140724901084568136498214548135390737572434011169213228917452415381879880686433579068914272101826904127347718756669095107606799180467027891030600230154126226769776481968728013079547908421654204506810147272316472249918933215220293117705099842841697525901821198540683559137309721186050206126977177054466977511222187811463786809613302064184502908891736227678516188415126416508,
  30435418654401586196710431355237029447579403601878690093626015723091552943845385761848310193181329116322906278813056396018432670612650206998020217066375066326355406555693327464734822483001335628741091831872546730090397419195232188234819728050614842702442016697574252607720800974523500829433687189160065650617869935877693404227537386750986359628687142195484673083277792925440504021707584416745473486629586490858855189956912826047548536,
  108128328173512451104125054422579720975945270072506845095222391430093052575713303861415303840315078720826578211725694938839055366372568587495202796611377768345960080464690149429032243272122026055043791414953727120503846798347107139893645947669552042999660117601802950259946356370867339347473578862199546853995652086541047662765140431423648712553889192779367214128131299483859851994810095039417736495529706411770083544180,
  1183750470465256641080356810415579738264615552984827110455890029900835935342889369236002381024413061833654847466957735128917004902867445056847750921681750721858575972765754387125301139039879212076614203804190014465888616310630992404843495006700113853099695706805344034677604538949753640645206071426603420035283463598673407530498914428254495046376444639248129550705303716967,
  4151288558132291815897352346098955505863977817401649991149999975019984641598484006856077652265833644996112595119982857162474513860456082838351264030180075495877541915594446577077298,
  38871511264440496860784583922806896182058028563173500160571559117264245999714410682027498338797554729772258991524292433857542161518399548805840023129325782642815721108180816628934771555031544329306343546572140289612418708358800851296782235216508402119244286086243883571840338551627943085509020148918826832143702277797256891482,
  11240382786377878228970036987742186888793995157582668940014389686748710219559226677447499284593160411263321623909850198026857028528259869817125794588890674686774162249053544206770757255626714835945527755186392254773379912176322373099610411774026462804191520661999951263979438935697184834719434838839688418389,
  186150216951838757458692443779582154423334861659696873120861615219387147942517503986280157507188266157449468955673724048703705284291343398,
  2708842176825255700659071499533924425826042158000882382051518874059360648134570614216496825622961523174729502705866791029208099,
  208907197430727815509962625190580877179594263660572265525887607051077114803755336247343122208149085708330657610160222868233258571288613856271145165669815786636104344129232786451347900730420,
  3039999827607648556440291943589994875650070951968842790314921979022286756717299231202096011957460515380526450610490033697471642099679067269188019645950637446892569192703126266929,
  27920117410072291672043047257081269258,
  1730015833385624581
]
def zc5Chunk_15 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977719955243113022351881867653780231707089775180520121976571274487925131559439819519285540630188178530789620197044223306209644484317270496267275660744817996971757154556758883637148647210119183132887070123365811736110333044582869433720407757819375634581592304916843389768513916498883744010129645541504662703393702355956534964882418117453762473592392698960769216582849726152210659039823188570576132539279991601034716008477296761251650881279892822495114566661324448911559020327734249645966518862978432949513036220136777851918516557629466466786383048191260812268025466741132093814653070159048823228376736525139528514837307332350272201349382661099827824354973244722388,
  167871185779606549950915850221896137552720149254465870696127613833061001153376200403272314943034424527372161514368595325644532878856840020413483225510453143200210357841974694741650418014915689791353176602705879123227398002612583144072111079326973007071230739600168398952208624284550349229036951239878415497238173717116368273517650483490981898155376496002112671488784657172076900421327106289526453486258358195804739001555754566209818322626168553340837420321016124453945430116048368410763256674084418617199786146423573086552563737290454992347367225831652468397451808085375725640051074052784323829251264218578381077574478615173405019588867804721064185012,
  337549451723754354336358243512042525165501648499040652886556158829209277820287942615034165052821648687590839680036734330763896680784446374560248609471146881745983450434229455046042498517697609025165186814160882605411273040881981877857071508877787562667169193549608133610650180522879024174004258037064579232874407780846475384526055567059908852336755758156484893375992452991360163521776200602712759838312708281395283632417686248821975585165806280087806858267815565780404495616498144251866998432349771193496237664401273682065667478932896963686099024702484700924480668,
  15136240906693790503861475706141581561217436034685963850046120711361038671452587163831836286539879246894398225261269636502945284684195602943466188776981441087464309244925990758478733647771361107562833757869294471211218336423340341275685647808581134046809273808493662756540601458391454039968841757828377564560393672392738768640510091792069567374705346980999132766859050020254959439543502917704897635618299297975800357585155440383637505296615723775598378886801847824697586708275361102770111556019338310248390197853892381840,
  30435418654401586196710449442464251990764293866860678432048283315256549780472440451923500179455242537247086584420391226895909791891376488354741063621800453821007437428744986311631131852133525614089513395356918371888116929335444808425581629308216609428632005983387627710909313647366172239945721292742461241635812969286134194369637753850863522042966015871815033236531720594364909190007072715172812473655075588001992370046869999494106232,
  108128328173512451104125099124308116045417264524032312214937750617768102355094303010634878448720444178077010653289434710187310170956730832223597022267652906583161975850284906013444731499451127313804926016996061469110829367306566925837127441657032819829145040709037345585847289018387320771264310957156901568859492402942731085589397135275943875303538597254491890810204478912296259964645118660629270594862219306222649085044,
  17678899279568474546394182014480871443409837474144942605640031182226215527932053365863795672476345347513158234078465803032048109182678112087581999753924585362573562528595423003730856518101354446573847763288804973574625075728565765237352221879270536022951965462128396715135744330266371986189189830249557825027137446445219961909096505130446640630783808152022598584269191294141972586695693847076640347379133494700833995381739167151156242636634680078428925150581365447783905611764619905229564200124382043733924137261478958468195443756938079712539648479023293003727245249654832256966720199675142251069818553316136393007751803136412585099998692975843538555671866123088780327660056570854058816910498834356776305220139355334,
  3647712764402425599900077051486859597855506881403407917504948673354323171610740095040466096636021914695674982062838519354973617685737360888018455420632790115161486393585332596421213275790639417012947756260679881388491282966073667014833809947301547298290557374980230159059390984353821895488881462598354829775422088170973045625902939508837470,
  126292243551850383171048901346362273958566038639161362353850334063636932761875513351979175951110998455288778765218718568623093330881809879193719722068762846606050019153976324950682698586161239734096654877550397944077285210184496974592817185490985927334716982374194216624122757135949319298335477513699997943794599957683235409205666178692178646709779293136422585640924380418435473952037177614734089435423168505416231470535307686217235337001514164907880270809547079922738281253397336903596863103778787351251292528043159791796458015680333459709107661018784982838887431821903064639938028038072953126309365319388188642474,
  2744234078705536676994638503712555142500623645089337901394329341102320297926243494916641863652944514196571291457315134550580283313073347583453972584353841993041831330545478168305564586487604948509427764064303539376160419205075602716998830929409357259982265052868904042742122925457355401498080630978653268,
  12779339496845341823720604345191626114124463312374660328462557479188591394118173251059149495743710234359504823042501514087621990159219434427116006257234966829640059017945664758151816835598430847705706752788821112837880912902996515775660680843778637496535230887789224050823512089071380297254308517551918112645702637128251856781153102186222453879667881350262432397682600257204866929325310512533717250829996351668587748979375219910867721009445890625830747549333087853299253962277093423827071993946996705329541780559795848406359734281571476,
  45401334236477956891493350416026068622545334525337505625104939539243737286591171025330368686551513134538655019799990206841600205009664381836874883523660838392942361122576485137777206701781545829631564236407809794121588978432825617227704653190446005025475016131016367218676769753704330547225155944768171955276419969745186530250536604278772650007477664162051285353526236584334178907145064809170853170757035962825931168127232542212405790999098356520293860380445304713972613000228352009440961854527151880452890475896441408656,
  1553181445871064128801741445023135693545903274696376241925245446837909587105717556028810661256621906363480524085466183299527442549667260900753697306828858093591658469516979282874712597357752778928669892920309879262297839769369971776,
  8566808756926751648343413584874438643256032286032106495111522915808707340380959953888381291238342705310561877568725642032106237687186910278066318150657767580731135362956449812739172327545683245184262523957424960216692930622683863699028729274273586037334022642205654144527185358729503825759444287140283337405054269119357122899273908359805013270972687391657040761997163339305408769463242172810290822055786890396027401502137315888296752330100202015868,
  30435418654401586196710449442464251990764293866860678432048283315256549780472440451923500179455242537247086584420391226895909791891376488354741063621800453821007437428744986311631131852133525614089513395356918371888116929314075506276554920861343195565439770208151785611055997637923328636725582523520655880943350446558032410076169616148438545714631998561293694223239872463500561542051962017739317334328100734099934705229165858538916984,
  108128328173512451104125054422579720975945270072506845095222391430093052575713303861415303839919989520440543829976112019802512087397345430119470571210618037704339808950634107407065554897164135498351987839420611342026596102030275093883835586437010567586296769541398930992610855632511307133575959747111738089869479379179262443189602137902663633517131481932215628350480757726634178791490395966867641014468372836707008001140,
  1183750470465256641080356810415579738264615552984827110455890029900835935342889369236002381024413061833654847466957735128917004902867445056847750921681750721858575972765754387125301139039879212076614203804190014465888616310630992404843492349196021378404409708089642476024229206889466304688796954470517800661547086709416881934444165205297616043747624818319529836113023052903,
  4205526488708445644279111071624933915891917867953182478843858549397748695334793498718731176753546360499987711402163516293352186468591840236448030170172984947913120788548166826388265247707899689206462494067607674385252294618384342921714811848917471260841818788675970008497497070850655196941975498430114270029275045217451679125164918567525265169029675608503395,
  183565521933683664579046166397752788536376453064117497479798239120914726688087076912511369789990761538828967845652492382511837028824094359211863596517767480738176730811153357812751913816487168456686140612074059650863127822783087080461368920449310475238132093030475839362521895141131344723883089240397552972274616490906540664583765226938157735349344,
  7139569046761674703071947203244660581425765879409408933325412487306715142985124772604438129657788659882752870672940173960324919675893475695173672491387571527409636366735323146687215093722272953723889126757488113348893736967187060845983112844231777654041725565968254684529677048295517263,
  34637103681786650866048715680080481595477364750254296820923169302099678547817577760219794780408304489813077111682035878761553769443770513244983603029893669132988252835987544157685061125709059081586695764709184137232914151639784861123336019137287482315173801172714672808610892,
  30042898448319000902607188857665750088309568303890602514563864142595714861801105869012879220898467926517849936175329074448047133131131404097144040254889033371871674178657826922261894652692944064137918915696122763621133393929152226691463433713930226337369159,
  69647064818114016370342114138176022607064695294752565548831279292174531672296102806610146885123790026510565361631036883429536404607745450025611128020440632019284140248858396543391792892980,
  1013498183137766556615564537615515620666915424149957333412476572152438626978198631064299070350880938735071182041880629308136651592325440288195548462978922645842018249806400803889,
  6816434914568430583994884584248329,
  487233397258981268495893128023049
]
def zc5Chunk_16 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977831155970329528406709428031282024418978446118840235920257387546976029366721537169179411787730037464272269972698570174151441410434982910936815371166044706578193230402612489131305907650510956357584550950693300479338623284885106450395958788221719837685802082034605654041503364744957918410163107736784389560206444749759569186538783547290658609333204884113746713270742870830539803819639879459621446091941098971613671038273455867645460072335869410778598183126305055701282316283448667261845464631703242950984417625584096479039677251176329078928091053390442333639853639597714971411790938521658826474314442232630826080657532564064414086208752642798682373983714001554644,
  167871185779606549950915850221896137552720149254465870696127613833061001153376200403272314942421041395700222899831387055606257143552742506886622510020832652844958633497951456682635186921189937757946288518160170599460941237188260559676971427001352878577756060906627855546494499045485507668981442948979088963517686229754674097545931899301852912892520195393189336613483982807353748816907084956287183377178694512845152981148231801692717718054645790055439728911499145939383474658053500510503208086225626371731887936905033805764642069705822137782890691778827277817544084850010468869431033620327502247123560861042949951147173234615910528729175338831623228596,
  337549451723754354336358243512042525165501648499040652886556158829209277820287942615034165052821648687590839680036734330741949329791524221415838448430031144611196420573317580952262305428435190499103224642522961577392721884090363848676099703179835069695211619110497634708385231113283434883206265909621433243259670968457998948086727600697861523985416987833503171644153296701783845596932624211710699273725574720003860943391386857690453060032346899339876541131034622583848042153145841270915633563860018618748983778403136791170404632321584578923902510332907084822088860,
  902190262478219896785108693942986492628193172653197006693911816618667525695494394877691121006368593690133967741588444610375357536756552305299342863077248558306270695919855600048537639852024022498605861745820362416435106515363732373277631329395095834327237107398409039922725618604348742031753897913585330346728883915764448562765108422503791602765233604091850023785470167611089557039963962466204042096822779316401810368086589968319868391463365668003430161928960911091558456882815206562981982502010506095116815436942,
  143727200945651608582613547595893972432333216065431544746150886100501644692022834735177911581954098373671586124579447937334581400687050335899166359944626044832484450406598091677464630584564532603391315172889795976477677761263951911145291589228472805937136054159047438333662093545008272093281851446474988891697606025235547397130043107330415503054354260124235945211068181259393567194080119591181174441583415158008012240670055778823211469106695636309967375486,
  110972249347505611903673837476631490438511992061940009203778091794171866993080004030574547716848796462373166516745222469612098531838998713503218405673300676394300592871491772247861682272324854787278848002141829631520004081950968860915150961512739354970653228881046236789776971965905445026692035775300509950015648309999602859322451142397631850049228892599699883363742580861286897888955863985361438186568922089398425492926616002111486503732821655007541428957276917307446643777302145602920642362633486534208634826130062493518209210210653793537791684089193710302726144026044165298974160733618184282658795275517055375220762805923432887079004136530540873701027749918792595004696385239618792891657926960435311068016138773097710246610010390886400932583476374421942643622507163159766,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439669533018399686300068015540283098798200962746774694234708464406308823655760824051244921648027113483698025004587852532733265872724117387978980528833511829104638864131938138151930383033183971221309637727550198729304179027197275603356308340564808835539096717970089455031909193997409996471125148358596759072139497150080518347312877884497900782455670199788278162345988407387562953223669574826212119621151931394619300338757952989710288195147148976108286375841998960364796420196136532508927497794599278815561443236733264946080368212557707930675850414329767013635266700525507839844654227490046625615077312503102152564403321295604938,
  17678899279568474546394190693560384233316090646517669007877057420221389742990981264376722648049078370302213670023079440973174461190529166488408729346786472235611319977722476029715819938086026334760170645075084603721104201625206219002239919547642741335986610677596896648880425672691909341598358778800359906803600713183777512884632288958545789366564954553708946808803152700132944756793320112600256855221221795362493628130737800048744143641284295692798691830455799189136850003545506177430016779672157285211582243090808141083801743451543109282262930881070163735848807279977280139602852649752253991469844020491774911212083395299457503373236849190738843726116751685121783261372115292256869623988500733997674783038083435718,
  126292243551850383171048901346362273958566038639161362353850334063636932761875513351979175951110998455288778765218718568623093330881809879193719722068762846606050019153976324950682698586161239734096654877550397944077285210184496974592817185490985927334716982374194216624122757135949319298335477513699997943794599957683235409205666178692178646709628646648720938223745038114623714836566869414393494608196266643627590587262510749465975049083181725766390646424900150726981961431285325514732719251318778359498775519704178984047144968054364915409299461476074935900346348989879176914155211095101084096296172941337260199082,
  163569097441764871894993756253119134922254558945303431603771224884388004130884929067426054978473659291407192983941314083012519489841369887641746057848631340823979722576256793981188548030022911263860970004008251525618201632620569890533136968861568753238755115270615769654998917083565729465992481874,
  12779339496845341823720604345191626114124463312374660328462557479188591394118173251059149495743710234359504823042501514087621990159219434427116006257234966829640059017945664758151816835598430847705706752788821112837880912902996515775660680843778637496535230887789224050823512089071380297254308517551918112645702637625278313513799381649265610107682385300100720883560244601483606761159424656104653234170884658786331188114823337280371978443568699017955496063627591365668537718440532963421416792541455885712802727976544423034236903104711828,
  45401334236477956891493350416026068622545334525337505625104939539243737286591171025330368686551513134538655019799990206841600205009664381836874883523660838392942361122576485137777206701781545829631564236407809794121588978432825617227704653190446005025475016131016367218676769753704330547225155944768171955276419969745186530250536604278772650007477664162051285353526236584334178907144971887382799603988300727182557460806510155851686770358504690896735767463607872176927633582716163323838784999368244399341425493018438274192,
  1553181445871064128801740481863413970979964580808541459700214811256421069346682839900890439190689936585424575655088518405018049935842335003243391483986835380741990307514822273328972415912899755919377610666838502960864453799958285376,
  8566808756926751648343415355692735537938297664706766395384056505677179025113140724901084568167800405923950871199285153074901851049593143733437016903420379922614551345716169075077148545311902956351707292863049978931152792969893994162829724453066842651532108908054649988663797560660549990108535590471088584748235948343497781177392254110441065592060629083139807917924379720621532668620258698143218318616830950756783272353686307082000541729253088048252,
  30435418654401586196710449442464251990764293866860678432048283315256549780472440451923500179455242537247086584420391226895909791891376488354741063621800453821007437428744986311631131852133525614089513395356918371888116929314075506276554920861343195565439770208151785611055997637923328636725582523520655880943350446558032410076169616148438545714631998561293694223239872463500561542051962017739317334328100734099934705197359186153845880,
  108128328173512451104125054422579720975945270072506845095222391430093052575713303861415303839919989520440543829976112019802512087397345430119470571210618037704339808950634107407065554897164135498351987839420611342026596102030275093883835586437010567586296769541398930992610855632511307132832884267434800480835533096342554488060834496252005887266765819350651087777450507899330699679940139354768588525721034115783029959796,
  289001579703431797138758904777289675950672030617231443292073349761813298279833693566565892908353233125876374861986857697988972529483130959808019148552228560223793875777793725441435344593260290015845129661935503591092408161518680851315427282078301313093367954024346021241177472274549743536611583606250242101098388508766018724845907453664386904875365900631917988778357862,
  289001579703431797138758986917866147037259656490436306263645026831258773277072599911133393804788345174232140494862728302958253150114122328331970439863708672328753899601014254669262973398408010760892139600632327750461087966462644630088743249315434906837014088889072870123102833713248609543163318962528759927135519216166230941026407520824613291930572465410041463894781030,
  772433223392229460660747817021918715686218247952584813814425264244257473295214679087551846059579466750012222880342676684141551744197176776585506755493401384807639622479888625354575940267073875541307235761709332485036338171541168369561220507758146274449699597353182844742241123569093742321553060578371346404018690722904,
  772433223392229460660747817021918715686218247952584813814425264244257473295214679087551846059579466750012222880342676684141551744197176776585506755493401384807639622479888625354575940266375162776736231190428640829145919555667383721116575826710508285157968997705042604883577234955209718959012267469731100003540190366808,
  6192589016887415766826573140829571650066575731240049150950175988703939828302767721221152906524606718867032784340536667351821801804403231233325742099881111276325999067507141328337674757106255472641078744196641788712738864138443265358462921597243415875189148907485539402,
  661338422076478442543718815782758687394945966977603459678519053512265707414078526247557535679495393344831880331535295982626,
  78161462040376037819603335962308860075210240426281832359318604618562248274060453000953727013148090897241394121084952530716747386125803178583889949050272596843440628834400674595333750532153525679077476415634639471751058218547811461248322626,
  88951845694869296446580213372481536783529113933169247607671251406122630774787094,
  6279783791574061506521341480489392407507995370640361131024,
  487392037395057157588027866887177,
  16784386
]
def zc5Chunk_17 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977831155970329528406709428031282024418978446118840235920257387546976029366721537169179411787730037464272269972698570174151441410434982910936815371166044706578193230402612489131305907650510956357584550950693300479338623284885106450395958788221719837685802082034605654041503364744957918410163107736784389560206444749759569186538783547290658609333204884113746713270742870830539803819639879459621446091941098971613671038273455867645460072335869410842044343289467466240076934989824383666599336030056307799399394401004610829596159814941452284881334565201137899987705169764409459585524509715998020643125161463202394872549867252963030925521363878565821917787156744506580,
  167871185779606549950915850221896137552720149254465870696127613833061001153376200403272314942421041395700222899831387055606257143552742506886622510020832652844958633497951456682635186921189937757946288518160170599460941237188260559676971427001352878577756060906627855546494499045485507668981442948979088963517686229754674097545931899301852912892520195393189336613483982807353748816907084956287183377178694512845152981148231801692717718054645790055439728911499145939383474658053500510503208086225626371731887936904940883976614225946944468292999401386571062643526867092440309356677744957411787388227168790619511028101626580620992516860028064871955303604,
  337549451723754354336358243512042525165501648499040652886556158829209277820287942615034165052821648687590839680036734330741949329791524221415838448430031144611196420573317580952262305428435190499103224642522961577392721884090363848676099703179835069695211619110497634708385231113283434883206265909621433243259670968457998948659760091023474000664154251098611263586280965025807203130986029910182649398678330866376940705790583718410992251655515670033937961584099102497682913835121955259309619208733129266951182704551093464936951115505490907892910204555399528917765276,
  902190262478219896785108693942986492628193172653197006693911816618667525695494394877691121006368593690133967741588444610441520678657846332847367055833133692812734038090469409067679737591667130082445746486264510225323638414917694800620357598520900755287288090814419016365587649221289773598347358231170227668309381947337198552208154157814834789471148909734019856034592915965403524823444943002590401932061596084086072474679492303475996542037714283474045965330992323213159358853095418532229247684784610366193412344974,
  143727200945651608582613547595893972432333216065431544746150886100501644692022834735177911581954098373671586124579447937334581400687050335899166359944626044832484450406598091677464630584564532603391315172889795976477677761263951911145291589228472805937136054159047438333662093545008272093281851446474988891697606025235547397130043107330415503054353087286382235649922460679978440859963380489191764631630673895067004909288913273130665615957510151285430553726,
  81346712916366258842991100656719106458176577775578565512435551278576740519997971200284030477057117644794199248947517407492835249421060683626951275079979078911678604713690266741836130362584373199710896746684290455204991852742582373960784935076332137322479008991303864629753639970957195337660438297430713064059822517914423386507909361063080697734284600232979750920950147704723634916458,
  1400666705194961818844857548427139841657750078311111156904806461587773561113273782829406399563199627203730913091853343903658018097791445360848150817156753681890787847416450317070499958442873281505458599941789182740268816612114786122405739106104374269078848202431789218504086443633268738313833997837849031203816431563869841311368389440493984012079742389797533807423171734458439955125092660564061169367766122551739938517403494817185670928113923110492590990119362809931370074370222340989810757721188974175059983679673487349113218989769138747368473095995664375999032081297956332110381981227918837061760621964196203378978706893248294480951380787244069139828225769536696613644752087782032789231128360467890435014160529000475569228109388245751184755918,
  223139079823863684601720261901047760060868837679504316574398762889839190664458475162306051709330201978399343741085256535367893772394634750560269957195074705967803910173223488103528118754987964339609603585466525660265779519076630754056365670120140542403075882166731011958320524378983931318549871406112206951143220489532026901316729090477624649513482762400714598635440799960580438441803662702705175668402155238095281144304518883738337379895933149946551241791315987139620605489263551348783170170076531285945767106072196520796622713107139814047693461329645909153349755643087316535092475198007687504305000604645739222110120998261572997925105706208729774110868413168795940668840552524444339390,
  772433223392229460660747817021918715686218247952584813814425264244257473295214679087551846059579466750012222880342676684141551744197176776585506755493401384807639622479888625354575940266375162776736231190428640829145919555667383721116575826710508285157968997705042604883577234955209718959012267469731072700467432666200,
  39933861680118376927488694545355321934048314070814200406229492234740177779549318000741795748078504609243410107698802815147505073590922221533458979456246626694946190845009960587857707090553666763435871166647172349274630239307234336112725300036390504974148135121051804784541642954825589571527761,
  71478876734411205170821195613582817090481541627066611313381818429229051935752149026069183432981645774573984721954151241401750457204695103851316111818052319603996936959071991744601913479189004616479562162169695863692135261773188576803706657406189838461918214168072518524646754628348714831189563287439698283259586596518716028954515507840069266182730933659978743683752262975859176020446975880769130506905882493823179736868139531044375998679320311818230715804968614848755039181792505435274106068824948185060557391417985528633909903968682530311318,
  15136240906693790503861478443810440833980049682955560700730730113370853084704672268238280268485931011450668641995081609053197922884227707963875356903312900571361585373857337886340320946309294334419101993233033197822908796488283355107261897750556965304981934212353099480450228764648841923823962276401320168746252850255971451359701857847855668089758990556117896376232369847187918282052038544917782475122170168431917006443618956417250499137592184886142231845837290718187013528216080700238022318382924159233468938756835773584,
  1553181445871064128801740802916702399061368403694789071995274694299278237008433714040836492684547919382180641176135273227997086041563648153543749628612185130482161639998379820863428321609780087205566353542790199424836893234411080768,
  8566808756926751648343415355692735537938297664706766395384056505677179025113140724901084568136498214548135390737572434011169213228917452415381879880686433579068914272101826904127347718756669095107606799180467027891030600230154126226769776481968728013079547908421654204506810147272316472249918933215220293117705099842841697525901821198540683559137309721186050206126977177054466977511222187811463786809613302064184502908891736227678516188415101242492,
  30435418654401586196710443151255272526691833515836373693017692374021801068743875602026463539883000939418171054621742697485513981100928555443441901551172804172226813658943703017624266510855465627718769823286119192997437036490455645627873819271283918785023738421187334073670990487485155686885344757402932269906244154379813789127521102888717614856289726548548321356326457001498307535209673214705749028283057949918556552026715409291938936,
  108128328173512451104125054422579720975945270072506845095222391430093052575713303861415303840315078720826578211725694938839055366372568587495202796611377768345960080464690149429032243272122026055043791414953727120503846798347107139893645947669552042999660117601802950259946356370867339347473578862199546853995652086541047662765140431423648712553889192779367214128131299483859851994810095039417736495529672916247838209140,
  289001579703431797138758904777289675950672030617231443292073349761813298279833693566565892908353233125876374861986857697967778272215165925628234140911416337666830538059337286228445245089389452297156438594921205927762695636954449799664259791787459253638835678167909765775093724758133107107468541954349382662850974619210392056873625166872303865963461898898670017629402214,
  866863668190100441948254361350651437964853025316727101243171156040318895139219903489353712157179898061229198615152605451165383870803903031258254635226242510286233701214576951358957008329542486355719571334423918424456081991917447979156013028935071585913247517276595849228587996936098367113971471207554915839601599459303137884656220540055987523879420387244289940946685030,
  772433223392229460660747338020208729070243169327998872220108631583766319411005729835004002948976330106526022704358692044551594675145842442460364615636787403185121129559724469135530626913143235268864751135773585895669865826890508448254989902568591999721008527420768970118168848723975293190194207494711877495147578002520,
  772433223392229460660747338020208729070243169327998872220108631583766319411005729835004002948976330106526022704358692044551594675145842442460364615636787403185121129559724469135530626912466703861846713083369521553252591880644215296413351754122317847074194898235073735243824755358924386452432544071400523647098929810520,
  2064532261001268080833477716450719928457579324625413237788594563133370814098830549824703616904910071694385546177739611148676987005836279910201306046817463302517153097189744333105737124435601557798966949363683080136518717887337784334812764964566815909944509901496661066,
  661338422076478442543718815782758687394945966977603459678519053512265707414078526247557535679495393344831880331535270808610,
  26058060612343080747656938517321919831120669231662555223647254416593172417691389217830083971246196446857050849148618002327091180288466300062940194074052505522788266327505439553837701368221733681554753167083476049607593752067686045136718914,
  29655440496997405996390909268188763370940284329911070879660643516370095154662422,
  18836286005658721867480457847445450724742807225957171082256,
  487114651759980626086765896141833
]
def zc5Chunk_18 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977831155970329528406709428031282024418978446118840235920257387546976029366721537169179411787730037464272269972698570174151441410434982910936815371166044706578193230402612489131305907650510956357584550950693300479338623284885106450395958788221719837685802082034605654041503364744957918410163107736784389560206444749759569186538783547290658609333204884113746713270742870830539803819639879459621446091941098971613671038273455867645459297024406504580311046338330112271529578597143300616657694935311789070875397010024495230227745067480340046343224121268291195400842854365060618165570810721673273931064323057765198805792360165104868007328217799535695313577220845341908,
  167871185779606549950915850221896137552720149254465870696127613833061001153376200403272314942421041395700222899831387055606257143552742506886622510020832652844958633497951456682635186921189937757946288518160170599459055047150704838607326748295855384385409297314329935526244586551540328472075542202073240406173584175922866022763451860248207501092329847489508582560652474141750444910721094103056662261780636160794355274473680172619908495464876360144671960764801462747038620886942310116728273125840344680672159713693663260703274150022459676485021366878720849503077227643263090946879690601914209913243082094823136855974690551889753488976396403531902356660,
  337549451723754354336358243512042525165501648499040652886556158829209277820287942615034165052821648687590839680036734330741949329791524221415838448430031144611196420573317580952262305428435190499103224642522961577392721883853363782863631081797262710058123524835824121099951209923065434755104986559729683203903164447900393086085419794961421236240713126192199377641921976590752661876321276696089384882559407782060910626977330543655660117011941422896029986530860836840648547759847731332680246654298002343337648255998947548562181167767310371085775190638632562711334044,
  902190262478219896785108693942986492628193172653197006693911816618667525695494394877691121006368593690133967741588444610441520678657846332847367055833133692812734038090469409067679737591667130082445746486264510225323638414917694800620357598520900755287288090814419016365587649221289773598347358231170227668309391733143638139928645934941653629236639531108804006291166553244250990170827190788991399591083079956102210265673190468909708068477051632134037620776924080524148381012460360401401548937985387675390964665486,
  73358867801248355231824338914119947996530091805875893099620330416728203599592134437165608004418935830748020167013385627814040114145617329117539422752056986078256088483614562685814143474709968971337306628089212212366586018117124785999439149082990653494021371404957793255787661609318110446301331777385431181004090400815864291677724304659237123891111188719098841152309185988405315980216799702769446527883951304550481716287898835483349925421951669254203585012881064169662284725980798794691551616993495854576680310019568108316994326829972602884342090598316056072872277117899501719759712097008036144272722347025127299156513791525651164027031909948373219789417170583020537313209191009898144437493097853818044120136166180451234362189563180770706100200969483261834186571218204428061099366024576211425206828621599122557261770003978448494496692384884519259567953732281567380524306353026496022751213837618424,
  147507420587928822726664808970750899155254643607580857762303019131842566164096423785463801072973559332984499985093070986271353208532615353846176273997273400785001276391185010169687467562638508208366061217946487986992584863747404295943660702812779144940730043264800073630756186307824736579270827626178056747273845072775581532809956176049066524685283929291918358879343332436861218929113546361349291582873408828991155300484371127981213074453321108971374539248244038873885764062211726943871145731556731914030687501046942178798174806645832585487380902361245433480594655681795140410897450264181962226923662385727818242405801315835631332263279858145719536825444822820453708153011703511220275081004601568867562118316338603451718264398895911902019843744922257776123148647471557627374616185946095325108184915373579046112,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439585874889343473139711049480422556083838349994554784773872428059551418908499803415678086629056870768997139856748726405662484542216609096432276350191325276799843577805441224828227095388989121306537276578656861988709047415164389752827500637226898667301247751468468525836663030421619727389285335246159874170203938285147254731217517175799661784059923514573184419779373600548477361582482825134644852590685643909424454333057109668417027551015129310482787771620915471361465275367183159277482878451047658488656409759741397071825498891152506065987732063988631335909465052161692263962538648062459755926146087998118631627668809028996298,
  3647712764402425599900077051486859597855506881403407917504948673354323171610740095040466096636021914695674982062838519354973617685737360888018455420632790115161486393585332596421213275790639417012947756353601669442058051701309310388541130669687908017311197968645853717152307821786358940468298974787040431952277247078454157090885817511971934,
  126292243551850383171048901346362273958566038639161362353850334063636932761875513351979175951110998455288778765218718568623093330881809879193719722068762846606050019153976324950682698586161239734096654877550397944077285210184496974592817185490985927334716982374194216624122757135949319298335477513699997943794599957683235409205666178692178646709779293136422585640924380418435473952037177614734089435423168505416231470535307686217235337001514164907880270809547079922738281253397336903596863103448662843779594709586479900757392811087235551090263048503315264247618033260826685755347034189544120585344117178440074923178,
  7527604314795159290495449384830133554849984564731202265849729422547634408585757812975595948166310695128964112116022024668639500789750211190803034428880384362104536244510193166177433644900395854359665803763294097428160024296313343917895387738405819376392184637438906229980156250950653511186568588835000869261896607737734044146875511329899945624888509006570702657719467867332386036758805141542613411006410264899315108855111304192813112708898654933523814164176428871858180885050438523934516024907135828290596905910409324805433514170147119479163287969839860632975760200670153888183443327719610801565490195991720,
  12779339496845341823720604345191626114124463312374660328462557479188591394118173251059149495743710234359504823042501514087621990159219433168315331241784423170629291287184389476623536076940357055857319035980589219943423993662384795373736572362944217909984471059869228847510360109481594073820912721434764579002391237990975153432640170030438273723575048151709208762873813561914700849924651148479825841140186621622367747336882541076135667687746928863046445848786649005158247413969443251647236224371679808548671937487668412116303254128692372,
  15136240906693790503861481572574851431363514195580071810713951939331568305906798370317510170878450085602640624602267968419932979662427665314961603265541233631517460852494885006750031772689047907127022015203341765599720202030659356060248316836613947164738290034313732001564386836309888196813378268080173614041898444027260054884069159599822365657803682144616360356059175103898675083544618137358868358659734062823821934260374824363894297157662696396626565879198914395163392192411086944369335759647728792367500358004968000656,
  1553181445871064128801740802916702399061368403694789071995274694299278237008433714040836492678872762595155199476142086769354058318450430490022368032966854751512029232995477740536724332873220093768717340770519582626330483827836726336,
  8566808756926751648343418675976299868942207300580146679252250468808742609794946589248262395727609747807653348612054643432143552316787385720719003149883338387906294684786551454101211741207393307288675819280505610407025585509979037079300928877060546331650655148395114422059230884428934888922393321277146834680354325078604144461448264561783876186758309165464580720944097811706601940575203487462524544241497637971495557221088702351157370797858209819772,
  30435418654401586196710443151255272526691833515836373693017692374021801068743875602026463539883000939418170542948844406440216060480689808803794065783385164294141239324030837597477161289493633891849382837611853273437011656894961309773400867233609435690480307723385939410318513261481116322469269173356419595072859476709840898703022526987998347819113639582483538996436732650498988876949741754405646802365072862742043375679593309083274360,
  108128328173512451104125054422579720975945270072506845095222391430093052575713303861415303839919989520440543829976112019802512087397345430119470571210618037704339808950634107407065554897164135498351987839420611342026596102030275093883835586437010567586296769541398930992610855632511307132832884267434800480835533096342554488060834496252005887266765819350651087777450507899330699679940139354768588525721034115783004785780,
  289001579703431797138758904777289675950672030617231443292073349761813298279833693566565892908353233125876374861986857697967778272215165925628234140911416337666830538059337286228445245089389452297156438594921205927762695636954449799664259791787459253635998733715898293502202049560138016774141370919304263701111543852476939859100226805423466647553365159500814159060151398,
  17225836497749793358967247406033707515640628339745466391843077270647666975927956616826645084947449802415296094671828330927679947719354093199982178338555890455768532253223641797717517947482471581021451608716895447038405471485534071900615512602483537103529212725475471497192673827599631054066625154921900478837971583854718540540324719103882352097497314983384462436,
  890554874121685937475605117065713101313055832833724312876531438194893746259387316851099405312078109437415399250525356256040173975330640153728416707753954966646848642564233850295992259447348064948435057933408091800553185899851769765310244787625520808767318649911792779968437540224233582713870006140946098174796225871100525111081548751965,
  9749477952155474743725215618744193325498707680336636315522942938722419572407616710513849031307111255936672160009452496485056146434065594142971619643859915196571924606664428099615284631579847531650811116341861783586548979005864367828823171796605532237626255019114138702873672105709080153168,
  425551476881603878919598293497840200748669713489663918589927506689231624295531528742688899046170273720940106846348441647886834243106029150082921696936968952437093646870291540206590836919741598018065566443714158258527735095286535095869326147860959913792515240523849797281014891597,
  2064532261001268080833477716450719928457579324625413237788594563133370814098830549824703616904910071694385546177739611148676987005836279361212704958336894439059863150497648444888690750085015569366875010822634053500062503382067100074326619682899106267918049547474963530,
  208907197430727815509962625190580877179594123181887036152167355825029537873700898234024857652527749684187583698501069094030938336386732340803456499581067859098074838701262201991218837074996,
  157164307472599579066783648175222962018599069340170098185325558506330659898496324958274677836912836313417556513481445532395897500342182583196238072523818,
  1918655858827851419635168727573544893366526815245,
  487589923990295458015064075799561
]
def zc5Chunk_19 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977719955243113022351881867653780231707089775180520121976571274487925131559439819519285540630188178530789620197044223306209644484317270496267275660744817996971757154556758883637148647210119183132887070123365811736110333044582869433720407757819375634581592304916843389768513916498883744010129645541504662703393702355956534964882418117453762473592392698960769216582849726152210659039823188570576132539279991601034716008477296761251651656591355457524615507297257274688068287663389018156424879409574452374621717241668150075117975213663916751338297262307628548895513221970592834561608654615598686855989919113008804657062570069732242141378644787889165372843108547431636,
  167871185779606549950915850221896137552720149254465870696127613833061001153376200403272314943034424527372161514368595325644532878856840020413483225510453143200210357841974694741650418014915689791353176602705879123225146743536377878113037547002316011010499457767443526980103216834535127935724457684684689209003753138450014116395014822005628341422174485536986448491980307669754458010867341213649341272652136809349911798811527406435198385617119485862857479439414647019273768774403058696655500533434998390757591880600682897927833335702031246335985787268760696781226094474039227577939083056358709621662478846604014371105686739312147521993533009928340376756,
  337549451723754354336358243512042525165501648499040652886556158829209277820287942615034165052821648687590839680036734330741949329791524221415838448430031144611196420573317580952262305428435190499103224642522961577392721883853363782863631081797262710058123524835824121099951209923065434755104986559729683203903164447900393085512387304635808759561975862927091285699794308266729304342267870997617434757606651635687830864578133682935120925388772652201968566077796356926813676077871617344286261009424891695135449329850990874795634684583404042116767496416140118615657628,
  902190262478219896785108693942986492628193172653197006693911816618667525695494394877691121006368593690133967741588444610375357536756552305299342863077248558306270695919855600048537639852024022498605861745820362416435106515363732373277631329395095834327237107398409039922725618604348742031753897913585330346728893701570888150485600199630610442530724225466634174042043804889937022387346210252605039755844263188417948159080288133753579917902703016663421817374892668402547479042180148432154283755211283404314367757454,
  73358867801248355231824338914119947996530091805875893099620330416728203599592134437165608004418935830748020167013385627814040114145617329117539422752056986078256088483614562685814143474709968971337306628089212212366586018117124785999439149082990653494021371404957793255787661609318110446301331777385431181004090400815864291677724304659237123891111188719098841152309185988405315980216799702769446527883951304550481716287898835483349925421951669254203585012881064169662284725980798794691551616993495854576680310019568108316994326829972602884342090598316056072872277117899501719759712097008036144272722347025127299156513791525651164027031909948373219789417171156053027638821667688635407702601189795945712444159523714504640060661513305723462246574049245661031047291757396051229870060085996664489686742456470804533375758397964093367607340587083445407524627498828050564430635322034190245243657933294840,
  147507420587928822726664808970750899155254643607580857762303019131842566164096423785463801072973559332984499985093070986271353208532615353846176273997273400785001276391185010169687467562638508208366061217946487986992584863747404295943660702812779144940730043264800073630756186307824736579270827626178056747273845072775581532809956176049066524685283929291918358879343332436861218929113546361349291582873408828991155300484371127981213074453321108971374539248244038873885764062211726943871145731556731914030687501046942178798174806645832585487380902361245433480594655681795830810411429839438411180725353440864707286633686880587602997609535009639753827587741997151211460406700967417502029437289350515645766847740935427270398563368303988837455874759519363475371620196111063902980344794047358142601363778671799700704,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439585874889343473139711049480422556083838349994554784773872428059551418908499803415678086629056870768997139856748726405662484542216609096432276350191325276799843577805441224828227095388989121306537276578656861988709047415164389752827500637226898667301247751468468525836663030421619727389285335246159874170203938285147254732587373958125046341176537915600255289588260388242616308587630496743774634524843788289200121870771686470676001116762225550340072670537192084855431925139557035159052426658245245292626032195263979772212170010581030159578221486894974155272546931574425782296111269858984812473666847911797737144191058605771978,
  3647712764402425599900077051486859597855506881403407917504948673354323171610740095040466096622693567317427802217763260719382145446660243034965332637237815346422471674413735567313030065354654168415032487874156514376745348001119536478807919678148811993130006601224492231346842994263669358214271388585058922274709792595793524638841031536675934,
  126292243551850383171048904609545974879824997106110611678262055686495196316552375025074390277227068664139641214095041896717961180973852280382993691023744788118183387082647608408219947501552484614302698391599850454623283413054465167824555431928998128418009736518008638168839659239352282968756697139521309131500540884142095084054147475622883574636467328312526027758547409417520476184833253877639479467000115172262645788833468645113194336148678905538439148245374801804739668673691335288784786543037282655057375147322664796370336948258715266308601811297409304593457475024089507927421908886867427373620336127277952666794,
  2744234078705536676994638503712555142500623645089337901394329341102320297926243494916641863652944514196571291457315134550580283313073347583453972584353841993041831330545478168305564586487604948509427764064303539376160419205075602716998830929409357259982265052868904042742122925457355401498080630953479252,
  12779339496845341823720604345191626114124463312374660328462557479188591394118173251059149495743710234359504823042501514087621990159219433168315331241784423170629291287184389476623536076940357055857319035980589219943423993662384795373736572362944217909984471059869228847510360109481594073820912721434764579002391238488001610165286449493481429951589552101547497248751457906193440681758765292050761824481074928740111186472330658445639925121869737255171194363081152517527531170132882791241581022966138988931932884904416986744180422951832724,
  15136240906693790503861481572574851431363514195580071810713951939331568305906798370317510170878450085602640624602267968419932979662427665314961603265541233631517460852494885006750031772689047907127022015203341765599720202030659356060248316836613947164738290034313732001564386836309888196813378268080173614041898444027260054884069159599822365657785627025271970422833378372374810031432493059879362883431725479437332287478990869334632639841686500428097303519670444091845192780415421273821517784992808438154012987402391391376,
  1553181445871064128801740802916702399061368403694789071995274694299278237008433714040836492684547919382180641176135273227997086041563648153543749628612185130482161639998379820863428321609780087205566353542790199424816064086117725248,
  8566808756926751648343418897328537491007168472491869874627634108701304509302104951598482046243839381300253545849044743996187364077820720490876078382250409253102768310510193381901215461260038240239438716035680261679313619844897426892508586582438338089544812153554700062404921748649446058904201571753703216389606188107677612648605089085155365362185382533306920553846928558928064359569489273402312745340467085843002169410816476661178770659598835649660,
  30435418654401586196710437646447415495523705660853744331660864850438411455659848758518693643423348781325724385735345667125180039567997680668430209406311277300767952687423335600688107210885046627707976415646307014139725286021210572197154407281043271821133476280091123515574471840709769275109890395722404522687426536519331609928657137624132167246886485696463637104345351220834219918104177431470767766856621075379448173072512087891541112,
  108128328173512451104125096330450091353598530001749645748703739355024388332795270357861384196437066894869923972139216157358666918822281702555944575372139318222534986904097516144073878237938137708658506836048184041090241185095790066400507075390689222037962374429837757400662204211710561582739780290014607121461233584220566719395753864846336063417567169726729383055072277612042915755992432088345784302163468503365829694580,
  289001579703431797138758904777289675950672030617231443292073349761813298279833693566565892908353233125876374861986857697967778272215165925628234140911416337666830538059337286228445245089389452297156438594921205927762695636954449799664259791787459253635998733715898293502202049560138016774141370919304263701111543852476939859100226805423466647553365159500814159034977382,
  17225836497749793358967247406033707515640628339745466391843077270647666975927956616826645084947449802415296094671828330926559929666200199462999744946594415642158329948461378812703103805819390291229879441910523014962004054817875995718572607084723299830083108812042541822040579628870586043751485398339680566895644765186466873557974042802285987969870624061114037348,
  890554874121685937475604564814340914291206770552443487961663530307121096427987801819209415194999383904297830532170445330924673825018928592698393878227873117465030993091959918448360555706089398202166660650261313550708788827400059592091172447738303890352807076491377121019720361905332982715736566688036514432936143511515677457552542891101,
  29243674815535819583782695744490129741593778159100745029999121219857136987492271278187725128088750714860895828476996062371812809329812938560461190023569680385355147369556398706764427651576952644133920400951477351880718965491313791774639687913927730958493316602104140597410981737598474531920,
  425551476881603878919598293497840200748669427329528198187681779471889320466273679524981585726830059485123256873733521720538844708530554139893118106451717925624802840257621781366235647885962901072798118851783337715258000773051257629499870968064813522887329857851491092249371491405,
  6192589016887415766826573140829571650066575731240049150950175988703939828302767721221152906524606718867032784340536667351821801804403231233325742099881111276325999067507141328337674757106255472641078744196641788712738864138443265358462921597243415875165082796934837322,
  69647064818114016370342114138176022607064567303061537439079953592515873914906887787684452989387057438995329951458838388289696650930276188525807101239417190107746216629322273224236323583028,
  52396627996829897770091969343359939756574976596028334883820300818811913786687181630786606464228693612650805973466843061323455328313828952806737804536874,
  274104037171618574465980896601765572628105581581,
  487114651759980623131278623912969
]
def zc5Chunk_20 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977719955243113022351881867653780231707089775180520121976571274487925131559439819519285540630188178530789620197044223306209644484317270496267275660744817996971757154556758883637148647210119183132887070123365811736110333044582869433720407757819375634581592304916843389768513916498883744010129645541504662703393702355956534964882418117453762473592392698960769216582849726152210659039823188570576132539279991601034716008477296761251651656591355457588061667460419685226862906369764734561178750807927517223036694017088664425674457777429039957291540774118324115243364752137287322735342225809937881024800638343580373448954904758630858980691256023656304916646551290383572,
  167871185779606549950915850221896137552720149254465870696127613833061001153376200403272314943034424527372161514368595325644532878856840020413483225510453143200210357841974694741650418014915689791353176602705879123225146743536377878113037547002316011010499457767443526980103216834535127935724457684684689209003753138450014116395014822005628341422174485536986448491980307669754458010867341213649341272652136809349911798811527406435198385617119485862857479439414647019273768774403058696655500533434998390757591880600775819715861179460908915825877077661016911955243312231609387090692371719274424480558870917027453294151233393307065533862680283888008301748,
  1199216554410591421971184344073586647871471372536123044790756462522584789881420670862987396719822359214869463812777661114111171090657302239038445923821807361328181153347676453243915156994950198399739302651883870273548186847570142809108061175314885682990852421701817340287200083973855108796376936923137086706243067579082926195043229246970062140690677738688023755058089198855207903171292876744933950290943059840846113769361996408025664311983968466082831038892410014564583315155171815876820712242270795633799563406390459913772462568767196389798152506520,
  1199216554410591421971183755343730552581933659156013192884639925745117072238558576209823935958802313070035300399484616548236186450904299255150202155673320839952581512829311046698066289697180573920211656223852837718246336149727054703263499022148582045703251366463557968854142897788630743011847069416608674335269441676094947802520098849826358698831895854383525989314804982575247155503970662662013363146256470331705799242274771022319736320357098701420308350122207297386788454414351387458914368818611965164425000255743821441576861733479869706570622307480,
  30435418654401586196710443151255272526691833515836373693017692374021801068743875602026463539883000939418171054621742697485513981100928555443441901551172804172226813658943703017624266510855465627718769823286119192997437036490455645627873819575329867174880691970963829839814258970892345219684830455837268946841425514897129297708772295055345490454711473398957498090680146248532462913905594980275304986717153446279134838890170809906629752,
  81346712916366258842991050211951314610033252902715638900840064991643513032718057972605179184567798226529583484442883102753843847692280724096197060651110007950299238374417564454075481503238858315327340822525052457945915937060429602331455180385683115311066807000530664444618015152059055930091279702497915099518845735616508188526737320939385670962948461461238410962732428294379288923242,
  1400666705194961818844857548427139841657750078311111156904806461587773561113273782829406399563199627203730913091853343903658018097791445360848150817156753681890787847416450317070499958442873281505458599941789182740268816612114786122405739106104374269078848202431789218504086443633268738313833997837849031203816431563869841311368389440493984012079742389797533807423171734458439955125092660564061169367766122551739938517403494817185670928113923110492590990119362809931370074370222340989810757721188974175059970672105608030667368383433010045618533058068589174124854446050846286719559969156463813899619629628394089693464765692531031901879661142396377605745742928739305087259639192458390121316823089553078420523238305168676123039834215462028525440206,
  223139079823863684601720261901047760060868837679504316574398762889839190664458475162306051709330201978399343741085256535367893772394634750560269957195074705967803910173223488103528118754987964339609603585466525660265779519076630754056365670120140542403075882166731011958320524378983931318549871406112206951143220489532026901316729090477624649513482762400714598635440799960580438441803662702705175668402155238095281144304518883738337379895933149946551241791315987140117631945996197628246213326304545789895605394558074165140901452938973928191264397312986797460467499082222764652461979455441810312697125353160033725622490282017736437464700051007324233291251674116212689243468429693267479742,
  772433223392229460660747417853856799011864215058530695885974426717138666528743122260422383756694196587109391837770933401598975789876434762627833898842048381006827149748038845372121318547202685360181649336725166523077058664170098070362982364944174523601252258450507688684207870659286622060485992084995800380748976884824,
  39933861680118376927488694545355321934048314070814200406229492234740177779549318000741795747932590603672117335160584554576028676426073444358744385091328771409779272783493631332599773284367260745569210046394945810669557641527273163353954033814208400091605357357043018983516362041385224828630097,
  71478876734411205170821195613582817090481541627066611313381818429229051935752149026069183432981645774573984721954151241401750457204695103851316111818052319603996936959071991744601913479189004616479562162169695863692135261773188576803706429732040574795700869431447865146894143726884378686065029062007253044418464853468095613061416742270137856020833400527417817484993440282824890494522070466830694903008797547600061795993752898579444318595607482721737986040458855216079843570475488855929496298471322539427812749655462235820104925679190234107030,
  123055712007612727332558841125995339384786733286803662046309530213242000920743144351051282899900035637463492358992278231681514175236694337514969472505056824004005120879251012638938107973590812292060017016050656456330811067230950506169207185105895706142273702984,
  1553181445871064128801740802916702399061368403694789071995274694299278237008433714040836492678872762595155199476142086769354058318450430490022368032966854751512029232995477740536724332873220093768717340770519582626330483827811552320,
  8566808756926751648343415355692735537938297664706766395384056505677179025113140724901084568136498214548135390737572434011169213228917452415381879880686433579068914272101826904127347718756669095107606799180467027891030600230154126226769776481968728013079547908421654204506810147272316472249918933215220293117705099842841697525901821198540683559137309721186050206126977177054466977511222187811463786809613302064184502908891736227678489307554808607868,
  30435418654401586196710437646447415495523705660853744331660864850438411455659848758518693643312141057848433656607669327382727478084651737388035570151197481362249115023039631836807031528581536488458449693370038701413557903059917912808777545599414537538079443054150112162783195469985445215321529606509970353718959401031588987244098451862373208453282237404330779661616820338048466174680662944536862066547702817104637428645090353383574648,
  108128328173512451104125054422579720975945270072506845095222391430093052575713303861415303839919989520440543829976112019802512087397345430119470571210618037704339808950634107407065554897164135498351987839420611342026596102030275093883835586437010567586296769541398930992610855632511307132832884267434800480835533096342554488060834496252005887266765819350651087777450507899330699679940139354768588525721005686810340242548,
  289001579703431797138758986917866147037259656490436306263645026831258773277072599911133393804788345174232145353487397694842033656611134106050345415241836669651874564451093126722770266445096655361839260438921403202609213751845892458040402143717491222255196700386821026479896144991962626238541381601830146370156595321894274741131036905856432111223792978788379946291498086,
  17225836497749793358967247406033707515640628339745466391843077270647666975927956616826645084947449802415296094671828330926559929666200199462999744946594415642158329948461378812703103805819390291229879441910523014962004054805781399318568365327398485500173225041517963660928804924819134225617946798719248027752021416545947069088470439203472404998524266821770554468,
  652155740729951334980704893943058623534316596341383830457176081576044643620732216265268576791583442337094885603967530965589560476032464760957885750210185428625094791108355819074908148247060821468643276330653617643012784081441988352650163566715431968447296412318515654338529117002640825420148545657764439687231153656387535424800689244,
  11240382786377878228970036987742186888793995157582668940014389686748710219559226677447499284593160411263321623909850198026857028528259869817125794588890674686774162249053544206770757255616870008261273514412016397593144092834615953272635695671812832691272995700056689896792882869470113458409214859004722146389,
  6192589016887415766826573140829571650066575731240049150950175988703939828302767721221152906524606718867032784340536667351821801804403231843313076459019607050508401065347078692156336789724806114823721456259359587072958785523150883910019785021517778474007863398236173386,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625595509545697670073162033360859007535545379224826336145706229288555372447127152573473642894638403092871498915142843859368022097463006785991771958342,
  39418841724185850771887240980495528799323588583498983033207856962254344923558158146035878578887462542184893781330976,
  6279783789701088726955607811357491922899889225945768266768,
  21971005632627348554422237327175829770350640107352250911760
]
def zc5Chunk_21 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977719955243113022351881867653780231707089775180520121976571274487925131559439819519285540630188178530789620197044223306209644484317270496267275660744817996971757154556758883637148647210119183132887070123365811736110333044582869433720407757819375634581592304916843389768513916498883744010129645541504662703393702355956534964882418117453762473592392698960769216582849726152210659039823188570576132539279991601034716008477296761251650881279892551326328370509282331258315549977083651511237109713182998494512696626108548826306043029967927718753430330185477410656502436737938481315388526815613134312739799938143177382197397670772696062498109944626178312436615391218900,
  167871185779606549950915850221896137552720149254465870696127613833061001153376200403272314942421041395700222899831387055606257143552742506886622510020832652844958633497951456682635186921189937757946288518160170599459055047150704838607326748295855384385409297314329935526244586551540328472075542202073240406173584175922866022763451860248207501092329847489508582560652474141750444910721094103056662261780636160794355274473680172619908495464876360144671960764801462747038620886942310116728273125840344680672159713693756182491301993781337345974912657270977064677094445400833250459632979264829924772139474165246575779020237205884671500845543677491570281652,
  1199216554410591421971184344073586647871471372536123044790756462522584789881420670862987396719822359214869463812777661114111171090657302239038445923821807361328181153347676453243915156994950198399739302651883870273548186847570142809108061175314885682990852421701817340287200083973855108796376936923137086706243067579117081593073844843543339689436852794903675247434656524300267048007865997704034241790222384835076336284272726483032423415048045408596677064465119130022391391598825212833809691573107233356618350307955252047505392340321590879633992060056,
  71478876734411205170821195613582817090481541627066611313381818429229051935752149026069183432981645774573984721954151241401750457204695103851316111818052319603996936959071991744601913479189004616479562162169695863692135261773188576803706429732040574795700869431447865146894143726884378686065029062007253044418464853468072829011952647242381078001403325527652105738020945957395549096096885910459125754583235694601437857039237139232378784812712788305802549505685970943068837829267798641170871785079174418122059856525154635074700164872854260681878,
  30435418654401586196710443151255272526691833515836373693017692374021801068743875602026463539883000939418171054621742697485513981100928555443441901551172804172226813658943703017624266510855465627718769823286119192997437036490455645627873819575329867174880691970963829839814258970892345219684830455837268946841425514897129297709945132909055051600432052814083832207419248237942272866646857921282636367859659138824987988075655834443451512,
  147507420587928822726664808970750899155254643607580857762303019131842566164096423785463801072973559332984499985093070986271353208532615353846176273997273400785001276391185010169687467562638508208366061217946487986992584863747404295943660702812779144940730043264800073630756186307824736579270827626178056747273845072775581532809956176049066524685283929291918358879343332436861218929113546361349291582873408828991155300484371127981213074453321108971374539248244038873885764062211726943871145731556731914030687501046942178798174806645832585487380902361245433476933350816329095023319395474245375970581723651483439570931783589533269867516441627575086658426088638711352465376489829343109398865853739092467822369036211959365011860477232482486320542515957492497188998395871753959392428061071323203156173241675176479968,
  4976167762986569509723928530643767258762952713060654897674031028016577436860827937130365516836976648699439585874889343473139711049480422556083838349994554784773872428059551418908499803415678086629056870768997139856748726405662484542216609096432276350191325276799843577805441224828227095388989121306537276578656861988709047415164389752827500637226898667301247751468468525836663030421619727389285335246159874170203938285147254732587373958124929397408401115611291048999605885982885793865339356653452219647357232904910908598404609533282002749330601683590035195875116302026953109292063872166318674184925336776627109767183361005838801041025543314481177716829356516189568739906915716226870876697156615959471068487698446973726847852874954,
  217420623564864730829005065648964619508713893974030489772853176197667310929938560428647166290046090763549505595137984714208460908278069549084809745587870797454896530337171057723586707959112655051364195176343794819473427005949993657977062701366317090061931872976377077232472463861324177701224961460039385685889855636519988290996145244,
  10005902396417054531032795625008529267122672869868678360923402797686195344149586371027587606121355835103444052842448586591457140003838228929402354293873063405953213256412850709317605244500521899004703322168869899621948444414275090223430266465399251134184420068201261067096927066617036078255988438414811045584750069512614075574920219306188606135360543269039456916378405049775636381042208478750457453488562635080618202629953635448976065759776496620862825607842128677089848831501013714876788549156663678939446555962955187824116967191971624994895051806233787688734040541995229693900559179746664206819570768903113913757939550224883056742903423438002,
  9749477949247650617062666544057139828058882547536848415097919573033104670520414869474807189621343256197796364882057744154595375204610625675418114430375061785964965806613418549045360127170198406600337916743423901898177080566827477515975993890346844811851020922933579251234418358936903093328,
  20119515164122244974157697718513545370610842771875597913975744414206334392275219202204693476143919322306811252632820178921467801922725087455562081319633248302553437266855587785983102843542979473432414974141433639360372900240436542607894261309518719720225215549946481209175787118575429893098865584602409319305678741467702446148004872699619761868983705109760859953883274162815369014148496927250706709760640764035866176983911763167438924004478650975692389653262834945251672501789854800321805168973089520032348315412586696920059495644645110014556601910904753306,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625472200477495034310183406098045939895788983196346437865699930508759400332536887082064069673189017204055585187574304577794917450942549195944311665734,
  2411342295340601297937961830983521324773924304980814844020091617144616883843955744236374079207944617399725511854893412181999468699835882108080980501100620978019296712045157891177575186593019973351121949488301856983789871982222471718579001627076005141304595812144319255604254318496018004969722478391077542765660762269598182918847190079164744967273848905526635845570199705715017074741125736510042206575954328364569146063183715900673177375614332962142141719460719744,
  379194688933365265820737647678584866367420417779273276130938678208685377760934521297128372388990946075465267425287805439007626188573880516089261262489784734543811971369878681923168129794874816852062962256046425143603988284052543,
  30435418654401586196710443151255272526691833515836373693017692374021801068743875602026463539883000939418170542948844406440216060480689808803794065783385164294141239324030837597477161289493633891849382837611853273437011656894961309773400798906498572145685435040025347417525519852410686444236421909181188312863856062525262339863495353091773028783226054479382872596764144399405096685721647441655544748503967362053864661684586473647508600,
  328898964429215749841141272415209010701113690808021939870981233914560530114231816035432872559832754508573473064792642194695424035967329585190717203939479348956129809072344507477142281772399500531204876979407930,
  289001579703431797138758986917866147037259656490436306263645026831258773277072599911133393804788345174232140494862728302958253150114122328331970439863708672328753899601014254669262973398408010760892139600632327750461087966462644630088743898120144983666917897169273445966212045642029697423146013531885600594551626855144874885375711530335570079681749179503937878590162022,
  17225836497749793358967247406033707515640628339745466391843077270647666975927956616826645084947449802415296094671828330926559929666200199462999744946594415642158329948461378812703103805819390291229879441910523014962004054805781399318568365327398485500173225041517963660928804924819134225617946798719248027752021416545947069088470439203472404998524266821745380452,
  217420623629711375759846342057837827857643195148752806261294233763276143065526235408868337605905666917704676848563294151801779400899393035888998577073013564101971899108604879886654374705954346088706093487058245577589485209805622604190445165395411537535605697903176017634845426976874609049544794484428680211167284686711344085268958300,
  2744234078705536676994639638216422084178057076373792759989190643367811167135580344789331683087068351589764684491764074480150099135035108505269032105976383863348785121445021052560434569994192612587750217875670459779642620544639329585696502916498738054150761901983851646286329368141898549714430048774614100,
  186150216951838757458692443779582154423334861659696873120861615219387147942517507120999784475814953099228948924288661996846637067765025830,
  661338422076478442543718627815899518023936073730684175305546600112148595735979142724688122382262158387254192446653618904098,
  78161462040376037819603335962308860075210187866965743316830407559090725581474278422881018185938363714755504698770926989721216591720951917523222265002206898082611628185492685806423886279622737330757120055632031941392260739695650237830925378,
  88951845694869296446580213372481536783529113933169247607671251391767406945776662,
  21971005632627348554422237327176294130127960524324704619536,
  487233532701187045816738160587785
]
def zc5Chunk_22 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977719955243113022351881867653780231707089775180520121976571274487925131559439819519285540630188178530789620197044223306209644484317255646889006837191698023138859096185945492742893702858127545683364266651494818189065483782747647533107479834577166594361503340856216921944175961965551517893073618390136310069413553786348341683611211870204058273915872980248843307797575317391985002896443673825144700659958175225624733552154764395096330510916255469349293732696285007082882295685721554526556936821541039961466915576268946281315190987262318911848237787725335650933232453650936612937686547836890965481685058843069733756472129280016636689337476958862558145740959517773012,
  10005902396417054531032791746967800709767350510028950613506294121328651973806393170551795658054019482575187773368870933392318062714149953151552869409945794534695765843509119435647154928142767536124776399296872563047499977025696956659862140835853985305180490912956184409773974335584196749715733167957269716187810126575705959732686475204673606624745886986804770546163775392658387371313984048122366694186378110081480605813839377881163715654174108939330421572983998227987121931151326079285154079756037290973629212002847638612440707902740955389486961054868469988043362525451008518033460823684534227498501486756396420898458363197809771457201836133554,
  1594032217131282951196840566836960942641140743397988311443280024973961716682408558087823510994191933315649062702666067788281698767189653930331283378694786658761313841040487308435750358063927337821811928763623205307409195093543478538724078556554985302692251540514028331778414324813296145098456986239595336276565138530269213913062405171891033952887739884935405212956688887696181200920087610525708371466990828262490514783815594009424924513502800931489277835561356363674135598576563925089516772648405639103173162641664046226708213831484913391704757245716118050632078130873495013890845576354,
  11387242034242412628833602613468456325803856874297226802543702257948088550750940889624862126640857297306206659858317379955644186129321891275020027623635781034490621327729283396592887469420784508676401956301851171755835837225027783667426392972204436327600199773150664256778731530740716863999723115321869666603379746597567787969272815915860233888284113074220939720655291655591335695605154460599061342339097603179972622906008005428327215848875288611003432913327636209311419590208533826694,
  143727200945651608582613547595893972432333216065431544746150886100501644692022834735177911581954098373671586124579447937334581400687050335899166359944626044832484450406598091677464630584564532603391315172889795976477677761263951911145291969808479781830362631293749308227906400036634559566382269715740548461387802594877348752683452878446007869645149283825191147115654148613715244979478364833176079919793562870005319990998621511329605324628506496406025931902,
  108128328173512451104125032071710526251633423562305900466732622515634264970591210050970368403900071699023421981334217398874267560957371537245212982609373322321444362532180435113086717492005338500071698382471852013585608220070167260920544968070620945945073250888651303024022398611541084963800545934501018834755051454390342309872983210983674293003721402658556984004661154040717725814205996844174201340914157702749188263028,
  17678899279568474546394182014480871443409837474144942605640031182226215527932053365863795672476345347513158234078465803032048109182678112087581999753924585362573562528595423003730856518101354446573847763288804973574625075728565765237352221879270536022951965462128396715135744330266371986189189830249557825027137446445219961909096505130446640630783808152022598584269191294141972586695693847076640347379133494700833995381739167151156242636634680078428925150581365444122600746297884118137529834931346833590294347880211242766292152702604949619446266414356123842073886809795837226755582125282511679634207130138191914303028335231025882208927186624708206312109995144906158527420746627266142083934463894911585768223516134598,
  217420623564864730829005065648964619508713893974030489772853176197667310929938560428647166289251659352626073492632106585465797510544076146779378213717805181756856121298412956909471707565961297364968832055344143376432797706975456603567529468151169756576094625058603139253677473828748599478116975315431761426004217271972835438312295516,
  10005902396417054531032795625008529267122672869868678360923402797686195344149586371027587606121355835103444052842448586591457140003838228929402354293873063405953213256412850709317605244500521899004703322168869899621948444414275090223430266465399251134184420068201261067096927066617036078255988438414811045584750069512614075574920219306188606135360543269039456916378405049775636381042208478750457453488562635080618202629953635448976065759776496620862825607842128677089848831501013714876788549156663678939446555962960726394282727753737063512013081011066701801976393437406879243024113672279513350607658418447274825823976993673839578648971126508722,
  9749477949247650617062666544057139828058882547536861422665788655327385451350795587293936933905941498967673758706414220351428381504930895776145212815248435181201390234275269701949519432845774512801755598302946070769711764360070974572611195122856827580260732152150482115836592764771549318224,
  1199216554410591421971183879286858163512399361841416234611019159210105800168229293954652158984179456371474936761428128416625726337595289197895650942303731936368551091364359127639717033120571343507314620860900499782584482445742877877229110080571098310960842105743079257558333105956043594664299519064312679244024324600208517401558694645854933581865350547693359397875944089527738666501004142977753233507835904334099929123351996676166435134131984235533913293569519753227721394004747268043052997579560442080699171165339661492355908647330547750677547846808,
  15136240906693790503861481572574851431363514195580071810713951939331568305906798370317510170878450085602640624602267968419932979662427665314961603265541233631517460852494885006750031772689047907127022015203341765599720202030659356060248316836613947164738290034313732001564386836309888196813378268057389564577803416270482035453994159834110788860511032653947580638647148849705985738249623264544408235682584809301629448436075334256113990559260339874389391807150457196666778804215079873141396109928648703698941216044577983632,
  1553181445871064128801741445023135693545903274696376241925245446837909587105717556028810661256621906363480524085463897983162180600103341132117104227088802038906399866808591128215638585264780341515780855429468315411488272354063158336,
  8566808756926751648343413584874438643256032286032106495111522915808707340380959953888381291238342705310561877568725642032106237687186910278066318150657767580731135362956449812739172327545683245184262523957424960216692930622683863699028729274273586037334022642205654144527185358729503825759444287140283337405054269119357122899273904912129465215385986709656721214680816033398415032129857080180976322794901658790901475743791955219434538967159181151356,
  5518008968405269345686792813824803257678895831243398617954464293331107558800971851698720956436787046265311009478208153311119183263015657393935063725408643373108083238770333241743871332153688368313618019352838215584828,
  328898964429215749841141272415209010701113690808021939870981233914560530114231816035432872558630993313712371679210547160856293675550967729869914278919902758498875064816080386401997112940170829843819731406031930,
  289001579703431797138758904777289675950672030617231443292073349761813298279833693566565892908353233125876374861986857697967778272215165925628234140911416337666830538059337286228445245089389452297156438594921205927762695636954449799664259791787459253635998733715898293502202049560138016774141370919304263701111543852476939859100226805423466647553365159470133386556748902,
  17225836497749793358967247406033707515640628339745466391843077270647666975927956616826645084947449802415296094671828330926559929666200199462999744946594415642158329948461378812703103805819390291229879441910523014962004054805781399318568365327398485500173225041517963660928804924819134225617946798719248027752021416545947069088470439203472404998494571211685639268,
  217420623564864730829005155533621362625257771687920974823371933153050231020358231653100440750019069686868993957647792054697308099445957068781351735291492911779015781876033654857419985216637711169051527815773459912244430151330998477858946481353886916202958654763621284171981821343807027029753419468004418499706109831811651638447643740,
  2744234078705536676994637936460494845896971474019206284183200607116384330947076825548705880027627053531084380837365771002650641730532194779571727194553387374700723205335337941106141908111990926744513612106052796575532205121172454370022073187018179395554570474121081851557480208910445516288924521201095764,
  186150216951838757458692535166071137663679850992194944584614252502708539041383126062930308884763322595387432205479189195986572087364957222,
  661338422076478442543718952485928986333191840402161235291395700040725596982522653145971634404401564905340053021657770656802,
  161459575702265244761650139056109685962029418838011834504019382117393796806894215766162958659123046572789324928331785249,
  29655440496997405996390909268188763370940284329911070879660643503140771232494614,
  6279783791574061506521341480489392407507983830166299227152,
  486956166411284810687290365971465
]
def zc5Chunk_23 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977719955243113022351881867653780231707089775180520121976571274487925131559439819519285540630188178530789620197044223306209644484317255646889006837191698023138859096185945492742893702858127545683364266651494818189065483782747647533107479834577166594361503340856216921944175961965551517893073618390136310069413553786348341683611211870204058273915872980248843307797575317391985002896443673825144700659958175225624733552154764395096331286227718375611027029647422361051429652078402637576498577916285558689990912967249061880683605734723431150386348231658182355520094769050285454357640246831215712193745897248506929823229636367874799607530623037892684749950895416937684,
  10005902396417054531032791746967800709767350510028950613506294121328651973806393170551795658017458998900665217627965632415190764877363592796720415951063195040521540254232374231972407515119906530257838280091295873665121277841835969223032093528500014344818062842022473093361936959653874069920349897959763761647183839411331836517339693903986434828973104228962017586581528825748499269678646704099148910611826810720204725255029535951411460569850565944528318734546931895722788445580829211870104922009461007943465983925636923911928056849411513385251555575759704053333435641841359172395925448847512030262887607373725666254245339527100827161822746381490,
  1594032217131282951196841514141916353141647914934607327222857839096246746132486419370706911270004284815960288435936052449192105798537920098043456133455601446691956408893149557833998211750192925101207061186445958359062812904615512996346691636369663136283054990736739303666133596686269830165767844046823584173267829926470308427763774185079510179387837433207617225125523280009987793777754742302084545856912678344878765311593756867631961459856363856318607895327623055774389984493550654651108966193905542415621726236134548179769903487305404265327765671184465329188842637953567635362245774498,
  11387242034242412628833602613468456325803856874297226802543702257948088550750940889624862126599249548200055570406683079003147829177771382863333566184863843786705344624644518913807824126453558129124425473075003851720540975235464928699816475581550586836549383577654471699637828510843197999746978113072054631239041994236658101120521136923754947642797240199418570025686897470956489098209878555162423403757580333209524088218180736555901955881795840861289908531719080644007998396250963577990,
  143727200945651608582613581018962696450725323011386159130520737010649265234335424027637278561954881969380714593475327063688738583604239036951053996251945682127703814143384584569927182456098758789321272665783237395526257836542026544767893375448644840864711722749700989731066011054898651014202570587200579175155637420147337606582066278096867471550518947263893790116255681438062930078294489325123382958929150148068713179168952695287457077306001735174124997758,
  108128328173512451104125073979585893819048555698132836131071927262403424196946401998880786052421146832423099734472928924021374756423660588225011969794966988069053710305065996513026367471943110458676039817433563458025698036885019183167569060039446753583481321465456207226585652655161044467605748673583799116904547906538015363040710975304079344389121913272322958238758617657106931190020228769291396496729335157987628551284,
  17678899279568474546394183841655505890725751135421669170399033819260814085008520105853039774488658466026621219318119693299379707650164369858547774835277730767907182889193466243029864856613443489010730701860854687216051090465904922055786668186374350672819067501253746699263079541554404861459134710636840907929429297863768346641005028178021465650554719642494553823764040666063200088580293928988840260360227559721888670265876902589555499623187701710988986535483397291436909517409708386986587453017012266462851079615112412256445144097019676075594579194800626219320563237719354750028193976062473182764086284307676602783991095343303223494274472763392948117543792565809041471382213834652743284232658214633841540653165579462,
  217420623564864730829005104973501944622622669499652681914113643084432810382977047818995643823961948058335677253449569706502752165033563831946421108804867942118424422524701644529420037129162548238609526828066030586667853417302427113001892232235724876475545730474061216855831797723060089831622700744151323962447491700155555072387845212,
  1788903652910281269222065131726985091042601924087331672000281552849633454672029370927660571529167370213734130010053843870367831527906570414250938814329420986170346188256521541147847036619636561964593585606379983027189726297519328764867426845033481679017811138488533849777549468469918759521768890140485094083982586141138633656342955664169190093798248483910924947260635848839727006357560334051087186633804867946411883292995997598950591085834359904497025271424159513652687025487131362136217508683259206399858062509061812312989046001333633750505281014769763868173463067879285369121815767842703791704805075232598527926247639978141263331331248,
  2744234078705536676994638503712555142500623645089337901394329341102320297926243494916641863642917380085258263385430105122348324972930425683438125209454192742221788658940288563164750798613950287285189344861134959304287326930344475658619171960308851496350854623790284188788959008778325426825169988501908564,
  12779339496845341823720604345191626114124463312374660328462557479188591394118173251059149495743710234359504823042501514087621990159219433168315331241784423170629291287184389476623536076940357055857319035980589219943423993662384795373736572362944217909934807018503438840123922135375644222689711087114210101754620871320084857759501438282189969167482098419721075541626994958014607132294244696386336545965319311693278990393820773229577976097265128537830019767800454800778163669388696782132353002433756682635523217269743192742215066868255892,
  9614106486900373354207788781638199812768225053644742494482468364540911667843898477533105225523793455243107023900820384985811495419077053318933953261223102635114962682205797529060918170401713533667482982774518637786904853123172182118391843465417224878131654884405545767258604956079232017481555706924640459890318439051853163567908121334943323161873507887938391750984421945383592853251017993780826504925791668960613335298130258324565766517563265840097677789087636537372711280814912367510642519560948874,
  26058060604571151038758636726007877129737616227914170682066544587004344970185911605897309729990808061347565945208083963970378834792287131142639663027092751503131422339310676133561496034855528428697601488361628387991859732082760976376532034,
  92576828352872379350766027265279508390483500434392889680404950734542328554915654613556731540280992694205387555001905624763740551460256126568904896821918544830905094526628918820884544135430810367984054004180378729707903206462,
  5518008968405269345686792813824803257678895831243398617954464293331107558800971851698720956416624839118708221534398059195872783954152504613057203758923402686463181627358230729416008603298920198798488956876865012995132,
  6444950590939071840293711205151682576751621365651467189115508756341003675325735716009682489111487401246193740176047305961963805098596733274042107740374835945599475298413004356644343049088561881623781275131836676480704303940730314752164813315777732849744777480804211783655457858232592669472858308247458356610940652538585001543846474104499487079735180284803056373727503044059144154574393057024337263958447712373874,
  69647064797341476915081580660141225759268470984946744592567544344557073403763558374162771699309897536712815982740643363702885117863397273882049255059841259528727841809971943703360984810548,
  17225836497749793358967247406033707515640628339745466391843077270647666973528516154273035458870987139499788411082335963625505375704598760649224536848203943541875623371981871715363440503098740417370216803455560563703985644929105637620153254974367478396993646887982294553127571531767759125122120854757284626358016629164039072494751114350161525653617308410459466852,
  217420623564864730829005020706626199778126652966905148428140510328886986432614209428517923631591646461010212532268175129620281695561261863451756317926726835318611082297841776964931776295431981982950844885317703503591012897314467673850383898373609348230665790159027617436455166480794185233334122726571414656478550661991132191785288796,
  490627449014004600894152383567591716541504152061057458613166258539077706564945195405047976181369759454017452383846328949186341304668630363048668614251591381937362492646087603248214393101675795888470803413654559519075834208852714423165753002148048436288845016403851911108060161021936941596214832210,
  141873576680598121947335539425609652615075546740720895925931835197862648191476782394747088299935352523862622803245730073156408129105308783897361687704715753785507280280031582968134791597021494078140117776235260330089622082754720361918789533909438877362725807573329521245635980365,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625595509545697670073162033360859007535545379224826336145706229288555372447127152573473642894638403092871498915142843859368022097463006785991746784326,
  39418841724185850771887216536061991029339380054012511702807103535552286578075233296471204318391575050833779375684640,
  88951845694869296446580213372481536783529113933169247607671251406122630799961110,
  18836286005658721867480457847445450724742819892331139828752,
  6329498589058338179528214232298505,
  487114555015209871989502812097545
]
def zc5Chunk_24 : List Nat := [
  6614461502284146064738858612651190504196620694167743107533385622548103256863851503572113611708667289470977719955243113022351881867653780231707089775180520121976571274487925131559439819519285540630188178530789620197044223306209644484317255646889006837191698023138859096185945492742893702858127545683364266651494818189065483782747647533107479834577166594361503340856216921944175961965551517893073618390136310069413553786348341683611211870204058273915872980248843307797575317391985002896443673825144700659958175225624733552154764395096331286227718375547580869484259950512635033372026921171744706517932493841575936191828547530127123170958307944433104719847486789172243238883590966183906675636876518024935178017935361031337301678976182768218011802125545206147452673985748,
  2118832249194001078143451324254992495091119199307475080356987512577433808915583900596284919405894010844494331032987896916709939137802378521232611429084400365085254449905543338966319658852743627086969383992684860341252237552765105332246719446127004162792547469719579817981292308999896609530901467010448864243328060814937299942753123392138177149196530242363732126334359715167665079618909894080772860480953793132895002215097747250723800378894102109653822808457943594779747632365245201874731098830643418079038363002599622280409137503482711950322916850665251559271382961027437398618842534667552413062343330090604674761965440172,
  26743422817770434429346858235435581722262718402091821967183036675449382208526106948023601895615916854817806390469493494758535889308716754470445786691815313151494506054434933209921233558939157594387893249262938586501811409479521580631886948780816537836014184724306292709885717648546665240819882895517022178706950506708203045366390859777670233007159935387138317953415514015916082021672706478553291522303879871479210476120767754079188778444519378097165493198147582267763165511523056010962053642458138402868241582276514544297477177220053323496854818604662040353712259714172241829722777791376657572,
  191046219252764353035069258085442406313631237850875802687182089740017629160993521685641263840369324033888813430695644835595155938507960261772751109646643944410030172481978800073764720504195024429202936736059882600174173667560910684983680329291290514164347985204769651851454546321417910809005388275790126331750810265782705514013562186029239294861071113150330891351780969672288272596080656937663877199895385537160257626110901386376027249330515302308077715100918198561942657791053589583050574984,
  40455610538865061545385540238166029706338279232313006494131385400624540703132143916632098406584954045980415341577961514933806940328928809516879557672243132844559723811881679334653874211479971831225329442262514849807167977736305199720956211299977327644915701076865410204456863154424214099910365036725317251545969179637029706771499596964302732762643677032512341121988214182565579587879240939396947273461645420601232783653190519716687055151284740239875257645949595569622146,
  147507420587928822726664808970750899155254643607580857762303019131842566164096423785463801072973559332984499985093070986271353208532615353846176273997273400785001276391185010169687467562638508208366061217946487986992584863747404295943660702812779144940730043264800073630756186307824736579270827626178056747273845072775581532809956176049066524685283929291918358879343332436861218929113546361349291582873408828991155300484371127981213074453321101760314146509749294546561911249657767185119556139553356610539538652461581325544975340762845594259188575631491458812188699076276770791108247241092779299693697414144863391117328677621386370501494441718815544195203708602952500149451636292280631961977572848014107283006377778933221845757103225864117223864365472357752892628144587513906681451190774999356974159561647721696,
  296602711855564684255357243455164219917978323561214594752325396577043638240030303656239312553187512634757285946683466808337446021263660068620745464730818909083024675283502848948020537150212769918926655302951161032036127811782027512793096982083130738097630824387114379182823726293839226114188280350444808910208182467136066763065995340637902582045639110235937312066896326979790456085732163769670044110273809930914115154102004655812457586226440155183839507595626395009329428230885573257918736612471209224826084199091743566977441350000510481421783976734995787133446838544071683232641978331262864078647120586035380553141720537128522405035085793006771679619285619874053132706132737747755931005700661429506306945052900333665127624,
  13300125588408928191764368941716050030539828416362704817763225314713060235398673550544612303853111672658967247334286342160247490744846934626857276066304251225468300166736310675644749068325107996768262062117278599925751119935555483856022484760651316567246261871944482925756237261350063115646708678726752703383052128100287141661460279183342505288723221102373631199002564466421224849018089233427676177033820194774143824014900294924794059042085988378208939550559102619149804469796141629810483028437893101282295917419363541132090142242452235977523912051701756860804054714724506711606466635872133422741925878431361602269964403160938478535132843774406642948862521739969590189473121963196,
  772433223392229460660747338020208729070243169327998872220108631583766319411005729835004002948976330106526022704358692044551594675145842442460364615636787403185121129559724469135530626912466703861846713083369521553252591880644215296413351754122317847074194898235073735243824755358924386452432544071400497047713613886552,
  9749477949247650617062666544057139828058882547536848415097909336881534845014666885543996895978866297093496123459304174960606369433475872614004220479446321495687449033558007122877799787998082978719272757505554544384598869036428306658305924208044813089338508320351035927561419981048890002512,
  1199216554410591421971183879286858163512399361841416234611019159210105800168229293954652158988561263781014069870966856191257480936398492869293377098009041472564215754583636507644255982825977428338193601394054419388770400981223164188526495743497813297527031780638924976645873962113313985075620999765739598562361469394584140953746108454923915746223719284602984313597305904999690429823102956873571068689260436420559912486357504553635142867177566926688023454174765360989409861430579594255312778351446290360790449224637009099552821438958622673236203146392,
  123055712007612727332558841125995339384786733286803662046309530213242000920743144351051282899900035637463490290209406237329549358003722633911554669261505474598903426723261839178841650337944087737708536704207731962636215142659330092211913462015277000462692256840,
  1553181445871064128801740481863413970979964580808541459700214811256421069346682839900890439190689936585424575655086292191662082577997233653166948619667486945665637402976436041110004772402584564322405694575379266483516096326636932160,
  92576828352872379350766027265279508390483500434392889680404950734542328554915654613556731540280992694205387555001905624757721237444795047873354800412545101206985344572724287578898469188201859583023184144542584263575192452158,
  5518008968405269345686792243519725985412770853714710966088879775536752128052175796952330171132211870235992392140231375160149240948864379117059232447052086945934976368082916689451228380974134648579047114366016750095420,
  1573474265365984336009206227355457972967200768071151761908875653608892063140422453018477300646481883020031729101554258083379130219652803936616263981131750009144013295745158501188642620358792708405991839236530523951319571672215171476765471546052293962366773769338017605952494423145418217370402413465660910731377653125371761317213562694125919857719148886567791172281151487937810871393454668095621178719279275121,
  999425764618741155087475954795514234902655149846133738620743830600429622402019372943087661753853793393647881199473403810874885041877037859652396321090859713159659220814152452064505554901361023092300931103990940635588304719627867648961385128456592485474730847945175168529090433273666943721635358718856749801626347101720750693285715941655880490485141582018247123498846719276041831180678251,
  183565521933683664579046166397752788536376576501909454065930601994750607508863556400515623220805963636223632416743360691776506874477830123944229910308743744300145926192524813552491896023894529582313369417022697405464254490283863422448212045934934378535927130282580086917663295281556570178146444273320053905310604989472383667398501369071159981640800,
  61198464954336605213453158459294504618807553598344330138936233030799839121117920446406939885404925065745727615670757417505237944286776398185582497579445143602397992623301916324456570425184642453290032061350438968868734170135255114503722974613316550009198020725245362572517330007179030540067549095623037823092683546213158945143561598696283653016672,
  29243674815535819583782695744490129741593758494325955621214395406189580523748942792726091611183287923813423788827082835337919832332182115961573619242809201497207817045670364251283908900793315161231219770859688108236103576361565914405958890304931751826234067715783729056741877094993880953936,
  141873576680598121947335539425609652615075286017041599778501301461400283331860798505860279420552415190274363849449618959407324239641684022251452838010444468768719883616205015272357335657286567317362803679743400186803031523680901850876735578590968103346331263588423297956959462477,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625595509545697670073162033360859007535545379224826336145706229288555372447127152573473642891503683465902872228201064379398497804066670440824382172230,
  1553181445871064128801741404891483612640954031223903339032324825942775307092440314023981239877978049843171900181985677442148523306841915152847606007300495158941996901068167348024684979540007467439323009725810626134961400843933332544,
  29655440496997405996390909268188763370940284329911070879660643516370095179836438,
  21971005632627348554422237327176294130127960524324729793552,
  487590156170184406453926479539209,
  486956098690181343314315724196873
]
def zc5Chunk_25 : List Nat := [
  296602711855564684255357243455164219917978323561214594752325396577043638240030303656239312553187512634757285946683466808337446021263660068620745464730818909083024675283502848948020537150212769918926655302951161032036127811782027512793096982083130738097630824387114379182823726293839226112149978213451777469968148086988780125559015814828752581855937051261573908324915243287326177537330724590134434637260140619854528848978916079546882430509959719580575100132465659887581130200200233557323781028800929938542629139597737331411060204591486389978003461946508771367622566204541947353237549290951416555699249394473736489436255531715400752069039396674335470266370448337048686767744689009135826530098328573161629640685580521079573704,
  792749261165197383866570528847935797604312206289929438696099836511198296272675606640852231016940574208436444242852112183585613414338048376253680948394790364829796562596339623668476883669203996465698603507890462150329084502034776521102054968877519906078522303267713018404079938906469399224222428990387435244874067376732240634018131216128966941242246631568045025246635769346174855680394312422035869388902444458768381218252430138502398812928854111247744512322864896111984756557259923819987593112096463194161615906311216629486981072058297454294668628243109608805617438460932505717705939900465801960478879313599291704073717047603769002233287179821947352714486820912271120665786,
  1594032217131282951196841514141916353141647914934607327222857839096246746132486419370706911270004284815960288435936052449192105798537920098043456133455601446691956408893149557833998211750192925101207061186445958359062812904615512996346691636369663136283054990736739303666133596686269830165767844046823584173267829926470308427763774181418205313921792045629562435188937023668049059533376070828066819554551213598040534740960878468275777350755121079796733727216746840623527508093810905370982322107199138493958296820435246950805138208371254013727962003202277204314070516001555961663843208354,
  191046219252764353035069258085442406313631237850875802687182089740017629160993521685641263840369324033888813430695644835595155938507960261772751109646643944410030172481978800073764720504195024429202936736059882600174173667560910684983680329291290514164347985204769651851454546321417910809005388275790126331750810265782705514013562186029239294861071113150237969563738233644545696385752177797348299759892913478892278786049568155400370576769151609885888929522585638629978111097406589407504370824,
  40455610538865061545385540238166029706338279232313006494131385400624540703132143916632098406584954045980415341577961514933806940328928809516879557672243132844559723811881679334653874211479971831225329442262514849807167977736305199720956211299977327644915701076865410204456863154424214099910365036725317251545969179637029706771499596871380944709076908297276697748280893460179218868858600345731323715368728583168695738673773007528001452974429581332394146180966717566487682,
  384148990567867269533497574397343118046929684644705844831357016284203605492907269569603069253811742666055270577890161209661949836294635076092946910505183623701185587622858583704411933723874602875295596656217320307993331109050450313275568655518407875871355865263689051542413539990655178860013999680164937225916199771631847580477980793664064578131710213114191186041047809067497024152193001463815656852950128,
  296602711855564684255357243455164219917978323561214594752325396577043638240030303656239312553187512634757285946683466808337446021263660068620745464730818909083024675283502848948020537150212769918926655302951161032036127811782027512793096982083130738097630824387114379182823726293839226114188280350444808910208182467136066763065995340637902582045639110235937312066896326979790456085732163769670044110273809930914115154102004655812457586226440155183839507595626395009329640893541448631004872712341743716975990567541238265809463175210501508213659475561222280439463385857171617602515107329060060986133337968809115327235837101652744915071178545697829439977951766221331715142609293434862335400593963265568178362479095984263531720,
  3647712764402425599900078465250267033908888428138878831844211884562214814101576632232716783110292458230415698240376702094446743417930523979482350216786438236885440067019495205955374743679489418376432735349223972307420713414355713567596714168536724352704454528216761738287827616318663254651753337232217259872301529143171961011126694072814686,
  772433223392229460660747637396290857561434497923090283372408901685562946621306849049644127887724025279452452442717350701083319695192002398963002139015784813545992984006366713350004847630581211030795602625323999506058708201219140352592926108059522919827257109357793545134072082084952363462110600918889200935805239954520,
  9749477949247650617062669566737139144054764177444873146052122127622113715710282715024852477558228664366066920824903031041871355857158745491567133656310211595445847374270009909144948020154703799666960734044719811834626523268367757840020825204196900628454134551038038277475987049517966203984,
  1199216554410591421971183879286858163512399361841416234611019159210105800168229293954652158984179456371474936761428128416625726337595289197895650942303731936368551091364359127639717033120571343507314620860900499782584482445742877877229110080571098310960842105743079257558333105956043594664299519064312679244024324600208517401558694645854933581865350547693359397875944089527738666501004142977753233507835904334099929123351996676166431371240386608791378913336879404762463647459839366986094561363898708854039767582528844419880508899143207934712604527768,
  902190262478219896785109160165214702846792074600463902393360122827625345511003068821931937389859801345887063090882849016832153864560912803869784278370058465408674551223260468496823835961383418794470284834607025436487199164979495709223669108203801001514663774321821865334782856223646942196351833407818430767201514564413599831422466673686788071527688982283473749768995994526085752665233337216654966647449333628947980407879028820624809302879384582565137755907321056288855920438435404130383025998517548440320171052174,
  2411342295340601297937961830983521324773924304980814844020091617144616883843955744236374079207944617399725511854893412181999468699835882108080980501100620978019296712045157891177575186593019973351121949488301856983789871982222471718579001627076005141304595812144319255604254318496018004969722478391077542765660762269598182918847190079164744967273848905526635845570199705715017074741125736510042206575954328364569146063183715900673177375614332962142141719435545728,
  35089648668371974751614642896798924263187281103176280798217217920240609729720101229560882772900289527020148115914975819498059990289561131912065036901922154036864183028885714755998563291985482986654416155772950980227176798248874135876816604680439997774441083487826388672754609702620917305026123043951193434850731315521962575714092091645066756861003890691570176747661078988357800825735583017876456011208381204410497506363442683835942136069633371938555005,
  1531615527704702254925645046366213173774565181988433425943813593917533074951729345129786376866537491649338820034535171035916598185848062955153715974296066445337099621550331699780586500445801897657655245263169339957952317306707392251240763659792740782585448647640301957125401976368912085590655621382290257021778296985786889519895690846981446273326176542790566335991560225826909196276877016272791832190408102697829382019649438897565778101406842,
  384148990567867269533497614100453606681445500017371035622284095119358413852642200443964184729548629778245250362991551678387677406947519598273298401421192836643428167294765349840560884587581917255661037611082971638523441975888442598452051682292392495553415150772746323539572999446773378009373725426909895666922708153880164384351091767028836132716268966118516964514140353102291143709159708803531914950929520,
  81346712916366258842991081739932594315628217505324601977955637263944839445748486192235179716447761250732375159940496270786056843511471484105944549816220282200284001692004461492612756465444212856460585860726392898822880292533145943357297751094389418410189599159648705454820815288202275228798597773558846089246519283301908662373362536364271651320655077767283577595115657150299826556010,
  4205526488708445644279111071624933915891917867953182478843858549397748695334793498718731176753546360499987711402163516293043769433500215027426517057922557253431740363293462523556739980840785607828823247035633626041274628906895665563413928492627153953636817141783973286148011171581065094614583969150398954848802162730286247924575948372836921276225794265902179,
  652155740729951334980704893943058623534316596341383830457176081576044643620732216265268576791583442337094885603967530965589560476032464696718721680054877471844223957823023852770170460863537672003424541086195164047803143831900340119118712449343053761284784696348044484850790008968504549850418452494601337371171129481235187780454190172,
  490627449014004600894152383567591716541504152061057458613166258539077706564945195405047976181369759454017452383846328949186341304668630363048668614251591381937362492646087603248214393101675795888470803413654559519075834208852714423165753002148048436288845016403851911108060161021936941596189658194,
  425551476881603878919598293497840200748669427329528198187681779471889320466273679524981585726830059485123256873733521720538844708530554139893118106451717925624802840257621743236821071615714433386030466158397476960142878216030088496202455720110501303316137370086358290162224876621,
  22000495707485668244013414852238851615832174002349749567564799650312820589813496927508939316896198757216868047026056371435564791043771151078491770857040446609106258312305750351911856873687178345817448588161936083455425665260743826614557097164200806368326,
  9623740655318811223605281204549227366732462061592428067211862850123226343044058394262647717252481282700782763039,
  6279783791574061506521341480528426043767429542216231554064,
  21971005632627348554422237327176294130127950672700502979600,
  487391853584009797171080215923721
]
def zc5Chunk_26 : List Nat := [
  296602711855564684255357243455164219917978323561214594752325396577043638240030303656239312554271266820536423916690926393318933476443487977756499137297906934608698589652067329933901093377510816051810854800685224122484063904929117839660521223987989182524156386138909584569664353266752928222933865331676131512293991253292941342577964651786425840407747634145821139555269028784939775431971004691546876492219326338439004472666386761515765115942628369272564110008506104759590673176281956001874423938687876047253380674808158708471959193476352971158716221224747852905982782576853369913028362712568595462393496128246247207404898949787959882738920215653477167881163558408727534771749763046441650123753524082631885054023488063422860488,
  47251538107704960338268921027459657127419259550991061822914190323717479171003107047327154449225001182786989850740012537946192744301839930775749418633578193144702254050465067736547982074427617404961506715718122473762515896272328155934626820203618877979178227528156100056270529074230713520301324585481361182673821733366241006520259629330398227402189471926670427090664016805288630366452864403795194809490073470157594579901479715448915108747289701533722289389335643610775305925536635650149627432021212765595086340246255053005178531149302300127476230968161682865798364850335711966693967481767435026542328228443674835497380822560330068451046946810818022334002409731263672,
  26743422817770434429346858235435581722262718402091821967183036675449382208526106948023601895615916854817806390469493494758535889308716754470445786691815313151494506054434933209921233558939157594387893249262938586501811409479521580631886948780816537836014184724306292709885717648546665240819882895517022178706950506708203045366390859777670233007159935387138317953415514015916082021672706478553291522303879871479210476120767754079188778444519378097165493198054660479720429483780479800633574502142560962865769524008535704236143946244396650935491126182473254775379699782207695136075777615830453412,
  191046219252764353035069139613757169020316671246742279853218710432319792600715933725387999656893562925633106466893024424862680640022549605496687037142302609821283701077855264632236081593839471812855074420200587920564365940803471454181170181787170464013598970932614159820569539433026513237151550362008669905363969080821665639529671270191530706054044185851772909955083341789581344104579802967488681532513596316262432709730833231503321400284241322484779457137073908308498169664789836490870885512,
  2411342295340601297937960896406782381930706091103271983388185595196179889939946020096959516194307138106090694568289110001913514470137254801633399883431262441145926211571792994360552435158128873770601565166730862023330383880831199970339623098293523322654446849491271200410028032799646571881319993992305613346794681558340018678132572547765561580812463230379498774401232503143913527477865314417856406772645035238125942006574783150780826323617778383749940776739540096,
  108128328173512451104125073979585893819048555698132836131071927262403424196946401998880786052421146832423099734472928924021374756423660588225011969794966988069053710305065996513026367471943110458676039817433563458025698036885019183167569060039446753583481321465456207226585652655161044467605748673583799116904546733700161653479565254724664218055005174170333548428805876394165923858639086263598850643580149672963091729524,
  17678899279568474546394183841655505890725751135421669170399033819260814085008520105853039774488658466026621219318119693299379707650164369858547774835277730767907182889193466243029864856613443489010730701860854687216051090465904922055786668186374350672819067501253746699263079541554404861459134710636840907929429297863768346641005028178021465650554719642494553823764040666063200088580293928988840260360227559721888670265876902589555499623187701710988986535483397291436909517409708386986587453017012266462851079615112412256445144097019676075594579194800626219320563237719354750028193976062473182764086284307675429946137385782157502914859346429276209015554382755856300208441206503271600778540112361484656055628628757702,
  217420623564864730829005065648964619508713893974030489772853176197667310929938560428647166290046090763549505595137984714208460908278069549084809745587870797454896530337171057723586707959112655051364195176343794819470511257485589396745746468088121712500994542462791027377397136507782234059908568677367719934970133135457514827844422748,
  1788903652910281269222065131726985091042601924087331672000281552849633454672029370927660571529167370213734130010053843870367831527906570414250938814329420986170346188256521541147847036619636561964593585606379983027189726297519328764867426845033481679017811138488533849777549468469918759521768890140485094083982586141138633656342955664169190093798248483910924947260635848839727006357560334051087187324204381925987139741949799290005727974878587790061777243089505768804181059777893659310548266435512895663764344263418097061935824206063058347329099695068733276250398503910299966227515016314252431211080680961206629189065133157004561551985840,
  2744234078705536676994639638216422084178057076373792759989190643367811167135580344789331683087068351589764684491764074480150099135035108505269032105976383863348785121445021052560434569991710286191506295915689295942548822735557876204085572974770841928055521200153928180340220546025910120700829493037997140,
  12779339496845341823720604345191626114124463312374660328462557479188591394118173251059149495743710234359504823042501514087621990159219433168315331241784423170629291287184389476623536076940357055857319035980589219943423993662384795373736572362944217909934807018503438840123922135375644222689711087114210101754620871817111314492147717745233125395496602369559364027504639302293346964128358839957272529306207618811022429529268890599082233531387936929954768282094958313147447425552136321726697801028215863018784164686491767370092235691396244,
  3205223686386986147969612435041509332137755481765837928091558986065978648460105109271790058795179037309044399237090912219430138233812274696573434561382221747995954582358414347273320769768844152020186290593959655503587110767029156764776483379005826653444254171345372311216866106178884075457916398169912836277945183883471616211160773429679987506809724679975019160643655939365323566018094083655423964081189154253987300318129950756018803347418104191728760632359254847519948667978045054332063687207029898,
  26058060604571151038758631339628713944203121166295683469832009494894930150474954560986251215903674401501268659975869815319786802495233001080292273525262296857880905880082008865084926983163433230897622946521262833486080496852105518016410690,
  1531615527704702254925645046366213173774566211916259058640566520838281360111308507366693165737923137415758466528839298430987034803062868353532429418664302142665637176225832478740273522373415416913058472885626715730495933687526524273401062439786593927589417240831642445866631894540197523242049472394187493022208325584537004641438125002776971031855385382474405959204885013795123745483772917739028799849971197928408060315932694767834652011924602,
  510621592967619869334925173143086624041253113485175031190880870974503144463903075436950818387915529387431970229188416545997435783547991512913828535578945116944725224943300087364096862945321454622145472583270687425762875955114804491615284775088516926187452529840554526462046157406407615253007618678203222053336326036214934345596358079643809539873170182239637599574624818083915177969314794825061816421201733190612993399834357940655843358805114,
  1573474265365984336009206227355457972967200768071151761908875653608892063140422453018477300652231187571692545486813395674675926658857040274527430252221205858891481773239358872946937383270735533079187610054995851831392018333239060883259603690669639661786788457565168941218091005733983756326394779348622932651715412598293153318302071877750112799605837685221445486649918886306984524632718167259266723639007343729,
  81346712916366258842991081739932594315628217505324601977955637263944839445748486192235179716447761250732373792359230607886862079297397330275807216956431626726511618242564828183547069541245280890548900027969198398412136234125636632045235248833860638056635860612488916271504022374565601181249542655326428054612698275934540069253967360525689513426893328485203751191207251162867192302698,
  4205526488708445644279111071624933915891917867953182478843858549397748695334793498718731176753546360499987711402163516293043769433500215027426517057922557253431740363293462523556739980840785607828823247035633626041274628906895665563413928492627153953595534166610716689351859525197331339210233577167735547134529680660881274657734710569252880632897215538844771,
  217420623629711375759846342057837827857643195148752806261294233763276143065526235408868337605905666917704676848563294151801779400899392978073750896529756475167870686649283099031582425528403578878990423444779227412197605160589212705517924936351405209994019475382401095843723020482485471648692278380074079394360310228245859124140575836,
  490627449014004600894152383567591716541504152061057458613166258539077706564945195405047976181369759454017452383846328949186341304668630363048668614251591381937362492646087603248214393101675795888470803413654559519075834208852714423165753002148048436288845016403851911108060161021914845810501104722,
  141873576680598121947335539425609652615075286017041599778501301461400283331860798505860279420552415190274363849449618959407324239641684022251452838010444468768719883616204980869878010370904305998179105852248818226106016365116558791161184334386329527562951889603439299824070284365,
  7334692003984131079738083217203552267653703199192041629532193394188406948681910612551972466039665021122521957074054949816417757112092629903803619295450258528451403695632906238819746833839025007502836748200831636298313462018462105386663427582642838977606,
  2349546058427444146388007681620581038194846827442209919899323685254634415888718670668068697208660074002656286,
  52396627996829897770091969343359939756574976596028334883820300818811913786687181630786606464228693612650805973466843061323455328313828952806737779362858,
  487392037395057161950890047843337,
  1545287741469320844611380427784
]
def zc5Chunk_27 : List Nat := [
  296602711855564684255357243455164219917978323561214594752325396577043638240030303656239312553187512634757285946683466808337446021263660068620745464730818909083024675283502848948020537150212769918926655302951161032036127811782027512793096982083130738097630824387114379182823726293839226112149978213451777469968148086988780125559015814828752581855937051261573908324915243287326177537330724590134434637260140619854528848978916079546882430509959719580575100131435094185933341114733932965918543058453554833126620208459602481729601868734574815820678318278977821275236273395295540532044927987772849236730490294477936130536133921768676019243822173979834419680469239455894185366032056389531224833638324526427027088378727255884434632,
  47251538107704960338268921027459657127419259550991061822914190323717479171003107047327154449225001182786989850740012537946192744301839930775749418633578193144702254050465067736547982074427617404961506715718122473762515896272328155934626820203618877979178227528156100056270529074230713520301324585481361182673821733366241006520259629330398227402189471926670427090664016805288630366452864403795194809490073470157594579901479715448915108747289701533722289389335643610775305925536635650149627432021212765595086340246255053005178531149302294588906064965513991356633566540888456677298361910462105299253500346076827310667878170831923911009729039354447368696173969583115448,
  26743422817770434429346858235435581722262718402091821967183036675449382208526106948023601895518199284268640659970610760873870928971437740151918117271405365794807895382443100902030975381642157176842468028745731486727372393742469903049944707762801017039039797700766269699703113813895462297398636666216010303360082640552192377855513529373163453023570971306387236831610003287187690933478947897050171585422356648389487686251211385482893131126722762295794012541297014209888263595836926727607526119955568373262223464865212446073576650404295587436679619007958031345378336379248382392788887507128290468,
  191046219252764353035069139613757169020316671246742279853218710432319792600715933725387999656893562925633106466893024424862680640022549605496687037142302609821283701077855264632236081593839471812855074420200587920564365940803471454181170181787170464013598970932614159820569539433026513237151550362008669905363969080821665639529671270191530706054044185851679988167040605761838767894251323827173104092511124257994453869669500000527664727722877630062590671558741348376533622971142836315324681352,
  2411342295340601297937960896406782381930706091103271983388185595196179889939946020096959516185496354517590535110528527401555713690189890821010317733956721983683114888652717538350195400460212603806094773669550193822813144987976469393141404120598814425802061808476894513501152568398023416510841820130676780922103673452371680875993060796225206342265062809144075064874634064895939855681329213508318596028309487361252406181413811664280169498014893981713850552520019072,
  696584098958990928545056708541882564505984094595182990218697768718129008832615519924020461306059473976533591026934297349695100268925075339841954240638741513227508504340384159676353090057760334514750206632730343376572417892242636588635654813890825569933799182880589495425213166258466831809792776710704674878182910757150706777403386160228593545430651577580229668930424174236947581461211440072844858445893597550606689854612525299569730727591812234275419576519408800981898364399540869969790210010955324575348173562581106812352811696267967570454946893377299932413732232497113082356181656408296103057952983352965374765349695182389314396171571797557392056203974956651637915336829231775562165429628673735674823888092697836170027318609642075836940619282397266074104489707148478016062075461925910173149480686677883749868730528222661740334310,
  17225836497749793358967237169025885442559140772095984775578141137090659598156618221279479563239564304364899530246059472436226613537012100331716645081167695288619696487997831783885668020959188584213861498289286134887652914240459578709785859548492632113684159820679196679695055530687698675297896071136599914567079045018838624665319758119691753793397129468396440676,
  217420623564864730829005065648964619508713893974030489772853176197667310929938560428647166289251659352626073492632106585465797510544076146779378213717805181756856121298412956909471707565961297364968832055344143376430354782585409076086760583354176102380818251416262674758617525996057604498058549060097066870143113758600041511044254812,
  1788903652910281269222065131726985091042601924087331672000281552849633454672029370927660571529167370213734130010053843870367831527906570414250938814329420986170346188256521541147847036619636561964593585606379983027189726297519328764867426845033481679017811138488533849777549468469918759521768890140485094083982586141138633656342955664169190093798248483910924947260635848839727006357556672746221720588417289891621946706739655660216346707162885886770722909959412675422116392608732005952108407440482684525689951632846661450512646261584353623861194308365842204744047368578056404356536833692452191901137093044473653154125687966467564928765104,
  2744234078705536676994637936460494845896971474019206284183200607116384330947076825548705880027627053531084380837365771002650641730532194779571727194553387374700723205335337941106141908109587404360662479104496190818638694539701160466952074138626179856267821215834152806834199919304226918556937221436699732,
  2064532260385512370807442923495236904417652337287884884939208378376764985248932562131763235461040393851742510096436852297329399753010080542880211985858759494166450847808664298847306621334354323707101044580284281357032877482235908296734933103365823369248285917049795658,
  3205223686386986147969612435041509332137755481765837928091558986065978648460105109271790058795179037309044399237090912219430138233812274696573434561382221747995954582358414347273320769768844152020186290593959655503587110767029156764776483379005826653444254171345372311216866106178884075457916398169912836277945183883471616211160773429679987506805901359737192476636511636716120369457702719967395476252331954091514312506799409547876816226450913130417594687967279168366474823516828220017995531767778442,
  26058060604571151038758636726007877129737616227914170682066544587004344970185911605897309729990808061347565945208083963970378834792287131142639663027092751503131422339310676133561496034855528428697601488361628387991859732064465102873572418,
  1531615527704702254925645046366213173774566211916259058640566520838281360111308507366693165737923137415758466528839298430987034803062868353532429418664302142665637176225832478740273522373415416913058472885626715730495933687526524273401062439786593927589417240831642445866631894540197523242049472394187493022208325584536674516930653304958514351964346317269812861296266169182608275765181648340467723471086606934559531483391729519693703898205306,
  1531615527704702254925645046366213173770698838812344485037463466515052224677688457716687277556845756030997677240990737635270249820109969820475062025871657756510465270538731850689589935978952883817711947921647827517516362393833474548302848438295619861324023268479751394227006671974278321750347198691101945946166265044914745905841087934389423274785235536445773894179636772106444707539453628762256576090370143167607114809272621438024565699644538,
  1573474265365984336009206227355457972967200768071151761908875653608892063140422453018477300646481883020031729101554258083379130219652803936616263981131750009144013295745158501188642620358792708405991839236530523951319571672215171476765471546052293962366773769338017605952494423145418217359589242077124079235880826255634812522633503194840244938194021514946523352081574672765137797686331604996937509360156169329,
  244000430815122352316278309276248592505531042442903744780455036767683013281743010972433511170374461277746064745965186477264376230927011196204198320578823172158119926956580188492310926489590093528393782007810288241110425956940397375234713166127097774774104210924115031379172469060953843682039882499720886182037682397881042649727957993568330197872349019047423614135460624823252400190570,
  1026739865407335362372830143292880745197449444427335785205617308801815473192223037952194153649501889355491873891023849178488211665478268152364000141722885465085378216269493829041331403733382840080291397132893324417163920719139496474171082904254830288444937332007149056354224647385677358650189004794040613757268638551791543801694641233445649600734346349666,
  183565521933683664579046166397752788536376576501909454065930601994750607508863556400515623220805963636223632416743360691776484090428366028916473132289313669300380214551391282682905379482866611759260452688921392959965843526398231425526897945577634013914451619044633834012997280931244544080318290575543991804530907025137969241412939813697247026089056,
  9749477952155474743725215618744193325498707680336636315522942938722419572407616710513849031307111255936672160009452496485056146434065594142971619643859915196571924606664425735494906976841325187324094322974894117372385179472262643777577289293069016805792143153090787229848326793975335750736,
  186150216951838757458692443779582154423334861659696873120861615219387147942517503986280157507188266157449468955673724048717356820703751206,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625595509545697670073162033360859007535545379224826336145706229288555372447127152573473642891503683465902872228201064379398497804066670440824356998214,
  5518008968405269345686794952468842768101900841855578999543485089215178998829146600343098469487223844407608553488791178559397548421976563136750847630553434296068349244521895073577457607214595709306063787827449921987644,
  157164307472599579066783648175222962018599069340170098185325558506330659898496324958274677836912836313417556513481445532395897500342182567715114311496746,
  487590156170184406453926454365193,
  7095370618774677953542
]
def zc5Chunk_28 : List Nat := [
  296602711855564684255357243455164219917978323561214594752325396577043638240030303656239312554271266820536423916690926393318933476443487977756499137297906934608698589652067329933901093377510816051810854800685224122484063904929117839660521223987989182524156386138909584569664353266752928222933865331676131512293991253292941342577964651786425840407747634145821139555269028784939775431971004691546876492219326338439004472666386761515765115942628369272564110007475539057942884090815655410469185968340500941837371743670023858790500857619441397001391077557216902813596489767606963091835741409390028143424737028250446848504777339841235149913702992958976117295262349527573033370037130426837048427293520035897282501716634798227721416,
  47251538107704960338268921027459657127419259550991061822914190323717479171003107047327154449225001182786989056358580601157873741316621193264839031821035213472796745305218930105313260395357318344678614539724652335897248452820746923058150538670643824612464548740610403695825501721062289631445547079309991231412060248783617010981807696781575586559130639200009755822427118282619306443419383758646697117835396102586548030171772155822468006984942829778651538958420621736529155640452201288837380866977898953480578752816475983333894399717001287400078100827055046787215513882482698500114159419015655624942151088159422592288203994742953226486217710302714760968485440730434744,
  26743422817770434429346858235435581722262718402091821967183036675449382208526106948023601895518199284268640659970610760873870928971437740151918117271405365794807895382443100902030975381642157176842468028745731486727372393742469903049944707762801017039039797700766269699703113813895462297398636666216010303360082640552192377855513529373163453023570971306387236831610003287187690933478947897050171585422356648389487686251211385482893131126722762295794012541204092421845527568094350517279046979639990933259751406597233606012243419428638914875315926585769245767045776447283835699141887331582086308,
  191046219252764353035069258085442406313631237850875802687182089740017629160993521685641263840369324033888813430695644835595155938507960261772751109646643944410030172481978800073764720504022211520627207405547705338032668007650753147006858525458185101603671117900623330679906360753920941056950054168273148376390910057887145494229553366700730498966970524004843121662145422793305588898142044371222229938670735144860637891027686799517952072967419093806791155015251562336617459637270880144075000968,
  143727200945651608582613547595893972432333216065431544746150886100501644692022834735177911581954098373671588540886393019735864021496123757261701401542242874729103927288435270408004359713094355330971792948003091198465957023791905497615778973153051306283734204682584657252615607334626181490709852717303150083219897188445701323331091854140957252323096332693329873629464821237561982752000871704826375097137099153701906210787662133687328357554205147584664702078,
  108128328173512451104125099124308116045417264524032312214937750617768102355094303010634878448720444178077010653289593807785713916065534869645110559904387878139548966823942731421034267873300874452608561263314717531878851489567451656766953410090065530193981663762649245017106860107275244914699495908586894205548687362784475100577668510134476428877361290297943791710785507000612833033269626802537587357996200285775274708084,
  296602711855564684255357243455164219917978323561214594752325396577043638240030303656239312553187512634757285946683466808337446021263660068620745464730818909083024675283502848948020537150212769918926655302951161032036127811782027512793096982083130738097630824387114379182823726293839226114188280350444808910208182467136066763065995340637902582045639110235937312066896326979790456085732163769670044110273809930914115154102004655812457586226440155183839507594595829307681851808075148039599634741994368611559981636403103416128004839353589934056334331893691330347077093047925210781322486025881493667164578868813314968335715491706020182245961323003328389392050557340177213740896660815257733704133959218833575810172242719068392648,
  3647712764402425599900078465250267033908888428138878831844211884562214814101576632232716783110292458230415698240376702094209570369795282422672162448309747751264759381568235026712434482421540899252892704871213578948174073922845149122615900431860851114792835398026206525907305903591180038413247159391648970490149839368742210829747353559239774,
  772433223392229460660747417853856799011864215058530695885974426717138666528743122260422383756694196587109391837770933401542328526994002787514871937560648333805144744296716925947139876161742620784821678867621463792875633222284386495286280946993143235640916620986832023460886217634705349773038209035368328124668724644952,
  9749477949247650617062666544057139828058882547536861422665788653059724834619766602983778126486362961719443378320892280650854098237634651546745706978831016535187707242647793465961784931725707693316337166544672931979463269695968816153283375724420043210778073578127077059901942557504887065680,
  34637103671455984315708581339500266547420376959600628845305797520988770676706025293011287479305824999755109940237621980928549221686955905234516494714425318886646037244814779480542824676611763773700042893514977960006920835490384504383751797071218619596164449986398374802230348,
  902190262478219896785108600698499169170292937475554176603068486667641339030152825209365689811948882143700817818782087053072354282244249381827690028175625803556805002462499746739404955573434059006764895198607305990968693961460786298266398200286169090806689703539372184746914303241613226493819459641524507984810484799305508884634873315752995504102218640757938101959259191299634314880241870410314504732452674550414789849998073536536064650617126704123552524464038054892445322404384513371442729824837201637652255739022,
  2411342295340601297937960896406782381930706091103271983388185595196179889939946020096959516185496354517590535110528527401555713690189890821010317733956721983683114888652717538350195400460212603806094773669550193822813144987976469393141404120598814425802061808476894513501152568398023416527412957066228086943537389850118849847907350181123410530789267859076338495619397891135698765290066912099994930107395558865780635559820791620570620629729203503900362524378270848,
  35089648668371974751614642896798924263187281103176280798217217920240609729720101229560882772900289527020148115914975819498059990289561131912065036901922154036864183028885714755998563291985482986654416155772950980227176798248874135876816604680439997774441083487826388672754609702620917305026123043951193434850731315521962575714092091645066756860962034341742922632987024636750241548596033484646500533213174325131245802377579324830340590788027227421729917,
  510621592967619869334925173143086624041253113485175031190880870974503144463903075436950818387915529387431970229188416545997435783547991512913828535578945116944725224943299963545065820530905066609596363616014141902778310632083623150258251394989358337934971454803911739485473046425800520753131368382063901090394424048113394527864522976629518403122230198473181424742339907392737916483178949708461238041616497700028827362297098853850908094106746,
  1152259456287087542105520892258262082797748980769579810570723987348141347776415248746168846157025360913746810105974195044340891913364277374226095472683710019756556139159687352861082322911561875317647235456842604602398428058265940190226203508323853913043879540282811004333457774894056633813285760342360440355056200472240304930124767680530129118526536097144980558741498293618362507139965590152185327025917040,
  81346712916366258842991081739932594315628217505324601977955637263944839445748486192235179716447761250732375159940496270786056843511471484105944549816220282200284001692004461492612756465444212856460585860726392898822880292533145943357297751094389418410189599159648705454820815288202275228798597773558846089246519283301908662373362536364271651320655077767283577595115623232565116154986,
  1026739865407335362372829851470931131809550260730757441123988903661559740071971069023127728699596279418942312354043827220056686149558554745226569865764888903299101755016642291598697570241186447560171507340724529879211985990816489971121780236552117007041459665204094240355834245813148241440911986921414616706365977836291913848917216447149722941657635646562,
  183565521933683664579046166397752788536376453064117497479798239120914726688087076912511369789990761538828967845652492382511859812873558454239620374537197555737942442354746909866142040766885753139233796666589793427674578349743417566523108329229815560616082100262326524875412069696230335451112185117225647453410094921785165169710367711457031321816160,
  29243674815535819583782695744490129741593758494325955621214395406189580523748942792726091611183287923813423788827082835337919832332182115961573619242809201497207817045670361631050490969490677937090742326559230709003634518802560848690805880204203721662530981657029720831763721781447917319248,
  186150216951838757458692535166071137663679850992194944584614252502708539041383126062930308884763322595387432205479189195998675511405456422,
  22000495707485668244013414852238851615832174002349749567564799650312820589813496927508939316896198757216868047026056371435564791043771148911381424184274320326174742019656851711096389426480809961507669726887008425509644610466051749705453210016668975424582,
  2349546058427444146388007681620581038194846827442209919899323685254634415888718670668068697208660073977482270,
  52396627996829897770091969343359939756574976596028334883820300818811913786687181630786606464228693612650805973466843061323455328313828938873726415418410,
  487233532701187049475912899767305,
  7092487611153878416390
]
def zc5Chunk_29 : List Nat := [
  296602711855564684255357243455164219917978323561214594752325396577043638240030303656239312554271266820536423916690926393318933476443487977756499137297906934608698589652067329933901093377510816051810854800685224122484063904929117839660521223987989182524156386138909584569664353266752928222933865331676131512293991253292941342577964651786425840407747634145821139555269028784939775431971004691546876492219326338439004472666386761515765115942628369272564110008506104759590460513626080628788287838817341555103474306358664009639937368266361944366840722398521359599966235263753435543155233714771398554907278745472512433310782385263737372702827462962419407522497412061448952335273207359335245728860222246570013636597292412824456392,
  47251538107704960338268921027459657127419259550991061822914190323717479171003107047327154449225001182786989056358580601157873741316621193264839031821035213472796745305218930105313260395357318344678614539724652335897248452820746923058150538670643824612464548740610403695825501721062289631445547079309991231412060248783617010981807696781575586559130639200009755822427118282619306443419383758646697117835396102586548030171772155822468006984942829778651538958420621736529155640452201288837380866977898953480578752816475983333894399717001281861507934824407355278050715573035443210718553847710325897653323205792575067458701343014547069044899802846344107330657000582286520,
  1594032217131282951196841514141916353141647914934607327222857839096246746132486419370706911270004284815960288435936052449295749233254671502032190487271151640466472263979503343349111760174123126814501673163059752100031729825518142727328867354686641743138691047525021399445349000859388104059289731273571981274442153661513492502452064439681008444128564068497073569640688680760501953743341758273265588473591201746994085260371840617941195769905926863202389726781878508546523247861028122196020039006903920822978267727020864973019387601613717520326731470676431627483898363727942826787306736802,
  71478876734411205170821195613582817090481541627066611313381818429229051935752149026069183432981645774573983520268561153577348491626525530423126986026160822218886416099620677894335769939957638538667637407349928829521740573526194384163408613914525456802136182387023195661250051718248589343564480301160914023207552306208632185100832205257335101915753625790841049924303761781326545412799760428351311771444294249928284140721198601185649554439668317687588792090416970692596568145353480680234548649411371336817918405721309339057432857775382795914390,
  30435418654401586196710449442464251990764293866860678432048283315256549780472440451923500179455242537247086584420391226895909791891376488354741063621800453821007437428744986311631131852133525614089513395356918371888116929314075506276554920861343195565439770208151785611055997637923354791883724913434191113812405712563929435187217308051560760151787081600285191364925187723801657345434196713322075222426503359934537517622795789242731640,
  6614461502284146064738859979905574943930625442382097792850619065414182364528179408942136032393502978227923304840637592650180967559754771799040937761861126207965647749393687978259425298710158752636840820440162994356155638811049989516446051687761506734529330067696943091736851451748934091728451000161973675365793270578201845924418353551251407388712653553828745978058306122250482158072479419089321867700717483053472266243082579242214925279239341875891904234875415070596906040209660889101623873394202197714460158281992796288263431866665384781216876858465360551073070639780814962634866741511368421988057654022465649280432522774587117713636655284901814602760894726219630585415313890381139815758885723327190352934357690751725830865561155593921057493687273531440308575800532,
  1400666705194961818844858380818415532171087843058057378178216335780302519296881011330317204245654095793803080060290205741557024292680520399847668996899536913702253192947679568095933722301443964382737730747654775445419728100348906144986487709413190126813124398706863282391814692144319624642550315452042751363888538359672419383905092271284951416103674616349568542950182124005416000085198916562363197677622433109814503265480437320238342534260053973629651160217905751451571749728931582478733590423631698477494910890341309003675687434227208590649396199114803763030201915345380836227763749113091917422990082817404346132167730912701405156499811743158808649353669644825572063423830564870667187535340677348125444918216442350773784799131363713869852708046,
  223139079823863684601720261901047760060868837679504316574398762889839190664458475162306051708514875947638777622500134813065586880097044556076377456215464849901958785978352404353210278255600492912870995013656558013467906757790532502525059436851144277778958381188877949885633180276448935656312320700679432929831763985625346940046406197594149554124892035631305321529344208528953965585904252577187049922000982091103432846885843737441027373465427045244164311247612689682565838566381279695503472444067935908719981147903092096703532675872121610848952077436358614620496549053377557603871292867599378852164044211189274558441899918984296755736990457916217810343560982609532493131835087257365122238,
  772433223392229460660747637396290857561434497923090283372408901685562946621306849049644127887724025279452439456756794767095149987105765046932287624027745709663322116574107917145496450333013631279581072827158960089719523432491684483587323949961160267444032266221510456091135441708765507764110865214772634577678907739224,
  9749477949247650617062669566737139144054764177444873146052122127622113715710282715024852477522605127849638021279439588519538251080584337001646578391437688332465642769407624837060491524503725767961232921483141067057997471075994424646961434036671972678614589198496830806522549326510064655440,
  34637103671455984315708581339500266547420376959600628845305797520988770676706025293011287479305824999755109940237621980926297128940919369324978523119699369919318661738886962750637604370824920184643745471716960483356220263527262648499879474106977927274717525536928088916495436,
  30042898439358576008925489782926697872137481132636965557164634496101134358453165072304010907261405283523236140847975217870814885068897286689304024155390701455447087006829406578374261573506429900116311365703998426248947913620365220265848211328940135911031879,
  2411342295340601297937961830983521324773924304980814844020091617144616884179839129247194433604774120210433920715925783809054311533506441683583233217730708887848837602846722563186518800942896117641051378384978464234302519424933505041656268316505988099868041341117942941454462000991355141028280734435156364411225223422368912213371994361304003259108910065122432203613835598847543898060820114472836464704770754585996113500533863920842904397359442043115483278038011008,
  8566808756926751648343415355692735537938297664706766395384056505677179025113140724901084568167800405923950871199285153074901851049593143733437016903420379922614551345716169075077148545311902956351707292863049978931152792969893994162829724453066842651532108908054649988663797560660549990108535590471088584748235948343497781177392254110441065592060629083139807917924379720621532668620258698143218318616830950756783272353686307082000572972975544872060,
  1531615527704702254925645046366213173770698838812344485037463466515052224677688457716687277556845756030997677240990737635270249820109969820475062025871657756510465270538731850689589935978952883817711947921647827517516362393833474548302848438295619861324023268479751394227006671974278321750347198691101945853244477002178718163264877605910282959207795533973715626200796710773213731882781067398564153901584564835047182844725927791024390153440378,
  384148990567867269533497614100453606681445500017371035622284095119358413852642200443964184729548629778245250362991551678387677406947519598273298401421192836643428167294765349840560884587581917255661037611082971638523441975888442598452051682292392495553415150772746323539572999446773378012604689940885312731937173752876690855729060194778609561135182666894426380002510820665271024667961534992458402578895984,
  19603905941797241559096658729704330670513106669179324132576861030825464595819814166072887498419292255208185328409671583481194057845317870404246144555107251222806916834721965932809922401811833186464838712,
  61198464954336605213453158459294504618807553598344330138936233030799839121117920446406939885404925065745727615670757417505237944286776398185582497579445143602397992623301916324456570425184642453290032061350438968868734170135255114503722974613316550009198020725245362572517330007179030540067549095623037823092683546213158945143561598696283678190688,
  772433223392229460660747817021918715686218247952584813814425264244257473295214679087551846059579466750012222880342676684141551744197176776585506755493401384807639622479888625354575940267073875541307235761709332485036338171541168369561220507758146274449699597353182844742241123569093742321553060578371310375221654991960,
  879069545312276201692095092334127534382738892569284271453195213699393799633953770615882639184708675020981220055668623440036655021020650846823317907728301558828,
  2064532261001268080833477716450719928457579324625413237788594563133370814098830549824703616904910071694385546177739611148676987005836279361212704958336894439059863150497648444888690750085015569366875010822634053500062503382067100074326619682899106267918049547500137546,
  661338422076478442543718815782758687394945966977603459678519053512265707414078526247557535679495393344831869213273673970722,
  161459575702265244761650038931709915256174100701235247934697896081622165823796155582346052888131891408215160322804386849,
  1294419717958506901727817797982156288104730104287871619565285093356563,
  18836286005658721867480457847445450724742819892331165002768,
  434959831041339294674909709392060612918389772
]
def zc5Chunk_30 : List Nat := [
  296602711855564684255357243455164219917978323561214594752325396577043638240030303656239312553187512634757285946683466808337446021263660068620745464730818909083024675283502848948020537150212769918926655302951161032036127811782027512793096982083130738097630824387114379182823726293839226112149978213451777469968148086988780125559015814828752581855937051261573908324915243287326177537330724590134434637260140619854528848978916079546882430509959719580575100132465659887580917537544358184237644928930395446392722771148242632579038379381495363186127963120282278061606018891442012983364420293154219648213032011700001715342138967191178242032946643983277709907704301989770104331268133322029422135205026737099758223259384870481169608,
  47251538107704960338268921027459657127419259550991061822914190323717479171003107047327154449225001182786989056358580601157873741316621193264839031821035213472796745305218930105313260395357318344678614539724652335897248452820746923058150432591568014322854506888032881737505317096125778111355784149644042795732855746409018316087940854244405629469660812900113253494337559485757145731399135220584429006417162421461803698411857160938909875383311929697695430720266916962013109739207381086852041571020629360067384064926494222278609273212056546654841593327049321068829194431407507855298539687763573462971795999123211078020407505531901291599884855507048661433025094018403512,
  1594032217131282951196841514141916353141647914934607327222857839096246746132486419370706911270004284815960288435936052449295749233254671502032190487271151640466472263979503343349111760174123126814501673163059752100031729825518142727328867354686641743138691047525021399445349000859388104059289731273571981274442153661513492502452064439681008444129254468011053144897137634562193008880230802501151153225562867093249236754406131380238370100663679116891653633063632864831272194639232851620616862825584219792386344662456895987616493300862189068966237746282160235585161181221121690085527391394,
  71478876734411205170821212235651525666026330714360043296508785136057209242364329792496010045971514361629879404062212662283174640582515897174085476343514634002785169246134811521807540945684673452132781212207236227306554489775359149987584982088283676695433953646026613235713482177793386073698127344236145788403269698609043374729853887759510784691922620046850865565442865144449131424458332893764159787423352178531673117195640323177275151985471011210970911183711401341709844300711051488950221299259500713841083092013542371954408132561317346151574,
  30435418654401586196710443151255272526691833515836373693017692374021801068743875602026463539883000939418170542948844406440216060480689808803794065783385164294141239324030837597477161289493633891849382837611853273437011656894961309773400799210544520535542388589801843183668788335817875977035907607615524989799037423042577848445919383112110465527368380744918383500862347579200591904657757170519987562905085457228864841381712937577614456,
  81346712916366258842991100656719106458176577775578565512435551278576740519997971200284030477057117644794199248947517407492835249421060683626951275079979078911678604713690266741836130362510790157255851182919732464923232324142896304290556361189040732310576834995265283701939988885145687259796406469216829206171561579475558750379453774404719872983581352037573868279005269011358243884138,
  1400666705194961818844858380818415532171087843058057378178216335780302519296881011330317204245654095793803080060290205741557024292680520399847668996899536913702253192947679568095933722301443964382737730747654775445419728100348906144986487709413190126813124398706863282391814692144319624642550315452042751363888538359672419383905092271284951416103674616349568542950182124005416000085198916562363197677622433109814503265480437320238342534260053973629651160217905751451571749728931582478733590423679131662109885044836127614565836385477466471153303842366691164099654615104246583741679376178363958169794959504548221496752922869571430267170032527147893769176126875140592473955456665797076031274600132791335834061302905676190025910125154431055282834638,
  223139079823863684601720261901047760060868837679504316574398762889839190664458475162306051708514875947638777622500134813065586880097044556076377456215464849901958785978352404353210278255600492912870995013656558013467906757790532502525059436851144277778958381188877949885633180276448935656312320700679432929831763985625346940046406197594149554124892035631305321529344208528953965585904252577187049922000982091103432846885843737441027373465427045244164311247612689683062865023113925974966515600295950412669819436388969741047811415703955724992523013419699502927614292492513005721240797125033501660556168959703569061954269202740460195276584802714812269523944243556949241706462964426188262590,
  772433223392229460660747497687469190128389207835477100775467733476159931633512771144890387695788869718958500226115350223951100290797702815427817830552721991405805576168472220372460085823407833287435435824249433141537736405803498019992813026261396862294448891904738000177610781556821763372590772355046309070369256901720,
  337549451723754354336358243512042525165501648499040652886556158829209277820287942615034165052821648687590839680036734330741949329791524221415838448430031144611196420573317580952262305428435190499103224642522961577392721883853363782863631081797262710058123524835824121099951209923065434755104986559729683203903164447900393111585263862806291880514801423829077356207167395627743852140507493040008855863506059272470284085078987064068766182220501720993435817940455673309720116002028135500914901663745005088056940785890652664516236898883463912213945085486587436016901276,
  1012483586481019792183294435955248337723940261210303984702554424715224143106162392402127678446343074783111767652902201040686612652355112815287277445932470649011450306178426564315181101889703633150141561562281655405051834862292758507002401956388672629044270556675109736448754728341654622085931111877417822596337291489561808674287380858791838515827314950310267562197392652739218491885071755758103190221919238356287657719307982474854460247637130159634082092379396922798294894301766137249623373708195050995692225424018439926060252193406515215014261832930314481880272028,
  7334692001796527345929076738714894019650622206139782789129586828544259126230665704670624905818702914563625595509545697670073162033360859007535545379224826336145706229288555372447127152573473642894638403092871498915142843859368022097462979060706524017734,
  26058060604571151038758631339628713944203121166295683469832009494894930150474954560986251215903674401501268221894056491671812322174510420111544522765698937539957924267173294908888212571732140324614319612916177291149168425682219720182598722,
  1531615527704702254925645046366213173774565181988433425943813593917533074951729345129786376866537491649338820034535171035916598185848062955153715974296066445337099621550331837013345872476718681335081705626355347873544770265636596372850174670283956475180064815302582516647761475566579555759814733925535580982595168225855339622217664285138299182097659878664899709656187687686531082249900974257545433972884795369781863479054164347843140200172666,
  510621592967619869334925173143086624037714882425961206118599019942816246310108640377344677601268289933289344957322380804862463567762409994185403635029044496218353233236164204807187200983176635520875646578350485695220882039570545274972266268677714568492572816445832524655270000819445648087259616931639871811968238004438035189322028579660341167135164143578736002290625535628369181980982735338799817979097030719804021456963709452376141285297274,
  384148990567867269533497574397343118046929684644705844831357016284203605492907269569603069253811742666055270577890161209690121836405082125149881637567560693299240101841304625411141847740589193737912858943070614068634021086420398854742254445798673457739632144570782271284643385847280016449697400882963932583047732868022192588376973840545998395477230349396747926060412659521828381213271176365827846723079280,
  19603905941797241559096646572919531462813997581223275811749393047938818760680137459867060524105751310453473541484521960053363509956994445264745693966708292493464990715641262563884305943326500555524682808,
  183565521933683664579046166397752788536376576501909454065930601994750607508863556400515623220805963636223632416743360691776506874477830123944229910308743744300145926192524790303434120698766088515028904139379594542628443859359997218540647605446425757411687291980841824617749984468097095368916999695242337797864647853028471607287761632958342282349664,
  772433223392229460660747817021918715686218247952584813814425264244257473295214679087551846059579466750012222880342676684141551744197176776585506755493401384807639622479888625354575940266375162776736231190428640829145919555667383721116575826710508285157968997705042604883577234955209718959012267469731100003540215540824,
  879069545312276201692095092334127534382738892569285444291048923260539520213368896949999378286698084830933961318609630771417797526713196699972503392752838380588,
  6192589016887415766826573140829571650066575731240049150950175988703939828302767721221152906524606718867032784340536667351821801804403231233325742099881111276325999067507141328337674757106255472641078744196641788712738864138443265358462921597243415875189148907460365386,
  661338422076478442543718627815899518023936073730684175305546600112148595735979153861449420318105840618830444996549509528610,
  26058060612343080747656938517321919831120621344285658626286961245681373962203531330423366566561838177464299755692363683017204167938333827990585883355711810122632351830015050180100692479957677981381940382519608703224771511504319386765757506,
  431543456172183592518426438156002599439529648660552205978611069678611,
  6279783791574061506521341480489392407507995370640386305040,
  66919930950102191031733617334415423004908556
]
def zc5Chunk_31 : List Nat := [
  17678899279568474546394182014480871443409837474144942605640031182226215527932053365863795672476345347513158234078465803032048109182678112087581999753924585362573562528595423003730856518101354446573847763288804973574625075728565765237352221879270536022951965462128396715135744330266371986189189830249557825027137446445219961909096505130446640630783801011489097699130481498422098817173329029068422512733592110629016288114186873876167150496281885863742433809690748745267215607287862725180115139332812935361193761060077682328097688444187983916148786193388101354574781547105249176112851804175089427171624777499635761086830338758417513062094073379004765540635481625080599880333055518341976942986933918266591642546553752774,
  792749261165197383866570528847935797604312206289929438696099836511198296272675606640852231016940574208436444242852112183643750576797042647023560895546734172757734521577882395456589404955215379111027536659797508867175683777317924955880578459602965351361466601694438303649106606167415960345992349675692653091538993177168673065491626205732770745211823328446627216381082186162643549956859855606911295926434628627553949679349070025947041370302556601741809214866385008645215286029389879890829510683377082242784742463824773606943170540679682510768822784332032714015816448330896789888420551774563917675126506971142719767275627766995226841784542242151478885332541950420084552895674,
  1594032217131282951196841514141916353141647914934607327222857839096246746132486419370706911270004284815960288435936052449295749233254671502032190487271151640466472263979503343349111760174123126814501673163059752100031729825518142727328867354686641743138691047525021399445349000859388104059289731273571981274442153661513492502452064436019703578662518680919018779704102424418563219498963086799247862171229737000155854689738962218585011660804684086680515558671002293395660771461288372915893394920197516901314838311321563744054622322679567268726927802694243502609126241775931153088904170658,
  71478876734411205170821167910131666042208331923537060706082455704718537040074838526444263526207735124447420023006162120144150655293358127414499908361337587905961397356817977921329707759821411192720146112520617251921593843168207574745969474910030563163805806116835193073139472536371182238836091213217715076790883082773478970557510355827671950401356421455843315254609999265300522040172048932642049347074695887594970474746678940881454910545938640270870925195768542459161537692020416450181226674573274388016953064828664452991984585815666880154774,
  30435418654401586196710443151255272526691833515836373693017692374021801068743875602026463539883000939418170542948844406440216060480689808803794065783385164294141239324030837597477161289493633891849382837611853273437011656894961309773400799210544520535542388589801843183668788335817875977035907607615524989799037423042577848444746545258400904381647801329792049384123245589790781951916494229512656181762579764683011692196227913040792696,
  81346712916366258842991050211951314610033252902715638900840064991643513032718057972605179184567798226529583484442883102753843847692280724096197060651110007950299238374417564454075481503167611242468517822712438747526274957619088865656937869182848256868329061890102926338695391425642042008913912736785711578173657413994987776653387096876722619876630234539104983975229981187444159024234,
  83486241411862481763652449327173102353993950464804628319735116147736171238940472240070562434925594022186617011173567491547055130454719736994690670106942244447984768881999555018134385437862369045842398997175551118758882440632703126261429169598409129698851505495130764471054693404247728876393674509809978101211867163466761249638454642391373588930893319951425170595998128244563496198218331845973493798745398508737219503721536371459414988450533866802827300364506196659226028786705625323553545150113097101374521208714066410991934565265485135487191906687741951785624590249369587313476968384483537913231645695976269550565338946625600575958606074553650003563735364694909380507859492520105634088578532529969234569121779580748322802186211676916940,
  1026739865407335362372830143292880745197449444427335785205617308801815473192223037952194153649501889355491873891023849178488211665478268152364000141722885465085378216269493829041331403733382840080291397132893324417163920719139496474171079023157214072518965314937388407458125485601551646196890564733498667793443920477348892486420476830511387364885432110178,
  126292243551850383171048904609545974879824997106110611678262055686495196316552375025074390277227068664139641214095041896717961180973852280382993691023744788118183387082647608408219947501552484614302698391599850454623283413054465167824555431928998128418009736518008638168839659239352282968756697139521309131500540884142095084054147475622883574636467328312526027758547409417520476184833253877639479467000115172262645788833468645113194336148678905538439148245374801804739668673691335288784786543037282655057373974484811086809191227679300139974485072195419894783504733761148500596040766381174881520471150642253415845034,
  2744234078705536676994638503712555142500623645089337901394329341102320297926243494916641863652944514196571291457315134550580283313073347583453972584353841993041831330545478168305564586487604948509427764064303539376160419205075602716998830929409357259982265052868904042742122925457355401474999682846438484,
  2064532260385512370807442923495236904417652337287884884939208378376764985248932562131763235461040393851742510096436852297177994947854600849819150347977553357658317436044781278483275428901753863467457662589628308114795187894510425289882471893726313313274828512850619466,
  573045401984475454938875960209262359903348985531612783341554901870543460121387152524775578112828341438955487245370172559369295562450710137092905861918210798958633283556738026570555349268315247917825095586111047104088517111135296723019584391227999657321853880666694106944334654791307934837576024536435293191508396770395860549056583875341018433918205430635792241245868059983444013069219014845849238275395469506168859132626330038509509895835493141643020897896902881024191454563832132523048045704,
  26058060604571151038758631339628713944203121166295683469832009494894930150474954560986251215903674401501268659975869815319786802495233001080292273525262296857880905880082008865084926983163433230908759707819198677168312073104658644586574914,
  8566808756926751648343418897328537491007168472491869874627634108701304509302104951598482046243839381300253545849044743996187364077820720490876078382250409253102768310510193381901215461260006355602817098247005784244910349639774951026910148587742140344662172958236991747085214320117154777896557485294376562545039500006874657069567816144041268321902689174645769007106082952656192953759062302721356134025017433719695763243490869692896608200406094328956,
  510621592967619869334925173143086624037714882425961206118599019942816246310108640377344677601268289933289344957322380804862463567762409994185403635029044496218353233236164204807187200983176635520875646578350485695220882039570545274972266268677714568492572816445832524655270000819445648087259616931639871719046449961702007446745818251181200851557724141106677734311785474295138206324310173975107395790311452387244089492417015805375965739093114,
  384148990567867269533497574397343118046929684644705844831357016284203605492907269569603069253811742666055270577890161209661949836294635076092946910505183623701185587622858583704411933723874602875295596656217320307993331109050450313275568655518407875875126811251789397279637631604709133833969897095456736018141667272215297251066047208927919377621683669360075250146600609190111788675467618311308323833515120,
  19603905941797241559096644547283543667183204967914562196256756536510438742911534483144691260964106581094444903149984505054718024898316907408936211577953565719443909638339967105742457104078116573251898424,
  183565521933683664579046166397752788536376453064117497479798239120914726688087076912511369789990761538828967845652492382511859812873558454239620374537197555737942442354746926313613775581639507542698933903935170324398288697341686133696630215044633752113974754863035602991588166573725594816509797532764920125197777950709811927758989740883614931881056,
  772433223392229460660747338020208729070243169327998872220108631583766319411005729835004002948976330106526022704358692044551594675145842442460364615636787403185121129559724469135530626913143235268864751135773585895669865826890508448254989902568591999721008527420768970118168848723975293190194207494711842310775472403544,
  138099349784825509107067574358065429087929143115805673384864815214494973145849797954568882160269399250592843287878514869955027383972379999141645080923842876718963684928713514860876794841165474270167068554353886301092372568280169445889151601119325381333916636643132993961150066472096405725032150857360994146978902,
  186150216951838757458692443779582154423334861659696873120861615219387147942517507120999784475814953099228948924288661996835659543656543270,
  106733816236323434654755353967119212315455984297147119492431910891089633896345413881799684980341450348549196431261162763549846743020474372424877152359474367929880190484815908311387860923037422513802279763227437781681406251436681808226610981955,
  106733816236323434654755353967119212315455984297147119492431910891089633896345413881799684980341450348549196431261162763549846743020474372424877152359474367929880190484815908311387860923037422513756663588951092565958985715106224201795218256963,
  316020438954713599054643017085487375025568873117156157120430930962,
  105357289104537009892193954627930322128791418130017628412746843154,
  434959831041339294674909709392060612893215756
]
def zc5Chunk : Fin 32 → List Nat
  | ⟨0, _⟩ => zc5Chunk_0
  | ⟨1, _⟩ => zc5Chunk_1
  | ⟨2, _⟩ => zc5Chunk_2
  | ⟨3, _⟩ => zc5Chunk_3
  | ⟨4, _⟩ => zc5Chunk_4
  | ⟨5, _⟩ => zc5Chunk_5
  | ⟨6, _⟩ => zc5Chunk_6
  | ⟨7, _⟩ => zc5Chunk_7
  | ⟨8, _⟩ => zc5Chunk_8
  | ⟨9, _⟩ => zc5Chunk_9
  | ⟨10, _⟩ => zc5Chunk_10
  | ⟨11, _⟩ => zc5Chunk_11
  | ⟨12, _⟩ => zc5Chunk_12
  | ⟨13, _⟩ => zc5Chunk_13
  | ⟨14, _⟩ => zc5Chunk_14
  | ⟨15, _⟩ => zc5Chunk_15
  | ⟨16, _⟩ => zc5Chunk_16
  | ⟨17, _⟩ => zc5Chunk_17
  | ⟨18, _⟩ => zc5Chunk_18
  | ⟨19, _⟩ => zc5Chunk_19
  | ⟨20, _⟩ => zc5Chunk_20
  | ⟨21, _⟩ => zc5Chunk_21
  | ⟨22, _⟩ => zc5Chunk_22
  | ⟨23, _⟩ => zc5Chunk_23
  | ⟨24, _⟩ => zc5Chunk_24
  | ⟨25, _⟩ => zc5Chunk_25
  | ⟨26, _⟩ => zc5Chunk_26
  | ⟨27, _⟩ => zc5Chunk_27
  | ⟨28, _⟩ => zc5Chunk_28
  | ⟨29, _⟩ => zc5Chunk_29
  | ⟨30, _⟩ => zc5Chunk_30
  | ⟨31, _⟩ => zc5Chunk_31
  | ⟨_ + 32, h⟩ => by omega
def W_ZC5_828 (w : Word) : Prop := ∃ (c : Fin 32) (v : Nat), v ∈ zc5Chunk c ∧ w = decWord (unpack72Word v)
def B_ZC5_828 (w : Word) : Prop := ∃ (c : Fin 32) (v : Nat), v ∈ zc5Chunk c ∧ w = invWord (decWord (unpack72Word v))

def zc5Word828Nat : Nat := 97510660820503949477297444139190187068279834256737242215602960443497714338746038343989994890020311907054335756056667330337836505084199549082192750016048865619287974701967868130356271513380332747857387629386229198532725352872162654429829808445672773973856648430691003278418641822581099480140586493049071968832892014078648686745320074121443767933191005648926391320162510148413116505462385156605843465643899605915998125949605132280018130562614377416641847899978840670199064937747137478047354174396075656169979793284648196848934350563170680193499686733831783171428820132481486153315631238034535372725613239345358070085629725747241430615920912701111872496950369449725910679847590944494831327634869646993976488882183377275379544034414353431585025217588046076841077530424054752934749205382183056700028928729371762857717494728703297567078901946989036006863988297007426314902452222680036134805676404410885857795215871092458182019314526194946
def zc5Word828 : Word := decWord (unpack72Word zc5Word828Nat)
def W_ZC5_829 (w : Word) : Prop := W_ZC5_828 w ∨ w = zc5Word828
def B_ZC5_829 (w : Word) : Prop := B_ZC5_828 w ∨ w = invWord zc5Word828

theorem ZC5_828_inv_iff (w : Word) : B_ZC5_828 w ↔ W_ZC5_828 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, v, hm, rfl⟩
  · rintro ⟨c, v, hm, hw⟩; exact ⟨c, v, hm, by rw [← hw, invWord_invWord]⟩

theorem ZC5_829_inv_iff (w : Word) : B_ZC5_829 w ↔ W_ZC5_829 (invWord w) := by
  constructor
  · rintro (hb | heq)
    · exact Or.inl ((ZC5_828_inv_iff w).mp hb)
    · rw [heq, invWord_invWord]; exact Or.inr rfl
  · rintro (hw | hinv)
    · exact Or.inl ((ZC5_828_inv_iff w).mpr hw)
    · exact Or.inr (by rw [← invWord_invWord w, hinv])

def zc5K5U : Fin 5 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 38, .neg 26, .neg 31, .neg 35, .pos 1, .pos 31, .pos 26, .neg 34, .neg 40, .pos 1, .pos 34, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 37, .neg 47, .pos 1, .pos 37, .pos 30, .neg 26, .neg 1, .pos 31, .pos 26, .neg 34, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 53, .neg 26, .neg 31, .neg 35, .neg 39, .neg 42, .pos 1, .pos 39, .pos 35, .pos 31, .pos 26, .neg 45, .neg 60, .pos 1, .pos 45, .neg 26, .neg 31, .neg 35, .neg 39, .pos 1, .pos 35, .pos 31, .pos 26, .neg 38, .neg 51, .neg 75, .neg 81, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 38, .neg 26, .neg 31, .neg 35, .pos 1, .pos 31, .pos 26, .neg 34, .neg 40, .pos 1, .pos 34, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 37, .neg 109, .pos 1, .pos 37, .pos 30, .neg 26, .neg 1, .pos 31, .pos 26, .neg 34, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 34, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 37, .pos 1, .pos 30, .neg 26, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 42, .pos 39, .pos 35, .pos 31, .pos 26, .neg 53, .neg 61, .neg 85, .neg 92, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 53, .neg 26, .neg 31, .neg 35, .neg 39, .neg 42, .pos 1, .pos 39, .pos 35, .pos 31, .pos 26, .neg 45, .neg 60, .pos 1, .pos 45, .neg 26, .neg 31, .neg 35, .neg 39, .pos 1, .pos 35, .pos 31, .pos 26, .neg 38, .neg 51, .neg 126, .neg 136, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 38, .neg 26, .neg 31, .neg 35, .pos 1, .pos 31, .pos 26, .neg 34, .neg 40, .pos 1, .pos 34, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 37, .neg 193, .pos 1, .pos 37, .pos 30, .neg 26, .neg 1, .pos 31, .pos 26, .neg 34, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 45, .neg 26, .neg 31, .neg 35, .neg 39, .pos 1, .pos 35, .pos 31, .pos 26, .neg 38, .neg 51, .pos 1, .pos 38, .neg 26, .neg 31, .neg 35, .pos 1, .pos 31, .pos 26, .neg 34, .neg 40, .neg 66, .neg 73, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 34, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 37, .pos 1, .pos 30, .neg 26, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 42, .pos 39, .pos 35, .pos 31, .pos 26, .neg 53, .neg 61, .neg 85, .neg 107, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 53, .neg 26, .neg 31, .neg 35, .neg 39, .neg 42, .pos 1, .pos 39, .pos 35, .pos 31, .pos 26, .neg 45, .neg 60, .pos 1, .pos 45, .neg 26, .neg 31, .neg 35, .neg 39, .pos 1, .pos 35, .pos 31, .pos 26, .neg 38, .neg 51, .neg 150, .neg 166, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 38, .neg 26, .neg 31, .neg 35, .pos 1, .pos 31, .pos 26, .neg 34, .neg 40, .pos 1, .pos 34, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 37, .neg 224, .pos 1, .pos 37, .pos 30, .neg 26, .neg 1, .pos 31, .pos 26, .neg 34, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨_ + 5, h⟩ => by omega
def zc5K5V : Fin 5 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 73, .pos 66, .pos 40, .pos 34, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 38, .neg 1, .pos 51, .pos 38, .neg 26, .neg 31, .neg 35, .neg 1, .pos 39, .pos 35, .pos 31, .pos 26, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 175, .pos 160, .pos 40, .pos 34, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 38, .neg 1, .pos 51, .pos 38, .neg 26, .neg 31, .neg 35, .neg 1, .pos 39, .pos 35, .pos 31, .pos 26, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 113, .pos 76, .pos 60, .pos 45, .neg 26, .neg 31, .neg 35, .neg 39, .neg 1, .pos 42, .pos 39, .pos 35, .pos 31, .pos 26, .neg 53, .neg 1, .pos 61, .pos 53, .neg 54, .neg 68, .neg 1, .pos 97, .pos 68, .pos 54, .neg 53, .neg 61, .neg 1, .pos 85, .pos 61, .pos 53, .neg 26, .neg 31, .neg 35, .neg 39, .neg 42, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 26, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 191, .pos 177, .pos 40, .pos 34, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 38, .neg 1, .pos 51, .pos 38, .neg 26, .neg 31, .neg 35, .neg 1, .pos 39, .pos 35, .pos 31, .pos 26, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 124, .pos 76, .pos 60, .pos 45, .neg 26, .neg 31, .neg 35, .neg 39, .neg 1, .pos 42, .pos 39, .pos 35, .pos 31, .pos 26, .neg 53, .neg 1, .pos 61, .pos 53, .neg 54, .neg 68, .neg 1, .pos 105, .pos 68, .pos 54, .neg 53, .neg 61, .neg 1, .pos 85, .pos 61, .pos 53, .neg 26, .neg 31, .neg 35, .neg 39, .neg 42, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 26, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 55, .pos 47, .pos 37, .pos 30, .neg 26, .neg 1, .pos 31, .pos 26, .neg 34, .neg 1, .pos 40, .pos 34, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 38, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 5, h⟩ => by omega

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private def checkZc5Packed (v : Nat) : Bool := checkJointNfa4Killed m4_7 zc5Nfa4EntryNat v
private theorem zc5Chunk_0_ok : zc5Chunk_0.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_1_ok : zc5Chunk_1.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_2_ok : zc5Chunk_2.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_3_ok : zc5Chunk_3.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_4_ok : zc5Chunk_4.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_5_ok : zc5Chunk_5.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_6_ok : zc5Chunk_6.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_7_ok : zc5Chunk_7.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_8_ok : zc5Chunk_8.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_9_ok : zc5Chunk_9.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_10_ok : zc5Chunk_10.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_11_ok : zc5Chunk_11.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_12_ok : zc5Chunk_12.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_13_ok : zc5Chunk_13.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_14_ok : zc5Chunk_14.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_15_ok : zc5Chunk_15.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_16_ok : zc5Chunk_16.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_17_ok : zc5Chunk_17.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_18_ok : zc5Chunk_18.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_19_ok : zc5Chunk_19.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_20_ok : zc5Chunk_20.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_21_ok : zc5Chunk_21.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_22_ok : zc5Chunk_22.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_23_ok : zc5Chunk_23.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_24_ok : zc5Chunk_24.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_25_ok : zc5Chunk_25.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_26_ok : zc5Chunk_26.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_27_ok : zc5Chunk_27.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_28_ok : zc5Chunk_28.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_29_ok : zc5Chunk_29.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_30_ok : zc5Chunk_30.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_31_ok : zc5Chunk_31.all checkZc5Packed = true := Eq.refl true
private theorem zc5Chunk_all_ok : ∀ c : Fin 32, (zc5Chunk c).all checkZc5Packed = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact zc5Chunk_0_ok
    | 1, _ => exact zc5Chunk_1_ok
    | 2, _ => exact zc5Chunk_2_ok
    | 3, _ => exact zc5Chunk_3_ok
    | 4, _ => exact zc5Chunk_4_ok
    | 5, _ => exact zc5Chunk_5_ok
    | 6, _ => exact zc5Chunk_6_ok
    | 7, _ => exact zc5Chunk_7_ok
    | 8, _ => exact zc5Chunk_8_ok
    | 9, _ => exact zc5Chunk_9_ok
    | 10, _ => exact zc5Chunk_10_ok
    | 11, _ => exact zc5Chunk_11_ok
    | 12, _ => exact zc5Chunk_12_ok
    | 13, _ => exact zc5Chunk_13_ok
    | 14, _ => exact zc5Chunk_14_ok
    | 15, _ => exact zc5Chunk_15_ok
    | 16, _ => exact zc5Chunk_16_ok
    | 17, _ => exact zc5Chunk_17_ok
    | 18, _ => exact zc5Chunk_18_ok
    | 19, _ => exact zc5Chunk_19_ok
    | 20, _ => exact zc5Chunk_20_ok
    | 21, _ => exact zc5Chunk_21_ok
    | 22, _ => exact zc5Chunk_22_ok
    | 23, _ => exact zc5Chunk_23_ok
    | 24, _ => exact zc5Chunk_24_ok
    | 25, _ => exact zc5Chunk_25_ok
    | 26, _ => exact zc5Chunk_26_ok
    | 27, _ => exact zc5Chunk_27_ok
    | 28, _ => exact zc5Chunk_28_ok
    | 29, _ => exact zc5Chunk_29_ok
    | 30, _ => exact zc5Chunk_30_ok
    | 31, _ => exact zc5Chunk_31_ok
    | _ + 32, h => omega
private theorem zc5Word828_pd_ok : checkPdNatWord (unpack72Word zc5Word828Nat) = true := Eq.refl true

private theorem zc5K4_W_in_828 : ∀ i : Fin 4, W_ZC5_828 (zc5K5U ⟨i.val, by omega⟩ ++ zc5K5V ⟨i.val, by omega⟩)
  | ⟨0, _⟩ => ⟨⟨16, by decide⟩, zc5Chunk_16[26]'(by decide), List.getElem_mem (l := zc5Chunk_16) (n := 26) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, zc5Chunk_2[19]'(by decide), List.getElem_mem (l := zc5Chunk_2) (n := 19) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨11, by decide⟩, zc5Chunk_11[5]'(by decide), List.getElem_mem (l := zc5Chunk_11) (n := 5) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨31, by decide⟩, zc5Chunk_31[0]'(by decide), List.getElem_mem (l := zc5Chunk_31) (n := 0) (by decide), by rfl⟩
  | ⟨_ + 4, h⟩ => by omega
private theorem zc5K4_B_in_828 : ∀ i j : Fin 4, i.val < j.val → B_ZC5_828 (zc5K5U ⟨i.val, by omega⟩ ++ zc5K5V ⟨j.val, by omega⟩) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨16, by decide⟩, zc5Chunk_16[26]'(by decide), List.getElem_mem (l := zc5Chunk_16) (n := 26) (by decide), by rfl⟩
  · exact ⟨⟨29, by decide⟩, zc5Chunk_29[21]'(by decide), List.getElem_mem (l := zc5Chunk_29) (n := 21) (by decide), by rfl⟩
  · exact ⟨⟨24, by decide⟩, zc5Chunk_24[8]'(by decide), List.getElem_mem (l := zc5Chunk_24) (n := 8) (by decide), by rfl⟩
  · exact ⟨⟨24, by decide⟩, zc5Chunk_24[11]'(by decide), List.getElem_mem (l := zc5Chunk_24) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨6, by decide⟩, zc5Chunk_6[4]'(by decide), List.getElem_mem (l := zc5Chunk_6) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨6, by decide⟩, zc5Chunk_6[2]'(by decide), List.getElem_mem (l := zc5Chunk_6) (n := 2) (by decide), by rfl⟩
private theorem zc5K5_W_in_829 : ∀ i : Fin 5, W_ZC5_829 (zc5K5U i ++ zc5K5V i)
  | ⟨0, _⟩ => Or.inl (⟨⟨16, by decide⟩, zc5Chunk_16[26]'(by decide), List.getElem_mem (l := zc5Chunk_16) (n := 26) (by decide), by rfl⟩)
  | ⟨1, _⟩ => Or.inl (⟨⟨2, by decide⟩, zc5Chunk_2[19]'(by decide), List.getElem_mem (l := zc5Chunk_2) (n := 19) (by decide), by rfl⟩)
  | ⟨2, _⟩ => Or.inl (⟨⟨11, by decide⟩, zc5Chunk_11[5]'(by decide), List.getElem_mem (l := zc5Chunk_11) (n := 5) (by decide), by rfl⟩)
  | ⟨3, _⟩ => Or.inl (⟨⟨31, by decide⟩, zc5Chunk_31[0]'(by decide), List.getElem_mem (l := zc5Chunk_31) (n := 0) (by decide), by rfl⟩)
  | ⟨4, _⟩ => Or.inr (by rfl)
  | ⟨_ + 5, h⟩ => by omega
private theorem zc5K5_B_in_829 : ∀ i j : Fin 5, i.val < j.val → B_ZC5_829 (zc5K5U i ++ zc5K5V j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (⟨⟨16, by decide⟩, zc5Chunk_16[26]'(by decide), List.getElem_mem (l := zc5Chunk_16) (n := 26) (by decide), by rfl⟩)
  · exact Or.inl (⟨⟨29, by decide⟩, zc5Chunk_29[21]'(by decide), List.getElem_mem (l := zc5Chunk_29) (n := 21) (by decide), by rfl⟩)
  · exact Or.inl (⟨⟨24, by decide⟩, zc5Chunk_24[8]'(by decide), List.getElem_mem (l := zc5Chunk_24) (n := 8) (by decide), by rfl⟩)
  · exact Or.inl (⟨⟨20, by decide⟩, zc5Chunk_20[15]'(by decide), List.getElem_mem (l := zc5Chunk_20) (n := 15) (by decide), by rfl⟩)
  · exact Or.inl (⟨⟨24, by decide⟩, zc5Chunk_24[11]'(by decide), List.getElem_mem (l := zc5Chunk_24) (n := 11) (by decide), by rfl⟩)
  · exact Or.inl (⟨⟨6, by decide⟩, zc5Chunk_6[4]'(by decide), List.getElem_mem (l := zc5Chunk_6) (n := 4) (by decide), by rfl⟩)
  · exact Or.inl (⟨⟨21, by decide⟩, zc5Chunk_21[10]'(by decide), List.getElem_mem (l := zc5Chunk_21) (n := 10) (by decide), by rfl⟩)
  · exact Or.inl (⟨⟨6, by decide⟩, zc5Chunk_6[2]'(by decide), List.getElem_mem (l := zc5Chunk_6) (n := 2) (by decide), by rfl⟩)
  · exact Or.inl (⟨⟨29, by decide⟩, zc5Chunk_29[7]'(by decide), List.getElem_mem (l := zc5Chunk_29) (n := 7) (by decide), by rfl⟩)
  · exact Or.inl (⟨⟨6, by decide⟩, zc5Chunk_6[5]'(by decide), List.getElem_mem (l := zc5Chunk_6) (n := 5) (by decide), by rfl⟩)
end

theorem zc5NFA4_828_certifies : NFAPromiseCertifies zc5NFA4_828 W_ZC5_828 B_ZC5_828 := by
  constructor
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_7 zc5Nfa4EntryNat zc5Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (zc5Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_7 zc5Nfa4OpNat (unpack72Word v) hpd.1).mp hc.2.1
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_7 zc5Nfa4EntryNat zc5Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (zc5Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_7 (fun k => (zc5Nfa4EntryNat k).nfaOp) (invWordNat (unpack72Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

theorem zc5_828_pd_sound :
    (∀ w, W_ZC5_828 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ZC5_828 w → ValidWord w ∧ ¬ inPd w) := by
  constructor
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_7 zc5Nfa4EntryNat zc5Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (zc5Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_7 zc5Nfa4EntryNat zc5Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (zc5Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

theorem zc5_829_pd_sound :
    (∀ w, W_ZC5_829 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ZC5_829 w → ValidWord w ∧ ¬ inPd w) := by
  have h828 := zc5_828_pd_sound
  have hpd := pd_of_checkPdNatWord zc5Word828_pd_ok
  constructor
  · rintro w (hw | heq)
    · exact h828.1 w hw
    · rw [heq]; exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w (hb | heq)
    · exact h828.2 w hb
    · rw [heq]; exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` PILLAR 3A (`ZeroC_k5_d6_e1` at `W = 828`, `1,656` unfiltered words):
    Sub-`K_4` lower bound + certified `NFA4` prove EXACT `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`! -/
theorem theorem_Pillar3_ZeroC5D6E1_W828_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utZeroC5D6E1.isClosed 0 = true ∧
    utZeroC5D6E1.astSize = 41 ∧
    (∀ w, B_ZC5_828 w ↔ W_ZC5_828 (invWord w)) ∧
    (∀ w, W_ZC5_828 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ZC5_828 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_ZC5_828 B_ZC5_828) ∧
    SignedPromiseCertifies (nfaToNonNeg K zc5NFA4_828).rep W_ZC5_828 B_ZC5_828 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_ZC5_828 B_ZC5_828) ∧
    NonNegPromiseCertifies (nfaToNonNeg K zc5NFA4_828) W_ZC5_828 B_ZC5_828 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_ZC5_828 B_ZC5_828) ∧
    NFAPromiseCertifies zc5NFA4_828 W_ZC5_828 B_ZC5_828 := by
  have hpd := zc5_828_pd_sound
  have hk4 := theorem_triangular_Km_rank_ge_m K 4 W_ZC5_828 B_ZC5_828
    (fun i => zc5K5U ⟨i.val, by omega⟩) (fun i => zc5K5V ⟨i.val, by omega⟩) zc5K4_W_in_828 zc5K4_B_in_828
  have hnn := theorem_nfa_compiles_to_nonneg K zc5NFA4_828 W_ZC5_828 B_ZC5_828 zc5NFA4_828_certifies
  exact ⟨utZeroC5D6E1_isClosed, utZeroC5D6E1_astSize, ZC5_828_inv_iff, hpd.1, hpd.2,
    hk4.1, hnn, fun r hr nn hc => hk4.1 r hr nn.rep hc, hnn,
    fun r hr A hA => hk4.1 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W_ZC5_828 B_ZC5_828 hA),
    zc5NFA4_828_certifies⟩

/-- `[机证]` PILLAR 3B (`ZeroC_k5_d6_e1` at `W = 829`, `1,658` unfiltered words, +1 single word `zc5Word828`):
    Upper-triangular `K_5` clique `(0, 39, 653, 1875, 2111)` proves `5 <= r_K` over EVERY `[FieldK K]`! -/
theorem theorem_Pillar3_ZeroC5D6E1_W829_K5_forces_rK_ge_5_every_field (K : Type) [FieldK K] :
    utZeroC5D6E1.isClosed 0 = true ∧
    utZeroC5D6E1.astSize = 41 ∧
    (∀ w, B_ZC5_829 w ↔ W_ZC5_829 (invWord w)) ∧
    (∀ w, W_ZC5_829 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ZC5_829 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 5, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_ZC5_829 B_ZC5_829) := by
  have hpd := zc5_829_pd_sound
  have hk5 := theorem_triangular_Km_rank_ge_m K 5 W_ZC5_829 B_ZC5_829 zc5K5U zc5K5V zc5K5_W_in_829 zc5K5_B_in_829
  exact ⟨utZeroC5D6E1_isClosed, utZeroC5D6E1_astSize, ZC5_829_inv_iff, hpd.1, hpd.2, hk5.1⟩

/-- `[机证]` PILLAR 3 CROWN JEWEL — FIRST PURE-KERNEL MACHINE-CERTIFIED SINGLE-WORD `4 -> 5` RANK CLIFF:
    On closed UTLC term `utZeroC5D6E1` (`34`c / `41` AST), over EVERY `[OrderedFieldK K]`:
    - At `W = 828` (`1,656` unfiltered words): EXACT `4 = r_K = r_+ = r_NFA`.
    - Adjoining the SINGLE positive word `zc5Word828` (and its inverse, `W = 829`, `1,658` words)
      triggers the upper-triangular `K_5` clique `(0, 39, 653, 1875, 2111)`, forcing
      `5 <= r_K <= r_+ <= r_NFA` (EVERY 4-state linear rep, nonnegative rep, and NFA4 is impossible)! -/
theorem theorem_Pillar3_ZeroC5D6E1_SingleWord_4_to_5_RankCliff (K : Type) [OrderedFieldK K] :
    utZeroC5D6E1.isClosed 0 = true ∧
    utZeroC5D6E1.astSize = 41 ∧
    (∀ w, W_ZC5_829 w ↔ W_ZC5_828 w ∨ w = zc5Word828) ∧
    (∀ w, B_ZC5_829 w ↔ B_ZC5_828 w ∨ w = invWord zc5Word828) ∧
    (∀ w, W_ZC5_829 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ZC5_829 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_ZC5_828 B_ZC5_828) ∧
    NFAPromiseCertifies zc5NFA4_828 W_ZC5_828 B_ZC5_828 ∧
    (∀ r < 5, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_ZC5_829 B_ZC5_829) ∧
    (∀ r < 5, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_ZC5_829 B_ZC5_829) ∧
    (∀ r < 5, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_ZC5_829 B_ZC5_829) := by
  have h828 := theorem_Pillar3_ZeroC5D6E1_W828_exact_rK_rplus_rNFA_4 K
  have h829 := theorem_Pillar3_ZeroC5D6E1_W829_K5_forces_rK_ge_5_every_field K
  have h5 := h829.2.2.2.2.2
  exact ⟨h828.1, h828.2.1, fun _ => Iff.rfl, fun _ => Iff.rfl,
    h829.2.2.2.1, h829.2.2.2.2.1, h828.2.2.2.2.2.1, h828.2.2.2.2.2.2.2.2.2.2,
    h5, fun r hr nn hc => h5 r hr nn.rep hc,
    fun r hr A hA => h5 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W_ZC5_829 B_ZC5_829 hA)⟩

end Track65EZeroC5K5Cliff
