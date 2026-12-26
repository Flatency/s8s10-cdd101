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

namespace Track65EAtlas24SideB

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
-- SECTION 8: 24TH ATLAS FAMILY `Asym_R4L7_zc4e1_zc6e4(7817)` (`67`c / `81` AST, `3,280` WORDS)
--   FIRST ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   DIRECT INSTANTIATION OF `theorem_universal_dormant_vs_active_em_dichotomy` AT `m = 4`!
-- ============================================================================

def utZc4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))
def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utRightChain4 (idx : Nat) : UTerm := .app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx)))
def utLeftChain7 (idx : Nat) : UTerm := .app (.app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)

/-- `67`-cell / `81`-AST zero-Church closed UTLC term `utAsymR4L7Zc4E1Zc6E4` (mirror of Atlas #23). -/
def utAsymR4L7Zc4E1Zc6E4 : UTerm :=
  .app (.lam (.app (.lam (.app (utRightChain4 1) (utLeftChain7 0))) utZc6E4Body)) utZc4E1Body

theorem utAsymR4L7Zc4E1Zc6E4_isClosed : utAsymR4L7Zc4E1Zc6E4.isClosed 0 = true := rfl
theorem utAsymR4L7Zc4E1Zc6E4_astSize : utAsymR4L7Zc4E1Zc6E4.astSize = 81 := rfl

private def a24_d8 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_d64 : T64 Nfa4Entry := T64.mk a24_d8 a24_d8 a24_d8 a24_d8 a24_d8 a24_d8 a24_d8 a24_d8
private def a24_d512 : T512 Nfa4Entry := T512.mk a24_d64 a24_d64 a24_d64 a24_d64 a24_d64 a24_d64 a24_d64 a24_d64
private def a24_8_0_0_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_8_0_0_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_14 m4_3 m4_4), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_0_0_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_0_0_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_0_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_0_0_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_0_0 : T64 Nfa4Entry := T64.mk a24_d8 a24_8_0_0_1 a24_8_0_0_2 a24_8_0_0_3 a24_8_0_0_4 a24_8_0_0_5 a24_8_0_0_4 a24_8_0_0_7
private def a24_8_0_1_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_0_1_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_6 m4_13 m4_1 m4_0), false⟩ ⟨.id, false⟩ ⟨.full, false⟩
private def a24_8_0_1_3 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_1_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, false⟩ ⟨(.mat m4_9 m4_10 m4_3 m4_14), false⟩ ⟨.full, true⟩
private def a24_64_0_1 : T64 Nfa4Entry := T64.mk a24_8_0_1_0 a24_8_0_0_7 a24_8_0_1_2 a24_8_0_1_3 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_1_6 a24_8_0_0_7
private def a24_8_0_2_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_14 m4_9 m4_1 m4_12), false⟩ ⟨(.mat m4_4 m4_1 m4_11 m4_6), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_0_2_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_8_0_2_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_2_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_8_0_2_4 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_13 m4_8 m4_10), false⟩
private def a24_8_0_2_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_7 m4_6 m4_4), false⟩ ⟨(.mat m4_3 m4_9 m4_9 m4_1), false⟩ ⟨(.mat m4_2 m4_4 m4_10 m4_0), false⟩ ⟨(.mat m4_11 m4_2 m4_12 m4_2), false⟩ ⟨(.mat m4_1 m4_11 m4_5 m4_1), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_8_0_2_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_9 m4_4 m4_2 m4_9), false⟩ ⟨(.mat m4_1 m4_4 m4_10 m4_1), false⟩ ⟨.id, false⟩
private def a24_8_0_2_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_3 m4_3 m4_12 m4_9), false⟩
private def a24_64_0_2 : T64 Nfa4Entry := T64.mk a24_8_0_2_0 a24_8_0_2_1 a24_8_0_2_2 a24_8_0_2_3 a24_8_0_2_4 a24_8_0_2_5 a24_8_0_2_6 a24_8_0_2_7
private def a24_8_0_3_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_8 m4_4 m4_1), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_8_0_3_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_11 m4_13 m4_10 m4_1), false⟩ ⟨(.mat m4_6 m4_4 m4_8 m4_1), false⟩ ⟨.full, true⟩
private def a24_8_0_3_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_0_3_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_13 m4_2 m4_2 m4_0), false⟩ ⟨(.mat m4_1 m4_6 m4_8 m4_5), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_8_0_3_4 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_8_0_3_5 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_4 m4_8 m4_0 m4_15), false⟩ ⟨(.mat m4_8 m4_2 m4_5 m4_2), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_0_3_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_8_0_3_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_64_0_3 : T64 Nfa4Entry := T64.mk a24_8_0_3_0 a24_8_0_3_1 a24_8_0_3_2 a24_8_0_3_3 a24_8_0_3_4 a24_8_0_3_5 a24_8_0_3_6 a24_8_0_3_7
private def a24_8_0_4_0 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_8_0_4_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_8_0_4_3 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_0_4_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_64_0_4 : T64 Nfa4Entry := T64.mk a24_8_0_4_0 a24_8_0_3_7 a24_8_0_4_2 a24_8_0_4_3 a24_8_0_4_4 a24_8_0_3_4 a24_d8 a24_d8
private def a24_8_0_5_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_5_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_8_0_5_4 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_8_0_5_5 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨(.mat m4_15 m4_15 m4_7 m4_10), false⟩ ⟨(.mat m4_6 m4_4 m4_7 m4_15), false⟩ ⟨(.mat m4_0 m4_4 m4_10 m4_4), false⟩ ⟨(.mat m4_6 m4_15 m4_3 m4_3), false⟩ ⟨(.mat m4_11 m4_3 m4_11 m4_11), false⟩ ⟨(.mat m4_0 m4_14 m4_0 m4_0), false⟩ ⟨(.mat m4_5 m4_0 m4_1 m4_12), false⟩
private def a24_8_0_5_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_13 m4_15 m4_7 m4_13), false⟩ ⟨(.mat m4_6 m4_7 m4_11 m4_10), false⟩ ⟨(.mat m4_15 m4_15 m4_0 m4_0), false⟩ ⟨(.mat m4_3 m4_12 m4_13 m4_1), false⟩ ⟨(.mat m4_15 m4_15 m4_6 m4_9), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_5_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_5 m4_15 m4_1), false⟩ ⟨(.mat m4_6 m4_6 m4_11 m4_7), false⟩ ⟨(.mat m4_6 m4_7 m4_11 m4_7), false⟩ ⟨(.mat m4_7 m4_9 m4_7 m4_6), false⟩ ⟨.full, true⟩
private def a24_64_0_5 : T64 Nfa4Entry := T64.mk a24_8_0_4_3 a24_8_0_5_1 a24_8_0_5_2 a24_d8 a24_8_0_5_4 a24_8_0_5_5 a24_8_0_5_6 a24_8_0_5_7
private def a24_8_0_6_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_11 m4_0 m4_15 m4_3), false⟩ ⟨.full, true⟩
private def a24_8_0_6_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_0 m4_8 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_6_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_6 m4_6 m4_11 m4_5), false⟩ ⟨(.mat m4_7 m4_12 m4_9 m4_7), false⟩ ⟨(.mat m4_14 m4_13 m4_3 m4_7), false⟩ ⟨(.mat m4_9 m4_11 m4_13 m4_1), false⟩ ⟨(.mat m4_5 m4_11 m4_9 m4_12), false⟩ ⟨(.mat m4_12 m4_13 m4_15 m4_6), false⟩ ⟨(.mat m4_2 m4_5 m4_10 m4_11), false⟩
private def a24_8_0_6_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_3 m4_13 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_6_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_10 m4_9 m4_11 m4_11), false⟩ ⟨(.mat m4_0 m4_1 m4_11 m4_9), false⟩ ⟨(.mat m4_14 m4_14 m4_14 m4_4), false⟩ ⟨(.mat m4_6 m4_7 m4_11 m4_3), false⟩ ⟨(.mat m4_13 m4_5 m4_10 m4_7), false⟩ ⟨(.mat m4_13 m4_13 m4_1 m4_6), false⟩ ⟨(.mat m4_1 m4_0 m4_8 m4_1), false⟩
private def a24_8_0_6_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_12 m4_13 m4_15 m4_4), false⟩ ⟨(.mat m4_11 m4_9 m4_11 m4_9), false⟩ ⟨(.mat m4_0 m4_14 m4_0 m4_8), false⟩ ⟨(.mat m4_3 m4_3 m4_15 m4_11), false⟩ ⟨(.mat m4_5 m4_4 m4_13 m4_10), false⟩ ⟨(.mat m4_2 m4_8 m4_4 m4_1), false⟩ ⟨(.mat m4_3 m4_13 m4_0 m4_7), false⟩ ⟨(.mat m4_0 m4_8 m4_7 m4_5), false⟩
private def a24_8_0_6_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_3 m4_15 m4_9 m4_6), false⟩ ⟨(.mat m4_0 m4_1 m4_3 m4_0), false⟩ ⟨(.mat m4_0 m4_4 m4_15 m4_0), false⟩ ⟨(.mat m4_15 m4_15 m4_15 m4_3), false⟩ ⟨(.mat m4_0 m4_3 m4_12 m4_0), false⟩ ⟨(.mat m4_9 m4_10 m4_9 m4_3), false⟩ ⟨(.mat m4_12 m4_0 m4_12 m4_9), false⟩ ⟨(.mat m4_11 m4_14 m4_12 m4_12), false⟩
private def a24_8_0_6_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_15 m4_13 m4_13 m4_6), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_3 m4_3 m4_13 m4_9), false⟩ ⟨.full, false⟩ ⟨(.mat m4_9 m4_8 m4_8 m4_8), false⟩ ⟨(.mat m4_8 m4_8 m4_0 m4_6), false⟩ ⟨(.mat m4_14 m4_9 m4_9 m4_10), false⟩
private def a24_64_0_6 : T64 Nfa4Entry := T64.mk a24_8_0_6_0 a24_8_0_6_1 a24_8_0_6_2 a24_8_0_6_3 a24_8_0_6_4 a24_8_0_6_5 a24_8_0_6_6 a24_8_0_6_7
private def a24_8_0_7_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_0 m4_4 m4_1), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_8 m4_6 m4_11 m4_15), false⟩ ⟨(.mat m4_4 m4_8 m4_13 m4_11), false⟩ ⟨(.mat m4_14 m4_13 m4_8 m4_5), false⟩
private def a24_8_0_7_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_7 m4_9 m4_13 m4_3), false⟩ ⟨(.mat m4_7 m4_12 m4_15 m4_7), false⟩ ⟨(.mat m4_7 m4_13 m4_8 m4_3), false⟩ ⟨(.mat m4_5 m4_12 m4_0 m4_4), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_7_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_6 m4_13 m4_2 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_7_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_14 m4_0 m4_10 m4_13), false⟩ ⟨.full, false⟩ ⟨(.mat m4_6 m4_15 m4_1 m4_10), false⟩ ⟨.full, true⟩
private def a24_8_0_7_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_12 m4_12 m4_4 m4_6), false⟩ ⟨(.mat m4_13 m4_13 m4_4 m4_4), false⟩ ⟨(.mat m4_6 m4_12 m4_9 m4_12), false⟩ ⟨(.mat m4_8 m4_13 m4_11 m4_1), false⟩ ⟨(.mat m4_8 m4_15 m4_11 m4_3), false⟩
private def a24_8_0_7_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_3 m4_5 m4_2 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_0_7_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_6 m4_9 m4_9 m4_8), false⟩ ⟨(.mat m4_9 m4_5 m4_2 m4_15), false⟩ ⟨(.mat m4_10 m4_8 m4_9 m4_14), false⟩
private def a24_8_0_7_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_14 m4_5 m4_3 m4_7), false⟩ ⟨(.mat m4_8 m4_14 m4_8 m4_11), false⟩ ⟨(.mat m4_10 m4_13 m4_11 m4_3), false⟩ ⟨(.mat m4_10 m4_7 m4_15 m4_9), false⟩ ⟨(.mat m4_15 m4_13 m4_9 m4_5), false⟩ ⟨(.mat m4_9 m4_8 m4_11 m4_3), false⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_10), false⟩ ⟨(.mat m4_9 m4_11 m4_11 m4_11), false⟩
private def a24_64_0_7 : T64 Nfa4Entry := T64.mk a24_8_0_7_0 a24_8_0_7_1 a24_8_0_7_2 a24_8_0_7_3 a24_8_0_7_4 a24_8_0_7_5 a24_8_0_7_6 a24_8_0_7_7
private def a24_512_0 : T512 Nfa4Entry := T512.mk a24_64_0_0 a24_64_0_1 a24_64_0_2 a24_64_0_3 a24_64_0_4 a24_64_0_5 a24_64_0_6 a24_64_0_7
private def a24_8_1_0_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_3 m4_15 m4_11 m4_4), false⟩ ⟨(.mat m4_0 m4_2 m4_8 m4_3), false⟩ ⟨(.mat m4_6 m4_3 m4_4 m4_5), false⟩ ⟨(.mat m4_2 m4_10 m4_1 m4_2), false⟩ ⟨(.mat m4_7 m4_13 m4_9 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_15 m4_2 m4_12 m4_15), false⟩
private def a24_8_1_0_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_10 m4_12 m4_4), false⟩ ⟨(.mat m4_9 m4_9 m4_9 m4_3), false⟩ ⟨(.mat m4_12 m4_5 m4_15 m4_15), false⟩ ⟨(.mat m4_13 m4_14 m4_3 m4_9), false⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_8), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_0_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_15 m4_13 m4_11 m4_15), false⟩ ⟨(.mat m4_15 m4_1 m4_9 m4_1), false⟩ ⟨(.mat m4_14 m4_9 m4_11 m4_9), false⟩ ⟨(.mat m4_10 m4_15 m4_7 m4_7), false⟩ ⟨(.mat m4_15 m4_6 m4_11 m4_10), false⟩
private def a24_8_1_0_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_14 m4_7 m4_10 m4_6), false⟩ ⟨(.mat m4_6 m4_15 m4_11 m4_14), false⟩ ⟨(.mat m4_15 m4_13 m4_12 m4_6), false⟩ ⟨.full, false⟩ ⟨(.mat m4_2 m4_10 m4_10 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_0_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_7 m4_0 m4_15 m4_15), false⟩ ⟨.full, false⟩
private def a24_8_1_0_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_12 m4_13 m4_8 m4_14), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_0_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_12 m4_11 m4_0), false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_13 m4_4 m4_12), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_0_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_6 m4_2 m4_0 m4_3), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_1_0 : T64 Nfa4Entry := T64.mk a24_8_1_0_0 a24_8_1_0_1 a24_8_1_0_2 a24_8_1_0_3 a24_8_1_0_4 a24_8_1_0_5 a24_8_1_0_6 a24_8_1_0_7
private def a24_8_1_1_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_15 m4_15 m4_9 m4_11), false⟩ ⟨(.mat m4_12 m4_15 m4_13 m4_4), false⟩ ⟨(.mat m4_8 m4_14 m4_15 m4_7), false⟩ ⟨(.mat m4_11 m4_9 m4_1 m4_12), false⟩ ⟨(.mat m4_14 m4_13 m4_13 m4_3), false⟩ ⟨(.mat m4_12 m4_13 m4_15 m4_13), false⟩ ⟨.full, true⟩
private def a24_8_1_1_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_14 m4_3 m4_9 m4_3), false⟩ ⟨(.mat m4_14 m4_13 m4_10 m4_15), false⟩ ⟨(.mat m4_15 m4_7 m4_15 m4_14), false⟩
private def a24_8_1_1_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_9 m4_9 m4_10 m4_12), false⟩ ⟨(.mat m4_12 m4_5 m4_11 m4_3), false⟩ ⟨(.mat m4_8 m4_13 m4_8 m4_14), false⟩ ⟨(.mat m4_13 m4_8 m4_13 m4_5), false⟩ ⟨(.mat m4_11 m4_1 m4_11 m4_0), false⟩ ⟨(.mat m4_8 m4_8 m4_11 m4_9), false⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_10), false⟩ ⟨(.mat m4_2 m4_10 m4_15 m4_11), false⟩
private def a24_8_1_1_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_2 m4_4 m4_15 m4_4), false⟩ ⟨(.mat m4_15 m4_14 m4_15 m4_10), false⟩ ⟨(.mat m4_7 m4_14 m4_10 m4_11), false⟩ ⟨(.mat m4_11 m4_11 m4_9 m4_11), false⟩ ⟨(.mat m4_5 m4_9 m4_7 m4_11), false⟩ ⟨(.mat m4_9 m4_13 m4_11 m4_9), false⟩ ⟨(.mat m4_2 m4_9 m4_2 m4_0), false⟩ ⟨(.mat m4_2 m4_1 m4_7 m4_1), false⟩
private def a24_8_1_1_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_14 m4_15 m4_7 m4_3), false⟩ ⟨(.mat m4_9 m4_1 m4_1 m4_13), false⟩ ⟨(.mat m4_0 m4_5 m4_0 m4_5), false⟩ ⟨(.mat m4_0 m4_3 m4_15 m4_15), false⟩ ⟨(.mat m4_13 m4_15 m4_11 m4_15), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_5 m4_5 m4_7 m4_5), false⟩
private def a24_8_1_1_6 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_9 m4_10 m4_0 m4_15), false⟩ ⟨(.mat m4_15 m4_0 m4_8 m4_14), false⟩ ⟨(.mat m4_15 m4_15 m4_1 m4_9), false⟩ ⟨(.mat m4_1 m4_1 m4_12 m4_1), false⟩ ⟨(.mat m4_14 m4_13 m4_15 m4_4), false⟩ ⟨.full, false⟩ ⟨(.mat m4_15 m4_14 m4_15 m4_15), false⟩
private def a24_8_1_1_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_3 m4_8 m4_0), false⟩ ⟨(.mat m4_13 m4_13 m4_14 m4_5), false⟩ ⟨(.mat m4_8 m4_0 m4_0 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_1_1 : T64 Nfa4Entry := T64.mk a24_8_1_1_0 a24_8_0_0_7 a24_8_1_1_2 a24_8_1_1_3 a24_8_1_1_4 a24_8_1_1_5 a24_8_1_1_6 a24_8_1_1_7
private def a24_8_1_2_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_7 m4_5 m4_3 m4_2), false⟩ ⟨(.mat m4_13 m4_14 m4_15 m4_15), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_3 m4_13 m4_13 m4_3), false⟩
private def a24_8_1_2_1 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_1 m4_11 m4_9 m4_10), false⟩ ⟨(.mat m4_2 m4_14 m4_10 m4_15), false⟩ ⟨(.mat m4_15 m4_0 m4_4 m4_5), false⟩ ⟨(.mat m4_10 m4_15 m4_14 m4_15), false⟩ ⟨(.mat m4_10 m4_9 m4_8 m4_3), false⟩ ⟨(.mat m4_8 m4_15 m4_3 m4_5), false⟩ ⟨(.mat m4_6 m4_4 m4_3 m4_14), false⟩
private def a24_8_1_2_2 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_2_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_11 m4_0 m4_15 m4_7), false⟩ ⟨.full, false⟩ ⟨(.mat m4_1 m4_15 m4_1 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_2_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩
private def a24_8_1_2_5 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_12 m4_15 m4_1 m4_0), false⟩ ⟨.full, false⟩ ⟨(.mat m4_9 m4_15 m4_12 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_2_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_6 m4_4 m4_15 m4_13), false⟩ ⟨(.mat m4_9 m4_15 m4_11 m4_9), false⟩ ⟨(.mat m4_14 m4_13 m4_9 m4_15), false⟩ ⟨(.mat m4_2 m4_11 m4_4 m4_7), false⟩ ⟨.full, true⟩
private def a24_64_1_2 : T64 Nfa4Entry := T64.mk a24_8_1_2_0 a24_8_1_2_1 a24_8_1_2_2 a24_8_1_2_3 a24_8_1_2_4 a24_8_1_2_5 a24_8_0_0_7 a24_8_1_2_7
private def a24_8_1_3_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_5 m4_8 m4_10 m4_1), false⟩
private def a24_8_1_3_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_9 m4_12 m4_2 m4_14), false⟩ ⟨(.mat m4_15 m4_15 m4_11 m4_3), false⟩ ⟨(.mat m4_13 m4_5 m4_5 m4_5), false⟩ ⟨(.mat m4_14 m4_15 m4_11 m4_11), false⟩ ⟨(.mat m4_10 m4_5 m4_10 m4_5), false⟩ ⟨(.mat m4_15 m4_13 m4_13 m4_6), false⟩ ⟨(.mat m4_13 m4_5 m4_9 m4_9), false⟩ ⟨(.mat m4_2 m4_1 m4_1 m4_2), false⟩
private def a24_8_1_3_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_15 m4_15 m4_15), false⟩ ⟨(.mat m4_5 m4_1 m4_1 m4_5), false⟩ ⟨(.mat m4_9 m4_13 m4_15 m4_7), false⟩ ⟨(.mat m4_11 m4_7 m4_7 m4_12), false⟩ ⟨(.mat m4_14 m4_12 m4_15 m4_5), false⟩ ⟨(.mat m4_14 m4_11 m4_15 m4_15), false⟩ ⟨(.mat m4_0 m4_7 m4_0 m4_14), false⟩ ⟨.full, true⟩
private def a24_8_1_3_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_1 m4_9 m4_15 m4_9), false⟩ ⟨(.mat m4_14 m4_13 m4_14 m4_6), false⟩ ⟨(.mat m4_14 m4_13 m4_11 m4_3), false⟩ ⟨.full, false⟩ ⟨(.mat m4_13 m4_4 m4_9 m4_12), false⟩ ⟨(.mat m4_0 m4_14 m4_15 m4_5), false⟩ ⟨.full, true⟩
private def a24_8_1_3_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_1 m4_8 m4_10), false⟩ ⟨(.mat m4_0 m4_5 m4_1 m4_0), false⟩ ⟨(.mat m4_14 m4_7 m4_11 m4_15), false⟩
private def a24_8_1_3_6 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_7 m4_10 m4_3 m4_7), false⟩ ⟨(.mat m4_14 m4_15 m4_2 m4_14), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_3_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_10 m4_11 m4_10 m4_1), false⟩ ⟨(.mat m4_5 m4_9 m4_3 m4_15), false⟩
private def a24_64_1_3 : T64 Nfa4Entry := T64.mk a24_8_0_0_7 a24_8_1_3_1 a24_8_1_3_2 a24_8_1_3_3 a24_8_1_3_4 a24_8_1_3_5 a24_8_1_3_6 a24_8_1_3_7
private def a24_8_1_4_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_13 m4_14 m4_0 m4_13), false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_7 m4_13 m4_15 m4_7), false⟩
private def a24_8_1_4_1 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_14 m4_7 m4_9 m4_15), false⟩ ⟨(.mat m4_0 m4_13 m4_1 m4_15), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_4_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_11 m4_0 m4_15 m4_10), false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_7 m4_2 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_4_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_2 m4_8 m4_15 m4_2), false⟩ ⟨.full, false⟩ ⟨(.mat m4_8 m4_10 m4_4 m4_8), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_4_7 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_14 m4_7 m4_9 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_1_4 : T64 Nfa4Entry := T64.mk a24_8_1_4_0 a24_8_1_4_1 a24_8_1_2_4 a24_8_1_4_3 a24_8_1_2_4 a24_8_1_4_5 a24_8_1_2_4 a24_8_1_4_7
private def a24_8_1_5_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_13 m4_11 m4_9), false⟩ ⟨(.mat m4_15 m4_13 m4_11 m4_1), false⟩ ⟨(.mat m4_11 m4_14 m4_15 m4_14), false⟩ ⟨(.mat m4_13 m4_12 m4_15 m4_13), false⟩ ⟨.full, true⟩
private def a24_8_1_5_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_10 m4_9 m4_1 m4_11), false⟩
private def a24_8_1_5_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_14 m4_1 m4_9 m4_7), false⟩ ⟨(.mat m4_6 m4_5 m4_11 m4_6), false⟩ ⟨(.mat m4_12 m4_0 m4_1 m4_5), false⟩ ⟨(.mat m4_15 m4_5 m4_1 m4_15), false⟩ ⟨(.mat m4_15 m4_15 m4_1 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_0 m4_11 m4_11), false⟩
private def a24_8_1_5_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_15 m4_15 m4_15), false⟩ ⟨(.mat m4_11 m4_11 m4_14 m4_11), false⟩ ⟨(.mat m4_6 m4_13 m4_13 m4_14), false⟩ ⟨(.mat m4_12 m4_13 m4_6 m4_2), false⟩ ⟨(.mat m4_6 m4_0 m4_3 m4_0), false⟩ ⟨(.mat m4_1 m4_1 m4_9 m4_1), false⟩ ⟨(.mat m4_2 m4_7 m4_15 m4_12), false⟩ ⟨(.mat m4_15 m4_9 m4_11 m4_11), false⟩
private def a24_8_1_5_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_7 m4_14 m4_14 m4_1), false⟩ ⟨(.mat m4_7 m4_5 m4_11 m4_7), false⟩ ⟨.full, false⟩ ⟨(.mat m4_11 m4_10 m4_10 m4_1), false⟩ ⟨(.mat m4_0 m4_11 m4_2 m4_6), false⟩ ⟨(.mat m4_0 m4_2 m4_4 m4_4), false⟩ ⟨(.mat m4_15 m4_5 m4_0 m4_5), false⟩ ⟨.full, true⟩
private def a24_8_1_5_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_11 m4_11 m4_11 m4_11), false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_15 m4_0 m4_8 m4_15), false⟩ ⟨.full, false⟩ ⟨(.mat m4_1 m4_13 m4_15 m4_0), false⟩ ⟨(.mat m4_11 m4_13 m4_3 m4_11), false⟩
private def a24_8_1_5_7 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_4 m4_13 m4_7 m4_8), false⟩ ⟨(.mat m4_4 m4_15 m4_15 m4_13), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_1_5 : T64 Nfa4Entry := T64.mk a24_8_1_5_0 a24_8_0_0_7 a24_8_1_5_2 a24_8_1_5_3 a24_8_1_5_4 a24_8_1_5_5 a24_8_1_5_6 a24_8_1_5_7
private def a24_8_1_6_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a24_8_1_6_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_9 m4_11 m4_4), false⟩ ⟨(.mat m4_5 m4_11 m4_15 m4_8), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_6_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_5 m4_15 m4_15 m4_14), false⟩ ⟨(.mat m4_8 m4_5 m4_9 m4_14), false⟩ ⟨.full, false⟩
private def a24_8_1_6_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_11 m4_15 m4_4 m4_10), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_6_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_13 m4_13 m4_15 m4_6), false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a24_8_1_6_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_2 m4_11 m4_8 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_1_6 : T64 Nfa4Entry := T64.mk a24_8_1_6_0 a24_8_1_6_1 a24_8_0_0_7 a24_8_1_6_3 a24_8_1_6_4 a24_8_1_6_5 a24_8_1_2_4 a24_8_1_6_7
private def a24_8_1_7_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_8 m4_6 m4_3 m4_4), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_1_7_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_13 m4_4 m4_15 m4_15), false⟩
private def a24_8_1_7_4 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_5 m4_7 m4_8 m4_7), false⟩ ⟨(.mat m4_10 m4_8 m4_8 m4_6), false⟩ ⟨.full, true⟩
private def a24_8_1_7_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_10 m4_11 m4_10 m4_3), false⟩ ⟨(.mat m4_14 m4_14 m4_7 m4_11), false⟩ ⟨(.mat m4_12 m4_5 m4_10 m4_11), false⟩ ⟨(.mat m4_10 m4_12 m4_7 m4_6), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_1_7 : T64 Nfa4Entry := T64.mk a24_8_0_0_7 a24_8_1_7_1 a24_8_0_0_7 a24_8_1_7_3 a24_8_1_7_4 a24_8_0_0_7 a24_8_0_0_7 a24_8_1_7_7
private def a24_512_1 : T512 Nfa4Entry := T512.mk a24_64_1_0 a24_64_1_1 a24_64_1_2 a24_64_1_3 a24_64_1_4 a24_64_1_5 a24_64_1_6 a24_64_1_7
private def a24_8_2_0_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_8 m4_1 m4_10 m4_3), false⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_7), false⟩ ⟨(.mat m4_13 m4_5 m4_15 m4_13), false⟩ ⟨(.mat m4_14 m4_9 m4_6 m4_15), false⟩ ⟨(.mat m4_12 m4_8 m4_9 m4_8), false⟩ ⟨(.mat m4_12 m4_7 m4_10 m4_15), false⟩ ⟨(.mat m4_8 m4_0 m4_9 m4_0), false⟩
private def a24_8_2_0_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_13 m4_12 m4_9 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_12 m4_15 m4_5 m4_14), false⟩ ⟨.full, false⟩ ⟨(.mat m4_14 m4_11 m4_2 m4_13), false⟩
private def a24_8_2_0_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_14 m4_14 m4_6 m4_15), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_14 m4_15 m4_8 m4_3), false⟩
private def a24_8_2_0_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_13 m4_3 m4_5), false⟩ ⟨(.mat m4_4 m4_5 m4_11 m4_3), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_2_0_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_2_0_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_11 m4_9 m4_11 m4_3), false⟩ ⟨(.mat m4_2 m4_15 m4_15 m4_15), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_2_0 : T64 Nfa4Entry := T64.mk a24_8_2_0_0 a24_8_2_0_1 a24_8_2_0_2 a24_8_2_0_3 a24_8_0_0_7 a24_8_2_0_5 a24_8_2_0_6 a24_8_0_0_7
private def a24_8_2_1_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_9 m4_12 m4_0 m4_6), false⟩
private def a24_8_2_1_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_9 m4_7 m4_11 m4_12), false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_13 m4_11 m4_15), false⟩ ⟨(.mat m4_4 m4_8 m4_10 m4_7), false⟩ ⟨(.mat m4_4 m4_5 m4_8 m4_13), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_2_1_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_3 m4_9 m4_11), false⟩
private def a24_8_2_1_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_13 m4_7 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_2_1 : T64 Nfa4Entry := T64.mk a24_8_2_1_0 a24_8_2_1_1 a24_8_0_0_4 a24_8_2_1_3 a24_8_1_2_2 a24_8_1_2_4 a24_8_2_1_6 a24_8_0_0_7
private def a24_8_2_2_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_4 m4_5 m4_11 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_2_2_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_5 m4_4 m4_0 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_2_2_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_9 m4_11 m4_11), false⟩ ⟨(.mat m4_6 m4_13 m4_8 m4_6), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_2_2 : T64 Nfa4Entry := T64.mk a24_8_2_2_0 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_2_2_4 a24_8_0_0_7 a24_8_2_2_6 a24_8_0_0_7
private def a24_8_2_3_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_10 m4_3 m4_0 m4_1), false⟩ ⟨(.mat m4_0 m4_1 m4_1 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_2_3_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_10 m4_1 m4_3 m4_0), false⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_15), false⟩ ⟨(.mat m4_12 m4_2 m4_11 m4_7), false⟩ ⟨(.mat m4_12 m4_10 m4_12 m4_14), false⟩ ⟨(.mat m4_5 m4_15 m4_6 m4_5), false⟩ ⟨(.mat m4_14 m4_5 m4_10 m4_11), false⟩ ⟨(.mat m4_13 m4_13 m4_15 m4_13), false⟩
private def a24_8_2_3_3 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_14 m4_14 m4_10 m4_6), false⟩ ⟨(.mat m4_8 m4_14 m4_0 m4_2), false⟩ ⟨(.mat m4_10 m4_1 m4_3 m4_3), false⟩ ⟨.full, false⟩ ⟨(.mat m4_9 m4_15 m4_7 m4_0), false⟩ ⟨(.mat m4_4 m4_5 m4_10 m4_11), false⟩ ⟨(.mat m4_2 m4_0 m4_8 m4_5), false⟩
private def a24_8_2_3_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_11 m4_6 m4_8 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, false⟩ ⟨(.mat m4_13 m4_4 m4_4 m4_15), false⟩ ⟨.full, false⟩
private def a24_8_2_3_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_15 m4_14 m4_0), false⟩ ⟨(.mat m4_7 m4_13 m4_0 m4_0), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_2_3 : T64 Nfa4Entry := T64.mk a24_8_0_0_7 a24_8_2_3_1 a24_8_2_3_2 a24_8_2_3_3 a24_8_2_3_4 a24_8_2_3_5 a24_8_0_0_7 a24_8_0_0_7
private def a24_8_2_4_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩
private def a24_8_2_4_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_10 m4_11 m4_2), false⟩ ⟨(.mat m4_1 m4_15 m4_7 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_2_4_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_3 m4_13 m4_15 m4_8), false⟩ ⟨.full, false⟩ ⟨(.mat m4_8 m4_13 m4_14 m4_5), false⟩ ⟨(.mat m4_0 m4_11 m4_7 m4_3), false⟩ ⟨(.mat m4_11 m4_7 m4_11 m4_7), false⟩
private def a24_8_2_4_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_5 m4_4 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_64_2_4 : T64 Nfa4Entry := T64.mk a24_8_0_0_7 a24_8_2_4_1 a24_8_1_2_2 a24_8_0_0_7 a24_8_2_4_4 a24_8_0_0_7 a24_8_2_4_6 a24_8_2_4_7
private def a24_8_2_5_0 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩
private def a24_8_2_5_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_9 m4_11 m4_9 m4_9), false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a24_8_2_5_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_9 m4_8 m4_11 m4_13), false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_2 m4_0 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_2_5 : T64 Nfa4Entry := T64.mk a24_8_2_5_0 a24_8_0_0_7 a24_8_2_5_2 a24_8_0_0_7 a24_8_0_0_7 a24_8_2_5_5 a24_8_0_0_7 a24_8_0_2_1
private def a24_8_2_6_0 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_2 m4_3 m4_10 m4_2), false⟩ ⟨.full, false⟩ ⟨(.mat m4_4 m4_15 m4_0 m4_4), false⟩ ⟨.full, true⟩
private def a24_8_2_6_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩
private def a24_8_2_6_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_7 m4_8 m4_11 m4_3), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_2_6 : T64 Nfa4Entry := T64.mk a24_8_2_6_0 a24_8_0_0_7 a24_8_0_0_7 a24_8_2_6_3 a24_8_2_6_4 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7
private def a24_8_2_7_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_13 m4_12 m4_8 m4_6), false⟩ ⟨(.mat m4_8 m4_15 m4_15 m4_13), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_2_7_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_9 m4_15 m4_9 m4_13), false⟩ ⟨(.mat m4_0 m4_13 m4_15 m4_14), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_2_7_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_8 m4_7 m4_5), false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a24_64_2_7 : T64 Nfa4Entry := T64.mk a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_2_7_3 a24_8_2_7_4 a24_8_2_7_5 a24_8_0_0_7 a24_8_0_2_1
private def a24_512_2 : T512 Nfa4Entry := T512.mk a24_64_2_0 a24_64_2_1 a24_64_2_2 a24_64_2_3 a24_64_2_4 a24_64_2_5 a24_64_2_6 a24_64_2_7
private def a24_8_3_0_0 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_11 m4_15 m4_3), false⟩ ⟨(.mat m4_4 m4_15 m4_7 m4_15), false⟩ ⟨.full, true⟩
private def a24_8_3_0_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩
private def a24_8_3_0_4 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_64_3_0 : T64 Nfa4Entry := T64.mk a24_8_3_0_0 a24_8_0_0_7 a24_8_0_0_7 a24_8_3_0_3 a24_8_3_0_4 a24_8_0_0_4 a24_8_0_0_7 a24_8_0_0_7
private def a24_8_3_1_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_8 m4_13 m4_9 m4_3), false⟩
private def a24_8_3_1_1 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_12 m4_13 m4_13 m4_13), false⟩ ⟨(.mat m4_5 m4_15 m4_11 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_64_3_1 : T64 Nfa4Entry := T64.mk a24_8_3_1_0 a24_8_3_1_1 a24_8_0_1_3 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7
private def a24_8_3_2_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_64_3_2 : T64 Nfa4Entry := T64.mk a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_3_2_6 a24_8_0_1_3
private def a24_8_3_3_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_6 m4_15 m4_9 m4_14), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_3_3 : T64 Nfa4Entry := T64.mk a24_8_3_3_0 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7
private def a24_8_3_4_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_4 m4_4 m4_4 m4_15), false⟩
private def a24_8_3_4_1 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_9 m4_9 m4_9 m4_9), false⟩ ⟨(.mat m4_0 m4_15 m4_7 m4_15), false⟩ ⟨(.mat m4_7 m4_13 m4_3 m4_15), false⟩ ⟨.full, false⟩ ⟨(.mat m4_5 m4_14 m4_8 m4_5), false⟩ ⟨(.mat m4_0 m4_9 m4_14 m4_13), false⟩ ⟨.full, true⟩
private def a24_8_3_4_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_3_4_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_12 m4_5 m4_15 m4_7), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_64_3_4 : T64 Nfa4Entry := T64.mk a24_8_3_4_0 a24_8_3_4_1 a24_8_3_4_2 a24_8_3_4_3 a24_8_0_5_4 a24_8_0_1_3 a24_8_0_0_7 a24_8_0_5_1
private def a24_8_3_5_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_8 m4_8 m4_10 m4_11), false⟩ ⟨(.mat m4_4 m4_15 m4_11 m4_15), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_3_5_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_3_5_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_3_5_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_9 m4_11 m4_13 m4_9), false⟩
private def a24_64_3_5 : T64 Nfa4Entry := T64.mk a24_8_0_0_5 a24_8_0_0_5 a24_8_3_5_2 a24_8_0_0_7 a24_8_3_5_4 a24_8_0_2_1 a24_8_3_5_6 a24_8_3_5_7
private def a24_8_3_6_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_11 m4_15 m4_11 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_3_6_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.zero, false⟩
private def a24_8_3_6_4 : T8 Nfa4Entry := T8.mk ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_3_6_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_3_6 : T64 Nfa4Entry := T64.mk a24_8_3_6_0 a24_8_0_5_2 a24_8_0_1_3 a24_8_3_6_3 a24_8_3_6_4 a24_8_0_2_3 a24_8_3_6_6 a24_8_0_0_7
private def a24_64_3_7 : T64 Nfa4Entry := T64.mk a24_8_0_0_7 a24_8_3_2_6 a24_8_0_1_3 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_5 a24_8_0_2_1 a24_8_0_1_3
private def a24_512_3 : T512 Nfa4Entry := T512.mk a24_64_3_0 a24_64_3_1 a24_64_3_2 a24_64_3_3 a24_64_3_4 a24_64_3_5 a24_64_3_6 a24_64_3_7
private def a24_8_4_0_4 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_4_0 : T64 Nfa4Entry := T64.mk a24_8_0_0_7 a24_8_0_0_7 a24_8_0_0_7 a24_8_0_4_4 a24_8_4_0_4 a24_8_0_0_7 a24_8_0_0_5 a24_8_0_0_7
private def a24_8_4_1_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_4_1_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_4 m4_4 m4_4 m4_15), false⟩ ⟨.full, false⟩ ⟨(.mat m4_9 m4_9 m4_9 m4_9), false⟩
private def a24_64_4_1 : T64 Nfa4Entry := T64.mk a24_8_0_0_7 a24_8_0_5_1 a24_8_0_0_7 a24_8_4_1_3 a24_8_0_0_7 a24_8_0_5_1 a24_8_0_2_1 a24_8_4_1_7
private def a24_8_4_2_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_15 m4_15 m4_7), false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩
private def a24_8_4_2_1 : T8 Nfa4Entry := T8.mk ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_4_2_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_64_4_2 : T64 Nfa4Entry := T64.mk a24_8_4_2_0 a24_8_4_2_1 a24_8_4_2_2 a24_8_0_3_4 a24_8_0_4_3 a24_8_0_0_7 a24_8_0_5_1 a24_8_0_5_2
private def a24_8_4_3_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_8_4_3_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_8_4_3_3 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_8_4_3_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩
private def a24_64_4_3 : T64 Nfa4Entry := T64.mk a24_8_3_5_6 a24_8_4_3_1 a24_8_4_3_2 a24_8_4_3_3 a24_8_0_0_7 a24_8_4_3_5 a24_8_0_0_5 a24_8_0_0_7
private def a24_8_4_4_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_64_4_4 : T64 Nfa4Entry := T64.mk a24_8_0_5_1 a24_8_0_0_7 a24_8_0_0_4 a24_8_0_1_0 a24_8_2_6_3 a24_8_4_3_1 a24_8_4_3_2 a24_8_4_4_7
private def a24_64_4_5 : T64 Nfa4Entry := T64.mk a24_8_0_3_6 a24_8_0_3_7 a24_8_3_6_6 a24_8_0_0_7 a24_8_4_3_1 a24_8_3_6_6 a24_8_4_1_3 a24_8_0_0_7
private def a24_64_4_6 : T64 Nfa4Entry := T64.mk a24_8_0_0_4 a24_8_4_1_3 a24_8_0_0_4 a24_8_4_1_3 a24_8_0_0_7 a24_8_0_0_4 a24_8_0_5_1 a24_8_0_0_5
private def a24_64_4_7 : T64 Nfa4Entry := T64.mk a24_8_0_3_6 a24_8_4_3_2 a24_8_0_1_3 a24_8_0_0_7 a24_8_3_2_6 a24_8_0_4_2 a24_8_4_4_7 a24_8_0_0_7
private def a24_512_4 : T512 Nfa4Entry := T512.mk a24_64_4_0 a24_64_4_1 a24_64_4_2 a24_64_4_3 a24_64_4_4 a24_64_4_5 a24_64_4_6 a24_64_4_7
private def a24_8_5_0_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a24_8_5_0_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a24_8_5_0_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a24_64_5_0 : T64 Nfa4Entry := T64.mk a24_8_5_0_0 a24_8_0_4_4 a24_8_5_0_2 a24_8_0_4_3 a24_8_0_2_1 a24_8_4_4_7 a24_8_3_2_6 a24_8_5_0_7
private def a24_8_5_1_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a24_64_5_1 : T64 Nfa4Entry := T64.mk a24_8_0_0_4 a24_8_4_1_3 a24_8_0_3_2 a24_8_5_1_3 a24_8_0_3_4 a24_d8 a24_8_0_4_3 a24_8_0_3_6
private def a24_64_5_2 : T64 Nfa4Entry := T64.mk a24_8_3_5_6 a24_8_4_3_1 a24_8_5_0_7 a24_8_0_3_2 a24_8_0_3_6 a24_8_0_3_7 a24_d8 a24_d8
private def a24_64_5_3 : T64 Nfa4Entry := T64.mk a24_8_0_3_4 a24_8_0_4_3 a24_8_3_2_6 a24_8_0_3_7 a24_d8 a24_8_0_3_7 a24_8_0_5_4 a24_8_0_3_4
private def a24_64_5_4 : T64 Nfa4Entry := T64.mk a24_8_0_3_7 a24_d8 a24_8_0_3_7 a24_8_0_4_2 a24_8_5_0_7 a24_8_0_3_2 a24_8_0_3_6 a24_d8
private def a24_64_5_5 : T64 Nfa4Entry := T64.mk a24_8_0_4_2 a24_d8 a24_8_0_1_3 a24_8_5_0_0 a24_8_0_3_6 a24_8_0_4_2 a24_d8 a24_8_5_0_2
private def a24_64_5_6 : T64 Nfa4Entry := T64.mk a24_d8 a24_8_5_0_2 a24_8_0_4_3 a24_8_0_3_6 a24_d8 a24_8_0_4_0 a24_d8 a24_8_5_0_2
private def a24_64_5_7 : T64 Nfa4Entry := T64.mk a24_8_0_4_3 a24_8_0_3_6 a24_8_0_4_0 a24_d8 a24_d8 a24_8_5_0_2 a24_8_0_4_2 a24_8_4_4_7
private def a24_512_5 : T512 Nfa4Entry := T512.mk a24_64_5_0 a24_64_5_1 a24_64_5_2 a24_64_5_3 a24_64_5_4 a24_64_5_5 a24_64_5_6 a24_64_5_7
private def a24_64_6_0 : T64 Nfa4Entry := T64.mk a24_8_0_3_2 a24_8_4_3_1 a24_8_0_4_2 a24_8_0_3_7 a24_8_0_4_2 a24_8_0_4_2 a24_8_4_3_3 a24_8_0_3_6
private def a24_64_6_1 : T64 Nfa4Entry := T64.mk a24_8_4_3_2 a24_8_0_3_7 a24_8_0_3_7 a24_8_0_4_2 a24_8_4_3_3 a24_8_4_1_3 a24_8_0_3_6 a24_d8
private def a24_512_6 : T512 Nfa4Entry := T512.mk a24_64_6_0 a24_64_6_1 a24_d64 a24_d64 a24_d64 a24_d64 a24_d64 a24_d64
private def a24_1024_0 : T1024 Nfa4Entry := T1024.mk a24_512_0 a24_512_1
private def a24_1024_1 : T1024 Nfa4Entry := T1024.mk a24_512_2 a24_512_3
private def a24_1024_2 : T1024 Nfa4Entry := T1024.mk a24_512_4 a24_512_5
private def a24_1024_3 : T1024 Nfa4Entry := T1024.mk a24_512_6 a24_d512
private def a24_2048_lo : T2048 Nfa4Entry := T2048.mk a24_1024_0 a24_1024_1
private def a24_2048_hi : T2048 Nfa4Entry := T2048.mk a24_1024_2 a24_1024_3
private def a24Tbl : T4096 Nfa4Entry := T4096.mk a24_2048_lo a24_2048_hi
def atlas24Nfa4EntryNat (k : Nat) : Nfa4Entry :=
  match k with
  | 0 => ⟨.id, false⟩
  | 1 => ⟨.id, false⟩
  | 2 => ⟨.id, false⟩
  | _ => getT4096 a24Tbl ⟨.id, false⟩ k
def atlas24Nfa4OpNat (k : Nat) : Nfa4Op := (atlas24Nfa4EntryNat k).nfaOp
def atlas24NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_1 (fun l => atlas24Nfa4OpNat (encLetter l))

theorem atlas24Nfa4EntryNat_invKill_sound : ∀ k : Nat, (atlas24Nfa4EntryNat k).invKill = true →
    (atlas24Nfa4EntryNat (invNat k)).nfaOp = .zero := by
  have hlo : checkNfaInvKillPow2 atlas24Nfa4EntryNat 12 0 = true := Eq.refl true
  intro k hk
  by_cases hlt : k < 4096
  · have hc := checkNfaInvKillPow2_sound atlas24Nfa4EntryNat 12 0 hlo k (Nat.zero_le k) (by omega)
    unfold checkNfaInvKillEntry at hc
    rw [hk] at hc; simp only [ite_true] at hc
    exact Nfa4Op.eq_zero_of_isZeroOp hc
  · have hge : 4096 ≤ k := by omega
    have heq : atlas24Nfa4EntryNat k = getT4096 a24Tbl ⟨.id, false⟩ k := by
      cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
    rw [heq, getT4096_ge a24Tbl ⟨.id, false⟩ hge] at hk; cases hk

def atlas24Chunk_0 : List Nat := [
  67036086516657539675544516466839821249469582105165965902202543152837631707577756445184592447054428623052656771962729237773755530430973361743097204215309804592783349402259680547768121035313086239917691882012960495381713191692428076707278831469497903718964262221015296973557353944691847352831841809235039370988071789662995670121702798555145811202509724764512686320909551689028672911604215486619414387776997747325437863792693528653250152415737273083739249094557457306325283700663682138850379452443986177371767728542443258015666949350631255795266025884203866052056759468500931391765867439708503872575466014105546515756774092112494607931390450889898693272931865341551626874378137012832440395254364127944339286741291640392401430438609986969897953134677108934225648369943134851780593265921166767131295874018542016358478295985200073842782615853124774097654158737841566460416029215716455722744991073045284146745199399506564368580516635220631450955175555564013571203468804094780964119850022119932613830552788922557603931169063033981285854888425935942564550138033339102617609981773578294537607951476457920335901758281783813456092644151787667053326484643005450536093394351165809329508334555583186850103640092547738732257463054121711213507856645826740961998318190004807956042506466912751046713456744986008053945834724534416853182964646887699400662094789558391390043928130033945920600519665065250297957576465619531995123683572269499092374691723124175117107916216173192530649244049158589578227570066523857910681396953524587703600441299072601281741511739001300782956822687222264487146163500622855896503,
  510746203388920739669187713412696983007542792407571248130070153079613069542148060954905867762536454155946601864831681132947282972808554855054208128532233928243857199537967109587551325849774561161161201981832862903033790141709162947514299299300785836253147916829014220394185964810091305597087065117694787355409885142220803128933273613333046419256129720931817838228905662115214259470649240158963629179205434651221222044657375848041332741264506,
  2147039307762441319174316513663149310928041244572139444391797451468688618763477595216624493327257150052518011679620025641822074548379138896837353018818277518581737719972156257630026560904470939116222051754383913367440252759431762036155265717699191305702387868386791788646825199903569241191936146038383825056187318975224217438004761890966030231453333390372498843047593701582902332161761093899066212576336135216300631600835329883525337994481068982659961827794291475641483571680671634155110180744573059464446277379544414793118892679601333867711577827007860589780380637159657295448230196903518576501530121105985541268292079867572944002432138016379114687117744712132821536277774346098685921242627339316126429495857251405227288446842594472906218435142549621743803028126785152787756749997100276568140516573,
  289072106595285153173290262474080752597450334487668050163291599807841774462862505678401146222520386874919209747743152507243809716000485541155961658391483370379552869688107226727991807602500230071937695607482368409767355152609763444494678531993148651354056604416329615121778632367088799956464329317616055613377336971026727393719803890499163903575160025210523997324727398,
  233399765439155632026159272308992979701954362073300305047565647757341805891469421503698787000915668979920128171527895380889762536554414553077317816876870292911984283338851607911086534928027487517035649218333301544389354927859411217244471185062718817426247951214156040868688476617351429504721601615538874803678675071001555367109995713886747742,
  2215504894091216893962296946882082820545435964730211430157498373368092600525357707242166038277354669371921386358946288373330202883221191672276496244774911246197191726100014485974068141122274666791669017474075698034697954559353911934382501358761765943691031110760093766982950120983075950135383160539707438762991811652633997732831063738774368073430465951931170616245125259111816419183454897902135132457602542738919813167440290294461799435239753512899468245865878746328153656226914827209880669436710219885629187300396558264783127329202093299441256483062327623604781445453340437336830953754765352641591414784626229937151876533843984574073224982367410,
  670142522359625999528864415808701869424186672049701700639515362697566411350036683870344823799069674962075034397234141373302907932779630734196592098138056273871797800626150810523701397797098527088158611758988103417805001948663871699924719349924112806241871235070660975119149643422937253536984641743955,
  40240257202027900597584607578846444103862101664579082211998716305952921783807228902570560166073469516932644649846629601827845777888486020468416286036406056053969185694539881202489738312199162966234895696736013691528791611839150008050575241103439784069852043130719220648589259767798764067099047847619441778033298198765111075790117283215063181537593275739732041877917758638626487350598379734797111046603505385554568407843238687972103620639939901343957763612531358120198728682983410524475768355888518114801879002692581802039038369390195008506208680207635537050,
  254005954853389200480149746354059600500010023452685330955802791318377333428170404806095562542132738979409560921541427423505360769984624471990626651911133162589270927028596841220830118983617082642188058012702106158101150547344350340988180057186507114622943498374004688299340515219828840829480750560249066424949488206985856167805519777165295012547409753023005956678409746082264594682394606721345715288604685195391163943449185422159899486878085377757757074997362887086439192594222832836058569208375382115955568181197990653912419474,
  382104088368654578524592540013306612085911248644038851825829106429127968340240635172361399502385248453017003041201620018208656880427127190325062757398151689683564148948782967714894995233146303010348717543609068190188925590759921743203551983509952341611636789959602290873726932944089282637874964822984545939009703572952233713049440921444684197170559020600388625877125290934419790783926354381081893347438943884261326603796869378212229800097711556732707091086850023624230137266881430283364820104,
  287463166274210299370634706292241501326834858663540916072222843779391847501948614514495236292157546729152109763456217374615107361202126231270536427198056171228405370461597518439993556840246432370212344113532424503588288811603077031364972991848457704692553667490015477819903545911385030864535608801696330755042771840856581522967917126325595340761175795170816075190322409494120168237094056883950883683040631254633097475055332633806722259116559827723402353790,
  11498753131353607412022233799037955409479592259815196907033779644146996115780279359962358423067372286551760148205090304200595410921731243559426585017978178393653403796984298351403845491992599828143947220177630658778698832514312332093425358036069228262402109172063076592042422084125750989305140053290141425343775457807594598765143784020532268857887537761197336692849810230814905007741607244618217618975392944229989131148653868855439768746549453947,
  145134668865800812921708487013712239328717398498135950767541520129775296423961869570700408860200429218537674578758534678909335329356311647439639754656647827490000684412951348404912596519948263001553812254934415205615459835354033488771566910962095487766086072841735971239477191124122207944132914512147926324996536934625565113138915731999583327991186752204064901172136755840787569378548593916557627332833027927050022003,
  187578468327410723543120835643018462140224584183091471278568928806146732947408970384635084629378619199762470650253361628369015063077585810659565793211360048413220274152690364592312979928529538794838849809959820253693003596973546547695493583430659180910808922645376732365582425219770882351866578387159716758523651294158740831085020251863016857059963831194464096631485258095240306046207764219562852007023,
  4849825171924123596381376163520865421602235481358118659724566855992889894996778784407592367124372730859563606466704563259121248641106490128510863400435331018173378116081889932201252749838388022164071492078585264837524494392553847872585695736007574219837294868496867403958245272082615429171082869635711208467582855394837397156264603070658249611732493219177649641430830926548072,
  4206552790060015878018606780909612692572049529394965485328540332024853163196913821939550434693966647588353207009747388967798475537852635831267406668870593839940339180115037900465545420982866167631842844721862268352822279150654361222269175471549485687685635821047180653349897585296572372391413817428308836467341213307456275673797054064772560206146509621697635,
  71247965451725217740175789384951983085527777431355397493657361697318553705986979135289206168656558797701314155164210412729459786873290950336756932006622850983754595040807081319090345920304785146750877139907290129090966273258543915694286280810720130175115842615864570933894739344260805454885195549917011591258585042982426119258,
  11243125848412275073311656537672808567675561678969244110997143735536012724500752009648339184714218109816467762291344523016292076798927630662167926455158200169996217743070884174168480180532733822019252492117409260904068417560785898527385391422740260856237002450951506556202953573752381883648345766207322510421,
  10320897684002430815800690781761203859229702890610428281447653952657070765556361291393104745438575867643542052870837810531683042763961524042536317670213836091873201877438063323901658412736938548306091306432125907510014113150328938220687846555538455729798088868042378314,
  60087628873383636108997648522050566196141062062809767681592729323179068586433459039723710039204712699865408918574639824891360904459610725668243536933773971503923118405331270631063641268664753375601114688572515477875493748135689975018387764103974302414556231,
  285343994919826963023166878314570222923195585949574403150263098844090715620038232844027230719974651779048065746318878714412481236813154223007578422628111494155992910461311040775107731812607029,
  301994391539947828377926167118842732886671675905325142407130407645204281408763403804460386502707077872818592458125629030177864371160444914100058203243208170778163263409199,
  7664442009239167455603308513210439292838372164378168335,
  1995870254449616489122569710171327498
]
def atlas24Chunk_1 : List Nat := [
  16366232048780306188131000768654213612381906588209874131760693556168195446857627380392149086345974026331222418447699457526313948101363602365153839042377868948163711406999947811722779036829278530305362593893691772297831083631446015785754855664442038262771329529054080568782045596419794243045201299892636444541282058812411673233092126088659710552887405954856507950249077142843015789860219897257205999097806951503261741116086738368586036078275999351561091209491700960333074680730957889020569666705539183462097754213482407989342633308064640407550066579179369791581972818887141153709153202917043893004702726197031280901608282921883155913512598606922447161060780735551324133360606259947213092114796596047683056281141069389178277839292472618886710335359148424933716736648456201594046652688523382478570152946988412080269939845007868110805184823809603620295317419183518956322566691358187737542363313846297679249060521052257410250141208878548857222377032323042892936237483357488608322845358495002474034618356113564893684172151586847257746884916066788802255635232837081831928553368206384749083370912612298179266582119398042251363770484589983165328534613093716182083173012843153868783005955512421199653082412700793854609580588721223912533990072656509111837476460899141351978318952320039407995485220156317933866727670045426442120574780130794696602000018729178945904264467446694655875213483757553073107046391139789127257990238820385695900137799409105858374661755420065762542353881141825205668817037845554270849028389591758711483196542350455497639426767193029253774788500180915478625890068147998134,
  510746203047183807020420729267882087560971415138120384437537706610700522982412872185282358122886939641513722420451470956934993757402350332872029809830600381718381971646816567023584391258732267627970079894983301795460746604451704684788398963160688470724846426935165893606892264517198596381622053270228569584433575788941696768932956435024543817820778583729001540383659881947597901700127094635213900651872437021081536463159369956349296540406906,
  2147039307762441319174316513135064679669464247837225847346904356011030266994615391874467021463339274512498320282468459564803187318954155199827981224897861561603792402579918488820920493200884964389113481475975618833196357996935030576032053054962384942404100824835837921874072751287060879647435475862900550387815427138709738939935459906909277561176439870403593759333027302243277682757071012343127251361267439596374545639636314502864922433815063757778647154035230455393627351486065826167194283218060792521001321439217762335235790499205524638225842966198127715787740305863530318189841661574156107858909437345355428209011424064473184463264516697132445875560250581511296099016028722968185754782656955768856794418777453082664043846008599872855125333959596219441831574539033255470452667020039341901727280349,
  342043095636835292491359152810811411141698113944361476209091117304411619775147551184018649225329558907363387697324833912262812596894574871623246715151393150412603911528699650452318349589478550500299069779234437813941160390377117657173984964820539585549624428874865980525938257868889779804528603117578328584078579256533808453850171024051966675102231677601405282160645408955634985938180368784472631770662948398780294798973784220384571733805981719140608873322336026375595018883908290863687902538198204472341808627965242861101185277707940802597814365185728301900063680659090125194441876241930464327602558549716832429446511839574219793679014638741819289636746728910501560292564053966090704210153366387148690351619880360120114978466879193659299021,
  3648602941367679687616635228019522221826430148008205277158085570437477547273509548147144372576682856340857683333451382496789993819990799935749443325606131414105740252704670575841355790771948798594157389670715502702972107046174462904196518266090817478763723327585304940634949437024533014415549033965124090504000379692768098656979978998010974,
  10008344200357820193949989440030599352521449528328650110012385593097212879063135939020011199154448720385584401194535669901574764683194259993200593867999992552039510795428434280466241813781516671088259855496868133013866457594386178864850983289245885181691000890686790169223993722038028051017869375156723095723992813462551210348349366234650126487955854005602432532003391135656642132942057214684504985766253440273695021724218214531435675490896100280935083654235286006340548657753116106404356834423699765094742846919208675479033721000971834376549421124404182137836002969197247616746023598562286816572196424666059528172644998661648375815343001570482,
  2243017622823954385112873235929616890522547126311907157547660035816015634237278982308299416439458009345627111731501640978156554047879782207304213512593787920288168144191581409352697888376969000705098663618110892797768560759747757454795037977268446388618536754419339632648851445965916971560612732471301037966157218057951248720678773722313447860773406316408270041368381157181425990242324005630121288251030480007386429954901790706001018220937042667662027594966756984032449111179657052389886316639474337564592596656317837369381819326647158973774063905307081171698185167088220243189780066275593557861469350,
  3542880981505104834781695577557377186642100454317871089818904912272342032881014730917595006970709436941156116442203148083535266451684391484860212770165928965531236003985924812682974012032219674294625270619206975105695686037353620572418688031324506071274023387814009896056626195547035328713882100328092366925506601532555888324906464007795822356640306064068375595754662128972885173282655832800979852501358929558522246501684338279011418811369573809207334828575349469967256668250013898864974114682533939177088881235182885461291061281592675189400760502397071972633755,
  254005954683435483134511668258581323339671009186609517388828412745406073161247445967351758238385644937227085476516445579497593101236090555340205515687128349454253338996076824902820227266081885674084119815202186511994533314117933263853216825896480809230897948225867206818501334761050600627115877248065624551384983695142349603625155281252861651977965443953812849442982660269897458864797436264957584402954245289198589532286662668990660191639030699973079400585231648311574359489476652571758682676802583189586135679364734623120624786,
  191092841603443204570269516348913932964092391848032475532592043923336793250001013654735715698276787304081909000321066900583157497019899695967161934802305818195378512713951149170303784693141152734649931227228959471466942791584042336529790377774918845472275851213615637490006144930484218965643055282345109080227396650796602725281515880631845818236542034073886480038012163331964539901508196272733990317263691790263960767733709817383114338681156210964657996431235014555388061905187545496772676744,
  9196419004070628229719574523190471845759431428154174844488889650764668473548233019736694459245291426354486558247740802240299187995233189740714537478713306117937194101442928059293225478884390035695038332485397028224899117510885074141915172172653166028933540759830289351862896096407801596956731681398232030609247571930049666147989324921659068127409724625870965191356987069381196945303381086757045083186365458236332939125407669799125648275152683458807472510078,
  2092016447681264873555643307081245030649738916405741094656154446277429342135887854154722722457169165769978663335109722037621311521513656412495073431039901720785494198206542329854933029233680583146362888514807467244801769348941512586761144035111245815678563167424518941636271519842437629717029396273168020342881121342156052302340014410718101019604595334394034845575232420245195639538045213629236543796848929654476822192802261664300776045095371899,
  52798645003878457539126967327978627646224430250815780328425082490191559159092688001867188989000753711498967134232734667763486092151183986865669711325457964552022824585580431744305034716652953890119366510107392720504024587787897919508734420293818494074432739057132291582197548683443112363522438333745308493600677204708370713744123724427727671462182171497406036597614236874498377704612077318226448104564899889383738483,
  93809261935296495480024685322219486696860264739430885819802531426585468590456523770414211324514452640442565761371091139221541663549159079595426515088668725893871142541219172595010882660320872472220067013543024813881412048678953998566935275040156735621580142404624260056635770682850181590545096356558263655875758766561100687413850233293558512944892745028356432027070063698786220322607147269521956207727,
  24239067703331542531945586271384515880689326087237625435926011291868588423026339397268681945198464422816455131002470172363988200846237368363180331167786931993504840767277248459160524000527727291740793317525865638045503765495208142709381041810489384013637287724353771639113704238448242984263274386391970784636000262741744442474737214886343572075691295112918413019964949802257512,
  229150520381555862229705519553989084672617601345381460939348812804041758643876710310078795505767467247344797153336072779400096129894111876262868528986077327628734850348207114614557851519682675186841092547126326198950337508502136808923733957444209473324423498996496024015668319534417593323295659286287347922839677278673897758830897639492583999256312125027535971,
  3601547551699580040174336857266011210322067797034562325736006602284366062414683459313953944606894519778140474559579533863243470830649981944810884395196299625102381,
  11243125848412275073311656537672808567675561678969244110997143735536012724500752009648339184714218109816467762291344523016292076798927630662167926455158200169996217743070884174168480180532733822019252492117409260904068417560785898527385391422740260856236237886831985888142111982763574325358471739789688869973,
  112492132217466938437759075987857465610287992839294257895861775677594883769776333483082135565052474216448462507233813674774051107857778144696597570134607007155707007754121473046860771061412386457423715335691047674284462554624792930428898420967631111294528580053204350026,
  1652027703625819261126998863080296185974199285370178883744569959289958560993876359003562215328238787672498744151092956043951393876291585329691669648144133624772167511842521102845235596766746130426246430368700932872248468971963516667165950443430991554148305991,
  1568391183797158615389844816601076618061316653448133568310850251427323641698369442637114298618414861646883597140639952453635077063262973058086953431222318429845125479859735338230896286652910645,
  332119751714842080512871239932404609027076756980194056074496606192086643480465933344788192537824004489650498080030533989177178989063215328786806520087562167699858946972719,
  71277508659263827066191189146492861938219484296161266703,
  1994897134543535037396077006567789578
]
def atlas24Chunk_2 : List Nat := [
  43178940589646823195288621743945153880481699464596523521626344608967375238012320169234716950398841836003851164310401986881768539104343136368859046207817411671541848946423181551425575525468518246752669266368048356452892164622398652678298135466973226976896632007579565522169784968485410379671110382109820152956227188225266773945020665005251740299397909423869335827433987855814818343976905058173390878889753523169734858802132294767138131763118669379507558655882507838213835263058009284541675056532483710540220780673507636925473020072784012247746202769225793310786989888570098708275073741947230033905341206412920141573482573589326380739707600599439578162906289251990965842341746613580151473880203940485923126235905813750118470737084338527994893675906731671261092896759554217185827734799193803946638509024185125701816026518531254822801775016390999919131593582887194306821483409236229324863464936207875917509295083576573902198542103439955416073248021913992482294257655745872701013352297811060472299023892959935848934205291719051409707420058108803421719501586157522320192693243649622395347830644186688575601358663856706548157879797043039919303735962740021945640285594897361371133205716031436720302498310765820565152630831659027457336601386198741658300481513135609612532574307828333078302076353909276421051215897418645499720087246943336069076860509290492330870135,
  143762275607762042621361011811658869877507651988242902557131262174439988231023850414354749518903367627327260437367891288036568161416241516762537928329301365491381577006962769638315703522408729946868056800666573332741973773592388188570836790474360922130934087595764235920114632077690145175388588041549241325003356840091126446235316286270577739603211629518890696800387892347296688061102666535938854239310365120207888401435885848757102817188348972464030616702,
  384242736886974445486181111079811017510339644372708908317911168723294079346509921363616609585211198015252749358575989306251434653897355590022867005803187101261296227543414804294547635819125221859792026487722682128053902081174700945077201935524474352703593499105133782456751660023877605556350186056461286861120120031189408807652005451219399331295867393386864861079586774013144575857794896003351941052632176,
  4849825171924123596381376164224347187769985310971856213888378440961719943986728236058129383195331806497842421488096060110777417382478365710494517600813852286639617461826836429432042086175124422661215025873529456359798770510729371060961656276673587602437802210738661169759018016762392392077421225737958977287025396204439438431637270059294953699787081194947016961062742152711272,
  61213399604603413580023433031815980309047103283407595186522553215471745102680731719087292430420347034156482214160998923913785765339733122869930375004823576761898059403285036513775440927538429876142746986132371001323962692043860645503079195193043329126947460273289343174679184237369062898742666491671305262786367968437642317566801696674540261739616,
  12962441569635613111480608843866032252650850719858596976946634878471909140351124457846313506554714182410390159534333613044655069497653377376626056392654182547448604332270315206416544147396489046520565279083972880161729382757731386226318708510220197546861276326036195155360312029482144710019370486939857047411083082405536336986,
  41385519266154815508312038672606217564296227391874080273134795582812042407718452650228683058091656231417769629186096067495522151914194703932746653168511697217924286793427305148906000914743512299122466837346022824318192191718293333544039623671775397304496454136735705224429141124436836185170594256005455059181227836943927169921694240416569579444931070615990048541183272411739118925891175272470573890906525841014457254314612381500693830830873485467886361973113546598115986915622159507337699959564319056370745271138757991064725472361156530637945306829278720036779256698807750635426190564195685735576427806330024,
  337631826061297112601856881521157226914803642617521739400107183271768378161935487774511775326783526676900675079776607159983099774863576271285213039140057342480750254694633304710288763603870223261321123840439093256910643377968033726381510261379247199340870613528061047046093081115179229822140848135718256370959832329626571950540869273343636211128004733685355353466876125242404934033031390605025925490191842701143942806851011713173041770389381044235186688002659468844455900325488647871264073865290619925331491987361989907086639622192425966772970259029126419142675612,
  2065036081311354336717735067151283474716364411133640193102122770465883359558525862326348300165546354089908910728585062543453589334601205365287415515898143771436648963310696648059420081571637439217243222925450158792944706417398965322517614368746931748191467658299855946,
  6410642825044005493302157829572980559972422115038861305559456730025066742334085224786020590809779696875095924816301640192694483190394650962834826742567137209014387852513857171430804789122473329218098009761508040522842156656003001247864531518783882701122398202540095526741422680034362929906389116561713996476618903576233731997400554924876201119033477381394101733643085184225362018182074152729715640732871364729996463606399664352525255361446640121231256918203924995666729672725126579829209178826955914,
  40465483205640919331891027076769213943942403790911199181579824273979932731798652857651978360931098204851962183883952525393747371247148571979276287220559997886819959771655325240329769792251907808066509180792101027490931100450233574944996307279142680430627765987183104073334045614947761403482554745670492943198347320735655386247201562807091469657762806696549789690240470650361304970611997946315399687412450052453429376527307348018853634789374882503922088726846130979099778,
  17134139911783355436958951133027160000185138452237728330037110484301926825237190093330148004594356104642216867608010213933381927912799815682149327552045171504256993599555780809359549412423999872539225855138966376213720985144669206126720164200269276968284563205065688800989768553280296313991931450535337871661940459898924812262022877381568234771675815286914032014745196563291978893983732753558271297873361617827290603837265862417956723622386205662332,
  408596675182464835714017744939178770020033844259736125367475806239686867784005090036556375443180765132037940242084267788028280600152165068311792197445024645663780021445799092482084490171363260207850716145767596995154490899717695007953713939143183193359452689187935522227029250187254615670929371729163155675618283010308364911093033830081979945730417800579031734286838206371728427248469622932949186921879055969692046519035347968461943,
  8650700382340002830130368632329179958080865202376776700507665207943886994009245353966756258785568857470809549196025899398845610443690173281655555363532729889468210938525012870854399682438694032210086450603122443173993324151232146733261611590528039132493637917322023328486111822323923405142289362597715650332447790144741425266368817807089221632300967646389787039412774028302711613533213143066302260008880110705,
  1365104427318095920491391520975401689170779813474203070976668036752753506109325534553041411634338587976492104966446864737572693393503014139833216440131832943212866465566344142033520812404862052080648746384697903287305069934866978978953892300078764073491704556682074243731539629760311169774948110342292813256207113703838572563518303926586451685512496194743616578563270390696365200782412239980,
  387910821155428923239929787640530425772642912494583376580828906975401226734764699724846027512051173734884252720038492770325406478901564364399984070157415279598468443063606798049936769107544019262786898580890228481343170273636098717354524818401931190846463386632343531504615196044216701652470736505446896645016871533515746652738848590621004690543921574386038229892197,
  14944677637842630268560408456258459937416381284673738197911562267083429713909885883323448875238052293881996515557899090850208081128345710308975237512891687572179716810136930506535952009211833653636755218208031224779198990229127592578596674398559278840841229726689152291462994473990634860141617741036799448408719587277901782284274797775692031071,
  879284070239155283245687709293459768145036083260391192806642236885831558206709828935834972942830589411139935658140880542167898717403521044244700862448876407852,
  39943607020855782233437068354079109737047763780527356287440692494694178574303408546533974783029576839689457725018399094642934975054539833025139362920071241767486601622137762143892730339880624637079674836776007026490053058035696961101898208907685094015423756408840323758831288416603433130318929,
  922576224208029766867947226448352877720799289904197359316733083041022468580988095018497767365814799140473023869559294148250475521050109208115573606932106659822436941654767677519358335765297000653485387104657825143916060686797067165108214589938359328481716030536,
  1553560478608442231569109674890245938482697864233640760407806135061144032460415355697101994647773676281663319481011097598202397104593044336889818793489185034987741830745841791571235329744583504613416654386573871529587518368953420864,
  508972038536481632840918364221226557125750983209571305485598745113549086582849743404049968417078135014251087296488783992211945340990808864916609630083601129807673349491329501067588371049577907445082236220860188321810621664318,
  661499813136464057862106159472589107145977922705259054246242126026128711843575132725715162328032908076033867962189743148066,
  529199478112545728642809192376441521465550640120841841430665523875848477794053309315451971244801889624822082702367
]
def atlas24Chunk_3 : List Nat := [
  472707681093196580887404695424708951003427996930567871994727837568788017406415058965126089616935250983279328874307901095668839447676948589603345456161356560551339662457788950430676168561547765811003103953583371257420863977874166124632949585084307320424817221021252826808105501183506820153856313716044155789802935665638804138290328313287177367917521676938280434229962670066464535378035835823731174988340826221150487532952375371785675504793324977444814500477081112013623370670443028946006303453117465473272574203561624059344621162734424999949846215877894142371545484629676239727932293070346107081459273346892313296409104677549717086262042733400337551878043669558878001777285689709084967348426695609066505711556649981272028342677776966510532548087503870358582528590113164797188687405186399348256070321803698853445932861372771725724819237507174489053602136638968418047004867004541049850115244595454164776857713757628108527836321834243375686077708308295180214900665607505507423973777061858538079577296850967469010003923662907781655071136126029298632245183845279285103990782824410806693119395378114671143261093197726328956446525291462028731233968262846468416181131393588914638935464820911481210419038871752642307252213675641769195307281679978600274307635053152217645210359890709082717790629854459519879233014879594,
  13257159761302894178826667608988471552661084155673122494842087074549132180977513046644518226998776212155871834797790034684541645346201792335728822321359039318987901629965933282397996339178302392184389383453050723742081431988759765640638244315890345470003019848898971949679245157985602081089790046211391087531778734574002743460876431822625355825098049630919783072867969207603827807219626512182488782973226359637498998451217450419217765040045087785042569706933849216,
  125843959571697967715620643484609567741423657297369308139147353026325952849196191968221102113807045166378429261823925822277997204128759180520809945327508953511672907712618204333593788962649097674252991748307489074926024542606853886078049360375904267865414277231997063182727956758479756664058365009401396191698058713205220367135622043527113208675754757665771513094006960308379822584734307064265092147650718878833,
  310241502431358315876308138809150909858147566840550814371228528574809742270429197918318024420627478855305991138703925319977268857170062440340523981072479587266560960573704506327050172226796470781803753811581158896448312812941185535877482016243996593559247420021515444407837479877363227178883567369243656833712435286981059814413433426270954865991405607397773309009732412694133864,
  336459004021881609471028706265080401731643270199550924020712535019840111422584770405922600760158390127013025298482141037084709731901727394608537832744240673930756993321473024028999623512381593303982366589742568682245631255674688572981336952751475043757439138810040879692014921046766690029400025520334876357431499208911084797250490866387357477637216,
  12962441569635613111480608846890768475364100170098233573720486786305092326946560795432554174434458650515403479674399075169502566321453136076994122940373304387265352707111183564503007525918206480108916488227410011632762432961797043367839112017896320638816888374169823819260103253238543428847758083195742958334136512633779541082,
  126323063450523737326875982070473615060811271507129198339851367589876411710116468163635742397054306439841286044351376721665185561007143796742912177358985041532278459788406497214594995274509547310291873916204341671408312760079794519619614593623599875395110074348151709239589573534917676391080765226186396910846431558474754191068893815406468235519882739813856959426640324397445531191226661431853472260043806829956886666740198478902600157142212013528196101772812889030657826483554313685372430465476401516204181803142580446340749064510922949486870734975311341029094122141227585236996705480136351253261679720426178106538,
  2380824505932913835440219030795242030270250141446668997036620093174252286028751841133002535625241942617895592043927559876128302030939521356753255454505392513434047970821610300623581908210591864082069264190504778140174946052470248555606701839451911056119790263313082138741233921175125071,
  1315977469908223906098807221942168205382676672559272107043497725046832072511013429597595269344935538720923625311804195152827993655768853659592410825666286086543712215972599352882455689705294556786272093237848507616096029463759900387057080751094252437985164570375740182685457052582843656999097340964376284595742475864457027104277766638951132033627887006995899757287397022868004109812398964790481626284544851443610695954435723904768788894734245144262831502406284077118001428688634656675034595579529395829891528093745616572703238465641835668,
  13131800082983948233963924905989162675192210644955463749734448172168432931236286504576242454384492461666638264747054775444756334214947714929301003536052555615667491648796521413327743211666672362311840251814851483473297772123022612612455243675683352668715971088638301076989603655359679911715792925831678144278655085297102392958918084622687661783071838770805550218684329270012638037541712737456830837596274305502578789309055808235054843640816742287361808900630308511574534370392794785580483424932239850635,
  165746619099405230468580598003207250720554800441651806049438180473082912842977363898199549170925743118486554819213161691176054599909566514668718561440612794428463410938682785955976108031516167648663699007543095643710417022314197212569160333043683884013287518076685562945853381576351146139917321555804936260049736831052239918525815574141218177211528224531748757692666255171138840458641878336895229804690366386256536426724021555072144195855534135337524419104359258904997330051,
  8568899369702460922083914986345190381923325135710133142131066680406799184583536579037432887950615021759582431814017373572407393936756665281946679494184572011035924677538926684888316346959707079781520823693276169288255340555697652799679099773454194087706343435170136776457117737092697385826430332764918437270919197420510588552634179696372470213937021311002109495333392825504665837433691731966699366620665734239037963624169159943335780150601794473084,
  5519355563196065729304641233044426747183224342737828310751541446732846512153900703199759333010785948680842610635238511476310302829687765911216836376386891003421559282490422101348006016501490865275897066204928116001852,
  12890294190400014047638419757807286809863660082585227925087629678466440668581875451824643670037975204233880038575968676926499608250393730678663732342449443577852124344479347621412809948629420583900737816384531889018397978768187951991773585718600458651745149050670189937752339716980504837029288299652342556903715384814717883232800354835989447567508021854769406580454607158802821883671894594308822538291460293293170,
  5591467734294920890332739670761568021119966347255899937315625524779733022689188753723062308414327603826235837330981629395902134088021804493036801185633903631898190743916692483021225785698182944251559097166105479560343205742708317987952375439277458282122746934419715678189016364308298927207128414195299667476162996196050911476594182753472298661547798862112478839131286794279659765700147337657453,
  13146742088323458236883742957728748934372296013892323759539163945339835515109487351869520232222730739311489649674266207224277355813178535716351230363574428056022160523209605032241942392582109474150674201940112478600597439896104624007654716033711223424731990793273319880443595165537808700249829931246102753766841280412615162507096808806475152210505903702696151913186974822,
  247496463192617047831730287023705895803872599193255238745702620218509032345926401562760679765774627801503594967815328235086508789645049598112479137719013025549357650070754352,
  4246709671719385250817288630868079897044136149598691493163456406058695280161666683846187211358782645690049206286546405899176881688291587164133032166832427285189626143531115060336865946834431502922560456267161588730028043507878915962383377038880981882414582031117105815252482113065383575307989511423995056833052335410264,
  2195921473471704733752953928517135691250110417132475330206525600630455430711925172780280742399165961843675038402337334615245807067626328331545916620883618928697045373370724328968146403561888697268925153435538274745324638176892347169949531774032743606890213265373175226065669976272474514592369745,
  31954863130110675902003334027789761476016580376489951307398232174898373060742235579240961559104703510000763903406002422201648108131868187506128984690929339975948756522422253740989020065756071560566714081623746884252791797631089724569528403192009915010173240196855918029117849372386382,
  3635928891015216706040485625600760713453231947168318761326878841834900510232233863161149994863946286940834400513956625009698,
  573759627217148843814918979840464325684711021649738063394647921489957806798052324364199584201512428225565,
  171735049233877591194492993970323513185369083714982456611071686139590151176062876765730492143532018693904397637846674453187709766829232068007795752,
  36194304054329124022911682599391500553571196259336244715767053811028693912597,
  29107514374947341064096775
]
def atlas24Chunk_4 : List Nat := [
  24438414325324475411473548969927885346376391586325010222570409354905665895385693232108593123735965980418459101716129874674096776419873894334739455974742257115913710572461977550338353431846772654843853370128634403350857844515649529032674137763819536231970222951294537892741279608148174877727875993012999564407775485127732583107659392744378019814954394662794096698222877551146001984202098710836218970591402440907407074780490642406992622683763055303408529716184388883191676117213676009249658503757882342508273843774566318010395399893749491576640554891779923364818133769030404825995688620622233944887519996991776239473944016727105230094261744435746707015870048334857224033716948799384332155623448136055705942705818625134934940833947762749498282632771099473717104687174563924991100752036088081441850324133761222594321518119738985311481946894469071067545108398359531935771124576946722402105502781312196305282415942145109008690837213757266809504576575049712581207947194684545556392656853219065869257260515723687622422197287774933976078945672797745447554015399063785301046738907232210629728188479319788374030969810651480215063678590435714245107822948461070563454107068914135307290101200102825017119034295299936653776930539746303546628317252235274674291850800235600921585198792885882122055011,
  2411930750522955065659779909583851329847460835435961264182403128299253940904732723245830725282862883266247798039669332909658800724350909649316092448952966981583146782285330469459466125352802069637237042152791305239566400604074335588731468781082439919171542830549558908043474700396998791151831064504882100673275732432436541983304689475177363377098736637847186760485029605838728162918084395881341772579047682076144423462803684193981500149195541467723811556213918848,
  10139106464380997761773436411038802601030260312657169579433915892222645906373821342888046786303969325867185505015868079558763762738680807860782691274900394827412516646751988314153890614082154852061002129476463956884672412126038705229074982021331447774514459884320930620851108328305872125383429411990299732883976797626469023747103989529819514657745165701804049668677434436836419397645997022649259269035048979187942466657059649168170822528311958943866981549944146437178238285386190823095658161269714797019017027948585938949536865603226854539965243457269120653646956383749245845868305531100510986101936940480551705385635460727790340767296328181181594860367710745998688841186228519086615773123447233213094367777729294693302233366032096551336786506104425151330583782765135698182396895023454900914463090116068584646965376648419,
  23505022553324925987023710782603223777235254740734625662725254507304761335306329694557538820430179045267699899964462533468808215370224483735123889198634580317768683299479077825589422701880086401476303086736541605245168267919365015108902483294398848464144497713603639403870043156193540161425465969385001023791351747215307226041836957316960420384735080190612022568345987995471964472286472986856467616992766969787150919213300761406601474234603345486124357383149441593692384298350216478764722165638346863594064073449621585810032981033476537386585672632827264361638210699970877005226775990911531651090361904911343765522959931715969161257075766318421894984508462728089310598616556860312618680835491516433748795991010028322377543428399845695192623713414548688,
  20581980381943691099511183870586819277242670082436834273247156935890578099030455947133898024358739025983106347588255725502467908354758419203665254075511120645175713837835959182740396183969148909052265357028229862608851915893765433256395281562606965838856757743965077399926316076350151152333237734253592416582895266742344343183015731466959551524573934318805557587549343826600350646707471827387057387035177260344858629408484689283948846042256869287976539602808046706342275621472259302734893483753298708503091800454318368976191024563114400239615616906922596839168827111541398543438248037373254517524513988656681835908698471724709574310693630388380641816233038270226035279158503775777703914041773248,
  687768176902550921021381522822097791814456687279471604015313323587830777755500633487588265463308958254467142993466944031238032056351020221056659253181371649472242395641664426658653771561554232973386780232874627531347293040364153299904306104653390941535639380883842703617927916586142900636893749562556933173095079237062932548339797362020415819462349795385647564897686360969482272555973529044931754720744283796597529734203242330940915083653305746035064841526021443745077784857499619877531385491715825327930225511582564845830003736557325638669011024029883825351176076991811791679163994278711468974554033805291183083482656277867685385309913908083043202155701,
  55333217231312014965477605408846627945589526492366441484218397192090771028302258036655828406508716880815591480247308763070785489253028759537842874511151837999283188620521184615523002721995458419713113995268380517615695776115412275872143400039716023479681338784772582709212099765297652483712363332399616968585972834752650173934387335002222657148173788247995455198953902051372725210260308329902535645308608404549411172343534270597279493965997717843701112968776230005961745639106231557393250398438255854588225705709669125865230845328785341449010527209578229717576717308619517255516956502002176680040598530791585098577761451,
  5664522078094905444365843953756923769392271159236850716104829824227181148116077022382088629112817702301934347346910257753641280338476626057854553127425461585205844575187106349893424316046420210843892914804151360000032021076614751597920102103621478287759377030454570972981556648481180527176274711421783008520765916597159094740809922064220350518866274212565629182657195334598311843938400630391846917249194738012315791262196175092540334478735228498000303478315964913854757710033030807521515610628279777679588457078518201079127020622870193710489541710126710585285824055610526,
  4261512767010208722612059312760183307031457110603137687109039939510087196204085694830362079301640579153088537564395901562881289685081804439397337263560517806133779120049868940272347591551332543556561522911131332677751564955514597806029097361923909126373277150141516980067514692135024514375861434256957237113969353362416103443203926032763130924435952321451457362132810314454444281372562541136433570614202890292681965286121936881807324773738519211894527132484446598412448440921526348885979879913998782754865802796374352283887738707530900,
  295644541893028899342354415644599971682551897348346453610103854423131144826153083970459144934937113075943061093485609118864121204452293182982547839386342765161721792757568895037245142920396619235374277229228257549640694253104863640054671908403966991795585656446626551617867632356164759574795430313646246874198796531132513575350514036733439933432498189183283593861896975557734410209376796614791620128066622748248403523440058065923931784795965068982367188020664627639517508151042424468253497121805890750516364,
  26064419718677214742556971944638466378434073541933068561205071007461363108628190546531977358050114332091350766473020119807228463284980592566906669727695921041183298429291517890893675378451806254423572288639944735354607699941967100737752130,
  35098211818301279936855715784069899804357939755868705350168849122946249460054165827737325109045719129127249640710215162152580685564955300994853599208180006957203147479199443701302543757146960198770127252227470283785351722308289179660756378577316999991909135709609055428756776448443330347813601777966797712351133396102765403370024824086431245513043456999767463697226918640042197652118091327579525193676027151832470916259988180991796462133883485975282813,
  30337097557573415806348233450857027348998784411103479034465862413414792349762014767284887857109950664406038376841823540640435583151350093681466233859624121391345106936940135386809889890742132551712289455012246508817468,
  12890294190400014047638419757807286809863660082585227925087629678466440668581875451824643670037975204233880038575968676926499608250393730678663732342449443577852124344479347621412809948629420583900737816384531889018397978768187951991773585718600458651745149050670189937752339716980504837029288299652342556903715384814717883232800354835989447567508021854769406580454607158802821883671894594308822604578817342184562,
  30733461579544051396803069665936946860781953927800168916649105836857259843794964446848589161199378755474818974888769174172169689189695864976901036693440626100137311050811419752020078513841849832294168545975227225726935548966329929441571765817997326548874970886237235901997493232420450115286798488317432304980658697398347131728962103097454538985931953649539370552215660560792298221535944575753325,
  289072106595285153173290262430326894392039745357802504166852677067014105689875758600581306951408024621376862245608586149475229554100554434144912945054914599452502731391092006370982397790809884737719149281863681002112313095492181637654470609251566112495263490600110065719296364680058466404688963454806196920752835001064940473768311479529668049638053898134224681939522662,
  22823095551534186457718094121098352742628541434091368122044690725688676052056793594655428018978124152844698581682300733099257046341133042881049323967124235290395065896949775931018290,
  3601547551699580040174336857038874108979690643737458630442178073349575140540901120881510226516448517565621153818003468024820370627953058677433343071722860370383917,
  15087343540611844797244907338740329016862021964527630410826104287303633706241359185809084537408023408994919325641582721026014043512127785573155154322624897358743092742088706299802386346643081632993492880923553566504419177135391433131401355847181574818936718482279540793722987251093239227607390048944671828,
  41545498057319925193496527526794701069036033269404370438194798301266016940733694532527456310687654109024928168134992888448522702005138043718695,
  143262892693431275746520199655324684901533367161648176905628680797640008228143893210882790411546360398668163571440706072064099629149027214317799895072998514260950771647622372914351939932806153128724764616195550590543214077932137129657259074,
  112989516211298183042726163202409767053034922391241832267271509546104148490307521948419482479740772074450834310207259246493951928839922643351430730119451160611840939011815000756452553486650379746835427781888448754000067645,
  210721002759087215394302257223945241299661503095002942278352268306,
  7700865944389744671102514146717170973214533880248044457176597541599335030325407796191244413340085625884
]
def atlas24Chunk_5 : List Nat := [
  3843053277762346805280983935001924771956292406205614313042401130695579599810189048810976422456756272207381364523754232731979211089588214401282522180122305798085148792642631745793246943465889351060561344120732333155545635359456006483659866100973839272329382471406582078384182496088596603858309188545420476714881466840392575115562974100961281482102167694951488232150692276690358727364459818768910921220085745878477653523267971465566186012630850321321134384203237278988635929279869668715930798428723721815965076769223197413756074016821801034818097731345606130884588292049468714513213905706078459780199555867575734438130381130354642809541011146576793901251892993270694431117439564551407064370906587836321002011816914835765143374094739440716179036371782011897163108443711403887743718973122370221544574001014856092535141021268198777080776912544606394393510143548004614626700934065772034524031071173764168145946741800302437489555981216216768368568870067544833102072497959123938340064931720347443092575568004300130657250424930024027482587213867191231337762,
  3206005877489635493832302373380183233393902242614009337977508709784781749702588177011025979997202475291565077833330631539375455950655473134344977464916059927155760531810058934615128809627143260574660587693298428766839460591244989399801681341656384916403537400783447566129177984906514375676615223417601483073580843238761696822525466905285222114911276833724420036882780714272402402401073985584893022005973264346903134216393467416785625881558128715473147636887877937784579624627532305949147714822343818,
  167275314163126069749099874124326485385991502100682431264116798587211563424229210499599728529259962833136967145040138095269790425044590331296986898914051473719068151422519958789546984642577212524593815971976028122942250506331754810718878245630746863041888552128966187205664095102292103356542680246784718896096243946336302235733688548205625395486709852143710818605272212412465890966612781656657247667045272479553949182492584557103388223698553033851,
  4031984486412672384163205166414674932672087156100060119121000595896945400556200855986307652042461363922946361637537357429858115408271703562995857601634653792445160626454986170500376628972349386839925798284528343399607122542755233377811130834293314343218872265990873131645356229705717633110075596296802911947254729895509184097215033361181051086169160864879500921446408818323116824570975853917828764685423,
  53669658759679980269272732367920167312501257658188863913424305821883503406890611094740351194988748416158428801857001063548036428484098837728336923479098651638992269221877925882363642160195138887010521431990909143793953473384948222640947904927075188096973780123165209626039657054937703164840813882830607946101991438914453480358264246911375735407202660943720907919508901257027090864323067202406808510474663440406212390896357035710009044354744203538329506953472693864269674674508421688322531699338905919931739947543716362747314906817614831783390093254940523348407123198631960941743964824551101363670169254654822210240818829519588662449943062338273721477403464290448123208084973733505958661316641614700726868493877118009094127205119552702837165261,
  731360057622433307438210855769659797705644477406043752037610507120455868299200918038826173685839472841211399736588944072317820777021739136200386945015701479213039230258394613186698395719935211068140174844245807404487651731815884791906284370571328839269416838204957412302163188732969641942071928965054221032524381509182994172931413646959356906203792519102147899903645384831950673390695597540402457328626894074530918030277996551771477228500605717998599437325099758830058172017411232221857803812577144006205769255173671832524667553551472790722461738880807134862202937773595625564463936271591397585826428166074185233849095572357734314916088735942591559874375917629045469838633830089916,
  81970851617483739814973691622004387231874932984066230244967442977700498284223612921616079107968919767957890371903126678522444953652134289412862989830877857943897179837318995899590947904155884814690312503796699710814137877938584038534896259157953135485674953682354731992239994077342030862383856134745570950133532092328013700001597916881076878541778704824666323373703380526692828665584524921984182349499217140128015153221283610934701649238767591857695427845530363175679184407454225437435757303943442080476859968654266604332499056316115413479330619823346535740006397928649437565182506180697832119010366246253312016393670130643789217230273663484300467,
  1838242510719628441829641554458751062738832017091296355976485436724361337529764139397518799257045254606561763705869404078246129941607173246890280990809141660120241961266953562375930154759586804815910547237462792089575670871652671590657195577130012005432891195397839268876343700203156074251762297641474869904723989686894254791888769908241429519159412154667349563696734196969530570211978419901635161705863981166395138402166588992949781960349166557123109672911665902362303503688714874194990757602933711563367775817933583791381035122119768927085829705862360888458903394512953856535233200973351887386448231591,
  82429645034496365381312715207328448764531607512581438324651860258389189658243779619520175743236104223667919116394998505144570262444223320783249906188345978430626457214804626920302743818040777987366758256977633629982871094465317491516140804360137174242624068255776595237527778760417711503749575553049431051164732101533969551337882906574607019235018962117880721298112543280736086139589205140260671594596800507554009265302943101338052409606727068949897548965681120797140122472694939873431398501461359401345547353485746715423670528793320144600637785842606680781979,
  254005954853389200480149746354059600500010023452685330955802791318377333428170404806095562542132738979409560921541427423505360769984624471990626651911133162589270927028596841220830118983617082642188058012702106158101150547344350340988181609390176454492939799618573291013715716938232286316302404767841552856039185541440882862627630058770682281438076037826992360861164457093379711771397428850079711485349268957347435097849164269529528304146253787137370268559339684638769274943050292739196045407695133569338924395300966816995609746,
  191092841475584238400000475285440956033057338135876461483897806644352729046980414306414813855720740684603372526409949408058376521259407955659592459740647351374930308341259100871065101132522499131033863712970696690641795575564617539070726904814029654503032589977446354510220862865402511947776128837100462159505848642209624775515629907402492572511726303119517422521070372979050697028136649803507382830886301807353710788197435288325552494449408236624481584784580225746396501484551647538656054408,
  34976292161482245055302786077842319584398242301196011378570981525992193699456334150642764187720072729842414904632379009219296384422946100347561139720970217564452808202503727932000674093711613651251618906603593943637144258643383297125441,
  92599420464542045090741495789147430930125206724205530509744954098952469319866612265367118450508639596243819556490082509917865740400029060849922965037728436730553372942895160380415335825784297862031888799928263706522274518078,
  1347498916795914484693515926418641863270564610023045870122458341459074956752815744936160720116362393857149685127228207973183086412219850742493780912146322042887885562465235352667102673778451632941595302734399841339,
  20931491295804520822363180028667031763861571420788926482741192247271540391055541227001060131933356056368135556054311167758800630783111608855427730310861838256041453714441604456343129288898290048923083713588921815374672091994306586240193362450065186092855897551409530491231430026026534730637158783909286005746458171426444096039177288773541577769725537962335176991787833161387613817221325690310657826741288048,
  1168769002409595571164501534409766817421779814930616058068207924604517051139891048118391833252952809844169952931170142810182440333555034040368730726293406774635764790700780835157087730542988758070,
  17230040228085825036364213373084479236128315052855164061001102749527341466538653290306407627547265566669515505171333917944146964198383953222329196039135134187489910804694414518534088003087632938487479047886352598793048447101842274469429929969915566724108930575857332966590776540463134457181564557235140432139878046091342492394317024692337710344562902019772255332,
  81083923758506367312712704679618021895031333879971183319274643709251377269103129732111892507694326587803169505131562474394336895711748702745298805442238840588193500206,
  163609014247955566291226663991032548691846377100407270265022061588132878643392558598585727616209086846814080624515378783536707720149726216285502738803692650957384367666948344593259160289529963892691382434418249045630637570368475564648648513356653694795701998392680189506801574875183387978800041042,
  3194869266360645414933707210686071463761265984232385983861532528960313717975785143406846170193183961965628168238001616029071704546334980177118351438373341164190262145983209666407982678440535900481218808288561023411705290213399057104196470158097380855466914192468503418710037675134030,
  661499813136464057862106159472590098552805633221812575902837690146988871872747078368161186134111510415358816218347397469218,
  401419399804930005767027137162052124541258004311010524628754259687838684876863915279512733319722784395547543248764765332104616138195476947286401370092854180122866224116191227257708468304167019942184232019001,
  29662677493729874381056446299653553286649177230400975157096519272032735189816342,
  1533524484727720244302270046316264137228864935310992399,
  1994896698788641208942220242109598730
]
def atlas24Chunk_6 : List Nat := [
  198681197773336177472276608259562756638014391319704375506104522714629286246537772220613731684521368882255806264020148198352023816184108370499739079650903379368509543606275214215852083121694711039937647018153666846792063699120422131444890313273646259727518571602338120016664410416673589705721417242095838766293931493414358744709625446409931650533302416047663746105461720594150913244538336881679964573440708424052995992235253069371164231522189073385677866505872555324213119180836493485166837141237854978916840189396672126460508798453757945297867395664549001703176921660816701964753447969925866336867527903964931127210807421515417377256081562300613377500190431079550754254293235354894889571799320789935185586360788672225537777585430430385764229493457984298960737416863155035208143412542538838610005419795637123416102688134364221670145220964561124427097741021617454331476848855016142647477706019271478468834240404340758113761311400126960040319276497016992704549307311852132726658668287083673548181694238716559361545241098648859,
  3206005877489635493832302373966504574613106102290636743631034023998541193321612743512811822514048567534516442353926963025811200174827413094773334997612982097916845809735339375643345927299510037176111378681108397967501252120920116186991166577535788004264720497451183734761713370960218170831495241807523718353035169302025214155301017985566427842693786943594108885099690096008448154689156034443000012004375832708890632720563838953313404758956274186003123872518372461515756282192493013102781056205982858,
  11498753131353607412022219045824852181028811024853835546011577604714578350715550916730212485606620103519027706569215108922008833528125225360585063276687105065315062633264179672946614652769434047749093633261236329007922196703964249842867289173573398468866135292187844274687225510906195999118426434835339265936854724357368238822402544072545029910878857293152762438023049475374706584599988633536901554561557156176481051539704889099415775272874364027,
  515621923347711731799266797131452617466313620646672968801530317256888112438992769066815955839190725450783057861622661302580664714967581287793193761560842700539810879025109174751096206960981273686974945231520504782506932298794429985276959310745665333421378565652076884047535511698335880993699172279846459066009376693619846012733332443643459896489342327911007050901079494454349008160493617639579708128367,
  18804004810318966917495575528585543968682710131989361025724524632732465687574396577942098237520303016574624820142309543552289548026696948720383266578225425085296230913224744053596842118809405872088771465796608298707026605433384586788654065784484957297024259431121419764166825016613758348704408586382463862725052311699855960752437903085021673260202575090750469673053414064131564603542177669366748455959570020902397945340648165939485336038404161321587203219374250954334750114324613558240434067116531278611597765446293967518403689854723619470635137820411781781331210625685390907517824487987147871139767772887520875966393371762622927544748771643372290073598868958854441631343133909967641132848149221230556285423489792524411659319049751655557893325,
  13303371302567211843320268892021152406731422378689446532422969584003489641610712825470526210993662896933551321511882830460155641396340265816039043057022381354996235485010053848875208028708666217685344759767768210005728053602566477604996093536165986146950904986703473564186293369582829102585735904663596100062090503526309331462712618781921297895703576267643569701370236958414655143665798519144674600169990368393898781864582593620603535908032679940832748652610019030061411321285139834839203344429479331301110775087229872628646078713248411102625805537401114670709794826010155418206355884105525275284976988250684579651047647481069383020228190623161629410509521034270813029747663047868,
  2622382225052780656558308967680161288115814024545225840790015559691837180885539086009381363095273492056838273244516669207708798805446561663073677701889592674324862725570274780742833681334316554818874405670905997293999209122622454940255897533194685146575555122386866170584134557799967976879582574406798871135979013590643423113656719359944318167599067068897175897548731374908718599592252617248877411771776231067204969911935337239686456427757862438691474007633597298470803375905985879041116484518142526249072601730863458156862748555130150747584004927992540444262050125994709142547836074047457760491497293216529142270046059469952587153492444882675961011,
  2744903771585028094070228646390781545933526988219353201244124020180270851160284001125423818217694660533793407924685564554700170119741694309785959057963607398348468728982162535528916120569513376428954899369634879553034994630760535065422414702918559022213347555482933365912557073942615446738498300866989140,
  82429645034496365381312715209927724543770066054687231991953057170586301041630681757604004979941241956830059080668793288228327533488132306291889327734308038257091390009423485344009941559750283883134846839360311601644696093693169505170606477356479118513903796183683368176518854131902222570573158411981909661612828340025644408026949510528767894454743064770898254975188860267323520167368961654510468907621545460641514917163335856887295764173056814139668986714761418622874801773856460527813847797584483050681845507724474182464621018797477040325698164159678089985179,
  254005954853389200480149746354059600497037273260641982294912756556001151290873051536917020497973761117281003075273691683972219316947294502703221442660323224467476046286372911516074493672472059790321582579102848317263573986066767274503265123081596028626002031338575137668472942074269791531481448995183356373344586819676208717832828014760821565278909475651633709570097550905522713669547916081887955276128582540899432553897137356042681701794016379898648920344201078289486231501232925906204540306241560393003994976014364622802932882,
  191092841475584238400000475291466737100359919697727637096285054740464419694437522857250369218896580131262050904047407383360760871274886579249517749187803719433841291111000513174995736172249775126793776590527132469671665000949345184958165639939674960151762252836841776218849239450214735548164791899157173504048397585852362014443517946768443597257590619102317397815207244973319167528670765966854518479117790470110755244348639953080424427309625238933171742913530121135474880050710107667765922952,
  305305022528295466895959461922204752215134019398397970981374274252321581341439966465919773787983368183031201155926690186528323818601443961453374338009360010289933931952512953641990936538637494728183023895726429009770528891685995257269313,
  92599420464542045090741495794987354920681616604077543145882430565876516633514179220774554937399571250372827774226664670919998382432515064449999612479622039777642629874804517171578931921482525526495190574724674755656660571198,
  13600656266386086007870646171204495124762767955643044921375043766947985504036656886086751503071192443743587230176553389443817995261931903726641182883179147132493436965220679519092037540839291386983016695228103097077454807628148965801227516663878625135830203394526381986646842833820400558089455469910191513057076336370565542208284445937762817132281181978451473435822514735711334610219409038166512179469705008311924302906837097590,
  8650700382340002830130369404902187735245168600958045280510245014002734565398263050975547191817685458160647999021201113061755166050093697142339842386518496233471686812270757078070843314037309044980253079978319897791885776612002666102269149676681949226251023801917293175169705659143005468364086157048985103666969218619212671293681320871438741804907470234127355334925697760710164361653092961358286277481128316017,
  1168769002409595571164501534512961102483056403123559790056718892059085866447015515007039197813438743977733042415946630694043093677928865799643603314475424727043724360224850400850421809119536090166,
  17230040228085825036364213373193143118563723282072852284317458980897050562208430280035970721728136577367122606811394416791647361155194025317752585474075709475335161490843583991454085507234343947673250191242078376482220477736748407597137661734176385001914945745063613910033972658672301045698823032850350980381157655093974542302673984800182828757409073251768882276,
  890772201886333839211488274039816756107714948061149264489686940187710311091964472611296335977999939319110345425054696327409519800138915416909269326967714691003240962080886690025465447591510484974963273773662619288154186067889849798004923785465126489676183472913868282578265056751771900781765707679456096796960389439367255676413181674589,
  188628351000205987638515483920840715263985079690780328516957525401978041965287505290921652129403827342705014034423051515392925570495633144609732513178669556605251950395548613439889604309049794955463856536590773043861571911987305483568933894281401298287093393142459093499877358650961943962499698291791300219960353879,
  3123844543890027421346956192984146036418095299569285877608839218982201367311369019478837632519839101367499246277467511443590218934531226358271016,
  11098125241524412208160854450815836788021006143128422520638753620208411130193750089647858624190339062124502861994728129184707660836,
  80317194324583838394843334751780255023140573199936570834232488580209737679676524881908299108091297865261549833544738626829314556916639735705221822799167522321326141266403395774505916975913281138344939811897,
  59312689344060152671779942532109078329876459782212973122294018566806142852275222,
  71277508659263827066191189145457752190239423831272870927,
  15484629272468484
]
def atlas24Chunk_7 : List Nat := [
  8353382278174479958148324535313393974081467443981894043079385521734619044549722500020770169038679593106366979303583992251806205997082472622381185653236579833581816412818764300566907281376941374704171164121453673680144854113018824305670739122858594949811015032069793896938237732417119176257932301064824377470439983647697587953792933232357771457169626928847257256701579421119525696873550014416659982819323983137789449861116874408960214067620279256696308962579023729886563749872902518913161357876674527382197251095976411278070752725053007629832214135807654457370129331532417881734551733649785893814375708875518768732374633727426351703457893477780031176601887535619405809098947747356940851139521580019802721000329483772122266985995877656159219294552211768823144930854255791036449658929438186159025905336492479089615652159304070405665706385903274240326571324063729692948537879156789788860324586427850131570063286526794964000037725425531983608825162664825550877164325043718436765514071610629211802148976058869570479492735836640128246539292954190483709929446650668299803968033190904591398975276906205711787785547175055887387192782232922139600569582817493977733939285599738451129996754978054751069480984653053380431989804424322168913688858179686642235538727982660919394507633591119106840101663821859522287262091211130039082863622351398413861840004794823564531936426647968906290555625030297487498908925112776777668282869050367565583670503235417657313771212116876931496465129135742866910179951518216006471043253529508678536964339089264509018849886505229770659361203620290246695208112615783745464433837313294931287370492824013962113693185308569461895897865162725859119092245479975556143395807517090032377260875741550788823733482850069415615579392357863347531958851298402868905502041593919046748991247100687119009798737459349809660925051360282617248315684839425944660962964482976728645831405443541388442037676076966722465507773177547027224031045621120202569152134315265800854807008725886949410210522457420335111143141102305167752039984,
  17621787899317079743287229973265396504015602883692898854234601341649686952438039253356483430311114959903663457464664119538986777841758473730311768493917056217209327243942125871407265474356608973763262224906151291801568474866971617884662522084902230876480028935534057745393184399409068449306007449071317742163583892033001761919644185164150718537771746145156394831086361108523341209363274148625309379926279305520374210834745762228776366375109095584011257144990677792003572757976532029047769255716607114,
  2092016447681264873555643307213181245586749300710481724153092451271191207173714985120716124666406114473350333641859101226813317473107267279560051352440900011443458791234817269518669529882016610990769757007408917502534528241302465753868757205855971907177126048946999049318826219552761131321562473111553690755114104577603563815621280803209753215603308033117921956813045422303541560261643963956926515441449024629859927480452687413137487673472087163,
  93809261935296495480024685314528394857049535376428435894923478787931725758400673573497381974399019230402973298351130842948191405932247590922566248314150940992059331457550288152667782994478898900866633167570877037147356925026732621442809400517286640807825955210300757009455431871402332347278733158448964682527264241223566869528668456149486266340356453467305379697735012748044818845629149992656514415727,
  1184039348614287987397796914817543703764812526561064337196935203754188303049849361823205829547861924884715034256791050200078176525795789018011355068891380997982125458827241864360860388416145770360202254693811515207874027991391756894053391909925724902593274708079137126684454758545393797187118647975440664190985017610829594745359380441647556307840731039964478095414699336807,
  851011686813695272108524359014550990115255794832929949755934149328135232312124230328865104959153323631702304169191530462110821089121922535746807906392017805634449455145790392481233953530864068756402193301522414735010429218468057500909977733855326931836216802825966580182192972316563798772468117639390374376445603309864701587717979792082870848947034092717341948122025841018746549677093559385382033218712198039814793092883570631783436006380457676810314204919392610871886270353473199188434418104235926544145830549528778128051473156748529446379023974132776667334885881106110754904646730044307760923665523273231602053153857917013820841667189003614598611509509841749584597137822434673852,
  40994177844665631514419156739384860634610784404678949199386062201290461371391984671058654146029909460686698888099495020345961623660914228147137285228424432253972266395333024563464130056379419653171300209668535358896988842728099229664571036378141487558479353222890073756652589157449077079053075253716124911553697212402223848776699527929029433405747589786178218495844536629338813998594191833172640924441493360541621455499264150394070170587800556527432185408658602447674932140889665936378063462773830421044102745156868300319013253605013119865974726217073581300436058840595650186553696227587354015717680958829159439566973675565005229989661200181320883,
  2744903771585028094070228647152442857161468608715578165819454925609232020889750257127642922439845933895190305034344701328166056619295621340669272461434435892266194545182299468258717317815244663667993529448274043034132533685816191707752482158324612085800090847812073828548047986531477287263009534807903316,
  453073942132405260192899491735448526584351617642577931443794570631755790322852472253590615360045352689766986763869513916257715465519823641502616617332206925808668987636572524036050640871567413600686307826301767503953417590628900009747674543124535769207305575183871296998389127596331475648612255098039634118717200591747810006561146665025249641636310497011649898581132141214058722313766797865159125358589863157615713572832486394873574928445929321996887901266396032508195944835074840931348421264374049936592901830803293842137247868087799413830207518074768614065307,
  254005954683435483134511668237756267422734378150023347251292593640270836058841878082187997463117066970564999037749448218284195282047638958172808446643776471890423167056542676966366788978621065820496373702367142513081893869481812782281876468176494487544960240203052152519418617067291183585982111882422851480397036478199293033127239292736377699357737532934005503546203882963124131906848463218812293719730027200126618463964350812832155784326316194461588786221820367503346947568095581068764994353119128638313368957677482580146916498,
  4302194311356708921700988510642410660495347270035848477451399419770075146596525062842178424668903027574739013949669058983391672933340580580166764251379575309973768666501032958140033534300235880086724189292971663349048907778773411622703786112824169708632384264382220550390231528229650477739654242228571953672880198447413395364344763558623480638809436685388896309922307642852329522661348123226022407049990266636037750557183716744641694802901269035675465577511993889136008147291790542854060062385289,
  47696072891703591377341002807684891243972803316172547240062283576579795507938049351519742065872736809155984122965258579416498643481550266121518872828639088431560576680904648197620016079744196865989160697047750563306812243088708441476161,
  92599420464542045090741495773379633892456496018231259689086640950192324421028941290172885141682884396234608558547267548792030026594353387205270015330242226293955993040964857540449526454654676149504033860324286721582157532222,
  1814535023175241475958286633175109809412063025052187516050396868776371964027545874523097960885548849392162814601278963721868258991519555516503518334532014415706538751141349769059458669194724151733576550190020604691608482256745847504682433377404832006018404807937811779668464206010980081351048411307338048326156960270265669707258635578886179983413725130318214719116516093977513275531246087694339236604061686335348370697210563702,
  8650700382340002830130367900392412411667962731356518529124509907481044087555584218149514163722086245353490248411873859388204429373094525682464964478685902721374864806550860077351217866493331265673398750837176622164606845525045651183864268523128042667563453353121616015950891876825639168688536234745240604939768759442726008601398225720242834360980913848722900625887540054267689563393276528697019695968611449969,
  1365104427318095920491391521052884846733348653716556144714037567510707276239845054953988801419853222884688080210648286296629422037817058539813095721052074490775528537714572829857806190440063791315213463877299331697199544203142651064831321533479558836532657520739312441883544142783197718423831210709462348439093148554424366568500074819055729332305173242688280751922219640040152455530313419884,
  17230040239614331879550578626864866249802821642128314223312276100137372279349346167000430634598080248786428659171858987771868652492255638803595775637687221497161213495170746422237354891701430622282529854815147052638446164064452065753516013972045614692622341250035348669252647386462488564059460173579671211584696798589382879099892383209304449829576675488455216228,
  890772202482343673734530084965703667438093297853565741493673234970087291814821665202553127706836285959371244776911999177313827794112616553848059112799095470056386508077175974079907340237340256500858598636522539498173503547188438742896429079990400086998274696256391498117079934426692478427065829581891525627736454772439815227491102151773,
  10275464713917021584117354612378416419436487931921530420692657949410680634548527490662156457700958001639618322951014900596927586754051561191141634387393172895016390388330769425850215425069022192216949213066129820271795901516434155036737714790728965510730825467524184549691452814588510752857098933723883866446331139159,
  23414447975302614052578666466425516875020115936929883655403304578197701981477070934842676326836856077865601147231834393484476573683637288327328808,
  604566565850399277311175356252274666171230394239018939525628204883338431547362336023469925722567919132778889152323141584180451202084,
  20851521115719251378581618630579758914965325613308910228259210837631680470242998359125285100004570898564478045475951938021195074421512526585140506940921463636000700503049998884596623318245470692776992276803930900889456831744707647,
  372311785212051072300953174439435424614176020750700594276458785677606175085453684162642355036245732933433872780829868029304523532059810854,
  27358971779242383601280558546581186523434801501682077504881782948800778219273210235816984,
  703979629620228
]
def atlas24Chunk_8 : List Nat := [
  105434507289886049700526871006136932032981079800841018022424562556534298291977248386755555186607431647804693123940713430611407716241511655071681445082268268193134739750920164387619013099977950901790342259769232660553637826086413213029497595013167158383651602935474073551097856001773563380688913842415245635456741712376825114044186122011801042478733058238103547120699901703926715059677760891707287226301527106318253210175811886833654426652850953099892942702900058066388406861468006020135274189507011941330553498509153017528405193938544300828410053894684636779863520743826754944978855530796519005817965629276346679701236227584647954102804748427817715944532960468602280796131625320356242045829675384223224280376838095689473153724836573431019285752781990741693348761870784357673716324232275847000316538700300244049957247397293118104310760561413238297859679837953317492429718725924258710757161994938400164838520755132966454455431903708642991995395384171818020492721714318587983157594184928666408242084355181211890000321337679296899888814503182324023246267273864766912052554592264808266466222942049059876550971796129538634129142156009772894710790335856056511246217663853179403201602968196244454924598829068235452567325076310866050261248039569834711904317747647598973627072099527156669037824931737196873898680856089444289295920739685083478739632527526713593605364633238484530264134585796353497614030217298115856846450063163055599178805106247419011729918851166850578575811434231666050447563668414632831246151902073676007856339488058222839207819535807809146003774197312126028653478398367600310326987240423642532716162740054520779200039569586728746158850762080025706927639277450037311874814223263107585238455588820920878956787815577770588814850492627235729509914314039296922321954464674483613932546018392619039655908532981774611315006899394335453308464104219686835911443317440653987990172012584428150811203595569967928829627832759510835589557176956184632126767888028418642378953542065066392300836666478120,
  3206005877489635493832302373804751245757346949820634163521034710498363701010894842402409594551614761694301928104445784625641175339096369199655212402536159182819786886243457915804578570447841301838998217311369040482659530346704090896549701571157700469989971400314946278841312326414021438388051585500858485887184400059239351196367688723883252474441520149271246266002291241700049985474348476539930021340664717450255357838302106785138068954302694407779617389847314663788718775239784524861461710053069962,
  364001831584813984578550274804725446558094706507092094239651700985629993449059315696664493299927546698364297017305914262451396296567443703206327477326369898613092596099774383212682910781668207422359770234318248027803651999402099726764814675961791823295658691343227887290578844428303012129067121043882803662295782379822620528303383595794583246096684842325400815659344220748708015814658662311583287844384607556575549310611995546805562273860892287304828,
  93809261935296495480024685319261374450779278404451799924714153993182086232276925481719112189889629732378695979018467041283893257534697535418928859436949152925625689231632311604121120421348398278345148300374665814762859048186031957796872924909851161806263034074328145600246679230173162959426521160881958949805787136083729030052368987375127811489375945188980535437560685851707082867448757135815639684207,
  1184039348614287987397796915101302087772560753346648537579889873229060328959122954724113971311385082876183639985263087708638139825952430143180271879357465524944466393763070660588589673561472686690894969345638388813356771473533095029909473789223872747623497665954444753530765856169955355141429960100282907001528410006810500297203702729693974346413047353425167600459726589031,
  299507233749954191436862803975044797367338761722739353328465323078716437143600428638949204823565946222269941755632400243520793568383064400458028162764256130979275823306466324469371410435548007212524904127759944278060748414918859391129739838108172492340334541862322328960382089664201356242603472990647313659179712219954589719171282652924994931157182644802459364110099614868527724272389195210228461467125122149370998222853590985817556008147321252734058938262868420953488030084878254314169949557301860601045945083814416560580008438600844241440290598357716180022817965240994796381539316460450274717361229539625955453210895527804817164879839843901291050369517154034489580650675689332677821,
  40994177844665631514419156749209231482203225910502068299522810882897939712496599938324046053039912563002241694702668457309672120744717397280164975863265112583232549721721019372100250627519919571400563536434400383256336566119221873321340323548144752424853177572777153170167200997785469713090029040268122758825592352620580214949801308639018313322343224075059764346470585427895041121514399872581961607571929934450250952367820374586395824563081399723687821656976425396158903996896431328557386295892627354803804780764990799080771469571204338914679366797377549993472408382310137369424260802401266406000785256928314785040743778260262085720263597035087027,
  2744903771585028094070228646979331305198933820790508116954114927023704944487340000759465451254862523390679329784827182358632285338341059090524580068106080321159538870042563169298576151044427447417582123977917763582250038295207803901108113049486185290690199690950101955838918171098922090838527850974284884,
  3194869266360645414933707195634339722353023366729476566091502100061442265450967058625885768748656474881825727609863916061926523497414211758077611824546254428000200440990273346888998744174625704817179598708875216384196780771238886930585617306605116998810102387859493040837714354637902,
  1396141875478990364524305601651299028099974006158882899366899737216272472467492006773480875585759930349905202305113025085573559377150182827184452505128172641930342812968056384786153519037374682958041741634367999129083405617432907240561855146150187434278987550311346774576678440047815400343100845091610864082807820807407224536362085774383825888456739272203543833310021462077537464865488726261520135668595136587140376577610697922235847433837071515257273642215848623041147584627617780940081234166267820081416405790977302036591152274,
  782716279207703365919823938965151469430082930788803725683222848728078558515792804368529755573605546532580323695282509350385991753013391736592705759328720325083542368516784405552227450945424900703627471617836867654084593311410754608124576505844307269506213992064294065349435805849327827790635698202784138431975383696337962196489512970204826896941070536848800335339594835909026480303399914714135929923507041606070634209368369871773902533660795686160687144061194279147447714511236265889492059214985,
  305305022528295466895959461922204752215134019398397970981374274252321581341439966465919773787983368183031201155926690186528323818601443961453374338009360010289933931952512953641990936538637494728183023895726429009770528891685995299228737,
  92599420464542045090741495795571347319737257592063613095741153467026045786655327686635006411193372737611667094370284037976124818573219739216193704016920037454198046166060015626371717743241704208031169652983467079780282666046,
  1814535021961148000785686666439772098846310834971597246899666650529320123197101839457983145547027163582219945346819084340665232861226167234467957237529517443154739032374968812676760674643264018316985543438706678294302583308613569279610166265821651130481842465515262483235705313434678249355976810827776325806596424485268487005549910152232150298625739658210102966024169602301092872905081716344592062027888829468496963611907871862,
  1573858251342105555417484810307784852680148499886639371957171130900934930575779452130861208639749969456169287608777975970289134893381953467509052407461520405002069347474293024915111033280087432928807751211787475647294515192908321536287405842873972802243108228065123976872898729523522304516458260098124550557209985284641201193399403119358184071726567915946126555139008438210651189698429028183851941572064377969,
  58673096448367467152467072685462698175573127171083762646900149351814549307982100522877701616998257871061597858170532816873428461378668777804645034508352601441513406847006789328594119127553849638787881097007315015065354564907541984252910054555007290665800570655714154878592762247800676168263825766870328690089150475913035684748538673174058946987048851804567688980698713833744419163563758140524,
  17230040239614331879550578626864866249802821642128314223312276100137372279349346163171480083669950795551976654734668443305466079402307900680098747140907041202083118467290603123494920778717198450726985716309842209924847171436382148818305090008610950847996299586421005018673411971634118686504953458168750686622802811630809295044300996276810331153685702642359096420,
  890772202482343673734530084965703667438093297853565741493673234970087291814821665085248177256762851700574050364026002441107372509201603480633557389899523693411106738496009314831281831233375685730708375622207232350955769333387856743960462308918160523837472282906873643992742059969074701974418517029224996063551091133466840727682547897437,
  1036794353447115539750314046759041711419235470113277515245970596112871916644318540570227286205867986394169771740623552071766750113940957094553696981261933265832406978600295861820491640832985069526343099131296769033229304112439746554738773710918381164487048691140032137713659139809774407299092700251784080836071220311,
  3123844543890027421346956192452218876418775558980545649815696554182367037629266751659733052755965172238903380710004696472810389796550646224129064,
  809664235754403751590851819974121251962449322275958825453809943802537575415735816680170617445136906660456079712703070338085261169700,
  1553560478608442231569109674890245938482697864233640760407806135061144032460415355697101994647773676281663319481011097598202397104593044336889818793489185034987741830798382237795816202022765449150004890646292747912629215833383523392,
  810995840436031865388891734709399232466557450255927754137464995988234143429473655288512046471821765169365269306247720842008441886042358301306060851040847234694151713838,
  179707648788403939292084619386594179157003,
  2001873847692297383568058096551988234
]
def atlas24Chunk_9 : List Nat := [
  2175091074345895806078812698231496860089912463416100970347085837536613639699034815723062293495636895347918511046565197378362815695160454604316183352966137882715465180455730166154807589314600056642821469897015024167486318614313160857038613164912534858327157334634066753829488843773553252854292692805352816702542786406309002885424563925538918217917982670378042360294062761194430264839247381293022864819467699691804140195960695872045359604687979378012794336854196405758556296371101167122888102371170564217618760362995945694783227935231054211230424054202604547573357565271489622146653088936509990518230775599799461365934445482203094192351529779095989600740524243138603705202236348307998327053675862714959422722703615382191606720084285213189882397203286756478122792092483710728056313545041379951099982269071975534398763533731192815684821873466321679784724604555787130721740716358267380643246248069738074079655475507902245423409029504913263223923238580424590434697496848068268545294,
  821303915467517329394326075793629473766951989234167782334774450396675930588605268724549581979454093463936241129679514513302303496888221104897237304732782779506982172018756058133160904306620312667698129668083031026466340954388533191388462374782608757944814233874160396268335047402571334066520514891754538522143581398017023360758175059768507393880101648493166912485417605425198555542889460989985029029704699933192497947601887101177141025333666370126768352006845416851225878136927528773657349197532047836180146245129229621876145939696430804799197736289756966383755043957982791948257144473346591225814992756486551487226395320405439658193492686054266925894580985076617095671685090206542790620420719573999198032913343919060114385358512306136330739116583562198858858900463065745602608567031879504541870023335955613427933115142011721905189277919860357212450177682931330250667742255793160988633425394332744334464724062516009609813324653057077423054939520535663649792757117367258572081184140347438893188850964,
  8568899369702460922083914986345190381923325135710133142131066680406799184583536579036033658395452520013528224258514410871345909380017132486522224273967910801890864690746081429210207842707069132418450008412782288925218259565925595980034632076535812501550827792225283842420984970136914359223432807247257484887743324608001913583354718683044147463637783527524402543569096042729183478236418107518774999472088165200936951488433200169721351883919277952124,
  6000943401684861150435462016196347135885916234635564556354546749546801635456718785097397437996000183314947566988233645998813335406051350099014941766768550887691020900581424899376533296821439229738909662599211524588722629713034628472179523191565777810562872238685340719848224433142225120371913927015973410688702611989901629355809755124639173147455849357144064569245125298209465773960355877948512394040431,
  6508063635262000617843727805802541608414774351170612007457868777186053421669582983576431352798728269854150580861059350255726879582260542195485549389795922725217900153172435215233757330776396978340782527623589437613413353631574573827431645134268781211957675741829860242724064143934120272050977836321482029781136294514517911587885779051379665878760481503675681814602183052391,
  408428623210726570697855067950303062976887888021688376597407404969987235942567628079722938702842939779394459596355721886593502858215765424875679709570913756014329502527359792048631589827878504153350672741324039278733057005220722532700390254294022105953751888487624053478084954870698394719540416710232144795558674229765516666396278314438529905772467035539958277109146119918568413511905104485614482357645204204515353405347342805166087769921111422164302308458987266771456245861804489582954382919925204412183087650678573075149561527539297078428388538509004182631190175639664802111856223698517242070225260237106190955322053744606306236672428538804023830913382215529348939935686922233449661,
  2622382225052780656558308967680161288115814024545225840790015559691837180885539086009381363095273492056838273244516669207708798805446561663073677701889592674324862725570274780742833681334316554818874405670905997293999209122622454940255897533194685146575555122386866170584134557799967976879582574406798871135979013590643423113656719359944318167599067068897175897548731374908718599592252617248877411771776231067204969911935337239686456427757862438691474007633597298470803375905985879041116484518142526249072601730863458156862748555130150747584004927992540444262050125994709142547836074047457760491497293216529142270046059469952587153492444882717920435,
  15087343540611844797244914784112564533774349819074446476787870910233876523096806418929727849881735217074505987830085333223055597534813398742887951347081826448566408308333487058992864930548398458992648756885828597992188188844878617527642409792703374280528040756087945772648620785086936292849581264358870100,
  65065357707589954433741776119646200031181457726295351354836113865494229735151608715677722719905270372383744876396539712507764862966030253425245812623033907609071333984768303689391199950141826992366117817707577630677450249234740613557352098405801314771109485542792207563075358563574862,
  11551964713761725653089757507828468782948392514065302580591196760200086560565474120151391571303670949123875499161289333858396136653218128967333538092569561821741378898784336399649995053674798444709570580532939701167684889151407403659857743534514605561763394010863859593995850890207326621025124397198482692805118641246165397837611476849986516776651616124045172297011126537488459785648042133209806877107537449895330129911555163209107842092622435074782198461878788524224854705978720958841268477685033221977310796370660396819958154386,
  5866767481280272378725961840867847305771017586539573264417108956421592887424954336892620847001352675294307532272826024901891896093853352768811838341154276484818563011413380439301677900071120650648360381400941273544732154846791664727885862093547062052995073523093049141581254156148921375857736198198418632799394186758030256164380147590113946599920900374348168140039514479318550865439842648547468899712785931065011525871652210339745856680283516594442392935432723957492142158640824340762694948770953,
  6349400712646419114565180935700063926220457575476316256729236167335610122334792385031633736093720808676200689545538664154284461600490170705342829854677046437454904199291614792552086458116550644344931001111928177421536662914178951534844818654800791137221932495488119811018322095402280112203140886104075241196762441261538162130399554361233202636023224812858659739186919432551247212663164498340714645897572259175159277147320144884814702055280928678890993527767363780678808706,
  47098892826024375959642995044290148882107074611389680196327482732212396299047808822947180742382425360830392417639440633448024700384556394564878489440428858962482170793509970020666955812989794246131075196120785327437216731587936743394074749803771705088082384010139833711500624374949301945905169448008379312478964011225681406441852925012024159353313542528443626362499506487709955320084387371545456305938800082575161721048345166162647585880199800032380,
  9973578500710462469583234562712556343548259522811094808135310836472169183513951688914813053894231671980514388154535723628759299018923956110994158084348258048944043305139888003811221884665939219258886733105077246928056248717553894655402609556127104249352124492421276485445617920256741757237796206509426212481241495159566274663202927581409777269583815631118634700732790924411513493827156077094392996701976991605352284257937001590,
  1573858250289047328711397830843945041018879060862097347425160750550203319900665464598878936907977938693144593939967826479759530124370932890473614315176137178725626106368393778388272526987076172239095352935581302240437431956206416574391480807409885041993980722730350063596546092292585092661086610688580941157874042416010678608276973181298119788308163812649393688841710380051831555463169005925852834310083761265,
  1365104427318095920491391521052884846733348653716556144714037567510708097184076231887553537370668101442322750469175248845261346727317203687139118264072590657522250827502114607838219103995956652363859022009966295178082672925056034921123972304493284387828291492264745131544785045849509293378335080015733556629440471924325016314684916584347132724624354854774957061028100832818695481597947284588,
  17230040239614331879550578626864866249802821642128314223312276100137372279349346160902472349786614955463391694136919529631872181798253885350888045476849022776677605305233451359839266468461488899346489821674331144763682944227565374198885209237964316429843367525299451941853392295800548247850788628926009508717835884307099011302270137502652615937085267321175430244,
  3648602941367679687616635228019522221826430148008205277158085570437477547273509540189176534043700640565551310291050505998775797797689767856675051069028449048211893200879654153534533856589368580328028939188642699236838491390084458543281794007555109274671106283056368217448482770704935777648143049447422029943768570100958795135267205921395806,
  10369945965336503384936313332902009744903734676164095654366848566146897442089820142127358335728904313310291391715506231531424342430622690107135811631027576003116067402517806557257438518827166098548751876791387060753978948356488964591601831601568582305966755183385488550734125321727130077962271285391492825781897268311,
  3123844543890027421346956193200857070498264935237202241417705917141137111381009818121411239466892180591462628112004124724278002455771656937802792,
  123085742157283808396437578474066183983888879823858860385705982923816883540467823102144367078431266252708957348244438216982530191751083443344506322500762377108670637550068627460417817324556782335109422543874311573584488968058900959783713778185188328117091961928,
  2147851908242157312085308817914163150573011741922680569152348812463552120090647918088215553647188184288477292058143776,
  4152301624996863582392206856669081761728733684094898264026011572082739257741510820637807649380869397528575176857705021465681065415799563683411020141477367639220772712884870290885682,
  529199478112545728642809192376441521465550640120789300984440943003570295849516715560077249869413982222276664249375
]
def atlas24Chunk_10 : List Nat := [
  112449572952253822002473169079214320991254466404937840438409113328782149926449638291154263040456984391873550666754715631958373564876181373120828581935465046771539028647846068236837915890508277614422024902053122504176962629085191723837062658016206324228021473130214972447377714553451742234978327623162752875651675615549838766797319011726471137975867404832721911947482604920595434533190742056051800999225471610421445583149826754489764775699418310693696592618396819526931471455422899996142945965024211372841842519543392798949805217740495127837939940166664420290319397727754889998110644212651957276729491058161602243443495881198233627970006472482224154029204408431757785470310132597174047035834912589578671878825717120875147372110475425096398725601217274804907935639351858367732899380523384709896161319240320539942973918534457372402454488831044624120072844638349781770192085989641568416182246508509990761833004143143183510854629857675415700763592714681607,
  821303915467517329394326075793629473766951989234167782334774450396675930588605268724549581979454093463936241129679514513302303496888221104897237304732782779506982172018756058133160904306620312667698129668083031026466340954388533191388462374782608757944814233874160396268335047402571334066520514891754538522143581398017023360758175059768507393880101648493166912485417605425198555542889460989985029029704699933192497947601887101177141025333666370126768352006845416851225878136927528773657349197532047836180146245129229621876145939696430804799197736289756966383755043957982791948257144473346591225814992756486551487226395320405439658193492686054266925894580985076617095671685090206542790620420719573999198032913343919060114385358512306136330739116583562198858858900463065745602608567031879504541870023335955613427933115142011721905189277919860357212450177682931330250667742255793160988633425394332744334464724062516009609813324653057077423054939521300227769313425178208849560888822867329095122727642388,
  143762275607762042621361011842483721945650340430418173891062779390184767478790929944290429070426021243546576282273448715571744233880466475344752418358958226589245136199917458559465308557261920741181398200307073336848237205706224140430583619109572424002500365637735702445765102481591755080870383860222094874971793961089347446541244104401535282967351136089714080014934745746837790439703300470558246187711952856528919978251302822628296533676204138441385970814,
  515621923347711731799266898924242719128439939079168157607927621245547209107772293745013904083829251479940537096230165650651517524813370071440717055194810550109727334646310741808542329882699129112061426775084651514686678541665508334576027410564715283854789377069696406077252360484274958669278618359315248334959931876973153442375635665164108792343600414010849642476271788486265278738738791382656829684847,
  1184039348614287987397796915093834762639156570061488333468842392812919908199884823256185900227602353357473145503971307046706641601046000282172828765071520501729576896580544205797951985526952241457004636029540878182248795841214646888311023222152936912628589867202590428607463653675081705314385579234712077160391847785177211288479057216617416732141861818891280568867040175207,
  14944677637842630268560408457200968875707075167307145966742317168432944123959292091873735548140767936970537046643825748505183028152139686063422706690502483420353165550865994793566569067504009988877899898086192846695006419608898927269541669164625940645857341482036783617403550786792236474674630560614244057091191013832875337330469122088280173663,
  2622382225052780656558308967680161288115814024545225840790015559691837180885539086009381363095273492056838273244516669207708798805446561663073677701889592674324862725570274780742833681334316554818874405670905997293999209122622454940255897533194685146575555122386866170584134557799967976879582574406798871135979013590643423113656719359944318167599067068897175897548731374908718599592252617248877411771776231067204969911935337239686456427757862438691474007633597298470803375905985879041116484518142526249072601730863458156862748555130150747584004927992540444262050125994709142547836074099998206716078165494711086806639820235381220014448828244071287987,
  20574137302285731470916859543871665107702162871809983993879499773141397962848272518455254976236259950836987431450462239025956188445683024913053331258814679871213909647401290565483114267961337109257856110735982745641959907700551160869832641582977635053943859983451371158548144124784472156292252090167917652,
  3194869266360645414933707480960342181751862152084155083360862561490720790044047484505052029786189785962817080493366722584574856753141150815259806038565813415691083949792501314231283999594129981470687611457210459793825971891756299856683448921285339415852898572665446014139627311486030,
  254005954683435483134511668258581323339671009186609517388828412745406073161247445967351758238385644937227085476516445579497593101236090555340205515687128349454253338996076824902820227266081885674084119815202186511994533314117933263853216825896480809230897948225867206818501334761050600627115877248065624551384983695142349603625155281252861651977965443953812849442982660269897458864797568917013321875061665345322379739323618847980371721699664511891751918619987631934068187144968483627056707325030647624128247816440408467272895634,
  1791133284494978523194420062760668049397682839660901788893003121956838813061522542562715644502052771390544214236008522380521309091502322033648252872249463201263106358722388892320070591484558537880712815765072358673092838991583496014748816451855252549,
  47696072891703591377341002807684891243972803316172547240062283576579795507938049351519742065872736809155984122965258579416498643481550266121518872828639088431560576680904648197620016079744196865989160697047750563306812243088708483435585,
  92599420526499709632953788134781468767795700572248205596252151505492239917506377707952839195236203734101444228290483890661100055081187613047810654131472406611753492548015670827408928838947343602233677501593048355791886636094,
  1814535023175241475958286633175107089921633290520897194012681201580278303934745920577379332580405198087093426045947355079494789335969183331572876103981804479034067540173388180659430347621874104055722318378417950164364969819313598944347585700519319292603464963929438113618595573932622719024431192932967703284270373677353499791796273722874281020964992103577455246155528135772439659961348686097462720009568880173601283452379878518,
  86523711504527806389951335225408587166677433897697541127688300808866495466668284923446782069503955398080989476496727546107709478671637828573617036739082132694409264012702290693430329180209170231074672559737627078989615873691597627526004262670330719197049877227156108639382017018354907924150107719685489731008289766809581761898037956251431688131593347715090702320090811747156323087091271576630167343485822176369,
  2729625969767377297730430082345532634463617151959536794118602382619036405786469964708274465379273207125954126892310322512954964666309067087716110972407077188334510630985170595196891134698540359663717309257882695982805631296922533411759416423129048922711707808702292922147024311173999734390388456351823313083310059035784546383577854350723808397472619896884220229527377878507407024959111767148,
  17230040228085825036364213377431034529085536932736202239611130741140151230811486873211085350404458248627180017397155346757759775793834783792542193142063705805885419726621099629714131496253280966756261406678444573644120166595857165335411798387133352736257009394282442037519956127135703445782030963775861292373963249868680905663815121419538182057700682223774092388,
  200583926808061588730445112453892203173940220738654750471885098695255291271992903638811896226513028709108434693649344722792454449755255231610451500101607453536412203431455012085683829475105073356873707526575159972210325751418654498428579089598813599993951279818530605690438702636542438063039331041061829201596657212195307962523901292823641182,
  188628351000205987638515483920840432561810832392843000188352206517757869171783159188393448939894900961851902013259716424856359725218486022342862006506614682729737753077311297483831738302952238066023436800771056034996148801414630160400355985484651867422614251713613807582912576835460270808728231192708492338863574103,
  3123844543890027421346956192452218876418775558980545649815696554182367037629266751659733052755965172238903380710004696472810389796550646266088488,
  123085742157283808396437578474065999510672628726724246824317386897289270870223720547991919223109625514289517613969320371025442972116058970273384333486295856394829336778599821912306098463215457632669269789048141263730666044794345012201505652881446566803068179528,
  39428461354604892392788622324871641220328426323141967187942201027739909961880339354256339317796706447459608143334432,
  935014544585404263204752952711480731861149991590751075040729755493754253806208635719471516871034016769321021688845144772155897379111924553321577615588480719848486875386391930848801721395,
  9626089204342338167219803428053115307498634832231023090516713651975860002037008710987213450833702635660794737695,
  29083896776799294960311303
]
def atlas24Chunk_11 : List Nat := [
  9506587415862228341366363731295566470253714971350788627795567285390709020105314952196777797631344796564530297056825760558302559229455517953849257068511132333070616875208050294916956210906330190157224997856332252322770863772667600263246241970040640265303325538757801005730821138927396806343635269772937598977101125681939470095295678048437257618055561604414309553862742458963662786569215702803040918834554495745374805784707111879774717352177941222701088310444188004495300564987036522985979044205210178972173306135136598359910711173034918554607007666038379041342387863740645888476065281802025428969437227571982763485057151323424131516047972949387927355735052134558204650933778046230272322951396349828805782647814957232972348223828863540175610703220673492730862747406013645094827832745475803517866008524271516546921045079053944642236661992222991468992732013114639473219562179873542943286893870579882618006810874933254533975940270137776151326297282148259358987928172818330923579571327947557628974393711407743712988249376242719806999824595661107255215539502466650186797865334391214850573397493002895870819560561995991132758029003030751976499501605553354821482413478272973894976461783730340156365410651390185863296591361118411392344958697822387844764978253610326623188910710602127679444489018059782780293927800766465068952890666304807086720948233594044092819919345732728143673509547549816042335694928202882945432260306718443786852143029018061321075415972708206371841206829554535593492423982995025794446328007652429871919239601856070054393071569262900954056972614010130112800867733113831485824844000443228129204215593997524835162782072740257768161677800291114342848219454992638626351894756798937265720158965286805011975254082044116407133285528057482849900629350383595398717908830053540813748799785819814062635665322194627258337013096283590278117841927714016311085610569220,
  233894305761611766513167547648545655529274368975183380272160382329820857506466311069879147962767833219166282267330149143143255296064980136130059306354948657276525605092479355663412512263754384661238694098698648329870690523441632025839590959385321657258105305468714192864210704099641663094746679464634020510543533334050170409031934388571266001466496383740513007782572809037442459157466083838350226927091645302252232877072627675366840011478898448613351942540251648608006154956429913636959839968592985226,
  143762275607762042621361011811658869878622720810170845175443709717207456754353883019098324511092583542173364450325348476320619237321302303873945376274353722963040687913683772876624775589306024928026998456248890464072365883365716680493296026755748979481655505883844217088091651073262138336326271968655475287222651847535924322030852075840509972381171932848142772378595233192988165650510829180348824211589732873687452340854204853002231839716276153657755438206,
  6843859004883031346202074709550768561705349662400237638091184201833023913254871751646923750532021584643315618657656973491700061957525984927112336541558189602745132707171309185337812957645275836960047221016814348428452859104155898234844549868970294394118407949587899794536578116110327773810717520445955071114805175485952741262498871387190961082881259922720175286738682536761093802608229514664778393474159,
  1184039348614287987397796915093834762639156570061488333468842392812919908199884823256185900227602353357473145503971307046706641601046000282172828765071520501729576896580544205798256316558420694149695271177772189146749428219205506895024305136841769514648234457320454869839504937086930766020923762114614473466351415662539311383607695294696402171952393804146967441537266525287,
  14944677637842630268560408457200968875707075167307145966742317168432944123959292091905860421658854529489757097215355055100918497078998816907818003573616478813284260990795420813224149188516876401252400723650769091387210990246253228795244732375245420764952352883123125538886978708645146694331029061407744901059316958069728922319533780317713464415,
  2622382225052780656558308967680161288115814024545225840790015559691837180885539086009381363095273492056838273244516669207708798805446561663073677701889592674324862725570274780742833681334316554818874405670905997293999209122622454940255897533194685146575555122386866170584134557799967976879582574406798871135979013590643423113656719359944318167599067068897175897548731374908720174151894361968300772216322457401218895768566337813655890226313673462178454081698748032667473726501166611863528767153797244215581696390983954413702177492610876880734866296965635906599449902347853011295396345551386806311822896951297642733600404193630357955604121445426287795,
  7529441323907598097734211806398246336664012399217499995944198075123558724414357783128070116637284593457546423212622619997499671023141190329471266803061851888479562170537315028894644347232651752689466343015002253643744675857349808815081202710440326033311219896249979507320371284866565206953988248587321107401743882307542655130676927457970024419076758222642142009325043466905870079304250870649124787870775191410053332100984945847896026895413467047820716488215563717623668218830326807701008893283517033258385396125473517405077800091277024112907834341410195849882270014290278782469384719083931973524829417508008,
  3194869266360645414933707195634339722353023366729476566091502100061442265450967058625885768748656474881825727609863916061926523497414211758146605548290069870071006253767831645862160754246574766525005745419394228201631030813861354773484693762484956149680382434364079276618097461562446,
  1040408390383351738918959792964069474061701899746999654267419365119511316347449243375704613921231725603761722272000410144227702417362841321822839195914889176201792200972927155961203538943019424853829851938004330458695858202721861600304322053427667697123749019298982598064176677806167565335827441888281003732273456562288188690424063227974517172454459549112625150544162072413646342923310784911681569960228973716417905911711307047389132839229969616319822968631066822542021846401752240060825758788725469620209003221359241015113387826323,
  1791133285693414049404055963882509735187488883017426534409960020751793674765080339494919548773110632395157477401632011066707410149028593589438453187693652139333876528383776516421641932321724613762443006326307238367371782995293582294329843546853669957,
  40465483178565730094868310055548743872738097487649576296821240682552320340474941196817007422212594097659100952523826575270274182251804057382855126801433939852806634427366539563911814952642701771089534193968745889934239729767622252392577192917024444418239468248418495183490466083589436503773025160759057423684002076014592208055660330518209896252857002430787176071698631648237994504095575838534417012662561652446373017432781937061549400139897612544720715243796312509910146,
  368296995536557523731572247225571243318454805849441161562847179384294357583880397446399688767655974499993738721319584154573423853256952275719267561756397620619751016338183233436010107894185431184385600170364896247476769868117184264365652475875679666004887909532163271624874762535824082715246448653543851276421584181839472101376387903502988970601675626343128272730526552067210709762164163066091484537546758650234836185496627118043234861416037223969916,
  82523437577296295212608020122149817074591959324919733138542616535987684274398146877549190612239098614872266435608592233932305625577475944556025210511027370336479467706888188446753612500023391200435593057159252147867644304716628224606131789209734992698189035036448944657723869752058262721746054379557326489362719223948734388215847019945328309970827530585940852031251568307532579528200000386350473830416982495000344542141832301686,
  8650700382340002830130367900392412411667962731356518529124509907481044087555584218149514163722086245353490248411873859388204429373094525682464964478685902721374864806550860077351217866493331265673398750837176622164606845525045651183864268523128042667563453353121616015950891876825639168688536234745240604939768759442726008601398225720242834360980913848723665190007060722328531154382084167521419130597055956081,
  1365104428231478334210169398646959891768531426172115805346106508977843668501754635390885695301091295867691327079559775354385690282210779466780509654514381992696446680248088899930494573886817305058613630277423418201908917674043646677650237768512262025900152360418210513744366121316095509520980800370342868328188474830703095994205777949182253846392958832615926495158699551620420594039372385388,
  70574244774239539348947817976599114213637010563370402956564311985754319102805730427027336076198447420895734197499471531178587591291674327345548421732896982840224199987742612315942136772186321063259259856983921269966587633717482791290759570780320416376886640042312027129202692188593434245137655956724647090123949680053009028142908981981719983912371291359561286538341,
  175054161655865814198406648844953040347781060598852984426453818857102520228529572042890801745115275540874210062780567859405835572480915024829138891456933385851304928686631142138755662938934291468291005672948600929825799717124258563233333032884911108768997842497963755493212661611952410093428365242188036738840516081561948318226934997945777246,
  188628351000205987638515483920840432561810832392843000188352206663203028764691947283651581254875649952996942657085455050449929893029959010428895012612017660991564965273140394697387718758863761933808622631892102693785386696376600406456627264431821025840374666265019392831383538020840728948138119093316766508648275031,
  9751857176301215069963137149337790843786542070474882125416976084570381312561159494392575785735951844626037697253351421959016104137198299062870432337043112705950653524097029291596548450109372421283113185209958801447129014364890756771709607493407142841284816440453480220937069935908555347024,
  123085742157283808396437578474065999510672277080653444323027036461993715403621062836417891832200072944211458207742571768708806225966927368767281274445772019222022431489503803217741803745142614292699142109050481902687512178838367875184624104065078442072043705416,
  39428461354604892392788622324871641220328426323141967187942201027739909961880339354256339317796706447459608185293856,
  17007827444607327505429588700786797816134346284243162637936568503726838467957030766728808028911935224560376722731817419662292809541277221292853690122355699872920527331404414695607573555,
  529199478112545728642809192376441521465550640120841841430665523875848477794053309315451971244801889624822124661791,
  1998630167945484534566314166020213770,
  33569794
]
def atlas24Chunk_12 : List Nat := [
  663389741539677689251706456151255156339096920815639597787195028246140214847182336580739316183750875757800273583231108301373166379199086861777237001654333908994134292173971850387023735236351072551661618946473111460373678901464505364880258515758184268420121877153805512660612131182159088344029668453408426212588692803467414016254255813714435901814842529801699039543388524578204913359630131096796381007730167588534115338775375561145750637419819820843764391265602121183392121115004463519577660410238792933823839389316241488214564763576681800234131632597485780239630016126702101979598314958104752835463530905115666418925002255168753136094709730540341782220702629667216288182354018118419464766484993894882563679161821578439069922725096419763803551322122427792500128665673126727278716141108666461477665403278109560800015032015972592129476255672391306534558326751816592601897895138081815941366309806894095081149841535197846823202130046547486315887676013584247662208321891512814344164923808023116545071029914284588315170748326702782470777129685151822396857676506203913090659843500347996726822305726847509107239814453251090574216421355832550227689359631565827935124206485359579703346767962331160585847310641916702969117471533792781930695256953566419332703749314687531965891528183331074971869282439549164848256473449281986796169186212987153323223914140555396322416529103091762507993124772915846804436422138393902407819558723165402719768661241133864173953546794665787907102122090263896663283281114184779554573771745370702624732698319097607210287088135096225187087100831705034348102253663492194967777409635819774128359431235723163128519672512284890532953575676609230534512644357091864483955938774141095828277187105886781055224127406691358564836268324436978543508718651711752028481549122900262865484045267463278951386656542197,
  13131800082983948233963924905989162675192210644955463749734448172168432931236286522842125344095907714624209474051177501779291708590742140620921755649099201175612779433679033559863136117011136956272311594286168546103706434915407380837074000834517255668505323953193943668046838937114764662859411017571062511144782709676583300835113847717607537850566770442054830020162331485289165117874875120688775758988706151922288942537150551774123712371561409979261116483072251758728397570987883694995303891243326831755,
  16092641043809379915398353245935280024357189144959893544741802477298365520481282865357930992638334209302881507740594481680291417847963645105065952020062393865192338542723310318586710272367997925362800133050271197715227935051212828062283512355301185978572850833184308837679110259877794798459864345620418909984484433164794358773399850344238030567527780126458679192939220204000468907306342367225276780200046979195049447587587543249457097581600110571631290930302,
  17584790949456743179264483267805351576209127958318533742623881158439088796143881944338489022767756838364744839982491108618263858629436253434119126120504509703152079417705115508175491222975020115498192740229952204999719418759107203021830509273562474901633731339515876849991013360009009568034007327288057308280326111124823933817616217093838344675371344300311026826151680881620338740781149632119798028521796108337176359980873749116342746469574692667150562112569008755075655621589061981201778935694410118955354570532714427099427381621822679570302213364531803210971832736402710219766166708606534436342274691677791124868584614967967778473384163751825356195814778622185090169537662948381658935599078881151825212992150879684634360119035665028337175539218504812390491184073602234195868606802125515085642453566686,
  1184039348614287987397796915093834762639156570061488333468842392812919908199884823258731094927443504639669083126755952669670644596737988776574818952771515907137257606650436395537287995753210230948432652172811608510283593272341732106720181040804253683485890933402498518675104802880499315981219272482939691367767657693349828082337815956664628783995685237212160010583441319015,
  223193533871371467613142308413302049778206826047198240711900103708656019362310543731926457919972509352938246526575647027761531321974046030784988156482948008359449860275547379531148158360924762508583365419745114989968536562463397758885369058299651761059297939985554661051861190142676742824658502765743183189948615609472123834142222695837012962555897499330852669009166059099377101675399801583945986150863671896077114595618238216144591127502515004468229335560633901984606039950303476689516760162193321759094064958930236613046458264266849830158692860642641183662840481233401573013247609429335202959253829449190627489378327921140606431760808288803793418902017065713555939726945053803135634622,
  225324199234228173857094559223297888989090041683784105471858680267569593634714840395229298538245294480569480480468401851143903901341209510510894799914707761339297421471434316738098735665830672901687227772003269215727724614494983906990171016646287959454000158617010079835580817643629319749614656649638152967094854415301908713826466305735512999552062455089093715316580823684415279710311076276849792841819371098524566280502959263565601083244420515271239619377068954654406499770497849132284051037325337151492481903693490431248421511811067554790316056373763821752227290670679329078633231756100512953505055848599541262953144153880498899702697066140247219,
  15087343540611844797244914784112564533774349819074446476787870910233876523096806418929727849881735217074505987830085333223055597534813398742887951347081826448566408308333487058992864930548398458992648756885828597992188188844878617527642409792703374280528040756087945772648620785086936292849581264400829524,
  337631826061297112601856881470053385672167497368111815108528029592724555342325424963669058629565392727060008133330605452084586904440748388767847394254395313173980211182316284270069252816417487548998472413605277584599217324276739108614419564059010497879108012733526728864765662245012184629669897129007698516537419134612985266211078195932382216279636719474425795193342074160889717147731147185827951370995522655519968737381879576610073771067586160439900135322146957444444083981583689772183247254388702932732800106529048224377405057772160557776190116748166312558089372,
  1040408390383351738918959793252764045811423692614118075818999444411922192634907662564787780809837317877759760108043727142882926840171840553065699149260813989531264561969311918563891739929786551107823659538437901531710506141611668806893621045909086920439197327409751741412807519361365183415602158963860284249690478355828619927859532975007591439965987139954797930306199679045434119540742219616416686638971765765015979436047492033293082913747985540672012409170667124822119526238039184309339531986753196736967288511234303616994760653971,
  3206005877489635493832302374067600405147952050511431276733987160952595509528213971276256919201956097179114121955896905779268557456147440149146557104040282175595100667927542871535512414228282713746684353610014033139349964186265784162759013863704161222906289903987633517602987776966454243328800884018374713606196803639740805348986438499255310620429466270732048035119281830357421070731511477007539182642479050958918751478549976160584698860784940899690977381662118548589396242493617039136559277969247370,
  40465483178565730094868310053251928078850352878338022346285744765290294939798087234179281173938020654711486108940858437162204841107869795506806607802762761091845741214162278361076845319239095800974002206977754958431737850048918957367472300062032714108254326471424084525373026357847074097202010915624716652089647938911883549652380289201391022702407236018943182400310926925210834135392208706353018584038307106605009075785557874657289728129507646249883841606383456336481410,
  92599420464542045090741495773379633892456496018231259689086640950192324421028941290172885141682884396234608558547267548792030026594353387205270015330242226293955993040964857540449526454654676149504033860324286721582199491646,
  7432335454925789085525142049485249779351810150613760065742425574508019564656827907429774067157750143624118372633839394248857338875603529248123576062184911130865123534498772523539463884751349799724217932111507336849790398033359710967096599291216329309528662493906463262938133281672364057661221179045073236903310646813921124496822755238452946529486389114928635946190919951129507795986254086132064387317137640730444159888611895706743,
  7866027193113835469904836578384630967255324596945758681539366557595641198714909740723102113583872175660318612404814401089898079088963075989820201766338093830674886265499078776806082709510359484221631456847080565525387346934294132372210039663067872908548966112861078561977837010078445695780245707438454315724551484315985669361999731733640985339584050111662615306530858296262345154019929837099216453323429575793,
  1365104428231478334210169398646957845851323574513530152225361743433028181845217351193579084977624542524184948529203689433482823156385836853914973478592539476018164331065862085505638405219016829983213554675866775330742731848202539647613721685826499829039716602790529007971866538977452948533286344064747585567513647356135186995507985333445436093582866449218404556295194144539823643640633250924,
  70574244821460303378639170055638386387751780976470666733052069882510334245387393917956108919222990494405948940649960621063715348199350390410105448238150849725027035445175211338045668882912705491909896919476799691605633138429302748919723429478881811791956853486156969878074096186722201960516467278245190345238375719843040104679598867332157640858208691501650065751141,
  20054519416205978958071990891272779981303773591452930355254967397228625203117010110899912703749742938818361705932531514234351903071791659587281302956916133093802469817711997728240800641648956182206977014183744476048871836173382745597974111202277790818969067431306768059484661291716334880803333414523163924638997327608934836413462316025140318,
  879284070239155283245687709165916962215477053087589414419905207822788182731764810068445779784143420623270213281572540078475201068637756984165470254086609720364,
  3123844543890027421346956193200857070498264935237202241417705917141137111381009818121411239466892180591462628112004124724278002455771656979762216,
  615173440218116689670127080783915749742371417483568640829441008836742456674516177277177893581607205130614825451442992058564939381842930974316183799551023259474660116551741665063088551151307406637089355831244014904267877834668352907749581463146817000631831647304,
  1553560478608442231569109674890245938482697864233640760407806135061144032460415355697101994647773676281663319481011097598202397104593044336889818793489185034987741830798382237795816202022765449150004890647569727853078212627270732864,
  93483399379084027730813313520018852833588743353904214217428373553676499533628230766295854546741188512108121930061704997433009878306970108804806827052606853391172352151532344920450282547,
  48110482236965756356030777227341586506602628732814439575675626404313759206082782482223122014657393600755568077855,
  105383000152332958622646082999820155876730095429789886074591382546,
  198317106276424008008606970888
]
def atlas24Chunk_13 : List Nat := [
  2356833809143941810943468539645291870737853375372735334946110541829043735785313403783687093748791865827031250486922105485281400586924458415357850788234138082778678907565861246052292213577853887868448690832938693021864931514615567795375236371165017134004393558490894778361067562791785293342278139240194527604148407830093297890010205057771613829994956751795950252213844054616504711531029169779559072877824262052591973808458815970630519975585385668792655136149968062338871707748227150317097981294405403694099161488808538991486915263268577548082773036943698415653720758650642970549421004584561788545697179504812149342729562758225203595311504509412052436163885110670492964083969475973459370146958469742353385637876149795172402160137524233234542063975860158793196776605587411976041480489771609759506764459324690935204724809238899013513006706234844879100472520689694251678850971878211652002357502790964698679764813729767946963996401331611303632085977758891628973743770428629369263848487776240562201731982534214851608463264393488083466284627168192224633208114803309431872903600081585284182574134088552530056545515624759057168860541352133531588071092356407475901122717535541467637993548444552376202833381462357575376804673559379857048750952776453073527931356475617732705144391699047456874872105667319497267400847406125375500417742165541806674117535565756589172489734523305927847347007187649637455145182861871921910906551496456868498076562774022919469027779934606074581238871656071052672533105388535601160195096878282160523965229417915628163874570759099076049266007539070839628119298702965036831831288114770635213483172482158020450357783777418927229986935707373611077817933787312509579173089000339782978996635009326486641543316957763339586278216656857534624463177915486048931757057766923482342779022890503665,
  13131800074197546982737110523021443398163000564741748673724302502496884388467267591391804473841994966905408193381490687935099386128791173015849789830887188375366630607056547099781752193709018758063605247954375868709781877112809024337774262302624920286599176903925919254655594147704279371648826886020134358247132428062095732712237613268683135686543903231799495262960973606273984189795565258336807115156393317424361923363175498070134644263005859406296092706314456032552822288813170299501653026485308327051,
  2208725308129873278407595323026297882651438794875782361562566866923372893941007217280851520251332249634380916120247413620143474540489266340612699073491112980987079891095809718354534206480844511903143501668250546088425569484322055442053803457547837171451873839928889974960210037006654460506309332800959283548189410036034943050680258262523157930872906300921145244843056880899930396479598832143251877327539939235796297386046892577886997144796903428586408908011868836636705718199617517638597656693908920699718104467658130211825099366480491448757009899292524935405788577486768697569583395684175891177601011173782500685151682061480586119134005152117746731304648771553667043761164521126712512414910972631128289991086264040175528441819432340981423129011442209934581669141899409598675543137570877107257895680216369465747679389070321811045983630017489193498472929352210589223504420029561188395845367026515610006949927363836,
  17584790949456743179264483267805351576209127958317840809697936162933431069769715075786808958735374101262247462115909678474058383832133411560980945965210742715576218148153030901247363357521210392682677351714711699167046595710373690495483356545914390373262768583028341543538830501204125511001766666702349421462801943650031244046421419041048331524812791000514034719248496116737630125605450787341712749564434365874577985369317828855466244780776278718723103859354833254527867577871409785132339882323625691903308473688959007892443405278063206876536020335902050166586070519076578584920928255772217992260757954640956697016328856117473757273254684279819080282568382490647982108098549530972108173700187613173191341597511557952687814333823295952471794551097408338052935126360303497648258729530476622798531299464414,
  75742554304530838836989291701452858852086808310681351164850714984084409733991503398026861430816688327975218408854567868528886398168974611825587034087880221460965059482127852022371024970221094454203430301588306881470305081729461646292686172015338046008409013502487963786741969842001491739876759694686482409140306291395302034146473760663057495212986225323824880426541152996455,
  223193533871371467613142308435823715963491924731518668162087457121877674552272296718836789159770496894640482259293554488164952047067756083432898107658390993086637558888560966715300776650689262359011313475324463205343805188074090459251735618319079690762295349340622242957912827795534568008658714764235017038467294667132109147975229722039388107694757392225521975618649242031455705542105687635329777629348404667233139085882367052882154059428813474824757164271685852439462567388280529167089611081613849277043619415546708511516147649246935554378493709729919179349150430155281703563774203926669208931715803837387657475354316964936713026270219249720774283846861164729191954077166471335750161598,
  40994177844665631514419156748950695433632737852096349292951035198142987431748491145830226014847660542053740361993974285637962466424789552910570907765589148222504185428853286255980773885624760980644137012077250748455371363755803453704312347744351214550954894517740718180570070086001928720315103293214747216634119662523786921273622407698929493848467504062049570681351489308339154371758895668994754263120691389076825792443175912218509238309449578519041571249410605506808013613214151172116747379338928404922831120420978476171450031516434677355388662764159155266492638577358891539945012735393321815570312491092800652501864875458062409451510993066675379,
  15087343540611844797244910955162013605644896584622442039597326443831303433149068295432699353101554921996410959949942034480621484550581227187343812841776983734967415680263570123781940967113734407482298925429469277095105897029631251143961902164555746878434316372851212012228269129691182557159268162530726996,
  337631826061297112601856881523286553633155787823269898171105657271775405968987077066850108955186958856378084257274485029044676417730857067466271050256068411722462126279185636366802764143020785881851667432447318675192668187111067659561759036379083389113466593602041689127334178943588783181300275689788947928381533035874088036892253251966113324338775016876109557879404590073302079021724877518341441154929953441564256788507406500683047862068327939275517452740745153348470928055590827282903808849888733703419046319622118401264253526979835689451489758994861074564517020,
  5718597121961944533091555717422152122294339093452637674719828365085688354204202781661745924548743940874563386822843485371092586930837679339250931991298243841143340098774585564993377378894520851829506678833202534176454505096237043684217153602486329043314384632100077418639969734075643347526175853089556922984100057974992650744052186201474752200794291993945584789048039439663283453638107399831610644555016099742587178385074237448576199524086601304601508449591206425451832535463421808868486939850287343275476757602260159492432400948371,
  9844951021578314933677795245237569129203389924628826170704106276024666837013330550550268400748067051362811894994585106276437669391738342685522805995228794508137610470548409405855384231960158603737909542809571697953466471976641196614923590378944552005,
  40465483178565730094868310056824752646974714780051873494869980228072662611969403632494476970117525800775437266788923917108107504922996158289025562186130100835514154044995089361295033729023272084407463816322884379557020992389687362636681576596696871838297914909793781382915576879941224372343939654917825022172401761397844881276652833416889861893043930621236534192075688356551038844256334312679943971653516445537977700392794151388061855416606151342684955747612992735302786,
  92599420464542045090741495795571347319737257592063613095741153467026045786655327686635006411193372737611667094370284037976124818573219739216193704016920037454198046166060015626371717743241704208031169652983467079780324625470,
  40851777538910054275412933377815178502708647547819599782124122153922449829718766912537220736749707913573460830376988581863145900006988562612249557182010249789618394505873700060403649900197674895453864414050880303003971586127548498090482228262433037370399932967491645593579884684083065533996579032777561939792703932229883405564498620274369389444822546286481369278798331880721118731589302942010195843042665632940852646433975024227447,
  1573858250289047328711397830933277039617605322115623208925713099800878251620454183691862042039516436466964234678760217231209938925182591764854397813743789590790812087042724488348024777575470197587350034237300426360400779542882141006157168716043165351342950959370915791620810792922346639056974466651950436138005439234208710778314392303740733428289486649996391249222405875797267853313853665088778995635674145905,
  6822691017283259952001143818626208651565685892284901311694086902697273324893105676964279236392890843653547359192797631559274119587235838433385679355660751575056443872436404271545506931614732807415863859486609710865526710820696804684028524538595282450411001945593871739740490984394302384865940798090975943641661434273092290682988372842912404135723809083903747713171876197552152529761808157804,
  352724858433525405881600254672004897739524922498946092114881390651204517798936568998807832750276120913099821371709981670334232489099401282087727486551149193048175345275614474014014816446818370866111817527233964677440456840134937085608397281944031825587279355240710980085194412012095489162940631349854073205490507523972430963183300816089183798612963197113312190135397,
  7295647963745432580633748427341572517430297076008468451366308531518300180173306535143117668187058050113031118980364070076919732059452102573151154646762000143329220651265921873359173791437623668449716449990928392239067944429373101817891916188296649434880823891216912660009203234890576522402104785673269784052554826987925341641724069596197982,
  772621725179887599437273075918228875946162242393660071145173220696615162911529404941534292145005918205962649620474028003579099920565032665036449097360602883781686330402950050205721445910596281968732386176172329085288083948320760419729517064781253297280750130430537035853140344605964867077958430509015049758320063698008,
  9751857176301215069963137150137311355986944579365556211861995901641737363574118411071477548094150325198054840957220057564044846958362887979108540508734740367567304955843303432425575852984988417372053610877054297409734303304916220802489534846149945783778986763613537933483755424737331776592,
  123085742157283808396437578474066183983888879823858860385705982923816883540467823102144367078431266252708957348244438216982530191751083443344506322500762377108670637550068627460417817324556782335109422543874311573584488968058900959783713778185188328117133921352,
  1553560478608442231569109674890245938482697864233640760407806135061144032460415355697101994647773676281663319481011097598202397104593044336889818793489185034987741830745841791571235329744583504613416654386573871529587518368911461440,
  85003864325455544348142050743291745607058621877641719243418358123285758600139219084364961477862799109749545497290462078175944673673721706897033085231176104516792751704815764966518680627,
  25728271504351046106373988777427640105652425856034185817533457,
  7241864627338129206194978103467666293954826787213420247397023906166192147477,
  2884767475281511429
]
def atlas24Chunk_14 : List Nat := [
  1396268887367021002553590721365889449435598513888638015417210120342924872626051870191716407206776145714197368939684269281860582831908489079189436572600375633121284930959103382367036428218371721253200860441177499057203120309084540244758568276341223981089231981111636321876418488156632672928731876732419866455227336257818760224913890018898331258814304498872705143886630663575017783085707049949955680534950211483376253643473556592230512343747184056283066982805725354849990216644822453264239925749767257057841764616485994606657914834325444566669691654070688558419452213010746848455256141525545810002118541987394654315835527199810383255669814963696250432310355606996801795720537844136576242159190866560691265138705195294030923605601414212036024655859343503104949361550236502988508658769334424301683168163792439096984712923721263220810082431494219844553173263266498911686079605444806792566766960708822996976467792822485873561463945695516214114712742978241178675786771865159854467866986992765920425951936142063600546459951766039010320277616879110985235169849769109695257437297838496958232737426379725399433973245150757085800493994553424492689799149449553684624547391963111943478403789453108700479517163024233668960020507055264604726814130481033934253155311224916491360454200409379549231836545592446784683305709567176312887167291942335467301381963027316640727275907120900145868709453406172177352743713682908211903231158549262932932866320833327439417702102732621770557027691537631225267202379080492537262666173678246766843297805009422405767946505967691352921566872032230616997508434311571252835722708357500190006642383997138212218490110927521628660050028759037082387148861754727954929263997739201073369096028682554321457431476306972125,
  56439575312155767680990239735898493359531979509806315374475244607841557583814810550803713390915620405774936177298297756732652007689621558610409914633255808912871478919609657092540814353643516787152927720396543252339619917502146843750783275702684795598978516916557028502894391503434458017964740799570667568194861662732753193371589946341577353399187634006941433097506603075261759525810396164720855731395076780008882616919955627639041020905408072759512023136595472536056039105711762336079316817815231829892820698997235848314119887576309735592632225990427816806502388791593255832776584955381932047807295117369386088023320474385740876679079512425892347647546893992440551683590249850366578735028520645297817719705445499749818597490143225441105290271123749294324490359957878186132176953723061540182720243406570978889289458918565483859702956181690482289829619794841265933446294962412622287786297436817840650535284408226728332009119200798571103253774746431337532440254223948217747012229512635937985977672813725823798551,
  143762275607762042621361011811658869877507651988242902557119843676793175694660241905885757388635800217578833264282408663225924185629333951889486241430311857297219353518948576919146195486806124778402332302057465086603585723032840048408359334313705508647927412105205857490263249816873361285982307757187324464814038704083254128633628290690454106271796856168035556413570425747530909276974548881161508597741143023424037071098397779211078619319449034123957505150,
  36021342226820954699112449798685995720256373121007589970456028550590906603571107007164444685902869348462361062247247371961577661592101357814256485548841096208041136964994235735505425653372321385120255884402686399088740127663349342215717326004425135733380978144626077702157796207691081570787422406599176141700645238609381384981972859741505774517725859880826459487618604021214629083617852244217681003777161442566622150449437999702411410318588517822237340294894270789944147687915782501926350227153454390574421696297983324531707563531837932687858016991986776512311004394138354642138439937869852832781874487312179210473589859426627431533806519480661061594854389593112307098355456622688611796227015511904293012184911533033553503450620540445878900843480553415070027729049098901661976837006390886484957528503119071,
  2801418822053469300564975388259120545831780533516013049243586682569833994874738954289418764890835903227747633684381459648925282177065178747405551404620566311727151776549000360050889530727436234698362908539229974623020149164634792586803020721531643928908972051376536288889130253423435986727254634610939335570196819079934753808584557922030092340449334757943995108801444487256009191722303217364583718807886057074085363921022865501868767305523240857356556711275625096549374740069697828790823840328536381272903628742589243819703581243740416118383996648959286604563692776594635234844447985996361233391039010945848440300324116047566709769593110975484194368886483372222344786310465151237879159385432759475274209517929840199265359663621327923453014398158,
  914200714737137531343430895047559951427309182737782138156605587637221659185426665825641357172637577722138125169509912893372897932345680109144768905551365424154990315046645260915349871547728215867486502537934182698493092870454363337805040582900188072483982486118928767500826408385017050938952857849292896496033747954792696886247736139680038832031245487149375786582605225815447679379050118279466388837583468686263029998887716635317779092294743125014325654838941919641453405691113022729454074622909089184598723464626971093652380990470521761455592402454981574283543476129025121508537541102886543037348448447956974650688346573749802510731026400515966842490030613900328995887007742484067250185407,
  167912152451750426683060866043702048496159694242186646703927440171593676520441819733348024406078273888681043687999513488851888322423985562840692741604209926692309445978423901152680095417710756722884423750127500411533114632697647782822874730157487317866972943711564202654490880733740557120956532826912024888795478642397582228421460482724603892551294503392389710000733075271124227623684393485826779684719593117721796091970148621710599804048815038609652423320842906494194518542069843809184152996768047208691096309131032232734389363118361160754998571507153844678560598100373814949223006256006586817383587756787403121507517108988994709848203573445968006324,
  2744903773421625194001760740078181192278644880436773070206145979470409599534451400343342181698154516006038530565404037924897232356101033329759687953194359623551556660848910938823291384091885051774251869992290651931240190540627728467439967379542235355773627209035247379077977713145714595267008893087142996,
  337631826061297112601856881489217326139521464371533571377774019618362074576876092533201174835475036225594818846864791670176725009823671834061181355782161343233513065277017040209866606812663431807783373672681894835628368861341161984759896112166646649468316809914850844293475221477123405439269661603296600491659195617276062124940296983806257044334779077751638177661390352511375945531750722099351888242794372426783076868316756208338001347381798009961521646948399785860420355371094146387239709518717790401633791080540571798516089946514198585189451902575915315075484828,
  56675890203741034584011492834402667635330891275257410236771189271924316713613138462414527186797232292916420136061603229323721665322969361212996325886124881319830547665848912419845566535346229946396738737672079316815660841423414903255223294518948130018970329688620019407132473438410459646613433425642567306296052791363583430320410786438772080524072547332541075400646049070112870828960493516611923687471706342250713059666363146181606296913080364002950980938248789176299427223625720584341423212429116414521102735248740000755186447420563,
  3206005877489635493832302373966504574613106102290636743631034023998542843433149560142588813985767744293892102413578178465852776753424019443423907640226297052199433434900943802519114928369530105315707347957362269039086820133787130379178823647236528089026184742975934164171144460107663364797646671520097137937612795124452965015325739104976860983575294902886072625259013254241077566958848298573016460884729024243072698834364789209106034146108965229957577655019490064511031738081347082530720154315132042,
  303304769929474939309053540565750671182807766947964441028177732031367284573572823786905962733486475322597557294844706418177271571321105300203050694992284173295282316094460698301489662312866335155071905131789666525700579913870614664452332807282505165285707400618844248622984654821156511397264778294551179086873455791875027521052675632041496330699649969840099918382476131848349835047786623764397549048278633619742415367100485361817736176008530687088920601071577698903745666,
  8568899375435855256309730812470914426251973952163204402554899507370416202245350845882839644071565331117158178262630852092298488109252879274101635948070701091699241398810483772899756475871646936581086244103636179201793294448254548751192705881142368978167890794954253408283554365510061460946636760672580301067912213541363649954937738457639851766241748937522923590621011688227665540815621072743868452751009156488382152866205504555920625608447718591612,
  408596675182464835714017744939178770020033844259736125367475806239686867784005090036556375443180765132037940242084267788028280600152165068311792197445024645663780021445799092482084490171363251006427153734159756235717357827685604116969594171195000806700361332248902380394689873625942286304424864002834764827418518922841006929670564558128466767437023909815968856985598866622497210181616642934463555915103832325038810921814503532268663,
  1573858250289047328711397830933277039617605322115623208925713099800879198104712390513321759860347509191200243184273033076474556117718368551210719336564864395905723422512212104231965285466431545130398138865169062083603866404772533037363804364633898605702893863484638841931484640188363986792093353398382404775641756273327644007442220912697054240228658300378531922809631183392115259950045228911666233594063352945,
  75047356787774463611396184997924628126126692225968279856422106412678096621324236226397742379797720137340864542026454104627292996301112373849358509940447318524735104791876585961861910445893382164887273303283797953627575092790641264308255832445893930176280979304189558820524538338526794570502916405486449125138146354369931316740527372988321530054193265457139777091686503354385145057984228265068,
  70574244774239539348947817976154026951181578456494751981992855099181503007245677989464433865124467293508636505897608274301771150852992026171991781084459882425624069103778921705305219579838650060819051269576050939503040758910593608384641232002129890723086349408551044317055721741233779930962625623425831920451379962389309454825803470114692236588370395471916426263653,
  20054519416205978958071990985754031415872415599594294757802117555240194938386823533904442632774555948365555970973511535418804452450217193957181094956513691538936282992710456648353865610217503514535707908250847302859344699215839949374754480572374171010219043559906122207025197191241494975291936588255970535285681615758953265963870168262118494,
  879284070239155283245687709293459768145036083260391192806642236885831558206709828935834972942830589411139935658140880542167898717403521044244700862448834448428,
  39943606994129776926569009765702874999517610202450314144318865798538854237523139579651638032637415100426166824445831064651784731718918062391906880944099356760532578445118489349029574173260690706467999050195094173801878474566201399395685425811351837155303465646310835368392679263224855943009361,
  615173440218116689670127080783915749742371016181136863317945835040840553201235096376281841665798521490721805795382247458125280768585220992003210296350746634491564450359921884294670034130153588222129582973606630609383351771177838515148026605546093126807961228360,
  1553560478608442231569109674890245938482697864233640760407806135061144032460415355697101994647773676281663319481011097598202397104593044336889818793489185034987741830798382237795816202022765449150004890647569727853078212627312692288,
  22607280401977468172107858431343098141273521199803376665062013384307133392810776869386741792128243683393075348855121258420624044592575169368417957559835111294090045942021690166927249777864604122313954452644949939829603389,
  210721002759087215394302257223945241299661503095002942278293527570,
  748631388912767247469667556543787303623323847627790
]
def atlas24Chunk_15 : List Nat := [
  59466529132676183882530648748035900503960625514252300132045614085369822231262926015066817300381664441888160019738576658879600384878589368885067075616752447957180093223077123832829115512441014170330414102373038904364420780412177067932880880608227820228307762244635180858815017483631439459031821987238908596683553113835838957986432301115934364732110075290215663522507670233844815382894712039113824445876757053019621668987070918755981572114915162053761888542493704953313689294556237165140637787627014368447075449803783600118198774926097460057972548266898608949897767347293450795622711097494299556984845044773961223749477922269971685724438279082754526390878602346085029885580582698218463207038006743279909379229960346996020745975555566933082203074782866033132024724387835879263950042071765152036558285734301082364815712742266108236724617797294840648239619794006643039736791330856048944990399080002797596557398438376504591406255814736380305346500796828434410583929720812653840784475385435556413070534631220431364627847636122293080460801225914748466335075788231611840982244158079057067752224791380025330784297193381653845581624154134970867116938490164075664763065329892442907850082559419955058692710574940674448104926999439040919062558451248463541711208136439571934318111064122576938634613623035952359893306172251940095812460987072968009225100137613095748897425128429198391818895480440958666949935647039060913880193404090731358411103122754439150234466364199038944532889574055452866717695821384301845752419295740433212063773292537012402419015161789303450450365601845529194071542202434044698116216668111451228256131099123702129608139129292173957160873664627152880761715203680274280879886362478242912909694383164888,
  53787853139902251966316236414931610319722376695243849543285737309884973359738678772531846614095143838287075414744708061406359869473792845482714835165471810806138825819704975692060972392859150259673324386690068497696659812943923550564712960752687093224134135384627247455057910625966505149025251417978597238093329509192178961133257247060582949944447711725144220216316857436722483933292159311091216849572840101209052829798317342350930103576274388910115687181495074489635243256811519818778508797346718723083404,
  143762275607762042621361011811658869877507651988242902557131262174439988231023850414354749518903367627327260437367891288036568161409778876104544587729543134623400222597648309343875554243357928702001735338163497661447638648950492570138434647827568105424527202071748562059690461426718833045208663543820745302574593171299236620445073218091532321368904111922096605334221814160540472120773061067100566456562771052277238059593418468437892348478887452671920311422,
  384242737144068739115596877516549612173363909581699537376787131072024998367441812314043074565551983038736870233330415328442895125190936877282373019364124487813409529679277074813764923690802169211534091357085593068342487403013527710400419011343411560367334658822769496197773907620864629740917694465681371487252482803966124016195020534896111279924234189634801358732082012166404744564545100774455470664471664,
  1401008518791071752344542950622101181932072902778203989618604149490402072093512984361735603952216921795147736057712739445111043231175389524562669263669986497614340351789407569219174484537481324757474851498190606229878663320337912608375655843148138497165111454559572252779911814026439326571619971568554899634806249501666729189076014837405288233120538912091194065266158321180609800624471235062290619886783337629142183190195480502359541318022815761545459059963535216075540235770119930985801923377949509866466693335634471278256241116467380399624451969036081072206384623890418874003733233088359687214814741492808396682529142035603367725083831561569194453275332833047273327621064181896419949709946655244185581789344258590195643919671064363875113635022,
  61213399604603413580023433040695168514896179885290069879776531121901339131737260408324816441053712007016036850204272187610960941893332325650040558120682225802814341144128700354190994949196732504282668925477515857837581110623182795571334301658350830483211361956475778513688347616637124263618352075094210626715059897281629865776355333957049426906208,
  12962441569635613111480608846890768475364100170098233573720486786305092326946560795404690288307153423772701903094449600328446337842279867099747325378483814497688653795808353877376675282726012698798333850213990904843257296130079366724229738044709154964424566750348647673103750403691501064772215328784472761107816021568014781530,
  15087343540611844797244908686154279722309056496037481441848412770237405829095052966221997689043535492956571052822217595211387113404089058191356844341124093479944089541571289506910404586276111856686647383507914872255244103662571910504709679399116465995123098529040732954163769683319773487212653814503986260,
  337631826061297112601856881489217326139521464371533571377774019618362074576876092533201174835475036225594818846864791670176725009823671834061181355782161343233513065277017040209866606812663431807783373672681894835628368861341161984759896112166646649468316809914850844293475221477123405439269661603296600491659195617276062124940296983806257044334779077751638181586241742136253990891712344298533544992233570254924603689255247663283310355439479028472838484513084571839147588050942287748009334036273464204121227782783279329380111464216085413688907371275140700762541212,
  2065036081311354336717735066968954955053943996798751025517103977357093412702696737044447253189323207791197647632559270393500824006591125768116768381977179791825488983412339296577140664756949680391207432248523350162324040420228326050247645674253756109525254314490072138,
  17621787899317079743287230056345950115867884858308952648017281966058593717652643604880249860884679960441481982906045477079911328669134108773692590762890611235150668767185964748499843509877101397410277587086886196701389217639621287420394502923184364698158286570824731194567693443529093134002711602387256670840612752940630223594680763918836825093138040432377343093900112998851124661338344949121971446032606651917427447133363724717351197658226176012971004040798599685905218331517929498042333056867521674,
  40465483178565730094868310053251928078850352878338022346285744765290294939798087234179281173938020654711486108940858437162204841107869795506806607802762761091845741214162278361076845319239095800974002206977754958431737850048918966399590808513800504939882728057368677111562567069522249249514584154067876320831078020569272916754629565696510150428605064382302708621421772795693629783770402933637972827705911814091848091806310026371741802596694482666097147101789549703990402,
  8568899369702460922083914986345190381923325135710133142131066680406799184583536579037432887950615021759582431814017373572407393936756665281946679494184572011035924677538926684888316346959707079781520823693276169288255340555697652799679099773454194087706343435170136776457117737092697385826430332764918437270919197420510588552634179696372470213937021311002109495333392825504665837433691731966699366620665734239037963624169159943335780150601752513660,
  7432335449952862211218172585690433357272823051451349102905675912552087794472602875942629523217665363076081969891015977609907900305398972042225670041438384803402926877329438495851040617856903644901422044699477560110837956484561191429170481704329050970466590646208340592321768581804508526841695525894068158962139455560796204765044163625548592302115300625394903624473008911750256364335299009063645330243445485232777031445445601520759,
  85735388347615317288399585397420162104776996539551442873307923444824229441763496865796342300399026406883883237598458543140047383687625149871831983353290089496745794414352811853181457567327396040388950890860223755774656888808679777239832012595467002236337756370573436892083937386604686256689802378892435479537492670162492934691596516643711039679884863851759798905482831291375736674199675391941410231199954130033,
  6822691017283259952001143818626208651565685892284901311694086902697273324893105676964279236392890843653547359192797631559274119587235838433386111322464628223561063496954254335192817257314164588821607769316836102647067010843946520777977332421762374834269884874891178515624955058525323725466159291886342538910520079335256324448632588762743704947495207781108946796423391417145673823380159091820,
  3879857409887306325628118939647993921007260263481565053424028446209735038692555866297500161588090937367143624595195459547027099736388339060433297718310271803124250770080760279591436889440684557905186798641405342347208099331437167052668482068702107771473872120343932108181032705608707756268760625659564979297017755684396490692974312650606421244540184013594858298037349,
  14944677637842630268560408454938947423712709711200005061223618522201745407433163140899924313821701931060469390927352843372172070712786088825190993662566456094938352823406359329410926509065463944285027116000389399771496434008793161196930394860159060513172006165057118407199287649715830855769752766129024388494729704752544982964120954251671501919,
  772621725179887599437273075879247619900560887421262349231207891022297973893759031302569686964001830046305749192607749693305282771958495035514021444737505886320196870215784830751454138531983469192143740440130629541291532337519565493093119004197965762904859955505005668168290726189420745702694830627293971781373749365848,
  531229074770306449383008625657869002624315499733187088611312468658549366712297579772644812643402258595115533074011497634987891535931798926886671084627946246709157148443033661452320707045194335078984299002063595221836399282020976025310466572084800859080618196095036366841246971510480169034832,
  6705053580848392155036871194115726090090751221137896650782929401254348979578991739933618042770175589111355692579377513439835309370440445019770202918035281765719287665315766167698993923738403843346823926023986085647730476176344061369774374284687421558180226843720,
  6363383724637877667632522942691178438465151562159256615887421425845410705706942702593478326265146420540890555675352402588792423430134676796980607902937681365039458166092549120615431285295886730465142271684079220502898368556029140204609,
  22607280386851085227231810493543830503516042724857699946846785825053579646343355935781466463926680099126872948269172012779780155754896176759063656114291880439672121876295449205954141940231544207394714676579662358993482813,
  210721002759087215394302257223945241299661503094992809179098412050,
  748631388912767247470063774626079908178598343744526
]
def atlas24Chunk_16 : List Nat := [
  35780063855156233258259629492184994863027250917269091841116727899801862281904704456459703180099570709115684225968874652517666859408609333142220037421239812061120598787830557626701175677970965793636735590176775683334314980857576499253837860133891462722756405463591991973270424508225178209077431568882172047866850876693851868018892800445703259081545244794777175828327196307138382633544949044855572021857492872062602335637211903479262832592836169298089961284417493210555569540564000818428333948678475729679513899945833797426428296827057810771146595042398784578051449368536158440395321197701609465729184516058889518854946164178407637272407890999176074247168280935075796703226316023973639186065721556119443593747842181561869037016861253047236639648927607674930463573700426568463562085703748948696682011233812211292662721170318833344084157143383293059163031573783565505490655396482258583738255320332778152236706944105556042529527700833582829244483986634289396587813739559331367540729081537843964163108824191791958928330754358543750949896865017654837278683024111001523029298668479745874921300221063441769486441826701069614212268340007443600235492791888123822383164733557839096068230970795238267862631262011290887316545729156507719101176473638320077938621359705787426171521980921933760106432220065675544861877524270611437093974880557390866178345461464650325405120519094998208869592740633425270410713541400505227597082933794528558452393284158363251116994884502879355370359214899014697950343095451053763806233142983038117550121579882849459220041283727148652964717256000767490661999102604796109959828683801563602375954921031079627693648712510836148470615779676072259097838146203674311640747473,
  2891191947467976969670804220742595375326689095502744772198574213397926677950473252231336772520733639258537470130281679236073996382713935023208837495231317448331031975400507273881626021947474442224623697512512896021936327603585065929800187977936886619927865146519257936231648631140210990594842419781825356306685980383939827499308083078486226078113814082365797379473386668514474247830436249638086034220879151400799960993907775580938704497358663192398537919415461013600336096478458571349450873799094580565129582504506144871197568675361219880067379401863905661536830845653486544270833847270092743451888806147644568050108963268912094807401198408184874014109729496561837820734945226171084143660345388995961618412104881802400874436218636224315943220082541383224899560821860147267252148742228038479957157040834187340754833459710163916540422585805022450200756657313572711296884058713339020909740927893006678600061330314286527953048590064125046513517339467670138485208519684661972581218203365798015247234850857143320448280,
  143762275607762042621361011811658869877507651988242902557131262174439988231023850414354749518903367627327260437367891288036568161416241516762537928329301365491381577006962769638315703522408729946868056800666573550759372748771888916076864674505876884307406875322860768488211730206152559314743538936687759214998023581954612165120104512498232045876337605957456984568834170039929043282134818327044629419990292902053315462416146383545574621781810850580872039550,
  384242736886974445486181111079811017510339644372708908317911168723294079346523746337283865607168678208537320350826921936855663897020293696884103158879331039669112466594999699807304525139577749125280140759865673276141517182867549902644413999726107848545888589703945122976236471132305276675876774063717304765479047531356364227552414263491876482296087035310583738814396736050383482683361709700299139366016112,
  4849825171924123596381376163520865421602235481358118659724566904901968702554225766649368499046797117711695506614189192588725190488310103871613683917797501507332203673120081453546756942996594794315950448604023735596317380314078430316433580617596790994945589906138314008791478251489182769494469328267614596608819482493044753253934831954680471015000131739271037624006305134939240,
  61213399604603413580023433036834651903657497742023631658645759045973728108175115992323567465452607192446488465527162227600233766093367458749512085667731026235345956762323052388239006628748520467289918953682598482968634400158583350064891114451992215911509915472582894645815702042132043063421224856679015783202863727154078437830950557066853317891168,
  12962441569635613111480608843866032252650850719858596976946634878471909140351124457846313506554714182410390159534333613046923605429931384731469169516337653521052558978515172227996932784704974742852156836316790310932206892619578585957239510787464642251678761357687334672807056060197960880712507643558751125269107801710621887578,
  30840591683360759296162794119385978160579230448557197382727569157662180865459833852439067176055567709265277200568227381057759070162318676934038134907238444519843696890064826509393895394730864184303924976217294896525288544068551753953689985751580124314435303505422618256242545106569080245484187045432036377255447503375274620744986519867706222511251346668369856274698325300161804031703166738600246646478552760933275506947371831717719517712006931022470954682402900979716960476212489529477396401062896498394048506140574938231948844399934805155294378329520045059949958195101248595371755524955417268984209963914943657,
  1382939959547072973217205786719381723681406106924113502908738930457073487999543998875405745085979660443651556396804830671807380074565617960801694453373295929577910005840922809584264986343192811680199757160144657331936872338148795169035968633934773783947558445389291808109541539358820402331243103708675539336311871057351127626725223738753744345837978371112328771770346893553167470993204220070905876202872939784737746423467585274703618682796610398021170954593316285129768391978103646805226446629620809590840644386840583203385199446872865511555853332131835060585088990365,
  2065036081311354336717735067151283474716364411133640193102122770465883359558525862326348300165546354089908910728585062543453589334601205365287415515898143771436649112149708249424739147784446431167069940233387185727747507182718606547459660306938041299756722344870022218,
  3206005877489635493832302373966504574613106102290636743631034023998540915410664558588211517657219702145578655204045425768067523506497679304219405169040144593845102767987905647279647351762174592781167434827071380049382582999091910410378024559076415344002750417091052618030549623999236869890420833143863267349856076001643255218323422964622754619855304056948378942687982334209042341485795807359282785825922262362546057569782048290526085750434471608897811240773856517403370780309047805886268760936961162,
  911025081802289549571348987123367885703393701467033371976577053073163000571705559433727956014154439233820578672461938629052209192004483185323789614435602976436531222422605717076160746656709833796121969546664081261802631261762014871151127688804565219932981839434728862863602575502685914401927075097672036288377847845263067092832363376777771571637157634754871838202617676210952335655044633790840483814254893583708622306301523930531050341891009099752798170081220918052302611587,
  8568899369702460922083914985048204614551092845795699067748339840592783107420112718268174919214430896016880719493306247940438074682263841751935944272049510920121700357719241635757742485124536177963524865057218634363846771750862631465000376476491283904742199628077956924942773239174763568902826748364015116237652336994521149102879736210542649803675806556042646357473142837681135531279490353222495127818534486746986966379038630010404642531263951932540,
  40851777538910054275412933185353470241388407836125911366645472822892434378753380939368880746402803305774707815024967491417707828528771311528076650236182903780769223990813112061373801299695257579498533246711034648688202333242440829625236107179964443203190419819863090370834849629794837155072294079674699054919741657609302007137994646608597806557863819886371191890135348425346271244289190862844331747326550453014810480860872959065207,
  8650700382340002830130368103751744309674603462121403908429820529583214577352387116978701316473702944977627952647948667636302352315466212096555964946515600298002184856982379638324662650883607901009700994908496497656244203912814413423585710300860088227069052664680591305860493666891851626288379092044282061318401095959418528308127610099227843530720193825174127123681951042998059389244215881912150413844016227441,
  1365104427318095920491391521182023442656241783998022445633697637885677007492477723079528143638170366798086287582225648329033969320709393103724948188943409607253492621477003126928003779857079867757190790729104794503065913864233974862179444200281576669146687293478646481109797533597075679763145658658088560145945305184349381306705294364529033840720424270534179535654770028337545562962071129196,
  387910821155428923239929762110765273285046430855665776585985109879679864967404273116824196249246607478467812652524837328367013747858647164979128326049875740419892535838342043489823829463562775325238100326900889429245346010759257584826620742737132633030825956296112090558562167910925546770269511123393701530659219908047512338126609673599127137696630764667752505965669,
  814106188263806495192318094048250588459643500077978689473030772220034232034452906781321230432153396518461353371293657259170261325851718006185754860501651223567754031496650914149073289474385010344360967149380634581238787277939887680574827453055931246845005195480458975145537235459648509235925014824766199970801312142908272925274812584258799948895,
  772621725179887599437273075918228875946162242393660071145173220696615162911529404941534292145005918205962649620474028003579099920565032665036449097360602883781686330402950050205721445910596281968732386176172329085288083948320760419729517064781253297280750130430537035853140344605964867077960355685768194201901101747288,
  199635195068661867163647768852995823128758544356530242135599953925888658834398436073658194309801378549314415270403441651069595074787669501463331727388410178674589827036432139942101507392924169748975022981537599934395579463734244888556941064763969468829122407486894543997355343389709370711800913,
  504159199538904867362728287837397075380009943572879526700737583532031234772233815812781602122521885206554780609274806854947885334868086814690685788848853428100369592875357276424320087045736217898945345013679299046004748421938363029093865104425485596768821914502217,
  12724050344536183887823218811953318608967099217572140767068103052970641084031057738189625735935280353032716145102131851064119824908237546775600345119395591762558810624877969271459637352191852602627710318895939914589845693223053496945729,
  22607280386851085227231810493543830503516042724857699946846785825053579646343355935781466463926680099126872948269172012779780155754896176759063656114291880439672121877060013325474810001073135196202272937044759278841639997,
  105383000081821884851707858018387853156346571336879815815101156370,
  170922768336956765566124180208410573224151920374021214768147652322887208264329155164145113639965723
]
def atlas24Chunk_17 : List Nat := [
  750573120031273671275223325826343991303689617347759869503308939912382454558555611981237782939859826576380128967759731634915466569243444066170170000887648679378713252264036588090679481582006944632575854920132460165485199577925062059048187505661883521569012071267402070353635825047514914328084134700264073205003687017024066002506362974359282164509421238192528128287484604027303552902516178083374329699695868413951745881386980261855113846986154874252460072626167234856962363169152394271521103151781206307379571304232108395466476129021938130343807825978519120213762991005862847857956569706005816574426914939112873282607516280106053923508266485733774933270989159668283412821111216395211149591357907364244196230510240763348492830388730415862800782545289032141924073818750011739580924202481805279361530106098692098335876042284849740440938233441968538758011663398894535423450791858466361154718679470619539327060445800918587017286531346704442529662742564469516234492118724077045038614255625079153556685846665166005563640669664061086513164923291143323351770514885046008484849720358067481518548142750653498788356866126765002511556501482508909684002486977129808655992761413983430028941550631391279247529645399920873068734795479068184996139621203511163119852467177121263601336692453792760924680338367884725927058526646653792871194042921308363148463295491057917046611710022183530542325384643533308006526319079582389191063018650694000053214593779155486605756791703874090751793209643476792309163974121955273647644525817881693211927048185178366622785390543152102192946008329855358892021680783310719328707888571068385371774364244723825802128875371738782158947173920494618012652282481274240634320,
  2891191947467976969670804221435477715622104978277186724214644415243963081019434755946960614208961777634230921888994415783219746924551187963829120674929946570941670047417533221508094165331342411425506868371775831120487821432199066696489545571524827398639881989651598867107349013804083834481569278814634737708470196471901862213576139752737921622965804480777000306620007218744144651750477178288956721924055474694758156301562953846599161240373334308239143191308908987394819282084884598465684616725325033408809936150942144749754101699185161146482305891696485370866667661588450367191185434110410935014627194588170589644845383027748543260609423621617275444414714350154407948526618841626636275130291780864151268844230096476848019141438768754321326286002048212621137912446797965653021852384602948202442629006618869756565427249131182350608442739157721219731253618717154634561909964676499262251593210833097777815963316706133095333620256840407482599470996012958427510212438407551516840619798262554248891317324966452770376984,
  588850281283389185146239863778017382582848407762844668173172769283763629593253758766600744991404485167638562719881823189622962846338690726119418583789931860162318605896935753417803044701894527581540440944559904724303091906525378055203737641199566956789343369660988091495228794247573328277552449866495056652739072079892056299655623037611998084197604973646982340976081914049744334087163612635717663943525828068621367501744123534009848477833833796795277577989247,
  384242736886974445486181111104043873030235084065354713181104986539388654976980666720093116191912165164535567979046190463046918070699942366273651285292514465033494157974944131326846582283148900996147388292185442831171031944577801058127931582507360240488679358861064185712577296652089616091690060604421245009854712030116476726873472608816095491123394617302879729614422874434492325615021421744989905279257712,
  208448712329696189557875643620344512554158907743882034846550330626565103770467503788941959957264266275919332323136262690160792705919834509858805782685751500485741185453771568804605319966874253761047985367608657068193716685682453204197308787666313245757267831435350142323389243329503543720675742771925089478518879374437615882515255354597836923556460148903709100596510644129979496,
  336459004021881609471028706265080401731643270199550924020712535019840111422584770405922600760158390127013025298482141037084709731901727394608537832744240673930756993321473024028999623512381593303982366589742568682245631255674688572981336952751475043757439138810040879692014921046766690029400025520334876357431499208911081295188076147191463280661600,
  12962441569635613111480608846972518094442642293583678597852797687307475622175777038234012863898757317457959857959733863371245690161119365006544873486864004873116167348761920688661268785334419214717849418660713548724298787988142805599991680607154732048560081472713438538690250685482946997613605460801277823008454782447452687450,
  7529441323907598097734211807585385651472596219736954003895242914387352810399008745501441110495628297685584265894715618651512496216623043444913211443693359005481873644847856630552198596511895749846837264602459856530605104105414045381504181353547183753568883108323510761295325429743596408785981626292027053942265995187153280806178656632128124376474731752690182273710454837587349410500964522785670792022519248339690002090682937493705464362419184351713649103020121114451952702648737009621058439274266677943866619286339548606582425333466699548295876386495229933101606906613035119096303630850865794680753880042664,
  337631826061297112601856881499863959731282190559998902239039722170721489066512610809337868720046693305583855525895805004094467420966280895956685007536364733959863891502103303806283190975192183117888554934972312133888717985597317148163877985117584342004593659885949583026877571927806050754978970185639825968159653671177202871890942365480909554971768694986275776176680696575557034462627015210954709274502187587101716116206606095860501520051024017124166757974919689969734303340907810601914804100854933942198629536183122314288363729397894925683306045625137502833609884,
  2065036081311354336717735066968954955053943996798751025517103977357093412702696737044447253189323207791197647632559270393500865935582593366626769375843210180773701045894719248708770699112154715452187054988516895466226884084124314246086047708490739078707881047050161226,
  13131800074197546982737110525009068303227469594296572748966920082079735197244061419896640111772808284746562654114812642012667499914867393079863942465763503978297350757683072412200798124228694309215277067925117979554199676063564994292506520438429263582746123160697189587630707857529684494354836417023740719871695702848698406008826695075957559173399522574502318476818189766969638650117680646365384514273969756148401459103523871806055744259875525531635161568292011538782968988413431898165458576373773458571,
  7123899955050211635699223229911838191741674595068184664510430028440099914242804960071339984051364371374052195469243697900338394586373237321393428818509140473968670935531029245601089006709015124128215145947871614513619227862048585527348292365884209803164935946296519833757266328716335835044165094438474512554321674455656886673885599087419656338044856816405587754746010179391904972010970168076983763971179328306189445091842527483573852251598630265497766047712730549370600051843,
  8568899375435855256309730812470914426126523289172396008116961009855202131340829632290230251862855071939057097536478698477276416006386831026651654391639446865067707751790011281421975226839133556279553400202642422331409529828034855837013812521091391261027200732226468753602575301587247347941649336319246658766448283855609298493945449999255721112127519725456080851959351264000202879290431778353300398147762316277025132744139058268014642912079795719292,
  404873924328591309113404800438746723499382718503715473437710377194402922835845684048189650136550823862347019812921484482610734618207457907777556432094192435236492062161878999897975554513450623825075489567281634255729782498117537494797712007328802584134627127876214427534039958937166151982060887172859539091291373460297568795725051379818552821451356469169178889584874699223852515226970328009823941012135822986280385657484086186366071,
  75511213793678542103440331220010515261441229739009409571048113921008365310065864251769797075627459744656268116425594117702084687925949865027241226811934229197990107983851324724356052040993825884294446895558436279937214083292907923273773710574926734564201067477178265083047237405799536055375574589728987575018540810587092813811524657180449405090272952409526540550226484423640319565429515395437882892408900834417,
  1365104427318095920491391521182023442656241783998022445633697637885677007492477723076593733935312134393795588419515462643427803153528338833217685835892447929870365037085889992336779184787028002340166998768528430316173838894231365439047718976715187737643286521931791422663405371388266773912989703767681205428521963024143793461706775017704919579197907335116407072357291640698477395766128151660,
  3386039933708309927861390587952433699552589094874174062203144346278753404765778849188542672823642861574727000476055731293743541677000179130216149490024497172478790919416389979019595432239512083703134905607981499908790374502544433001132816992041852181273419811643714029284947936399563861972680253404136796377889155856440453102075955669231401268587544075679029388137573,
  14944677637842630268560408456258459937416381284673738197911562267083429713910423589713119888992656601817866518315571389019054350627053438983673664912411905216675156022969318038657119282061165013715532784390185398128374547386216808224599433609115565463669986191842400075013860236401579027822470390317147824518720721277714684440495378853506643039,
  772621725179887599437273075918228875946162242393660071145173220696615162911529404941534292145005918205962649620474028003579099920565032665036449097360602883781686330402950050205721445910596281968732386176172329085288083948320760419729517064781253297280697589984312454980862162661428278839678393582990969826963777129560,
  219549744224231759977481958612629809312959288429230661288982145012467425931264867333943905212916774456897391437692316263943416466821913281064992105859344844920896761207968030063819407174641406643691776566608366069040773103703270799180628904245991359041897790772484452372343908807571849721824337,
  504159199876234479191808321429775089592108441435005874959660232391029288291958708861790791240484892097357566150616926013624364078992993095455031261195697641678070412606245609752162932126572929048535414788039189830922081654726062412096502265622986157943490282912841,
  6363383724637877667632522942691178438465169741835022133284758703145839332008382180253323727548398754731906625450576238807020003880885026610152334159007383491826313659125223719803885222453241938923597895646894795794138644531219888536641,
  303429567658447942501248597263180402150687959704473033042035364941414925832939472406964931087887190179315649722076169287345281226386348902252000522604475346553510537997016331064321686125259542137799432637944020151792700,
  431648768335142440352595386522257513905734390224272289845493419398163,
  995101800666195498367007822572539111819528521101669811206031852754531792420077500898328,
  16788482
]
def atlas24Chunk_18 : List Nat := [
  451607896986306425518028833158219047568988505599230736262827989174254763602552217908915270201106758233162163084064893486071242092123979243287124419028642862376859829231212519319666614594677566165635796223215384612681841861240939651776224360711314765757948832804428456018930724335309693410333667425505798604644415454541425899309764952170053732830967165127835798578997848827562470259965255705095714295665259746275752935592995959652473096546944270985644283324421635054701195898363812148231653384276683816431547736646318418106648006108459921908489255651098183122273539682651470267186220811005722554975855573343208243958114176911534260272807877659153195866520911182155548536427778566313108426297551079363304960722930335036628984703252039846077660673279708840206869124863282174362005304536702988331546502446952586061990643903554918543045249618631015067698932625200738726786043334151814598129805304981932729559192915496966354889920277383077986848653570900409279780819500930428428541068372069178311157968383014730044137188740443506975166558091981770239373518753020511379009392443350061532143513881733121731716744630710480251349169015678085409808939073752459161763216365706515403697784022747677797135879969776093419933261322939243791638344284529182718006942730912753823015921520591162540986246542072719881939961049335321715616581522681816004391412049183506221586865297792828092309324834194869931841245358082545352462614864024282255589864843282371091290917422140319396420187673811991323997488578355112355654253660881720355098960962038698663788504938835250405429442339060429779447664150492593789659097058131449555918906202063648453554836023041881258239206679907785,
  53787853103913152441291204710437143770019715458238761979768504656198595367911675575896637897821422734321920631254272581683886079651296842055122708339767312295105948703469864600374469116840731890545774870221283244254001873156362216622106707715806263634928120466215716245516452729824648131328338177712169418335118582671529086347505506444697914705026896452851768286112339560523705097302847027558787901575735845199352773626314679064475532593288685679812473726001816119747513251407501859761877712848597435813004,
  588850281283389185146239863778017382624488407672697167850776728230224321673210826209944579456529306988860195719293979758739081265733589843100382009445145160618448430150363884708646427290630062968387680598066191621794028025253688353369268245818608248985541877260507310642357025848824418618200538481718505694222934304857431238145862085371197026953942146663775499817027183280901048645989744333699955397378917407259342884749697527479458967271304430037538093464703,
  384242737144068739115596877516549612178989311866421136293340848452991907669863646879977870054958461573711039601279855031669395998790357724637966633733233106608034001164727418306425865726598969224494600020736879868617982813801809224480314001894373882398390345540960805036289033231764542146194869343285697063807892897427577135312711541867741738962975531256222335648101830318937111744261329135917440509695088,
  4849825171924123596381376163520865421602235481358118659724566904901968702554225766649368499046797117711695506614189192588725190488310103871613683917797501507332203673120081453546756942996594794315950448604023735596317380314104559901170678287534090138341557174275442196156523842019559066750715328726114758530176730294008440767296812067045702159487136331194639309266036390366312,
  61213399604603413580023433036834651903657497742023631658645759045973728108177095023464939065313921441045981259020580409422046620168410886077127331481239163767501439070082326686339560579322531896178822284862199390733822146093954862063384970773311412828282437111698780518931706926213186871208049805097401242706571009018812167681275654673359081311328,
  12962441569635613111480608846972518094442642293583678597852797687307475622175777038234012863898757317457959857959733863373573027049994398854509409464908328102577515966814831743196917079185514840025170541097073637006341413346205279642397872971045782871277950100021301092755703151178947814808565271370022093640441036107402972250,
  30840591662725521808319331563869739628431754116042563599954914977330597111394339821573902788590093507320153153104755173996595184503287985952184239022995225527127903181500397518209661435794412082632509717720957333660507041148428252450024829752434369231680602644385183194005107168589192246014464148270025710880091022856342850699365567380631906168220695157197083370714261588124520155378485270092790734301557435437070313046260967663248258587815539999925457501043315864132861911264928489747639301750199310714035219310186599953080649363766780550982894184296353379617903401492855826470102905083442763141898893567184041,
  1382939959547072973217205786710660001443035720161369044582839022681163276951287757924070200428122513009559043429717167733805859076806578968375596584457139021145383714832046719221501908039981990973454707088540654763574807791105462388361212093457501681534116596344668341040807220289391951982670429139380683322173053528381855637850578512139174180997276555946836318583970805971117534937579323922128055172327307684541806261178182282498360059663327158855985738791388682527438227471155870262490752885924400012567453150355031611643002755206935764526524542830910529118736473245,
  220836557832345245648717912589001776259291160516977423530860371067837782370884790949293953121407230473276178722475267287217941845770235241705671060415583939105559521549962665534266926400365847873462220364483336357173231501771901226331646541651013220333644695208100473930,
  13131800082983948233963924905989162675192210644955463749734448172168432931236286489823029351156041680431676903386032573405323916449882986486068857598591803432634759207160646218049156634273066344112998730073560410144959430959302493933998012836460187045997091404575374331126643523231156194691120748186856356485418292414581462715737013201888305100116185862869748573733901226437050914650902791223915002785850131721275090298681159325302352525810001864775648651408814762275721777030930844486025879248703814795,
  331422466179910767927572125974173589893066086412737717413677917430443714847735354998467353483658199124661273977586490468134076334642760383532528488911623751406492756473017517490366706829236275429856268349642727825782426840130133596093758837760779053387517880841993999913141129412618992656591539200890613198037616311940537037550175947096708394301044758694156493435416669982047046027975838855783840195197903388345604697767703804314149908855701310097985196952498015610721031299,
  8568899369702460922083914985102245688244722634838042681902579085303374785804839556248261329755521069466617229548666722445496488681868273263776748078724625667884226973904728134984913325772674237849957047389725990196868210905720476297120025373815151306299421507144958280635209630776275426052286403720527223609324678998843272943782283868144293793494183180612544942378381026151394117792899831706972437442660979036243996601078440001244681965485479187580,
  5519355563196065729304641233044426747140414354654124241273121934299275926607568578704944401432530223197826963118548598519040268079945781899806398163407284207216754961082307994854124089263353152835679220543515399294012,
  6446523393183937858401885515705982679950750447004121859973792346483149000717535796860410400198758674720666670582690825004670469498321176562621084695633323486274638784843050852220019100642745986149949701409530890632594425142023478837334685971939812259340879095534143937783195885865553887984839226633383960328508514265043613411289689111004866888971364382437544071872484746535314367139687155970250162891389969388658,
  7503286518443371923047625100363967153039781168214505290410975162558279468062195822495754234012677365394598245960450647715541680519519342168516741821532720912963612922854309131799458215786473502949233170860615407609872840824479038299359557949243162211186143022921917895805460850064106833519999327980222157299760337531741897975346433260026449109241813553854806809165237389064318486251959243884,
  70574244774239539348947817980159812309628356708514895483699951125441352252087711039713445071918659268757487827724546278298866387745459006594335149077729003714741471679175016922304543605416062666150776935639609310331766706441940512876085355381068205419095640025287690193889143887936597483045283304895419866783863882208173811368545062333014986431514279154158748476517,
  82143311528779689812262874690653306803420256630591202735124346459048448831967273414246042434558947077400009547499649082303905394982058637669504216911528481152214916373348342694874319428194124522319777850096617373896179040966175725969292565314198735861585769380362418882837181955710518909234834473754639256586675719671862097160395642621823867999,
  772621725179887599437273075918228875946162242393660071145173220696615162911529404941534292145005918205962649620474028003579099920565032665036449097360602883781686330402950050205721445910596281968732386176172329085288083948320760419729517064781253297280697589984312454980862162661428278839678393582990969826963819088984,
  2195921473471704770980834147452971756295313523921967666458718988260979766114896687513384927126747327167490645725913446628658099144820130023647607224916147970208191293049870551656629465478445067331748483965584477095911178656599000039253112825968543070350007118004061657289687173224540271928169553,
  504159199538904867362728287862833531804265645327494166741258059284085925096974896304535825928260664437031423931726654136992388201057366995986208696016424229335676992324038654611305642067108006988604739164530739077120384703110382935615535374955111494629575945303113,
  1791133285693414049404055963882509735157485555969735013660440729634008819075883098987129010518476266005017445463858859404219292034295141212859480236288719465161970157688813629155421241679075449080941337718591546630743092794467161646820877847081712709,
  80317194270844130795807595622908274301000757491838855656566239576070951496323065162746484158958681819392268865683761638102129872413832689940777931723497038901809916129617976341179170596533373429695923385401,
  1072899605745006924372568473980190379132691727556230168617510219158207732046877438352834090753900533987838572218946593471566818743329811355418149242977016875,
  579236890572912937303521816754782630636632381934842132412460190738,
  198152649852133079692655729672
]
def atlas24Chunk_19 : List Nat := [
  1296666493374518525216762961988362018239825600758907588117360860048122737628568642603524886778302421270325637147053738541130795522050066193172762592070235798190706668809670363665065281292411530399637341093068806615715690990933603091735028964691539907885664886185509778981622235511510830654330338092155891574578817111605985044407595786358495477851435243645443658833903374429249106765389799656653522904441724544777654805767939439514344754784506083783722078129267159093511319963827883520191964791776741584326746054284740377471290419441594029641261295183986232232832934300448385912258167624166148218097464369645913422535630201909663326612148632160103410475702627182155317338850136403450366845833126709352428194936476713405437607805021467503791044647911534870795977467372783321036899732162416683403669999361995852819122517737110355327089291815226068875865007714979171765666888508725124075173413280905846280820006473555317197541135080194918698606886590815665654117051758795656784975421252098666158441062132638435747045689157131819919431502992549096695395898887369095106460174418544898445441639640603750236242800057223549839486946758927147594472354180962934868173074564577640763634839957994726950480557437528931474303122860747451901988276353926816299394086962125206266028664967257810551901207430901161046641289729272857117652184235312041124787865199890685802392119266252803121275062966617458300393062603968502004670346622405754361057126985476138263661636466790774505324805174798622600917775067619133838545115881187324108064325798790138527930730262788852737652357260833847565449550847292584557543669403371861246769911230,
  1092049753035837201651113624336101414947388003618040368729526593305809097376032542660720031270036869599944796085006672805688606672547902017149124396209267717506322233703501796091942536982153437913309443705636703886112196901440326892545233366185970880421835827066846960664046639789631290556923581187584426406244752329518966651702390629947470384035367641325795125383733760938327248554239197615688165722727926000884361400707508573431871510937600959413479323899575897926576151262272722927716376708204363261601254450874846413604216793889408152257794416723951194074638034149246327251893033864176467361145816484123338583532562179745505511521744725299696627977940492160908135187357399236048609624906375197288227039002767985756657001162966562193948401117712149948991596548033203023971586015625896831963912813099350973334614187834780977401471084100345147528738468100573859364513605380541755549820991867403797203436364336672112713866972347646679813499446756555041738442702570661644774558414270421937925633007564580193252757334797804827,
  151782447428245258422158797926408082463071606261394202005197954419985131479832040824339573224181659401756383871087709518833619039667360428351442225966941292799689246892731909487547125602376614865361344948160920591742856721045421005681918542761274960110703087686600342528581776163752490275953954976635203204273029697892868190654306876645931932091874580718858456023469471298127489624899048244080966403398206706425157276655387045511196568328769228605582364319904784531139483085496787807463681324841188748927147121723250543492773668015744470310704277891354370157317990870336534860446005900930607957111220331646822608957185076055183659529473791517459637634629854185433200989235239249835701005056585763235953233473914169077995596114116810268798926122274129623407913094488805560768319083054466336923323938948943696947828402623204672362207859889223679905749712920145007136317464296614602518256808858432020957013444331778717731785983,
  384242737144068739115596877516549612173363909581699537376756612114477224195998194598249890591414437418624230827959002945003310579110360113563025413390494462069828612727268621539111828743137139994624115917439807622449801066032543122652985317270265740764365289248332859640572733388997709184652875821638045763847323579542773511763139436218969775083743086986533893548283058536398365114587396446908044361618544,
  26657028650033154530687883033644748452668430501865756907891977262019064239755159344758590564352000700143492472499987010448901394115764473670215562927543058719475579988162992314409648901559733498638294469075299666110733873222641207297124310650189780412112915381779745878680957639541943952848637423192038462502698608503466794070886719465651861464638058291399318172281712559524968,
  9298963098492590952633211245957794721787388904692306480501424311568780844117330673290082362500008773211422917533883990657881273790651000681586451105643249701180605710607356776655615230954762265237089681217622623988504076557102505245647629704023684376271796139071951407957245831377387417784927428848750001256477639631431547215323256962770933082453088,
  12962441569635613111480608846890768475364100170098233573720486786305092326946560795404690288307153423772701903094449600328446337842279867099747325378483814497688653795808353877376675282726012698798333850213990904843257296130079366724229738044709154964424566750348647673103750403691501064772215328784472761107816021568056740954,
  30840591662725521808319331560757725143147655515874504783781763152014639008220383339291815806386929063152189244682045462900138546225071188070683014730325590341380062196734294558245809085098365720982139738836646956913907134927267504537483476404037342058554517835723149700670307880747207631462499872588848729696953896301389512036563263663181277595637012251925000910132371996220633021418139504565732519328018479075544747794430326869155322696034759186857888083359151195485275463737745698127683020593372229552540809334714981370608436977968352469869457469784440530214601494534968125109991530881557432040637636196832425,
  1382939959547072973217205786623442779059331852533755503571106702011275219216435653875047910277311255779671472234069217296770938556277886549838581790868949950299602399916188872415763278768074099552948452619369276336291397607021492044770648461741298242589570554617346329230285774059231815319360566389828832866792143259344598674727873601574716391085110852001340312657151170210689127602055846771184824896922699019573730529601915903453732722134962525180900422137126634228912087746285469226738941270779592438633865276569563936836087207040048742977658607243092038394870758557,
  4261512767010208722612059313593335637868759403488390820500059312652604381323262657919462621124694599528331984242938632497671167784141594171940206397595597087294873713243637683740799882816635397161928045479341571933667997525595942976133177776502473209973852178773957591419694519747872035621889145767336493146056194661944649672266092391470667705138919444648676744956913942931441794437455364194765444704232198551786069426007063708356542770717089052482929999860300219915611420023163003265989361892057528683304792647530797677854086752373908,
  13131800074197546982737110525009068303227469594296572748966920082079735197244061419896640111772808284746562654114812642012667499914867393079863942465763503978297350757683072412200798124228694309215277067925117979554199676063564994292506520438429263582746123160697189587630707857529684494354836417023740719871695702848698406008826695075957559173399522574502318476818189766969638650117680646365384514273969756148401459103523871806055744259875525531635926132411532206843810579402239456703285467271114777739,
  911025081802289549571349008532288015355291171528317343704779082713165386599673149548024453162170369011715634957184367552716992696191476734376619907117310018384498389125900432672277227723176516595688294458567302558421927829769142928434651966457710830652875508356159138110299450296232226834403012607748054777837808411257700399659874082805593218066547506530965419158117002761495599302779016946533358504499029759941937533420626157002972260807340714406826380444624533297954772099,
  8568899375435855256309730812470914426251973952163204402554899507370416202245350845882839644071565331117158178262630852092298488109252879274101635948070701091699241398810483772899756475871646936581086244103636179201793294448254548751192705881142368978167890794954253408283554365510061460946636760672580301067912213541363649954937738457639851766241748937522923590621011688227665540815621072743868452751009156488382152866205504555920625608447760551036,
  30442846003006923617149634912715947185369932023805767716237716810933892517399414230475034871221346069812349375314234598520029933207258422712185476779757448123125956193038890202683311363496792554587795805378817308886056585637495626157290396441938058770295568191885324625081053072622575615388646634805027071970569822157585607954019246776351681205373301223290834525001999789774370035570244689038494031330272173066863692251159472986131576,
  6446523397497264354990017783020696418148755757656642785670431084015674955010218650263055630341244032855078801490923072340642856568853808614987907994393996543725475779637846494184450314832805591106204936439592161825550361745363953543482736697266132629928368523412728246045088914490176205326012135561015712332543336623960448529502112275564198178942832419811970841635455748452537997682033547946904597912511179656306,
  268269722147630823284602041738404364186867318192531007422900706846065920210498718218764924883243806677968266130653752972897353458584567906894027184747863505258145650543082626613355231061297792949085472342426457288188196355679721432614477232103406601610377419849762734866684032673587751302127464676166673687934475270377998048684314608375559369283859762596302468845820297272788525938915624735476845,
  21089268788269535787347077300889450901417148205920891615615271626754800892268981915780235613039338693376467672536021169965760274353120002272658961054137642298157632144099511269434526942276955710609681381836551730522370605180698392050590717315505809969313396824514764928965278104218237852513284805672998879916289527214776087244382315095219617318526345711758246147053589606,
  247496463192617047831730286978443203287046664920650330973584314846259063037136111000729586286596445469022893892806262596242037195494900014977890548844773603736576186415844400,
  772621725179887599437273075918228875946162242393660071145173220696615162911529404941534292145005918205962649620474028003579099920565032665036449097360602883781686330402950050205721445910596281968732386176172329085288083948320760419729517064781253297280750130430537035853140344605964867077960355685768194201901143706712,
  219549744224231759977481959646976938553177709497663313316176486391539147048090792563320772596341690041766139622901987313082685863542553110080716478022158662559135477335422695032032368968616033564046255799305294192404439971761158473171744906004555097304465976179038745177692100913707726435253329,
  581255982893777791855522224263923720470779617743088146726415438405975455902932235492511171176577530612705841995593271019979399751021083993961064524758914204220344338396308027564208712273567637879327877518488672649033756002404193364385387853827720405403917514575447958754926522291278,
  24040167098076479467665177989406164647868707621385385336828330172137918430873489109269026307858276234364875478074725194076765821610629577912792878460373811318599728283043384768028563074283682078039367193832017552227603576785819556493747956751481924,
  80317194270844130795807595623414806963737229938465489265008961528215464107714737223565274120768293994128132411948584535749447453251889956359348076781727884706441933378542377843255941631188701976648306900025,
  214668962604364864325030346507143123007647835313100508497136905872047354214046079091559839905501142227193562534984753375046575300542457001426406628930372651,
  579236890572912937303521816754782630636632381934842132412418231314,
  198239711406371649870165472264
]
def atlas24Chunk_20 : List Nat := [
  274579810188509733464410436193609450627770518542650387434407798416175773203044007176673309541135221167295453726863239224844405183314829747839105441416345814546312493104056662238917705403896662957490077200225460441402571741695026115871920241282174126792867057193083017553513314841194883608376923573246946476946901798351921128983144150620285328597445170190263288932729728567052630401740665928312365822980186713851855915171528188029829587823395813432965357699879033804677286076591502963379582306194500032445013878052988207076237716332521651883365643086468722705237042088356155461095344664424572420684981343997790040682785386808272708561983787288366833104285589204785853738687921255321794086982868841251568032322796586495143637243104910249026410484627465142261243068691843671411587539339900957699114305348653536053868948579473337157914108757491902399834740407087584877485962708429350640584811234120797780541325453697492345895195610855949363483607395345159369086488135015317527613333253101412624395141436003581243819093663639643125559658042689734745238417867587068011412765459988180658874426302152428285231563454895757409891876874110107496460448715246086880579088026977338244556248379927533138542498727842285083667158287236586173703471284547797430334266279331805484677004123985724654321160090441656071315584227915861738890987419114044215717603690235591116088338649444990248908036079063231344922102764382792412483137444771581276336332583528134075654071695247933517559391178679322052951783203736003842132145948977388417233592819436763003242465820281190716742597414409409881821624307109777033399736,
  902410429700621403748469860241853575816654524403962052667718200442028921783919597542726889288498878750156093592986292280915414785811626176435560274172313349363225230068149192874343118783524975836865663067018505899302633386698508628895156213606282542966773059625529212750312065020726683942663827642314017804818909396338045181258244901012478860978660800274661006335507486471998089826549651058844550336913839696733929687755076943950703165919765849176154152212456376306883597686028603221709643471419869202266940509326,
  2411930750522955065659779909659907379566116021874658673695920719389478123901459653485131721770393070952137666967071636026802049305998559969199859793434848979483952036460964561682323110691664595040716540513726903135870992654887338476727895628799486110501397731256871067312320180194373346050872750491551956000926638625743637997702847735523574473950593806525850265987315813154018347393625855660981218201086892463079502493266129340041713202572078602325247056469298304,
  125843959571697967715620643484609567741423657297369308139147353026325952849196191968221102113807045166378429261823925822277997204128759180520809945327508953511672907712618204333593788962649097674252991748307489074926024542606853886078049360375904267865414277231997063182727956758479756664058365009401396191698058713205220367135622043527113208675754757665771513094006960308379822584734307064265092147650676919409,
  23505022537597869660582903504012563920676722333941227433544850554365813593133544386835715545537517949704825771136464216902834734380848554767128768809253037117921416358590995034888533624406214769691373930188939557637092025799849406472915261332955329658328908636410113572191315502713911133947300394466787327419604238863355300285051389818090893980735256556925412258800946306209697412152434349913074475252371433160561475078641901559524520056690011498023542372206283686458978243829809327676429797435014869430203621526916553816107031221126189690620075547624141388242263520931154516117686797397906690054279202381380007894452076617141497266216996924524007463690440156245843211179490911581151568961885765790370962381921868238498673898133303578517253085678537936,
  61213399604603413580023433040695168514896179885290069879776531121901339131737260408446404287114668152790045070194094305693362164035579154054422542637533098359822487423846848308390805058373585535133381866353639285365331254336068106675932733133779598865693095683794612024876426477342196497203209245932845328703287361416096709245184751504505593400416,
  12962441569635613111480608846890768475364100170098233573720486786305092326946560795404690288307153423772701903094449600328446337842279867099747325378483814497688653795808353877380006990593537154555809094263638366212748060197345878625316884546756385032346330800392475900720389623911392686229043710676837416351569707243552134234,
  11243125848412275073311656538736405942933375421299008167196487375295414357564417053216491103358932535888524660289826992394439519816357340592842748670470514904028436327343797143155257366697785346846454089638413960574354838320929379046418093713955651217144095898998207920261584526044093250672614620551159479381,
  2380824505932913835440219030795242030270250141446668997036620093174252286028751841133002535625241942617256436947488480690628379533112460214008630130741867304451242035209774797727056491141570264980474146666385133841403937813804372092287208916012188332179149004088312948957957327094875215,
  23423373811556124807543010236706747018024418704737236235621829744631083638865184109208862492169206236240918152163803741760680093363429121845931622175507199460065634511638185594916334523909156907545588514872520119127215154625629944406597410553434949169186508005969495128018370659220106765900327844675212259413764440514368191068077413922208288975866612904293477499160041562627597210658972216073556090091088870398354036978777880362957264879883021446716847115934883515622370442432767462645250232922150089381743795089277024712263629210127508,
  721927836224344896107440029563405465678092472605053209835619154627528214677381656490842715274406824926625209617143987715779159035580906334355651116100224779773636970162200783200079436646424654164604986533539638285417775443133064720870812334978781221004521825802844618936673712370059767532832361532348750018070590094217834730533553965198435051976622844688739795972961640984798595699953870143251201043487852314029230555136800264947386808739503901352279849909422226875460037951944111996216667602649408867467,
  165746619099405230468580597987527654902735247309412664511779801835734204438159099167389790935069702926092799251398283128017937146074692284346615133352887675745784061156050306968267727136571390518371644813020845165634112642793881966961639256459238497921065092954728786246565485200216941107598357001401119317345261022658252086622669875385910922492243190406844308442413311891355791723598044037285967121981321780220563975248208942668192267953599337918416848670959351575653645443,
  389705915666209421201633531197299445348094808235469129152961475881442373513658292502684411196579639283497925714868636984866105560298900242885970856471993737100817483020982799760922011115482050480953607298422179771754423013727904158034573906150926362879681455844595747562384838554313542675812438138252433689170325767060302180203251045007469362449169123759181617956294696700107920168239197205677459010683148765698423393034767557354586180676707550686332,
  5519355563196065729304641234575948412458992994074675032251026068084032334894787026701784454472201456500591355483047051651158541459356003134892807228161064797989315877588770819759440083160723751495147160793116884077628,
  441462871932503415247603457113393631138006231210652608343892824099963652403123193177232865958794000680879084056386251768569281312394743053031070068531322196814946174518847479875110582954106685817711542113337,
  7503286518443371923047624606546490968398725967849868027604639851554242811544961838809542524203566788725008149814288290303367038032675815584709275290437383279867019547101896317854599844924055798882443937572198509926502989827319667889478456338000427114251708487248873022616447367182667219684728727346451471641454018766443617983435524228353189385897007253496969539592192264856221194933369853036,
  289072106788701402638906040547895263884051896099461427440382291583642324403056320038299166403428837206347351563440955161719558394805670548216563582112379866168248128479323383373148960807426641322711996391444945681826504762177213569268849248973907782342217085362095868135231162934792543927856951606214166666739663932688188472415615089342350809464364510766427669159480422,
  247496463192617047831730287023705895803872599193255238745702620218509181184938002928079745978583619751324057568125576221456946807464502268738241258404093164298996299063102512,
  3861506269156934786915842979216457276523671083233252626065907542488929730087090421785421439582756166556405308736373164493115727336521149629997054553670002801923460997620489186133439634929138670199936064810449425574546884796876930665013413113663723021110196007372301991153121551569552824859492346992192158323187120100440,
  7849700092865057346188928580942382697697279982963293397840912914558836253193467100411333583810054017985185400092014645959499579218952245453077524738272572034399316269886280722887199559878172850121925123407188980026473882708510428681151887236112161727813197831261499664791134204472534627408686330962,
  31954863130110676443740291105539243381576867598370411236227940946424201918342393583056181190866443316444793100904112312544866277964612964186346030691000457885212254667565438309344309752900809049987326139780379972546054052547567483467375271805504812837017142891912683171844592935042126,
  874390081639047073389485718828663320108041255484710093610814209724471854663475228003862285392893139212762018994175593614510739345272460569223673329306969702941178088153992876047612535602307665621645205662535088455122513523902889210416291667264580,
  98002783155500489689215609658704131968080503527577005610808404244607936879179311484822587850135056090662887359527475140432464136578114590654559470527793495907008548231404542907074676857086723373056134200,
  14751938781631905266039719239291640699346441768879369669698769925681179950602491096564462432337970181703055247191845945671210614282099582089802269152856925016497851438,
  29945845372338324055920464779553856984075,
  2000253156399905592278244561470379018
]
def atlas24Chunk_21 : List Nat := [
  3465684441931542216342654075915338264291045645268957711683972225106567236417488140426266244170327567720490668521315324200703861488180001744882018627122565289854653157055984064687204921315002591082290704843424352924391974856269559406908732377904079141397499861165019716075233074792025798731859051476371040033289720852084112207917139964975695896984200188669592345558218633785541888648541381370690456926176616945510761955224787159849707330282705066828429747260836427552157630078388460700631982853312820065224081040478278405737033775118952624395688499874905423700282256566662979398224740183104398521521444008095868487702993133304805600008780934835564090407934872523859349929982154187677233938570774580676390992696355534371097472832951510161068926611053605244094382567811850200877025831977150045406792141303714591003491755898210286034125033065630505722454576746287262340958452634218390074004919185028676705568232266261816472614195030349411126974493298468904428289180571843162404835716133186300307793657499203925335891187648483765352665299601227825640213140200563209337848974413301458895457458882281857919260792181914050448183253730246983739548820464041044491359683368511199999821031665712909585014475451978366099007519679857707926357861306054070436365321363149842731095095180189152432621186489810376572984223348669131856010082550776152884150021880085530297710464474996304289583254019634604154371224252307692172522150096854989290991944415674517018572708537621858792208045128417963930984481159484758821635129578640796464890847471362239100706620939539088272685835226544,
  902410429700621403748469860076818789959017928634100918116278650669194283435669230063889411309039326719812640910799916314166027005180751727986165457152114260052371335895579880934281673915980221661590838637995228315407607993388704246174122373157407339289651160516688874860907357040462751503738029959284984297601480287600230012197326396229011876377559074973998722412053291446009645506793534170188214080757626057567917192033037022461714176182520565878456204719811868394234481615720308600179649166220776425360417903758,
  2411930750522955065659779909583851329847460835435961264182403128299253940904732723245830725282862883266247798039669332909658800724350909649316092448952966981583146782285330469459466125352802069637237042152791305239566400604074335588731468781082439919171542830549558908043474700396998791151831064504882100673275706302851804885634752176033967409830599509659821714894499229541471916917625895719420415331246718388631061482691318962837013144603617866038551824958491776,
  2475367789155517031682967873195541263445936884317648299091884488525918728995538443672220943362441845778531469028065037901635177399524336459611726539490721766303336236307642045301209642994566816950861577090563807007344109448055893075087503646023319951915765522200333839534015517034720726480222301502154837065000123245279701161737294489195996551862760792741852655810431125449104509592222330810483544250705594043103731001188814951927132788347673472507975858854021445165177606978771043464926332674685935886378986504117932237074691267186091592705637865709346465589244654793720757002474082953652658557038893408676363721875760750376155637817879471266985785345582032382543077024809543172962717533939299429822605219137249727497690444882503520939724183095838062952538768045238008177829317412933116839317488218751177699968945378,
  353819217742856268124051982845719309894470201554747277547766384980736673606589439701138821410853401755934767459154094949088272727041554552048890283940854918566926996530100626061737256368400017779332116266964625832517053467290297912199482765372518994797704294425129219536920591973636447067326808273760345375749693005844643334484772012802141235847046534984655385144407179388965992,
  7487533365772561098020795996196162796175298801949971811953682835790999820139356643257804814224174848401852550424322581457780643384331914012143653585071347838360059641622398183766506745343642347812144389784198157067009849839898182217797608627661242849610828641028968785373596265479066921965737706624495483848773460510255346236232604959835899459316875182274550175234495378909118608942302574906764368870576485511196929970743499049107359964551010809071387227247007357919844610179505548573143361618979047339603523650777108984290955868562296271786017640753050042536690919117889098968932830955341593091268571110472066884286465906467899410125659777819339103796068193539981678645485867300282520825697472,
  167912152451750426683060866018286920776399953812122473133925315958357834354635659986752500620228658085340450492815658236799065186828847903677315757195016969712126330709337149445719466621415583836710796249241189128614443822758684703935717105830126384506534275436824615731243104288080663349565463219657879169157391248632295418462181217491855165427220824206054836859783189088893577053126307184234743085431961154221785029086175295251446976601260891542780229931082943246852736617270443968097208116647492227463392013412777577193824123209670440609852902545523851476714436694923418400035584266355406134213210685753321715176745960890561798290502182342546689204,
  694333796000440829223100450503228624263027257344058868003979193608626737461704145643711640647012439290508128003375800237952590647169407037067448902260545418865590550634731036445357188269846650716173981830778125908527798848733658974796507524916795473710012636392873881521919766434292976877498552455421491520973136019865534836212868742945202492078685555172402960306369633193036967058173253680449735887033726251315118486148976164869655043153602288743698623759827546411007593979638983355587959929263295820251913597549450254814222484374065181822957505700758515270568256370750251653531356436239290222068007174427249740970,
  605768377596789318919765563577091508509331929696775832511584174154272512501537915085863055369338982965805395988352890559461326455134616758677227403282508111786089061876559734759078751682041040048893240972710589015635621917296541178360162856945689622712727324393574772359092133481625695719414779898643348092183170952191332553684281167562637630364320286276425410752443462025033083195949685884030533563795673140631524194585449454913191970983148509529834387901113222487344230262961663239061988450289238232242884885477678766352799848682342369931302022581638158665794814765149342,
  310898859273011509544811289204801003041023616306732138930069648781743753395424258438574421468745434008939372805283338618699283578973608609849261884747661846928127961478780583437837183606120402520570308403215624385183905950631895944460180596903355955002365547742719826610049907489425310044009081018726910379061102154313283190290945148192114185612396412403100311940672802453805002977006260451048259088796077615199104007182105671716696599096638901701250989240534308214983251522647159480945240985558815647482095132769674974854837078461774996,
  26257993011380246500540622257323572859672754484554739423125214403168127453124110861368952543288565057576681929502295976326801692888318300698856194434762296928608777735249530005396765705607028265804065462485478426974325495579061498793257139410078877797857265941836436457349215833091089782646354899142510586665593354261115313556414258368830631020151140645246420080260583360121519884295430450583548613777799060558565350135253545009384284103070040230537479309240801350981576699314139919143272516360360430731,
  7123899955050211635699223229911838191741674595068184664510430028440099914242804960071339984051364371374052195469243697900338394586373237321393428818509140473968670935531029245601089006709015124128215145947871614513619227862048585527348292365884209803164935946296519833757266328716335835044165094438474512554321674455656886673885599087419656338044856816405587754746010179391904972010970168076983763971179328306136904645617946611295670307062036487743073313510533235923725847683,
  8568899369702460922083914985534574277350333330488614308899297811803044811912616023782017028348657857130802277508754133740107763814645059772047703635081667182673432617800872511187165757518898280716755123885047888794376157640685454995528378265960364459696884953968602533493153229333604672175580632220631262242610443152986944160388854187210288393301566731623527899005404484086561440272663121979326942156427817431051347509082068811659628995501659018364,
  30337097557573415806348233450857027348998784411103479034465862413414792349762014767284887857109950664406038376841823540640435583151350093681466233859624121391345106936940135386809889890742132551712289455012246466858044,
  6446523393183937858401885515705982679950750447004121859973792346483149000717535796860410400198758674720666670582690825004670469498321176562621084695633323486274638784843050852220019100642745986149949701409530890632594425142023478837334685971939812259340879095534143937783195885865553887984839226633383960328508514265043613411289689111004866888971311841991319491000206564590777778896772271655239991450495728225394,
  254294975270217253212130734158095486357730514400142310300727437157884615408322508187854613491806445851836377898880554759128117470565540950196479529592632061685770962391896029235757507401189130959073195572503821495099748309349444921060063495003899826311522703730447032210287664857402264775870144657052841970330028124165061540461936759150815865961709675976095884193853996645542219088927297640617069,
  2166709548407257271365895676542446161561055081074355386191280615874210698736181925361663816965674936354762115962906861282606356558633100151137908908532420958144323160180837240988256219457447838739553538729417309542759339845074391598580004032093342092250517865150821334601092362465167734674059719255567424904263242887078640581603728778147755409116508934555172976061244518,
  17230040228085825036364213374062454177155360524539769405200183380234715501442800803309339136534156984990422191406460149419449789298086379593003633258047826131487730538530040026750823457205249199877573832706216918322978459392859924494588205167431981497936810138713531431690082362022278685509019580313615624813327549130138578129846284337896756744824056151613115492,
  3164658586336819607295070518781439847996878712614534797373204570245511300594470665747082808931331436566100716876479308686934555332251106579305440447378466805123513201036905140803690937469911145528078506631026837794902375401732421195858176857181057439033241714157445369913413155729367753663852230639825838215881195399291993,
  1609028612925090288946166351049431631969720276659875983120674029658979274124774679024343067662043263710265382571852954401661157882389702459071993642871704619,
  10320897684002430815800690781761203859229702890610428281447653950780550782616612678685697734504901607530481731739179768170418790515200266990572131835300488048138024668111071205867175207064571071952618811326315506454777472762191222086855820404337658090981303385566743626,
  150188828178251144938995869332010681089446146846574375202500246298032826336551801093061009175197071565091510119981199233048080903770246819901412060437261537957680692517569274352529836260747722046386790887013940663366213665121162702365345727226040338809617479,
  3829819574621815862086668094306225077703270365555336167864466260930266977770295874012424836160388168390219662684025101508605744040593382799007491162242644200304066813252858168893034360693812,
  4152301624996863582392206856669081761728733684094898264026011572082739257741510820637807649380869397528575176857705021465681065415799563683411020141477367639220772712884870248926258,
  1997169438216476083326329002846604298,
  2000251254924005249934142316449106954
]
def atlas24Chunk_22 : List Nat := [
  43743087457159896261254415989665294430352049974317269327272025231506933702776102106139559062829636938115151407542301722416921771934208009713389137152781034725757262024332688225460099724066131044028736497488096120797202795824764384686128333666474298956184155466437981728401693956181381331120442531031713052162703379219145853002624081595132328672192736589688321452181084250747336541686386541342285121488066201385651912735757694321809652262386015337056537947070835858100179365035470285989927694019195842399146375581597367695917821212824452326299331840809289320816949030413158541529398861879189106345083302210055330499746247420981886746694913644645379801173667571477286845153905424719887144601995072249045459830258585250035436625038616705426353770103185867943307390413902278987844127418224247506245131763394014063009191760064552557910000150950042040239150994408202900693718476877752388981713386871815119692884134162376921499280298780370614013063844223790103558466944155312115928523663484885788258436725184804517281770622092665530112422189018868715124990697931801169379052660255750763342632334028005727711312237549647426786539197748944925770678095172258786804195731665666561950272337227907982884514437288175089001779665299976315337708205132177992875949467033146472955434006148452285912401832333934145869536729699092851272988547363569086166545616920219229121472098655014061111332940768671888622071206639045349360835127994151392270813626397129397160511929404288430528247582240869762274436747870644440758437936736864683352056817325719948712,
  902410430304418300125312222640373251577049831454315063574568849346171094042221319684586171078512587772243300120137288512369359875160299382360626923380515684558294260807926335501725592986836907013007396502749631228526964914390867784200364571940894564641153781284995547578280365184656721525458529165288811153570175282582213328806333589550809649791026811350723150135877872339553323538287730049358455022952189780629119326181204412705965029374988979694509767558566203743803192701921233644942699932487545292324025160846,
  5813506660858451415629554143179470306069294061987771514106082243460974324878751119179940803669808907863016212798655504872295360144846096979581877513106894472051247913846507822649384130636197000586120163205504859948188216900419170867497039235913335528852359479847126091229438581823968515486000828607692069288935278264468657833606897714489803756584835606727837328271913479683477920332216738746953232720371855621664942157400458641548817919315224674985998207766406844074768465416970282758870603336673174557869512533088324322955138685515757676116733085424437602959938203118609011870289027062818997272467961104747976040149082388999672304955115458621977284747300553270947067665054127024813675778124753295877890087959235173044437245919067344231028762055731187597651280954354224565496513473268602374234201781104834335374899005184849315235078353043249977104179078913527101754645589749663221267601368255214599382812500323461075270896896,
  6446523393183937858401885515705982679950750447004121859973792346483149000717535796860410400198758674720666670582690825004670469498321176562621084695633323486274638784843050852220019100642745986149949701409530890632594425142023478837334685971955479465721933306796090854461214612027560582043824257210626694398229352896630599526111779912178142815269410398024771575201499415157816704369039579050293495492025471994994,
  26657028650033154530687883033644748452668430501865756907891977262019064239755159344758590564352000700143492472499987010448901394115764473670215562927543058719475579988162992314409648901559733498638294469075299666110733873222641207297220749992710221143459221783337455499678498302663211966072740175395329378773803668594430135234229070771110890189062946574587932658050714132548712,
  336459004021881609471028706265080401731643270199550924020712535019840111422584770405922600760158390127013025298482141037084709731901727394608537832744240673930756993321473024028999623512381593303982366589742568682245631255674688572981336952751475043757439138810040879692014921046766690029400025520334876357431499208911084797250490866387357519596640,
  53094160669227471304624573831841891078905726204652716212952836018351243238316617818522041175096120187202442093316030181849890857271440319706038380964807626720327516855854356573655006694247131022287172530155880316825587919743536706326416949378437183764975128942663063591437230036116834960485782810857888439180344785189491284814939,
  517419267893345228090884022586765396899825431520531637545400998019164360617307879562389606226734107599472272695664487580808689607976991119201663821481329186407559436574584183920761604912145105406605932662200953309347022508624401255373072538119899321130005124226129681542787559274006516090944500167002627739038868560767061875643663113891059328235981178118553275159813846417945906635366799908646053357985957910942404077710698203895467528290557754189436079729308936460131641187540033373108115105350840955758753093827815873847003443333373069859499712736953076551702230774095606380072565758966763495520486969303639468655787,
  152300453224992985268793189825378458439063838510647524012448052181725383709200999679656689211267095978081633483296755019597887532952561151756601172221935370931506162656626349512614432590930878005702979758336215102183869414382307418437347381535365643814171771688278610603103251920758770767,
  4261512767010208722612059312545176253904977972848622101877942122703050115059778898430533786046167065851634630896114646638969093633094136916426206675190594262984157876948995095597950239326632072815164565206257914766643176776640030667592282490916325809397679209032241886843469959325669121385688229679250363270271770110053520236877517365087221025423001874936513614622590018896593194194701431725754299960581003078590030365526252168660840807156318340688892527916207207707507099516483511150193231579943034688372252370905196158173181978348692,
  7336481933291432031004344577530382777327663265952092026697146729251933010817316241707551526826329603524303447913131312721486747624730666339174190953025598159776589955846889196091552021683762381366652933727662573593896457029609956690689083083496903150662,
  7040819401438359353724607176118055511117265688302970060158906262009526349242267141545898602693823446823224819834200317078069421031355295979870184979632047895933150443107382230238908271804115303385442496278335882532780945728226907269713001692435035294120815921611823129603950389787658806183257465976799475975566988349101520379598378139156842586154529032953612683945513517330558102241700948788119710854898697565914824693037197998340521169252786348010264071635707176952239492227,
  35098211818301279936855715780749616240026965321681364209251523837145271549594075233411141748116102582807766128675856931799481400584786164826307394089294508780230380002512373805822630942797407357815828987433156152501764741295891657493315320254202904205439688063742342179722510075604034364304834633523949908026567759837349372619448208014969413303684815844989282373436182522981039540741556733789075893714140223504857992701080540708451672225600088753687677,
  30337097557573415806348228888416409726803831590002262663117814997161715648510705917384088794071302723169651823861765814620769834273445981710717142820535341525696923474246391847429356753489978607863308593826541231690812,
  470306409670523582996492234957907997187030956612058584291678720204555215363449841375964346360651124908946182514250305938131051096779965541314182866626210707596121228807691481928484949844023886218278893922641632871864684607255270427880767129218176853458722943810376160587228488627689928155966733759264030727590667034030975516772630292716881412370402518822106548766323727926533437423378511459323356388110941296360562,
  357684099774650403883186698925277420037145390190813812992247745367693998542766905102847973334141348163634680840221417706593129919225032700094190101289196025886602638679164840299702392598852274492357416793318947665889096717282750046360707502099682546593122901651636443223526777728204423805903582581525002187521607209055958605304079636799889825444328318603545098710379460981233876364265968969452653,
  4849825175169109791575896645976789919001673732594482648020781141531016935607953714922463114848155476406147085747868018114509455566742478190717699541231522420751296778543501524722079901440676570905271715054156423228481723603436824180398440477917808488823837036280313105143214663477153220428973869375770006042900545311443380421495848752618167014624477330298135009932076522671208,
  231257522695500035621411737182616825163797155826185050810815599334820213239941350596994171237235721192785717515651893036732190612387441853261827002813400760611563964029497137177248657936597613220167083906311195138484701047014676151055833925557761466220813429045813021501316303526340736555091004714183643046142387252430001799400242161343918826932521772339170403,
  173978823368779029973807675029776924324354855868695084237973961633536786115788403925621390307924345107738433707138037758934251452015754712760637040130241385366496358256620778028823095270800456673920597245195911189971248660278108304299155405476669171055005313212644114915382638350376644191476978756676557728899219984792685657,
  11801542720583313198125921735633677349338979605016593443782261146301374737798700180021554605034290356418943223077716752181355425313692459375385824344819108907,
  2065036082693056426769646884576355672046443097793972256551398366155026219445804478113887891323588392672432299919396708715181629331114347021886773518740115951729677509194838306432723610509752139098851251053075128471514656096817018147626716960147072750462872819727338570,
  60087628873383636108997648522050566196141062062809767681592729323179068586433459039723710039204712699865408918574639824891360904459610725668243536933773971503923118405331270631063641268664753375601114688572515477875493748135689975018387764103974302372596807,
  3794925839656307315525337441388475168231387835260964043648580888323089365932488896261310300677049527310602502736637679304760700501699565292947915463115873849951453072905572127973105996385332,
  55731209789836659869746629156185244276021850600869704546546253537827789549122602111323786945576106671094651723977065111855421453703495804397178327068901862930294690771201146506289,
  179707648788403155700315759359123957765131,
  1998630167490800887322640813647746058
]
def atlas24Chunk_23 : List Nat := [
  1961507880913418559177291769640074537768544664570618322841436393844801181617959729424128720825057363973334862508323662212431759652693194921834043019815728094954219163331843152435627189395349333845286015471677644183244142093904201933725508656632484449308156168297640367568849027725161358834168315432822536572058758271591096217157170023955541009799086093079299166795583160297499603448917716253919104084433239387813008770005870995949962348787816379923925282639590232912368774077241609950832598354760052348019875648665675772245154635962922976934254112248839003601018582490055070662899732300188471532999465246816832859723725079941437569451845172631887427761172840937270827887451097855899632630674384704246460130899849173255821434404603983717864199812325648417097204916645891044536745636792725129916386448598816174976672800099477696009211341031478748651443915796623394827778620340682239992105791281811228244098502342539848179058607217386852643408560599004630123667647204735430438284876288484421821883814752477482634665255312288487627659594080295672730544943400834581054037405473329350890887576704499639864838025792546311062176021157582292087847850294372304268278675281984980394037969451392391080685433072583216167055421849709780905309837031370694244445142905222188516840540291311635426555103034357851191073011564293585446469087951932489587556238187279933397854772093631709251225029429045797691459403139418123057549213692436543994838005074272842381737666309679680581136506030398956960318675244444,
  902410429700621403748469860270309522361994713387678918752600099912108338036089513307131533673504168778930127375717680065383749980995597735998378807974263613737709516002200959771145346856549045618877328732317929336639868559607909275588670631041658966587009293584224222770363463737575307745193594089120900940703619844444299112485832447287077124808737092789931519953761813629810272727084479985843453182707235138912620240453868120361823200301277823672447302555187616666440156870146604476964492600275779736208792358030,
  2411930750522955065659779909462161650297608297592936436558968142524028612998777466559754513101535750085390680695470300574298430966025501287179464769906016649169818451673347311635716251710717600512957127286602247239554197043039599180578482972149640246465275664600282760855837011473211348071421193947115467692923176045872593856333957752322185905803118087505406060977175233915544487724823660873783169160980824031213001085127887354106405910011627474257190810527224960,
  6446523393183937858401885515705982679950750447004121859973792346483149000717535796860410400198758674720666670582690825004670469498321176562621084695633323486274639249481019549247353308426800778189652543462244786161699974858717491490964353547912179501768372110682636177173933258579159745981687243108861897107609314526812092550116090051985296550415117837898795772260548807985880920833895921717254119774276275932274,
  192512035569895907348081610001113125310883813665124902402597663690625612998949965909379031124557153468072053649130202709913048636066888699904699704891328367913357941615831638324446896246004833183402646827313020534280753456364621524558452594514399942363776502852976399515470691697253244114566335152790085720108267715056221036404628600543706401686697552676900514057020465900253963486979738160488377915504208446292125483402308857748789033488943886717816780500373352210100905720631387098872490817671903497035635652105861831746123458065664004409707646834485586594755281370531256078522415009181798259753061425589407798327746833880352421028412368003905481926445628893978560992984854491809534126364665546610068770697863034600295794484684638270407481686612250725585,
  15337742868761722676594376450738380433859947545949969891595952499226030103976387809438401820970992679329682788349829589628293056945704914672158121973376634936989944703071693718274253797825385809008663514880665121213313023621124398668059710449634242232011827765745128209222745266763479241879085868820652411494673102199036658702038044032086036455859693809002181378122765375958878698736484213564750008744792799612617067838088838929973052882116003771442069219302156135729291204706194916260149832414646988723561367572827185799969023688164999231995122250720023119409879731104351318211890353501948699311981459563320309220350600439444018665108713060601023948533901006794898132310899364629127907321969132737,
  225252066680894095508157998498892715679919760170225841936398530234243462291106050569204293940889031926741136462670850541384550728701919279752638080969045875800087160963836889193427340022324723200503694072825282965866268389105608612544816440793003759705623246843925836385902965607799000135890310603902943500629101992447457281337344612195532839248436951673318960822881825248718482870581941185784019585313383986758674828958218825998182962809707037180266612016977543157759382214561515147381544625140363518679092709325781802458750885868863786299587613195563233966550465065594866641597051133466023246200088720012768734005981018331572304450207000521126619571616474294,
  2843991228417805636497821156190895288398609182468456814771083110845167709697853633735307530490446906950622852329861275324919620302640160825080791340995400264711023948510319733887418945711511512846476233043931511457859023380362110600103519350374764314883501188243900258150712022381360762494919120046949308687850873064864328647538068398142385021845467726184607018324910607363589946769904470097957472986592273575010851459005235194225658851937009558058866323297039402305584033208239048268917550335827604501958783105419329201822018988579997857080462917592435901165291890236233920875122057049826391040566343960991359222547627,
  31135004226055633509549905648258976186136549938254031254740727336008314820047291249016303779566325888096949982208877732519818848577344888539199958620856267547662772352351869746275567563094893331868579075380681455623686366118170050634567602483396463852742169281027832303895581668553499668307268631288360275866335804507892853766824223663289293534422276064850477269179661129094205568921069095223656784039248063516185057382123724063550769482097858530025140523002869844919550508861436764889934808103533089917082369374025811541950126044010740942467783261714993952971309247892638,
  181026568942849787572208602710868083811261985535510024108078756055245313423475727065061757487217019195537462887205683835491402672519863468634939883257043139006275252868645402855144013940965030504711241160068121455873821958016968276621703451356831560471236317051050233164740902459010461319484700935274738315394101118337735530926840857386438557898707100255827483483987102749005008368389417029573189455521990392217194870850214654740399561870227021163306489217368653569028728146229326347577039635269564934012415330919552075162660954304488596,
  586616955905691922970016264211025413343870417289967746455399631023229180508612102779158832406757136501730580226628502453485621196234031486924824603352906253952062901439548220042152707012955206236595610907271717529071185327510411171765740780353301699023942,
  2780766829900447023101157905705618123834907189970000951640747719096141226229213681342816315760607677122578180887631175833262633223402608229237171243722528501310683814797982821486374988931552334962742803771035060823447779136224961790968409209095831609151297020491229485039272576704440383628192975963754676496271320957704066037897149514768722371857012430289707672276701080894311833805577579920432014843266627731437861166569057409317812246325350725337469396539553422116345821556362373,
  9879268360752177571262457782414373679347085632293321772389644955591867706630010444044341792525468363175705332608822923587056152144632238823891528164617796272661889500953393113417635478915519131790770151549295563548066037658750435274119233438382041587575406646341836249895646190694868678769662822624734704264772902406742093337268300995690586547822013618980031056273095131353466543757755575060492944779366603586401899906280559949255820996096911762063344678986442904705,
  30442846003006923617149634915787826569873873655756036581242594764038777771864671421484460180839207526711322360596606329526855541122859538201621333379812160393192687127122145225443162275252856494235793684500833573519313404649423037827417014769205263339986839196659024810645822600079326976170088052025654918657699155362882632216130360942382740452524396438110691645742405664739665541925359132404061254845767366338006959849432478566583416,
  2434955688650015251363095222561664387341841148995879050157753129740422723017969316673181558711647663922461006369879472955154644444699392131537571156252081211532581698011505808945562506913080574580475099417135102863152545491543820635134255993774134279636183526078619828491036182406001958501687113719908772081322051553625719855058878178101753889663745331755844977447353510504270163634724412807504319125780572709801001286366325,
  254294975270217253212130734158095486357730514400142310300727437157884615408322508187854613491806445851836377898880554759128117470565540950196479529592632061685770962391896029235757507401189130959073195572503821495099748309349444921060063495003899826311522703730447032210287664857402264775870144657052841970330028124165061540461936706610369641380837397794151347600085551261348402856643978030222445,
  447230727579794640722729269565006149640912699727439762632219522819514936848060620467849254752660978503990483456286471292409255798742989140493264686421180597428991758706983640840545304705433088904800063097444831592251766020126340476139986945584243477569970701116043662268453909639110683500393962046487062996915035400942474280879727917924119164216064817945158962005252686604464663039082,
  5644845385619976488523094824820833113519108850757061902282637096559783856205261418503632204061742366106045147465580022079546976072414469688717348290705679230741047420590496928314770328091885413450912629871265338949104754638758017147465210798473232198002082207033863264592323880933318655247655110422338035575346064553546850225336434274450391992309794212962,
  15816729678466804887207292842870609004640946439033084725466875313039884999355201785207025042530533703817088722200779826700322882045202202780538160623368534684444415697819601044955280529694676207024206780437528312802444166289066889610685933959060966318906503557280992946034693961617445769838248314270394449708441320164611161,
  1609028612925090288946166351049431631969720276659875983120674029658979274124774679024343067662043263710265382571852954401661157882389702459071993642829745195,
  2065036082693056426769646884576355672046443097793972256551398364562744353969077753356155637533456379000791584026269998959129683155191949322120331674131997453244019996445991049334037669397478799968195547966430255474420725620159977834531584542050354825994912144950299722,
  30050230018868117284286518182145019411785309747735411822343112035471013396050713024412089654079498416574589261222978606207383538114272209539400472042552699315143881049517066552045839022444023558979543318118463700344433442983953743491303781360471385238142023,
  8349301456723316278874975685458227933763425672932171775156840904237631058019902136635558482970,
  55731209789836659869746629156185244276021850600869704546546253537827789549122602111323786945576106671094651723977065111855421453703495804397178327068901862930294690771201104546865,
  179707648785432099606030846699366093163531,
  1998628662155713116300226536346225674
]
def atlas24Chunk_24 : List Nat := [
  101407580653847051588495143792210963587633529307098042069695111283760951931772246055246166523584006539417802406020751181085770177540515700727740294188645808509977396930943929424464296845024439748301627815458606390046303477909618924583154725353677421324887989554864594738961323957523965091852672275429930968088059941920598472127282688502367889919949859021073933173292840174915349513394647559570293189135918605193001789426230184819520266598195046327119280164010502696515778828912880983651461111081533014543511156427706332506319016463828340929646460351273748818738656148986362194793756750940691520774205615171772010799598908626346714592910526245463418559303175566678321465418609700691222955140143486339619053566398065010464222575096689616538857495360868625297330687743566234125023312824745334402234500563473318951233918307501934389216654899427863851662598344461183891599105221987866442269127886970813586034981725948595607603543111788853010641392706774179366373303247150065748385988538994026609359099516909735472647752639578298000698526859468441944317857576083412317098029986658222850539664875636384926811217263097677556971162798234427290245825379928132701722546705638222123311177068222184740227464258470733628270803869614929930616026290848443975040724554970680993154873637139965452238350940265369403840123399773728174642884123562774865245984210665529592613841667126796859881995596373013534144625981356688634771980580579545990291878651096266099151022732785833208302997,
  902410429700621403748469860116647388961890427854175884522651624147810304925891552673531598653071853360633923139510309221697788605426576155503036484056779023971708706185547460989014877980968085573188740903482606611038367796785128986171096448713191418863411380200055291541496084386456418265991801365818286928935391463742937327962276885909978341933806695110216336357592125536380291056223067333674342870875713986286949538724319012571211561556527399636441859675414421306562303052479259494544110458602566512295557467278,
  175962518471856284315226296634691045102891977160231281722860854137744034259161701001261353313434835575960200697980739693689354328685794154812157833477294165321818729700480227268076909191886776051381546841857601958735167265754880573211491695552670448902257792381569817674334754416002234415413955868983436774486394414247456913403428854311230369872756540997578748398229115249124755537957050164969619026562398872640039998178102935100302470856729245797033550005110373504,
  6446523393183937858401885515705982679950750447004121859973792346483149000717767741429820266606440062739123667587019047950362788655958157407603776535811576448064049305585977347947153875508002193408757674271670673803759163286201294634097882722525220523774227490778407534861145027926582077324029849202675815928681282620243859494715371828817957663900158216287887033416383671973855608802475518350052133250488042785906,
  192512035569895907348081610001113125310883813665117316419433547875048135355652354453930729910888427701067497708620699349921209841586364261195347832848935700516625485303341567205602646065323158715077485257457089077987824957018841983529712407327208631006767429825077359019839851663755360809700579313326835762332266845705936540215964589602665508578079978900359438888755471495557990315080791920679146930568898871341258045800822697478370242260765930633128288201035761542465960511354354450741706607201445800083081321496649108490296599759446721794155339299730537987955887077163466838093667022395170148706651706125620266963072819139043263236380787208546553230749306105201013795546917408864022962990076138853724405222415403457795440010899857396780265421713650486481,
  12029630389450254056745104193568471727191809943044283891577863507929014747211407329489470444711837379169335095511626332487308636405743481852738872426387562954910460602123087806417329063320352431187867046020235405920838182546989071803269038411419265423975290205694353444804117597308001543291430158446734532147606208713547753176584684650143885678505626721,
  15484161067334372008288371641194122900749119512232880228137326399798382501869000808508813322928604561724886453346654067081225969396164854793341886596354495564537305221921470886091771265766116126664592382940478093429183664039843069753240472895743354795411432391541178725117074048914660356129692586517216635402393222486323003512490912149670718190232160409744161224711916259848849415805460378069395441709423882389562777702185591036419888484980515831974897727224425586688361174464185352951770467710616557940539355861458571076740999693107554000084554398785982274106119483171418654722920675761371558884760060849720368292484214079591177146882916699179244636633828534,
  21979667759476910460284078511592148459599447750896688174922162295993397571872660578540473416807947180623687635814735748461234155755560015078723497288187699492034911511715046862909482349062973936691855172493554691948542800380009256843320446142695187882971067883877483085068818836917765405700992575044226526143239897028421437320575609235040834630719288673486207038583632389413079565769894547089210091891415603561444136506716191535912010832327274892376700735895457181952645295876891493821313416212594277926433617004926996197052424027324670184854438999490084463028156126762581045083833536409719712535711041367108019334155435,
  5664522078094905444365843953756923769392271159236850716104829824227181148116077022382088629112817702301934347346910257753641280338476626057854553127425461585205844575187106349893424316046420210843892914804151360000032021076614751597920102103621478287759377030454570972981556648483015434196484762243300696423039373542671930303939341076885909647954205513818837046650765519569337116651712266742445106653339532930502230441416134257075020733171856752340385872834298848399078829420655542080036929883056964471141012009149933731037365939413856000272536141340238036201314220772510,
  17455156293673814927818994944074958324681122707245884713333104356817498086610126936357209074223157164448961324960422027908568635845676565987457099656762282192720522393950362710642468832170106879505971604185996459512416231167121038705618477915359151782836544052553900940894420447212896797134363259274576955334718940000581398380266540296047029311479275732287101783758680825499439781076648259077733721294731919408359552572302424393409436242098494992740985049557048465459483768614633512469566359333581431615288520456251454971632047659604008085,
  123999866104367458574660678455283870044022727147269697785392603714266295667849286156712327132770529845363174980735051945726659212050373088434041625606753909132725617117250292253565640944912097528390069869820656507162370995578577299489338040212814930864126540831571700131009068099405415093068880944758171369855687678765874341382665292952086711730066804941700040798627448332605645962473203509477746626284384968104949915624783863141385306902487173749328260509622532882860568403216818101825027462545333923413767056522172633730193,
  15284464578814681067701232385770719468675905712412847642521753377210283643836625317125438846902997639081873538979715015350611813044273329068374011469158248592786260407944011613315110306854398919556136377770686600400274974905850342441469336487962938975422726909263580352367620178505976474941518287820175534119279463093943845058523374310394173461530354847331190786870806741924241798800935026338361418850001325223841509415314303888068397931375766861837311975703300717152041743388169349,
  103666388241257105774991552315067939223687784325275929070054990420468674190383243841225921409952052219509673821001251022976625166285859265501398896136512346477956029928915511781831286595974454017824830166469788157171849566832658973396585386448484638868320848942625450345182126747623782067154608294927668067311193946161902373916900237780932458380191482376621392246248581496065962303123817663828722491906655025467472225017882410372459740779575517306604541060634973312,
  1446179271307842312369569559812054773341820974804266520602430344441865591443092808018495641998476700545502128036643937514756847002024946238209471985090449492415020350725330657215490986899175748939053528578277709383976635453,
  35433268766064651592213989918020321108299223868935277365279396691738161127461868969847833635985690040200435913506922083937671620377354949761661154769030061627261792004198452719019621099268890755932514101670389527240676655723446873019435508813505112942007905327655425542537614214941066140829927698282948768021970161058505180410066559670510679239994161979509596834423692842468519565593167277181743922304128928189554,
  384242736886974445486181111104043873030235084065354713181104986539388654976980666720184813689756842820219638209915872413315070437194566970119982733068026258045093626347073682609043200374489604354967000309435349030369128435211705859606783592275365075067544632656270969207044572657807448859944018512658467659676718851638577106287409350240172051092677901656945761400974749309245097147026485721916205019712624,
  4849825171924123596381376163765554731573632287636698893301590258569104023819722666225078460726128152503690956403120133787714330387846425693301084866434090126487634143311470431064713403799486681987266450297011501281472846625116272409284056029859608957126811964876787877986140352770015601779126500505290000448405953193595244539385184733161293244819793017857308882329782791984232,
  229150520381555862229705519553989084672617601345381460939348812804041758643876710310078795505767467247344797153336072779400096129894111876262868528986077327628734850348207114614557851519682675186841092547126326198950337508502136808923733957444209473324423498996496024015668319534417593323295659286287347922839677278673897758830897639492583999256312124985576547,
  15816729678466804887207292842870609004640956756923402756365957294034656174436722367633086216530969258215036144584184481763802019170390628884467853126854283986816210775152936528256469839519908419250087202316008476316022387243964717712307301858656962939782497030020208142702865837797545234432212408858654825826109122079282265,
  253123621447049692321854015322031667826961784695624393370598290066619120274491831193903146046354488865764104428863171892521179227036366478162523677065901676228614985009837856982599400194287754315622294693846361808155135779539222233696899970951415721458956140619639759603262450335882443178301203897420297967504470,
  45457920989283992404626859835128664715714184206986133961148238699259485458329579241710762136308653579784188013756707728669833194810405,
  7336481933291432031004344577067696330332908911251053727305740787535211778300237603980981414770648920461742188450769217507010329597165676422792544579358492479560025792229944112281735771447653828036620932091711153704272308483112242957337087503039366958150,
  19608690020650351170616048523383851324008872983439666666385590133295760423124809157355680398011802613439994566279958663452674092261218058406749441365488083802266954765426995094604963184190172215973514296,
  29497578624756260308878887717299738617504826777015222357368686546438981586944655621404388270351162395536678775330142560283180711534027935470068577419894220230412475438,
  2001876066690309360368297492158106634,
  1995871007378373380215280607279729674,
  103494566915
]
def atlas24Chunk_25 : List Nat := [
  5242649042673110176918679157437859583514100710615548840060819319891025210556331000353664581624139195350407465970324354985405377885804509397084416028727300509799110223782352384052005665762268244999831423836292973350058972049240849502201030178458212565422389783423689766308572027596366532947643498095066908973594585397268087199112830325105006111095145227933531636979619619337328773402281197413500575092095663785812236623177285721258966781416217780823569851451714441792452598478433937151525412542462544423994040371787025100241013644335357893381156603082137871988135497308073924295885040011661991164712655906098762271711122508168436877560273377126784586304203736228064506205026715634372125951743224065366413389159048628166753877596650180146398167308375856892174344046600594691077512782991218054344297844444850609182798385812916984051190516668674783087472141146375218938464380161547142811223473314290384209357707548216297075876446033716016856146178796843794062507269824851107006721945881589564837131146151085538130823119142110721525973607490019353121614227057053564532760627942608062785655043147084403038739899744673714428755627088024514102649227719898010992953062793023710456093052842130614069025572953995361497119027197643036237887336269421587254423412459191005497007694273923120404798885072488680036425473526799024864696138937275557611275128153485738001265036819965200391630369079018927709916932285882775147972753272437531868693764430105998,
  902410429700621403748469860332912604761743128212772841354832073685391400715203990086046526477706640164673395399354616234743880424970796242149611355519588832657847176358128091933724354121369490522364616208613798672235259585839377980137837517430698301146908684900383099341851615098838016823228721765065780099082100763426690207604693474831674172810057073614282222980475809851825328077926671421766561644115937212005307056058581647741519633206756223180214679176637890487184613731727535780144759702101671632480147344526,
  9879268354142023948942458509094709003625574433187993735628718043634732630565867303799109121840760966204639607319463995133856959799598205459492000237577507890034333428895188595283286776011873769519349843191114968429680715183624438380943468458436249852189755240749125995796934106977670268264754018033099434364853330615435624981052239579101654747580072418655378923373675552760337868685613811188456576363149018122471756613087247669029284331225403098171324850208171197569,
  6446523393183937858401885516112542531304828536142614139657445477848415972498279673387013750464807847993088763667141411375678162606436204266524162722030138362991378723083760279204528645565611483201101836610884453517555874901146586272710674233101663464830899831724604395385890036320929842880998064270222917574735577719958217234191398765461005546951718262701339291230963709229117701897146211457162032948538398215282,
  7698167907916514712003653224822758784834487861068331070786301135633453117060295014252046928512261561288793826741420799696794515371443404091120017366500614553890777916367289098125279134887616469933501458279450636944808770286983991501530028622469280387694018565663965617964451666317650557988174170183040300432246633443766685199238436350159390833595624847651756125110773951443016643616021815355592151974386361127925199714760130451723779600658967177248821891676746726939534283853635549665477287937887078852086998943398713004734625929764655930750009898723148541537767305410471023565671441904078806950009934604682352136910019118369158247696201066382506957640419633557053841560977846313921484829969230542987310672767212190820017621217292097924983260282542241090769,
  12029630389450254056745104193568471727191809943044283891577863507929014747211407329489470444711837379169335095511626332487308636405743481852738872426387562954910460602123087806417329063320352431187867046020235486350655134445450834315466635314786152650985931752075773001822170273782548176270182411149103715844371028692555448458512190874874309347958066273,
  205521546612503787673532494210164302877056758852692935023883770496521370217101995857243876564857972627012124038624419375432887070204141518832318421978607302394771223110746154506707706162092358190054725398715368837446625742090285954312169468031620641672425154285027601733783800798250323338539029884889551044527343359171529677330323960048442641915381802916073473034625760155360166284192622443408707912402951636163102358222450904864797313264929933427295244862899834345110476402561335614717782810430932869215660248019630426554495550086391673987775823596458432246585930209845089929688979997113787279423510341079718553847823923703389407011073002464878553614566126774,
  281809595836959069193044397279510275002048267761215047678402309378173973776980977495174317921290638531121865172230174479544399017136978321193992000978578958595939974789026709973554660629997085576008803145692289863209008757674004694083351864977992455536522677341011018511233300325588983998918877142709946376264790523764088340012776241147603140891675737296065959502219415323260948792263649837857931947516529516875698157181219450950710469459489636639063848091231098840076822031124707121019838980137870731402600899024724541451027050923324340315136451820932575090198476627658279691906304100229071778351144022525527198282044587,
  39943606994129776926569009769733442406253337503702665496196568055075624090157438863892954328534430371122767771302461476508194517135898008125446975274251062066615747553449980083259229400066040286775172083224152520381360159563649233258105583287131190213766376687500936482303514640608404713962577,
  292848927452725026588043687042718714702523920909233959023533949682016861238998117470607504686972703965564269476896871420267372547918629833465299301323334340526150713328702686248544544001866520149355973471256629662611891145365502935534487920110691775984575139204379646673469554055146289247900278456943076749355806599669635963450059648898612827067665338387243390880596145257853408180018928500065081186393749112989842417883881613685597649652439143230164666075058398324891282047831975405550808907904481069697545635135264445385529258614209874456822935,
  123085742074927946133478585916432237464056463855718183307176830413322787809719795966713548823690256941081314799453362358721205414510300522152799951625329042203502165802822071469304841290635723191621982154678599748203337635001637922204187902704703142699485629512,
  177884614112250175826918080382268479531225858079576877915039706159668609341699203674995333560841012374738654815610945232564615152902100803144034089537633952055957825764697483862833571779477724724799733363936605630844297821285698276874897761335865556996130366539064308599453216691073697694632139711486037285860178555937266523248361524367407893661520559368521681321439318044313999309685530465717555392292246267408148036976067774718908607146721999202008781151016492863587663945576502405,
  2411930750522955065659779909583851329847460835435961264182403128299253940904732723245830725282862883266247798039669332909658800724350909649316092448904057902775589335303088693301364068415880181686540087874467210576900290338428085249488362225721086081769349208547438768517592562075997040645590632410776161403461062842070365355626366511841579337274137605536185172230682609268645332089085532156042546009027267723383929212405562019276745648087422642748566981148953728,
  1649315176983087363828955031053244647930657993831091753488559408172932818699426031503271643367318709904026901840059516421107216486636562471479020534888174545254542422267722175842341767800674859588367301500235473690380225597,
  354401122322545894973240669083273573034710769244969128459011280113117165431473295046438019356688201310539732895730596028857178024639028545837535382483280415516300345396028582680290628322136782932174904128275974340712335769736538153698417296392571166340974934079582917147733625001254806067209968146105087116423747279523118960575596528107415863040327203721360664606159140282178623183476561512909618322205866172087410,
  384242736886974445486181111045885019779999770718285485211220886364795732397623404443085677956049301438756004379874957636660041534270247287713284744916049115899811061125096137301824347408954143613060388900288403867294294911183207191581166712622008624869404616676878945923265609342400865131893115981303286819032735743726139220344697956018751136260825330435169435761509209762701128834860930219853149324203120,
  4849825171924123596381376163520865421602235481358118659724566855992889894996778784407592367124372730859563606466704563259121248641106490128510863400435331018173378116081889932201252749838388022164071492078585264837524494392553847872585695736007574219837294868496867403958245272082615429171082869635711208467582855394837397156264603070658249611732493219177649641430830884588648,
  231257522695500031700858357363935481254646586642304296571816414261880956746356376687197090491959427814901820456185382974670623534759198898748145197118390562805461320871442734488378770643609601887660040492335510144901486323035080144074277329451478748681880546663754881191394929838074957510787221075171281581050463605237497787280722465232776803037456441184095331,
  3164658588454271899104704193084466838622933686194523868248025652825031606794747166866061585849587770735597120087293126558562916083691187189827021941354879960928283421509118323998675641849493740727955047265906329165466364665043148162574994817094389129549717319248696430391596750527961148253562531903908735620710350008276057,
  1179926384917145584953144202585361518068112984182825069281893137802419038330890612736575603888112914687417935130820296390365356575228342302511719833160733739,
  45457920989283992404626859824234545178751804036154435741128640863205757888925534668083609034597832538404376547405331751692725662673957,
  7336481933291432031004344576466203949239715345507713597918883731709944395989012037313640887495055984284019058465839164176089977051791571904702527566765536710688657292545855901507887565272741315618048850728249724028228906949284215138566117528992976227398,
  107779021467896341613184412445067871247418207188158388930158140669339717790433898442434462534081117026139676000606203332789721796882467077315401172981997487383726148496221919118675168767073476750904151096,
  29497578624756260308878887717299738617504826777016384716564396881093672902622063049941367563549339780661755363239317442220262105519835491703037018170095104857091349550,
  2000253156931979385479255350700952586,
  1997169438216476083326329002804644874,
  103410664451
]
def atlas24Chunk_26 : List Nat := [
  1717578303080145424341324343195370867661402711216827433307340963957271966014907779019727407437792630580913577530896029846547017538748744773907623287232511632949677083603088752086628322591330654650194993147219061400302435323442175183607760021229259960823729626511365058772121396669263534544480751517225082509773343278777624903047912571850709055521529718173963879073060799667980484011786429354418317725294606800002684560341596124562150240062314969795289542248064929232518828816035041273627810257888947528272735411075428083886717566781797852376258512513599391836308355809897727103281332931261474159301028554646617263515794222236878899204977687611709975150437508510780820342308541985440373392306216308081820769443130161132175412229970886994608330225875729159662368413170135133100654647318451388098446186958417823159349158576063473832196285658176762522946093505872882119763116235296359136841470950145743965317086357265232256375032764558905897230195800643344558061138229793715106886809785255579237901779550074850529370574063513055664542670158365647865392122918375945433683744502372754886443283265792577049615499948139222173954439677665183127123235730530162157231792644502187402760656302095418954324093857730281209360772713258960881375091852517100115866056389176603705553629081564159780620227131425322796302582193577505850271792147461341898547699986645397795449497385597636524903994926567940955321240958456053655482869452849299845910891916,
  72155736777099950358583174870784688075695221254214573403425050783315877961737645721373322236391439459302638961459077648557947682238087478826343418476740552033069526104868987336414504776579483508396726125891381159136372808413523919634126082151171090206031849855049761568978493827401067469379229120127258217746312637325474820005812554166892442225880937940254755257347471527915406253596657788314559678657244065389095746970644461722806337945570538596565127266934880506500726840687223059389133159213161403229005622455438,
  1105877871830857439914802784056759562195459372801423136100920870465412197515538049389399759161703394957982320548944386406638764278503592894771339965588369880487554028652110665523028184960764857062865208102965816289882462435689138906610859786336488416127746417312207327971128817736851033855744456528578240771253256125822232791952688511356746933231682163433900342864473998270791397208729534729788576568118113812901276519864873500694460861888850660082244158645894662589569,
  412381690486135519030739928291416532212692451436083395968632436323305853530974739287394786734512137058363274690707723621947912486042710866750648587257846170623115259533606547491450617967106424342107450204537990790188498865767761327359721810633139598624629891934309052467558403229300998942974664203688551411803947805115788158147202937142738670968881026618942549559365199420752426702271562434675260388322262041349234,
  529183476831000010622521437567580559427758052294054712868681489149153093092478561871440270281543749773837088776630637452476093894767371630651298713922906841015879985004091157674551788597680958870511294159688358396598867123645548126916374696983870058684909569045010272436948301858265756150256053405032367593873739432933927880154016623052259098412481577873595126807768503439127643831263626798382162733411201147534040683287760740190271296382998772742648138402577133104581737172578113627151279975464027328503491619589555384984266261044805961458484898352818956737519758290354336215821395567519639355817501324790000985062698321108409191148404310532093493539842896617920970976043468972338447924536991396081162011786335382157982493268104212627735650543833253657809,
  514539374939231291042578706104804153764237155798449759367406874343662120298246703124361769181506985383547433118186502565047421889240709271859858224029353484678348006934042889285871113142629506645981076892048121314980457369155736457524631651244999664092677685450872715548551025634245219239011639719460010490082851561668706955100411656822121307272160982540531710331891628535644681305475243362578291415635303390995338496639129043528371344650340971979265732326048267458193587041965520329155043233168265939725327034983203329167318931264869392415738772433814827919143942042744237578023581263582217261368608897154046886232559797819177965444918399938507002354208997514240316451544694049358547816108939761168682179,
  397961692816475096334202696552278116520841647204463924723014178653279103888035421984277248162522254632938319785436667534817080186519861226853800657323054151089345382528319255282574197968414049999679058776739546917837767457109063809656413723986327496145131550507120797446000370864075688670982946181958668927083384960721567218685019,
  2843991228417805636497832864745244276557487028326250587516524160102782897917025269897511105154697112666305771825133341264093242990522124687087494142339681347831341176292382063810910579357826033088630435373990217976741737669327979955360039304245778659433826584554360988524369332069023662546104211095963477547467181539266615851442825413166915117786658735382933676493740475630739061364626887661913076992483969099561705998058653639095754387104878624187945792193718916610766441289840057748561028036198267276929065187581340872448155555654219045843263836654857325545896304838748247595616206065717594565214313152174035246881963,
  32640202303067117247161124191619701603813840866669592761138629223802354452160637917525301111737761084014013056461432148035332706755140420970626488453036114810502740790130067170724183792146053757534517551803013961729718150450902721128587115923705953007717278588378971219191610667125743516380501859694792626631638530786603932511625661897610521711953425494841504279878880438357387760222249280634005674088700907412369705778863727842705240195748667868058365929271632689523526804691312316425120176274130609302557374122521103263451649787707122941706095375514722715862228754678220767379099070612643,
  16099528727365661508983247534197816248382038264042116317913789010948673699731183378462499674125505487898003077703199011582490552520126596526028609731558537368514587747376525740587415691571042578630509555126632736847653823403044255254455821032417147590244175308772283570892368841050381225360880116057173956965599105753700249587578487197157714935886250695482093646772357409726356613674625028987754975344231042160292362275118934208254686634978277051598613135316536371155253012380616069284060676789400289252220253691996721832514654762412847235267038359,
  123085742074927946133478585886934390702078850730854744887474843622782175113891594168699861264239560434215145278577807500164192126206695095121955372717237977858460106383598962549150258949318309679376732091638214554961440376897293920483546255008124787126247099464,
  202870971550982651208552439259709447163799290472077103506115867909334654547367288749785223906832298482154250975186470260603530890775887098155926083864257368213663422749636896083070852998606740121393088025173466583981530087409032193792318671522090845741989750601452808085694674642473742233563869170404941775956812391283432715907139033377531472916164512093974837982763958631484626377115497365978420948812629773061035190967048420926566942076380817090513665436188653790331835894783300741,
  2411930750522955065659779909812019479003426392470309016781366960976198793548644809903872101413836010981658793937336474901659117705893862964689093325467970651013417331477298019282760937159396232311267241324754662229802143875441218803906354003984458411679731669984294495620592722942642594495930406283044593256813146828382313810671851192442234039163929984140739259432023086023710677928631110149405115876366133596077495091281492663661537238902141194509006110503996544,
  1446179271307842312369569559812054773341820974804266520602430344441865591443092808018495641998476700545502128036643937514756847002024946238209471985090449492415020350725330657215490986899175748939053528578277709383934676029,
  6446523393183937858401885515177454873190437591900082903250061329918168422626585252494575490612146366168459882384024284152222722572482485293620245859550010156723491755289235500611739523771459907672030294413521678565331781603524233027285349324363435855906901901868270411110639134826674132707907208440724082477160799048031153811853235287235445792124210451872103332728373656328698339831240591216224751171954974657650,
  384242736886974445486181111048308305334474896901850873425606568450818563856278970986281364596614025006798498772622602233423156891613156906585484758092268121644659271161151397023386199344418519163666096263758888167167005110099846378982098047686231735056338251133538150714316133423302283053814139694817403428140843287887115833634209292602822238781821148186054721380325891083915260986456523916640570421808240,
  69664061213111613462239595328967053061297663012723353079531132797013668445760207089716670315216991536556710412347236950664220445711617314247923264700475096254457174401539806794933919044660,
  4206552790060015878018606781201434642172503520451160375088370362665061211370424682073526310373470532781623063503897298107283617077998024112091968189579438064187635837367447282235096656540465739805139013711756791640908818002034599830216654139616252177126442972467050891875479749313263588418282195918970603820482401973875687859853293444542182057162698316049507,
  17394522815362601987347603767465702708965838734078139758397282785206404317546971125735050730892948873260795689603808119958628915355168802457353917625584292187581307629249505219257430433194339839410959704466766480246503947737996407652845404601695150338108607032701583411796303933196267698978730399989851849026137767227927641,
  214668962604364864325030346507143444740346449374043838708745347962743783568627949436132403947078346335878736220312868060175731529438041079994633367914243115,
  45457920989283992404626859831975104118727835878515701589768857505728394132331144930195843808467021173673845569682707885565326708231205,
  40324919384384777968344251978416782961121086158408205288583833999473837955654461541161889394423633761959224674298098209040507215762374774459639728390069937740474869232842192545336537884233535943823901633621366763336283720578170741009907489097490588765254,
  98002783155500489689215609658704131968080503527577005610808404244607936879179311485468150319656783238074696989654906736060226564074645647586624647584181686018275824313740137816522590054697226254392757304,
  121498327014317565464807204061770900753291856048125293482820545614105382537299977239,
  2001876066690309360368297492116147210,
  1994897134717681766367179693296208906,
  103326757891
]
def atlas24Chunk_27 : List Nat := [
  6102063931763785207143244602418160367781051118700572407175787375725206963803187601839281510641628722811850513817319203179135263108707735476015526242692429665302985183938804255229471787172210833639223157644050350968365262799303306393055947940344409946162790086928016317714172333343695465204635125350396700517923929676476379679598638616691307332194788124631528628587278716352601591707790011847188501282682462090188425066875752110327902642205497478028382624330791831939247163120523400698501640199427766931253584243234755333726289332154372333065802935840336089641441062560636961731863909119729335938945626177508846636199970071732248652569473135584523416065527742485062462457920211937222537529756807501548439523173535409953328966388038477200724437302439643672124590570043292576587584531887569696445603238140683626366997169214071568291744134378180186654624938234806855489591428335303501515488274798378199524922700750782781598413723019401210113806384785005379562723029457749093429423841823836774553589743478107381391698002129271094023098483993371914334828579937297705604348516799772724851285528706923075095345205366611091324337629509727997802788923898473123635985703038821743069897566605823713477912576242025996035821195829577813832526356721637661637466846302243266486661613007860881032650066311858478269069978076047910345614985492194493753958019599788420978986215498511385434308013010218455013340572104298862996083567496584,
  158868277717398529157838083306075184633373392162322738334018941387448700277063756393521977710365072007838820237822181061934965166247176146243212748797607531929227289850514487334732906989405873761844179114288161729155616506683584362440790749077810468095442269282041334773404161997332155845136820067985178951051534185969045791783224731939689173312378871247697847124497578539089013377610758098547267410860619101103092083092897783611455670107561797418423873650938835335808934350325103376996992975536346144620481239102524559,
  97534456966660984825522805843816900090510657445486232050804788712309353818944625359342632087471818457691824159774499695275218130334592121852520538669436548337054900904651219946246948796334029499320396684718782125592276727102903956188884329364800115610490201726199013110638950146978600715110645538813759722883404879135230275030487357244851597042794406116048965076619256476618783534469910299460046068152968732294888739281562006645792130302497923993417209788397299823165990274947037643438864995443952829809795394539735473431212756062439975482623828072986578081323601322807289480918768151415802079697848556882168740587348571776502460059758914462951165833624184433216220114248355481936459253607430457983239878756884288107184729170700446877965291449377674670792142849152006866688989850860019380443155493193538004822629761108351637413133119772626240683214124794678258585559470952289595341374196059466480675043905360627619043797725834382594,
  6446523393183937858401885514323748508284655516460184970429085846949099284479048604497140886353269911341765233768405397426669079954849607601520088084457432732187907945929859752249886891566011631605674800190775087591381285662142101131797191091742474109652582626669035454467886309038384084118923056572974895728532213308226256365760943946245129066106688628867532148787809932846716566272711921125284317167632592669810,
  529183476831000010622521412688266967229286923908740884037833459678212099863195658472174594141312179656283951591006284761245927409425588911547143921023300122197745882140861906472265612434856065072046716718901364599695632397700859811417928260249716785547916039350717276440907621097325737215054346485523078044169864334734047917476236972610337109201234971624215717703020508318381769140835404996164234794583230104141367143314461149775493339561801222034817322366623866713069829508716503452787644860909005711459580708149330131539779988019856232004082437115579458074434816174361736012021121574823986244253838975484430797440015574099767948803388770287505679498288105594243391616372179024095695162963416338981114995299372735028422839402265374278631038688038606171345,
  257324624889500856075826668459384829763426529612320583800489334444147489874787501147489817889073708708045701780029490789089821956712152723116338206411760887296024888744126746590838371851474918781751152260942474284285998305760530021868069349649328050028621817747643092217667842520496322765333558875569439726198840899527111152475813514663101468239450255823374789008924262739862899494584966786683830224785293605969761730698661942285035677797457626071828315549100649142720510023574223895004184669496889312377076992574564080238778774985992080191280126285837137913664611407749367286514385859103680927629106959684832687058225234855060290783705238965286399721549756612860312104211671072250393190294761067879750851,
  2817098450707946486553875690780021169237703380980899300589164633920512876627119694838658745135199766556690163391077701724699063087655099855170489303134680612718190128761681498901592783712230350453182091456505995805052821833935750096168716885899002874318139844713055157737328142963978516327429116795312633151517660751728608740837116578862254564455255114752518545065416229830293226863530108570083376606400684987725978465518982892185986853274607837361216342747181551640821801729424404393738511298205746185447989288876666526420868177227778994408915508988113134436314507214245496828803905681859357580014851131423533164309756558047101590655024627269419885238684854,
  46051843475096678700284545178307823893199100637058023878644300740755535814136153576902657743040365591385719744652755756871050985829387507083569779437814875596247398869614952356674604287640928611224828823056702207944192696337913645072862920094866254835726347141916320573492961624175029692609452711732888865868886,
  163609014247955566291226664005478102278645862388045079526550467432958182363953516592122970263525948342318008846584927665284414231107397178009307471559792625850596069782053563839345290009913395435749086925939723855559491150407322783025728966193667211340834988942806497543183266310503281302282720338,
  292848927452725026588043687096275564714643762132274099217894517218458284316878134414045462375025676905744234339704766259344166827643655826430066839943592903906723992344029519800894563821717426876734836273844220611389425252748078278839813196701809045411986503171230355219498551595511019286441707391380566302000252759005516797317021692312330749360298599475988617950381585746453028325590049694330190796919436028136362858106426409979172761537569788979737929846273424306100598168562573212491003324544808618875435805110208257263843324740038563077749911,
  676539882694410447086952633274874546567484132137867413472688795974948687268288272490417241363762718733094869113624466056735746006719622310776980230586566471199287085417481433327482658908527346848437517468374758375637258031554790646198443619463473561017167924296,
  436327494560247419337067670066471254851619554765219679123283348252269262906151879306571309151565210627503280242091802643938868173681169611982475307102885553451873968172328830416656571426800940380627295890436338520422169172501994424539640008918721781268717573792658274317654301704751760731899209828759424212214505380790838224096188374311532408816971873082938621603195337500711753958391177347865850710372694703266320495019843141156173317558649164293524844011335925346406392243859491973,
  2411930750522955065659779909812019479003426392470309016781366960976198793548644809899081296349935958854450211668449989353098736104043876823595719566512394008995839840822823215335801888616882565112501695521205248346718795698742010501657872329807544358241312039622346336191385804551154143250939595845357592774331731276716660202152076898550004429297094227852536578951309783197344559613042998110324536736745642181255824899324861931300714386456511131813020966311709824,
  22607280386851085227231810496823084697432035303729868932100202774872196443729047661370509125518137165826422192058560723563145385817522198160439502607128768539641266023691774735524930092103012201262241548388620397652923453,
  12890294190400014047638419757807282140191511291703071369244404904831923622825363281705856686767762136596427523006038737246944846716597653043376394366566885876958697408588972593824471366370350070829923464381687675904302877877904765505062154960492167847787805988572224609367021185243576674641080345909902540935765505638392470780159573899617037344657936970894813673795835023737035304669672720194438655488760383460466,
  384242736886974445486181111104043873030235084065354713181104986539388654976980666720184813689756842820219638209915872413315070437194566970119982733068026258045093626347073682609043200374489604354967000309435349030369128435211705859606783592275365075067544632656270969207044572657807448859944018512658467659676718851638577106287409350240172051092677901656945761400974749309245097147026485721916204977753200,
  69664061213111613462239595318862070905585282975443121565071460195807959332398495030962612404065492773582700259831051439120610615740432040873297032461530430255048519702198518424720730229812,
  4206552790060015878018606780193322349833851087059117678268674480627667488796281822598664595417481581608552098774080186416590892853391597647357098810841268480878786771012449692224991751800707257161357172123869320786615311937148279087233821371081030352740030004549216950655550004259811164894012039683572394373620008174147016536944455922562012611496756583031907,
  3164658586336819607295070518801398251112697394877490582451027553541995547933492684264396137757829592745922582356235187327161533539145977499953151809592324543765390512633427828647918335352588539312545541363598945638087990895619343315884173271964120126115075868334096761487412142113672978811635159646435281687096697221225561,
  11801542720583265551087850103931839584642984122269666901228847505819200064135273791740649124773805919414654106223589512228007345070688608471166591456008735787,
  45457920989283992404626859828248168867743889713143282056878474222236255706392291832790503316760337586120373208245142748608231452615717,
  7336481933291432031004344576466203949239715345507713597918883731709944395989012037313640887495055984284019058465839164176089977051791571904702527566765536710688657292545855901507887565272741315618048850728249724028228906949284215138566117528992934267974,
  107779021467896341613184412445067871247418207188158388930158140669339717790433898442434462534081117026139676000606203332789721796882467077315401172981997487383726148496221919118675168767073476750862191672,
  29497578624756260308878887717299738617504826777016384716564396881093672902622063049941367563549339780714270098470531404953801427796644192576051481396642166316130638894,
  1998630167945484534566314166062173194,
  1995871007378373380215280607237770250,
  103251239939
]
def atlas24Chunk_28 : List Nat := [
  1291748641964561627896726224758423834181223737282772733182472593997002900655736916424767524824243015428652745374291150470566628125420877339203186578456926675083817868470679701684714220987467217320685162372886704935584154102442382625226278039907586763073274829657109053251822893970750573113090117775471297355289191216517003689401216659680424507613707029921119537807636599708414406225651145357911897619216966438482070598472315471003314625058720324219379666747859600415516594048844462368516020497773496528676770171088503851163250587312143584338528995214144778994759438728820739341985324036214710016839669290884045345915235685443359184457452697630028716439652712061578843768517769275606802761255157102285877006517565249658510907606864185588177557491087623563597939216523818095993772489658375613961479147827761378060908441884198401057153710308432183079319186395797203610630142355312811154313744330098957729430360445736841495880593310089460643228372005781723905097292184988534644168431838411852816012206336651414986482378009545597741210265157532813845065823960313682754812934814396845481768091291996229962366665221982268056771873413137491154247412673399321130092070304345957150089959259356676506284421063302686023402510369064103641981292621382152016999325107984261723146473515081315493669354496822142335870118669596800806857835238360519334067474950654171911289297097480813966617251797466370956755540732438571388293,
  4079922335978504450911526128583007692168826656340773094575656219055784188595455185215613226294062147261292738666178164426792817846303489212295170085968950737297252436121879275936821544208794954521173993613275229481727218545988375169733735926999015449129602832372884949333009179272348219608093202476317887430544630940759832364886636970597488223333225199527342258322643728506364121404025206265354255342095377656095007571674912731647913449076315489426429877051708200702432307117434406444508938047474098848731224007258275399190051535990993974037938016625876382385179316929836738333675347594283089094189907356224022776737449898092742004972434080079662746500620684471759827041074452031779265474635010935343958477417664292112320342647946337419376183937611059305000611868231144230304223630890447197648860283833325552796359532645936611118244737419461618760355421911226791023614347814479455257914211110826805671677033553502069153485479811132343226962236749553745011053215069828453853170775198113158291292738877930334010029677431800795800486771952927,
  9879268354142023948942458510590031785998034503558385732736479072158510258375249141366260127391072300980874419967330201197195746123341262703366526261116807602467180379829863735964239677350254201382893128316874070084804240030778472483639176953216222943009681168134639335221922432324399226790393036755131939179063593495213153547925675087417815846905945812020379020533292243694305806682828364036304022314212243167986626039660709582618885804048504348752756767371720690817,
  6446523393183937858401885514323748508284655516460184970429085846949099284479048604497147348993927904682364991999273378781078394415144047750799138885702299053650411021601154087374528787184444033748321593007481494476905301336002525302448162403872654034150311122691464218136678198864174327187102101991209203246129007399692422443947700162185458671575526916650279742855740583188559033653031131593993778687424702975090,
  7698167907916514712003653224822758784834487861068331070786301135633453117060295014252046928512261561288793826741420799696794515371443404091120017366500614553890777916367289098125279134887616469933501458279450636944808770286983991501530028622469280387694018565663965617964451666317650557988174170183040300432246633443766685199238436350159390833595624847651756125110773951443016643616021868445083880743338251892310474875107883653438337189679978958043213875613973977205376360992828692751801674154993864343414094662738026581091615617554766020502114170210093100273734451436497570465347646960496451080690525057322988048059798250511826841338328124080976647560354097494805157213343939714058515940399958401811500991872167244155219365311758545276094784716466963877073,
  1026990427260746063969386421088126550743303330215201938462268315567654766343489253318975622677139635077396006277306648227418134840626019361883701241578744440814267198077569296774566134877813221729171998582514638636577389819051553034915825333904638902362307623411991479562684768029474190289140312319738315857708865312532565522038923829947266517115080823906,
  2817098450707946486553875690584590087510976158937001345832058767100745656849269724970029834757940232972906261454099843448939604872990839768325148076028291063957860243892002567488844815914480895921017714863903865986387237745640944454629310740748596672072049771313144450554781244099176474742626082739027397741101403170479337811739610087914247588734763560293458791459966101843068223724678540012709011843321224772606267528657717190148084955991780042899610942630338012489220100333628295343232235771514438653479600420341250017205940429965059618357850044286741487807392845106780956584511392261778197781921970518713307508238929200269786988231219101117629771322231990,
  46051843475096678700284545169885762405297897593321171134580297975439310103107981130682276842303009483114508059697193114717899855648867548466948576860659166086267631307847751647440538871213283366137087580615954718125575934165281282795279401194084195276203359482318666215188148673588756088481097338716689472162902,
  26749949185172276947263767280073822806863347317140088940162756432609768490216442439022358981198312879301440932777136109660948402895349597131242107485510902386209056131604536963128687514076192623966864052413130371104238702491154651363511995381184500744378586126995378180678179378133720422173317760572559004053455767029401244901686901079484475573327863369047118878133507605864143336998216349690583764012222991358588854644350858357896263337706588516146575417568863938514072743566068268693006542322397364137315556569323780135361731909796534712050980790746273248753095184976647646688770924363123876,
  779997379482579447005299795273783990540197479520865087534644822507900790292860603611242941109090819245536731888055171130800280565502303800000184704712416990956585966740996081855212131148481436812531657950314879428565827575017972458482994467633824502156745139302757844094862677069,
  10019732191309081066861589374140652216247850571765895689820693968859274953155687644521825890954184111739686240083188386670167681913675331868118030958858499982739256611491710305091372296896686005995116293167245415426662513313546025838522826197185028979239231418082878630536901041175294938185700783019475022106822519055845875081696757587269805669117253734465516558641778144143882194169950717533423808940293726491153733406956342820673646980699761946271944865929531096666992060333521023337451533109233690783055350925,
  46653525750875058203125116040898022274161397129065323770784772542014221120766355781116772447251180312642882534088118411875241164618683573479046140398066825050795183776426257836791926522681330557472552797282780472990991697427762809597974042355976335666220660274551298086118961299212360296290698674055408616367286721699863981913930981718712442235384410247797569854875340549574640114790045140457353462700388590705818569061320999246531983785770327456660048896749274429551983372030006537667719,
  143762275607762042621361011837950428119150449957606867801094241636947118722655649480717725276024744465740571373131567779318637371417125540712529836189879758921984753880588455259867739331421538548346227749052935789466837256829662085586229646088689438202547344195839316556598692677785785107039133396939359371688028365491824852614753001449998748837856129262052323484127723971874124502867415795978240568686555445571571254846059202932933744010963134955328113790,
  2092016447681264873555643306896534329724387901805590592360206605823913032009685330832204691830469127299644654911302553308235214185019277125443753337137714136985040351973169047648577201193814246206656009068721358042688596099508564531549485093923036564086526357411222601495430084894821358749516883772498428400734649978777942424373705383885689976088986419506346081750803363563510179563248275962571196489454791689127990506222253584395766482259807355,
  6446523393183937858401885515705982679950750447004121859973792346483149000717535796860410400198758674720666670582690825004670469498321176562621084695633323486274638784843050852220019100642745986149949701409530890632594425142023478837334685971939812259340879095534143937783195885865553887984839226633383960328508514265043613411289689111004866888971364382437544071872484746535314367139690522602270783470073980931186,
  21123953004035108623803263711002761997495560192864498739885409738023521797021085912567431522514660169170265152708256592443420553256837225781914529351172891651252698621165097659552865231384926873257280691517377846804621530714601528038001922385654224808659273018899095079610782742145810053341873160486100458791970859243406195074609544050783295695965454438375249004363679619709906258417928182871303281270486128,
  69664061213111613462239595324573582558814072795126425627274447206204287198005525049071924738207379414485335281736265414964044491025517899015989774482244831537852464122876221663163069781044,
  231257522695500031700858357363935481254646586642304296571816414261880956746356376687197090491959427814901820456185382974670623534759198898748145197118390560046874356661331835315586699741508145352966173955807354067383224370238402417837701411732940763097543883881728219933672645859776483738370177884185989878082226788018944403487075933676590984113210270295264355,
  3164658586336819607295070518781439847996878712614534797905368928756025901379716424229619924452244814083732007531345579977665943969548047896400391873093447480403292422134738783431333053249293168062490371474674573634342647311822412327327337900700916639271984242138889717819690646941930881792964191886747215272345287864286297,
  539427282916217347888735975878835560750817152559724516994871007661027903604561868113898014243370513331836273694270052722385107732338577881707722740856186502744788006142756565502012172907237538168140448281514252168084840646899075072967804276604557577387353193391418461691622739025851198781996334159195602439253,
  55639702612895968016998664633134885496276730547721719077866977075703948291547502982674945498031841413588215020966860205773821759733226627140647,
  130268043035129629218616423753244575990539513536832483960818189506076393821748426684101189585120601497876008843449567333181791952240571638581968479855792249195375490749281702020059682924006217296084068349224288972402917801884247725669616706,
  5519355563196065729304641233740540584489528215978797951152265706190810253636957265991569072027353661272953173973612366622528564959393023700981590296815051149377813519763393685745060412616250397649589538633202643520572,
  372311785212051072300953174439435424614176020750685923240821665328519238772108071987560440527036927452047177980611589778909012358233857062,
  299516290154363394027853881869294825917451,
  29062640361611208694031367
]
def atlas24Chunk_29 : List Nat := [
  15337742858499339585055510310865247282674597942346838340581547255162974644394664965193630845494433806238782245427647981668406097836130781808322133437465473241154748198963928697356498455852813108654919580278761304602787721676168873143237656292566877961481664734229032360946661395185928972291323922035284280391383782503090422946138352751463229895440045161033332629266280757636186350288262792301113316509507123418786555408442168724754179908876500891978685839738041532610540013818925774047364322508464727366550202962278486211339954211514968808669935260131763258797816170675008948047034848077555849113983360224810310277550629298417860984191539323688826969491751538498051996797606218445594649535358966977,
  4675291158336221663556412486933908942115595666277528533226962270841056836840058357998356333044880055357323646034487989996463830009676789457246609151988132021471188494290769287724372168587530597911950612079040850290198354826145178673815936857828931884686925607666339682159620325957560485360521841486929462646111502495419028606270354369737887742629876466778781311317192940421719917098638194341055034487001945264277565976967295230681958510154477239463345137005078119038619734797047501742636511675677240485289299991767021266064,
  1105877871830857439914802784056759562195459372801423136100920870465412197515538049389399759161703394957982320548944386406638764278503592894771339965588369880487554028652110665523028184960764857062865208102965816289882462435689138906610859786336488416127746417312207327971128817736851033855744456528578240771253256125822232791952688511356746933231682163433900342864473998270791397208729534729788576568118113812901276519864873500694460861888850660082244158645894704548993,
  170105979199916305744789485729189976260186287019652021854375197920858143714944323629921434262656379002931185792233999960434265998982109750744423468848620796973109337062284454244984434264309276479057118491480970632223352638487654591046770399624727901212407499886434855331592242697747582808813807826030975022873797650471528125847445464025807537286202868000044937100422608116059295256221886515902064964296889477862985300937074568855589246909301168889296844659452186746706782309039027199531728612094685580013339694285163579189226486088121746112989346958413080254283018184775693311315805535576905976584490523194674172068587711323802531707789634413836743670055776019151781337722921473565739206354892684980034261536415253141742509800035777459050790753127118739649320505180748446162753552281919573649816539436036252500997034540723580133,
  19864883904201210250778116767410116814052351850951072712329742615014400578665004754447914030758499139812370459067167099902003786328934789652824297527189458764615877932229041527836197891219141356751878311698994930017577770170531167719694325226655531077145344633571159326482665104671645741324847476330086892961538134012784360444946998030817576930941820600262621982542623168302218345,
  1026990427260746063969386420900308303455260900614247213565266751842793909183289515366002670629579853639104083710642572826245781992033612157288642222229684916128007318346144910326499538423712053451477442094395210961024144574393406213459415181743198871773525578963083192490535832475514756538596403819586723883531852483566938106508948422955614526182032149602,
  2817098450707946486553875690104895545330737995312046659056136326924228809390078146539683796079572309943845910825390315304012156468714982453648597057252909218210855204143282360461489840979843897245286353381188837866915035398305177786434010417807103653191355353336721046205611725839487693438658637807002543407584353202462672450674785268381120407985532744999345300275113547572548483638224702384428491078838736782838415970900142048124110320059911789694729011007953483869270156546246072657743988230817841648549303425801147834388292659585367223604629636238157256175520372151839915377670787926500135690907354994130595905757445411913788557992852366382107117513346230,
  46051843475096678700284545179759988842884435681107645427892448219500934973932112458181715920240299605245331241929977997169118018430774825088227536728802343892649489633804607126165353522370621660323937023245186312894842645355038939564831336531862045867594672811779566251816159762026206784509435124004109710021718,
  14569214631733560038513606204682512223295766123288398754967861851669196383864788305778955888477707396251636516161558096923656790945712757536043765355830056863041786392925998745555142858156058731672223547953994675607871828970674783148154339052088746704565484540820333056245757185276681317874851670682015952925189922292891205052421573828084449294812615122969094504767721548374559333799927005094204641362648448115934587287557842757197829238984324135180516400964288165807989735827949308901066895591585835585452159700938025442893862746247891315107481199280805628211645621676515322901217514337960795300,
  11346822147490038243442823817949198548646633435906924051242681219163825783162770220348349023853276323977508401250561786540849879989494981701012129478561960071256303525210475110450185292053710138233826438778525740682639799965906609275386635420368893804896564371312642128021960021069,
  295644541893028899342354725505294427798868410959469599332242462997533577505511693634424018293595810106062244170385862373708195878518818905943503338973075181419302384647863476886873296290604917600932128588566826507822190265829628894621744839199340401550879028832426478524562631225831193270441455563510059164925560551322088142114860223250246849942011503038847211082422266030425655315932497160427908071086528517121633178632157460511418598663585862801977310799804268825456075017724661613444391500223178766027916,
  2403552495502518294354930841312269965756332200376330408905699853900106334247395330512937753044763474838633843984944427956380167411641557327416149255392858397269273333841824908576393713319133118200205642734683430783763230107319945407138268979416132,
  718513226376579813717843186853822089095476587764157174130074413690433657916878381217059493682469773397590397579027682818528610282027366852070511723090901326317155240751694288126834377211950930520403520841852203604459848067494451548985767003179782761202361765473440012840272804166683084813958410863509499303949640788919622877399572198179884609354965570772812461523747447617948922822326556395956543404671521401700314229060019392154202483011201766036676283518,
  27822724223911654886270405969501178058512055234576512206465964210716556605228300631835574965474683563690189694392989025097353374139777245715219022698224020813941302923981909799535877491883769943031962438762620971996683463081728081667359091313659510683176191606124014440673016806276984666897874464498149184664124432282416983265741129662094894765776570718502196355712122590644803055044762665664081080459421260420706219706737121966426341855657082,
  443001714642392938466378572552517043318676605217418688385724711526953320056585728406919242479018934419879470032959270799504974907900126297938461094506039452697842428795732232774332344032143949742943383862974803287180223057078298748063227836537289639937139925196573832397218390333490147633494221058496988499419773332453640296245436810966346157908416536268174453986548417884757038291110726673485674407542302242961717457908853,
  41910257866801384702324232220700694982978279006235308492546062811752261921347075022601844099478172123711231130950602000845254893576546932681782266772758549435934048059817786702991540088165642359289782508911499487032452893043234331609570847244571315820292250019271024512222520991878172809802844030949506338323866309322579857904098253224072956735709876068371303423126384695107056749634133315046509,
  447230727579794640722729271672008463921529972090936454674794270304131731221143228524375107367933767623715198453087228254197575015635136843826147296830565116008712870804329618286111282640672464186947381829828152686774805222043660102062184469466588158480446122041771625887233094845340992662107185253982713091015061997441161030506028657304514111645619834566097182971770065882123652303978,
  1013745513236959427918767255649099349212662166295573457902397932415013606133506059993414639528278506501423363849237462781466366405591065163577859012157819200021217022498931123249,
  3164658588454271899104704193084466838622942727369712455925571150308048564389729253815447163230256860504849555074856034857197342522495077966758979864468861242024497347067881898667829970504596933312423293326326655923498285094383296125034641941667812257273206214366499521715435083670296832170766566775131739131971460887925849,
  539427282916217347888735975878835560750817152559724516994871007661027903604561868113898014243370513331836273694270052722385107732338577881707722740856186502744788006142756565502012172907237538168140448281514252168084840646899075072967804276604557577387353193391418461691622739025851198781996334159195560479829,
  27887736894403251661561173268006480077820015079351255585894310636372623879685289340142637058086641907497897108541503449286479036640259627166491628494329447229913356913351239267083768282440462549665217023456836571520774309037841578206780067845162301025868311296997394975178756635440206,
  143262892693431275746520198980381690512268911488421076023500582115875979168030358000641896738876608621208848903018992416856361521888497582246234120652332466254123747845573918703260976742132249245124098626852236676079291788103870401302498370,
  5519355563196065729304641233740540584489528215978797951152265706190810253636957265991569072027353661272953173973612366622528564959393023700981590296815051149377813519763393685745060412616250397649589538633202601561148,
  579236890572912937303521936563423023198950193282323147842408958994,
  529199478112545728642809192376441521465550640120789300984440943003570295849516715560077249869413982222276622289951
]
def atlas24Chunk_30 : List Nat := [
  4589213069879468875089138978603471607375836559877671778844190676228020111635916991676138553743566516475925515458879823677899267854559459107133486733889521769511851333585211782252294984329904598470353826559484051499226190537834151773304391639057040077436777031242020020058528807179067758827848840665351194997218411289868113873784298063471085909319338575759841837280946917972863752146576904628403417586984028412480791553464298257137395698132992280517966558576360115806084373164866229787563229428476662010456160242769754557781605041498606511888628017509520798692646219510112144284567122682768705092967100579258660338820290595561456770416884501280310063150312459120452657289909017193021166609608333083819349719041601253119150199235549030121381823800730698663123303108064796504073159474253797945527392513397165096694537715948308690830805681700724758369315688340596194942940195301562806500021964702181370403729802538836826982591053472367053143544424667454365151625273312529822416773794530404534489235950500358488452224739241659814633176158678637094673187955257018226567468228185828249183769680900907928875828036319640561085567692013260083203910362694194625552746462671752943775241532954774299056575482100500579746418330644289822130858181460312028110152141240207050803418502291993953840346893294837760237499025984340380008370385178425604718834367339053385109510245099002608774113738253433744752905601,
  51580551689801591615949259670084249246941410164387030581149577479667412226645480670644186993198824719614849064438514320948910312245601037732750163683282828974584977976665227152340548445845309061165971997054785663152579857729521865920906307275639888050888127260636298037489935599831471265406764927106305644339999315512132367292720810242198449616939365271966571868146278352062623202422964347111976928541161310841397769596034011442934952676939363972526131945134443235874058343684561511806693024899753283305094201502177463801132037639853626896345489831018593135380450181061322950323712974265043435388923900950079076789794354882973412289328149841699983738494559205081942896603753725754677120584865979558908423579695240801316635966096805663914343985987705521406652287559699097254046011193308977625754305191087010549946736082525306632036939377243419997330246997182676439591955598301659185030118562368720282249638576378311557364568341466053643214323163782021339443387446574676430037023491461771840356121879726994747806963053396001876105862597782039170337,
  9879268360752177571262457782414373679347085632293321772388860282407574746778462613362341543872314958539552026397298275578551967133148019937718808443501750425146305446545180330354589253571579587810061159430050558592917210489922635205182998650700324885992465594486879680957279932781546890290454254648752688695906756443267637738066877548595338506546808319950494189516050861804093697082848930462657482830680576689549280333117503309537558844207873682149787345691190033537,
  8161414130268008803762484463964669187828356336805957592731203296049441816754492844185480199608903053035207775294703589560565563302172982220719933750788467789404326289886520957227755671294825657934244470440045842974642573240168051521408974429867370030386781285539050994202659146012838040482723600843155484359901296502585449288631667541614216584145703853871786283991228932609018576793618370784208817296439973527405450640403316661275559882120485824478249860317121703377217027539251695986258449586140579799967990754107001101570413807150388298724638864947172322055943922350514504836420778916262186916976756755497627777129613216239451109456318344531526357988202517693994849486891020715300254805855617740986853935324787411196713094209917611810295958371711453240202684301520518749829447270801594708329182556638870097908464886755924905189,
  2167535521099776043509845719910154927278756574036908870360788509926656405527853093774096218148630224979609867240986351764809097255471184654047309217623467352707388294146473381752077160034609893185869705015479434452751146121023858959380492949472331383444851782952649395168598703679840257052282794634426831812469002769697693682702889247902553881542826656165558803676918446941907082382577891873619354980204038983095548718873583910469597692533171975115420959120865215092816600585921068767568922202557179104563744257593292733088954786953088149367162277022056711764640228614078858457953680933728513990043505163182894121096283895573571288780067387098508690798485477492263808221091102973997064658493060681945129259334424694566620281329659052393568327579077500693646546,
  14146560913513641961383861037511890293530196413168858042828509128785377237259533236521970343125936983812178059263505138810622305582480628093760057515411863743344442429064401400263520528631296176999124412102450223338765664875315948115523869229797288781501506951831282231660555158385765317075186167519254372615268803272185004919230135144268014997590154452883023572790006603583915272827107849172646347802088331711026504222537664565107489058598514650403963704343374230518079070577538788843253184708685119181968974380144948597534763906494999830129827073497088881374594043236149972720654408405619535718808957444905146557976387830090999695795698617242247934082956107184703630376562251762266540405268888961568214211,
  63423123731801587745949175607695743023446768342212903339704167961915027230891049601162906936461501728026474978955896600136838509102845485693564447446147624098179028407873607342636365703000327768402825478252592213959255396171786710978991902552416477882188083864461042135608109887935460872770149345687292951102604171254359647339288710504773422865381516506374227464280403100651084266764922165371293018329272883715647644846560674548608986980473212551942171330179622723959229873021867157683189395848847064440190780076688053704232255289127673261773873510248287682313994516355518972658863912547488588449735979886072893786579018147686812916798967632522150885126047321271,
  2094396847865266479383567305021084164309375540764415312689856551039385764390109263752949562259015564831065217395726985738891457044116613947148097115514208431943837999387589230754471771270675403684842398803558255669953752791834987725641562922305233421975933783856376469883421119479855662840169351110861697531765846,
  2860660282745401160667748410909766782246508508100179583331699648094532133659072622859460616411768222628948634197696090220855446664629637218815983293500133371408140078405756591352812799449539848957934582084639419087917957956330232822758028591358373047255705696445679613128858333161175773413825791997911404400876116510530990313402092297418171310947849704118005428699108700553536319887973303203204736680986799622971301586427607914301395394893808186696219631868453976716934989477015324197541392799547064884091085775220805739282426348359046062868390524936824685191911949734459138417744413130947210404,
  15175772698418167696677275822386389093113036008996871789366178247660605963457848315376229167152018758090492633422117330679355184832208580693640199395497170995219738189415950055850605059584165104829302124112018073456428868907956509101387455139561658025546338790442871191915240377421,
  2930074848482415591084871616655440137569973258697717509840129789471205420434880111816916126496216656953708867699150753160022751855191970907744680672372167688985590997819601734148738705018767351070101309271488368625850553309633006121172533837589103710196210614713550255713073276982971049620579885691176862059122231391325626784580412365641587783533921032134053922411849204198824605058584472054960062810399251895420848954182880170973536679606677519121215618305919162135630519701262545811919574766332546480780428,
  1050340408046071514087154297259729573293014572315749623534855510425000861211774903731207846160121423920738909506715718289854497429488920030076385498980836406565663994987747624908696561335818199848454942572673536281657981750132306473427490475117334482730717782482893169123868064062906880361919911286059370333840933153384304345047844850332694240906399546927153648733564489507284686355574718917950717516344634763962540379579199167808960766343344255114639983204749157809651466247067482051280112776,
  10488183407298105020238536395710172957354305813326315982512286552056314603040319740847429830636670325753700774787708502631745000403272757220992912857371220905889196974067701534514242958538936141215655018424273138298052555389889639269402714840859079925209100122876148031283621967224147313884745529151883827608624709299724560308996264345167292049487374238524206580727298830637295738566958865621182073996059208893119087509643285539687360678876987030901191042174,
  510746203047183807020420729267882087560971415138120384437537706610700522982412872185282358122886939641513722420451470956934993757402350332874708581348566050020746652685215024667565876408515855288814162860911272162942795709220446134859172833393210248546393840323052975576844371055665727492236639285972989666931567449687026772686332591291410499625881810211411233381067605849764773596543755352297964576085721740128254733056696297854264177331322,
  21254517143969033740041274764647002526449596599832938384190409128883863968098142556476328415092826327145197228618904184612482475993616924018449790943898884958344696477918818193728173387005462676174466544489739811502832708556794070250300069735557449074539701672220853992577105169362928895827139438007966291559975600738242966086835652483168150140252726280214951818943832671795390130467475776548158488294952751158952184470572149,
  357684099774650403883186698925277420037145390190813812992247745367693998542766905102847973334141348163634680840221417706593129919225032700094190101289196025886602638679164840299702392598852274492357416793318947665889096717282750046360707502099682546593122901651636443223526777728204423805903582581525002187521607209055958605304079636799889825444328318603545098710379460981233876364265969011412077,
  81366564471608157187187166284956495903994718748751648321789663884806400475046956982127331349745298614647333616431086138633286196011853112266941842467660350769343286038135149756241740139357456558954373669139028103820218332631793244444787382842347295256355389493553564562163456421931734895786364357108927604032850206769507370886938628825241340553933686326792027506783618032212182586474,
  1013745513236959427918767255744999464678369448123315714176440564872080990546385977209216285686893147570449031191655856568095546666276599946570865055066936273567169782873839565873,
  17394522815362601987347603767465702708965838734078139758397282785206404317546971125735050730892948873260795689603808119958628915355168802457353917625584292187581307629249505219257430433194339839410959704466766480246503947737996407652845404601695150338108607032701583411031739813675599638137139411182213131305018924071056473,
  539427282916217347888735975878835560750817152559724516994871007661027903604561868113898014243370513331836273694270052722385107732338577881707722740856186502744788006142756565502012172907237538168140448281514252168084840646899075072967804276604505036941128612519140279747086145263304210479165648279246630571093,
  41545498057319925193496527526794701069036033269404370438194798301266016940733694532527456310687654109024928168134992888448522702005138001759271,
  143262892693431275746520198980381690512268911488421076023500582115875979168030358000641896738876608621208848903018992416856361521888497582246234120652332466254123747845573918755801422966713121523306043163445996802506917600950451090631971906,
  2350119433081441664265908141767433788719239357788269643399631578480859358844237898276442191504767968914461726,
  579236890572912937303521936563423023198950193282323147842366999570,
  52909728998423331446836314251623941729600232011989753097609766129255283649721271376574938875187688681104912841759
]
def atlas24Chunk_31 : List Nat := [
  835202178278882644342626006804141195790047261108236613658866255437628876351221447340032155456207435878709664981641589224498648638693027502861768161949669154704527081978853220905255065002679367089996053416942394394531345731203803426448361599749533080890774045064872320070253056813355437086665151231119222439182742524353947557987630439760597784722118700642706523013662724574107100343168325893183478434027090875806446599847547607042940250380213744524139614806579403636021217080797846033408941994698271193488617075409489498027935007422894334495611714155767116440027162823667179834237801486008584320199533172195681873401941106843641928305208700896214785995785202998856933433949015550525158022997672573475154480626784429684055743942184653089532560198708284815348451264247209648462732820858901086010832131756897272902118608184854368803967224801532216770465624248967548886119615486126245912575580914120900751537355792934653240651553389700323794666066091008403357415703439542737819950019471650536312543685505125454771513838304978501711562659394229341220150948790326016752490204122503385236230801244854905714485455714181504816899136981214292222141447501857885618382258043468783816545443640282869064009767699792564301667502081130406794311492104424735624600664484630554022131984397842092078549152802538286949776748182470568438133343503579661962119378435041293358574176543778262222870459471230,
  117986104684535861963651777307280040643060866097923509901287396421985949904120675038906832062541813726916351363503842846301524866538732701377128036749098707882298890739806685854752535027865854661464093826987338770113236885009171053150975233825831022685544643924518839674126124621154063569774745560288804732415071076575750930797662190970439248443791493997231566101969207180292186388722637985133320694281687562561304447113928055260446695053760730159005349478487932548160116873900613182666053955115186570000229305142625644593411205498887443918545355524245107218716737169855812987498810190000899439872174694762936384291707560530304808808694838826728891750418050595169724254952432040109748027171061664300685130642961598775459462027986361814194828433002515892121346850225728357512561625977263606355988400578362830769219360627031998128940775981897170064288733997529502135663951952030364591964554348045617030428489890904653872572887921035933347361216139325159791259661826658240451795529868947212880561319135782866830026393417233091930711710300541262673683156259,
  2195855075904808765935541984889315892128757059578804984312903253230133959172220230853937877998936782570102254416423164256167357580103388440147986990964585903222681021457976792617951713242253491826693840428448424567199747854472732465018096610388803838930136214028504810539183133607372777251103207788812782301330486783770425165575225401334081478672673005115712171161378762945927121672453216956183013318546124254327537250679493413630727472307870001660719534797923892790934879736095225018924598836209591819449549698874825682759504637621702419355535713060769335136091534282947358767954541988701137446900084735151488902998712311158258969885658310856824999944495035160862291480090145371970953620853941903572368854735512190398088500562601121568386196657608060782442462773296274768535577275067563570700535748025163320912177087805492534113313244034857053777248641524370621091419195009231476182217548304214926126693282154968188713067006301252531459,
  170105979199916305744789485730262775618846499801676867982805475528840717914146763354605680356827758452600356806182048844869537699066360964358424624374701098324381056296392416000717689634521610545893222036875576409590855805429309682257858563173275310990378656117071192490517197213837663589273479438966442215080212008499323294949950754248528834011929973899773939943901867849885214158910979595963448389422590998092179998076160986252165556175532308928848429663805025093017861414500038543721882051687241252281683077741211681448339279165160347944359833414618700481186592677260101702961752433761486479410797223844512810259723468285317193686806310128511264656402127025829307768961251754711855088057687454284532261677814447631148384990784255420077035419689012843838083569392741700343068695835693085460247398136183121529636899377048184037,
  19864883917492673706294872661920961280244685275423628705118702913428477309960793879935884007130122500150395558268040174627072655474494165973760337142515427591256693509338837625675959298117860014524559714061885902122040997684108255753377675344814925421667518904763179423348598168884335983844581759142740127433943381120163122972863089765218817516947344187393386324931419703139816553,
  1414382922037787874974828728603857094515401372521761879527485294705319751147369695083632010226959488560682212020176132781029633024265194912945319457374499631310846726928784928842243862361215929363031218908691437565379079590024290199439037785484679163967821800095213341948283618686584154077066286070024042675673722027496636147119069096603815955349958575422463142896116046973279081769076984971643145082499045684290632248696991471913636645592976341235269187848045069363664495361404082509483416922363037619930209953149997075621328156865384929322052140887758407130022663936797578297943723574265617104588901661926437676472792417830046819148497182917949143890241296082937851789848658936912561816779587303601269955,
  15484161067334372008288369821250862229996080549793565431188640396760447041696153124517844299115328842490398872484238223386339642872422212313836387421477222432517937848789763718992225297939803190369599269293484369245295790242824662982987427506755268370654285861040052459920093872191872763414435712042988430323605918485356007141932883146011231244991452178628566220887212226748767372423827290370539675435750429422582738731805189705405335909025152145744012273843618613589439796693793519640369752748611658042247125629792554836139969361129176192562711370258867892755278238995816647850019570639361997708725044325979925429300464602981201205108476885576625835558833334,
  596543800852168810006975498148616028886692510767355461829898345479100762939011062210967752933145853281404137976606912150142623782858379057633569279044454595294149366357804174206050144211899009280524794893243229156405660599058239426766608580372968562622781531376946218370147449718674662298544799979743939279179412155799494920181946673280944414682454721109844928363170840728790185825141304520381677482390476378603896382508421308626534257517664953037624648612375264800010429472615825716620492317501217817696274793475526927005557589611590517783397192894176809786725479556138199911356800162597776450488933871430964811106338224679629082332336,
  39943606994129776926569009760160843839018456383388136756853223647159292407012735161505209412017866829379931704400598202142221291422785088770259524941356611506905864284332953137634229531926534404129920730836458848737179139892861296967362892243457418475661841160145965232209169181993076856650833,
  1609641991721862766670264323865593642929045938117691250623668250401965332801415573394697928837922039065462535597666460055201973771081466121981759729710943236179609635050376378704239866957707894978342297472643463061200236658183450193467629393200830727562316510438377149148122717534470463926733196948822205334016363235277612293625062693005046989273186661101065673618593663839789024342127967966714430614730770045880890479834794504698875296870304426333710071890916880797110448625390764509295700615784969112549695375122168640513983141706659634566708375,
  676539882694410447086952633274874546567484132137867413472688795974948687268288272490417241363762718733094869113624466056735746006719622310776980230586566471199287085417481433327482658908527346848437517468374758375637258031554790646198443619463473561017125964872,
  2780766829900447023101157905933603427552733333108010077503932621627819312480824342597776110326181225991779514938351456415850565408980569616680699243265607502454677758374608138910781943883190617296986988957027387654986014254236145424629876505637002412575562671363030330668687230357532615717570179537246782333363045266776491399556368513272079832060126050816578176675935464639320962722860945604836429689280200838558888708192388775648206171312271019751958998873744292875560932599329925,
  102457407067971643900449375740107723848155957069000142803399740107263297966597996732829758587378069159214280368675831662812116279839469585274785422074376371106091398441747620094085989284272586568628939804014748115627749149690890150227831351984569268739444901026026100292859342731937923325796982185810331080218995169694266520376526432507043392778061811011191642085694380764188217322832511109127076791699782153095509052117081562731480825012153747200649581960689206400,
  1649315176983087363828955031053244647930657993831091753488559408172932818699426031503271643367318709904026901840059516421107216486636562471479020534888174545254542422267722175842341767800674859588367301500235473690338266173,
  6446523393183937858401885515177454873190437591900082903250061329918168422626585252494575490612146366168459882384024284152222722572482521863676500251221730206746723838673207796563107317820367890408965448893875838700404952805248972252663599625398842116232751442038528762295276356420992589434521885137656929766335191513495524381267335730542514497995675058945389526284128046328472763872602033015273016452830591997042,
  2111987398032227253449796900330015700604151235869483376081499152730276996423922635981128251092212633051178699376940592684644128983268118187635733629520410229004439662349213778887857092500880835207446531960082152748106495095901956402242605053920919977311780435713034986875178019837565722275103738276118170711435108857289907785561817771755137839961127380957823133277057326575388298903937198539041471383735408,
  5917741138508677375963277898287235322433917501766998397442873850553854595465414891911299303026968853226673615967399944424801806847225920010542073039010481443726766450414571600006360498328204176504870277561489675950157730240940602345650488339497994083959393752697019438123796729168478647896961119580029608553165204109678586522129212541204491490416032044487162296235211992167,
  332013430930011648774434444510017982437630815891896504835207122556058929892969604145430643670980774657451691590858055102026510553209189830128554131925054197487653349472440806751708210,
  4246709671719385250817286355532218065697468455042319573931964460961380580573148336267985252464094784623896672195240152364714797223853000880532058478156490497260022149559183670560678513512703714935848308010572536715404220974895738865906316779711303300261059036305929811829817927336058989329339406260074470586908139326552,
  942750553993392281961875727347767889776286270560806079236678797783844768962574111533583703191908222664421124589489688080568485381913316415580401455747386585654217650304383917833324709423690275305154440156685569035413542911053588074596310909309026131909864523888298464609304197278976447088152374926885132514658198615,
  504159199538904867362728287862833531804265645327494166741258059284085925096974896304535825928260664437031423931726654136992388201057366995986208696016424229335676992324038654611305642067108006988604739164530739841684504223778443777206524182513647015114479717813321,
  11098125241524412208160854450815836788021006143128422520638753620208411130193750089647858624190339062124502861994728129184665701412,
  8349301456723316278874975683931289489104360204134138339367264972215976948802363366798356646938,
  31834941600490246995388315638890951560146222131219576557867873460253889403744302622233624,
  8429006128759835516444899502017981003688071824360553487,
  3684960829626474176658347861000
]
def atlas24Chunk_32 : List Nat := [
  223193533871371467613142308361220691266432905941841342323390036044243569137067057086338221965972415818393213227978226331165152321482351412997787961389891918201355574362965469658792813574157765397364023285852472295395996282596228649128661606307585614139603133160792428616301426709897497447436053489595388312815876497028042558816997947969371791659895224163408040415681753850961599609529853568532836387881172630923237068614660204557014568353911514016143260396798306124456450713240151462835174469898307640152006007453874528295358899510127682541026500317670326338334368868278068747913323330808171177298678061839008019558305418414717666315609664382668800008148297777785752180550591310649644222,
  254005954683435483134511668258581323339671009186609517388828412745406073161247445967351758238385644937227085476516445579497593101236090555340205515687128349454253338996076824902820227266081885674084119815202186511994533314117933263853216825897098128593804437382254143624297158723906297731661298912557346254381231797744754490197178818522883042474931288792445912767899354373884726182407170853091381797501332471379479343263613415480044966273224874088434493224112504091192652140237028743113657849597481642117831589423817758812933266,
  40465483178565730094868310055548743872738097487649576296821240682552301046587341680443168367121095400768759899902352029588258453597002247220218647069418014846150954194976266567983131939760090288239214492407050996942134903837836573215919875231235218288361372024746086555713907385540992606607144576051855439838140576870119997397695590119648079532407349859520218923121577826548753607126144145965904635596256690051519240502202839494703763626566843346704608318799999884332162,
  6446523393183937858401885514323748508284655516460184970429085846949099284479048604497147348993927904682364991999273378781078394415144047750799138885702299053650411021819171486349708287911950061632353108969657967264632397868570622400576624818012008985045449640581458884878541684583059115413329756297482329222567573687460868721640332517406490823366632691830959670637586010249539294187819603398587240565541544397938,
  19864883917492673706294872661920961280535511757156954554315536470162383366216590261603291363593469681113813775869056968909759942827675475028127326036912929676326811086554851191294313624594146423541817814049099574644847189090402216083999684281551647246549511540885482271522902695116624149111918782623026555854482154247738167734828907175001426880480163302120502948895422211613260905,
  1026990427260746063969386420900308303447295215590024596345299319633350925075532084548823425423369594872286072253839245663560207849557686499824968697830354605125134701836846768691101960174192829847292536393797975193647945155995342014759314338240384232511621570664606314725956764602120567589661181412013114804540118036769892893703066090512475713150872718434,
  2817098450707946486553875690780021169237703380980899300588940882368632588335240627940758317571268893452706682454969239489213022449304390177288766733077648421163870064279770864623248500457624514363452116879293665527293304580015993326128185416405446290220177524428136524189613618197554573467522845306269669127507432357329470716064750436841374804232724055833304593816927639020533883799672151132897474944784400577076025270602276346416633488150209612786282088483108437111781386973981728884220880001558617862357280476065365500685125188130908463549568235531597372585104119686052878895114727924610519724109293261217110690292232882292822952916492060240329244105772214,
  772621725179887599437273075996191388037362235402088081708717208344189859758363785638452342981026012745974055407031408749297004351682625115307859986237526230401764354035968821564988421519662094993463123956961247248905825035669888352755498421872801771127294698651149497807103951703893479508668622656579838231923939890264,
  39943607020855782233437068354079109737047763780527356287437519923989175897257352163253301106628028991366052482826108557828882081905792150058323413361188483152768026855267059975324367177250378255919828117159258424181198137447505902822894958656284092588139518270614275903756672634440206795340881,
  12440051093066066090610930994128565819832916229808649603589917226394249446577568742308197002046083767991002115893794382380022697082236984130755016984240931899090146397519395025337417043945806091158034475296986924562143558595353020178555162998206694054473701286747966622331788101999614590224956769429529821433212762473241599808447648817141658241413591620508356399707275935884291319719021861352357016798063925494385038386569850507039159811285658431870419942610800036072513053960474598115812671408237664849889495004889691421318324765173230937850270871,
  123085742074927946133478585881501903993607192817519112924987349872515635702064329028361675388465030242116122365943801845170592979236552656553200802580852944494593128075882497270259888003858356065601251390979436326101891872391011658855250175217081765213839035464,
  2780766831761039859997538098089192251268721765489790057946695654003077554079951567906183710122084991658367056520671276675175722586862680268927389039924394720515971315238146768683564510038430347553366027237337540594554488657508661512544355031785654798619738011819072380458327023814260886365708651753740691932433352497124036385234152558141007004255400302265282953711170751659149244391420452633377722191852688996935623694061502718004548495535800043794122705457775948967727336351345797,
  103666388241257105774991552315067939223687784325275929070054990420468674190383243841225921409952052219509673821001251022976625166285859265501398896136512346477956029928915511781831286595974454017824830166469788157171849566832658973396585386448484638868320848942625450345182126747623782067154608294927668067311193946161902373916900237780932458380191482376621392246248581496065962303123817663828722491906655025466707660898361742311618149790767878406667635332422407296,
  22607280386851085227231810494684440657921631284294161427441085226529782135757888755198793740959941425068677507755950904621441696008988895208897491300558703448917616041460631890003107289728281646756513468360799577480275005,
  32219247382994270084730210625063448441877809549089827559585245419911746349936270298001826257239540431504665036410119786864222531948392759254303546434920832330444334143484226669797714778154432447371802447245641996391986573042868766196572299764477727287647543222659334157919541266078240709536457650622511598185674847821079945703646273194063919566602314642702572162200356399214545083067594868198591283190856668941426,
  768321406269074323632622942793803342592210250598375282838607126762385584284386830431572001383767255341793747127416058614667942924296716036997818611059599273023527706181345736612348041914126281191702095531325797790545396678322837680879957337948413537734198894135367177400585914197190320752596574802669179823725094388768349217485574254936766686473597241236799696309233504500274687665108319462545450435789936,
  56808323352449996654674967954444977903072890603948511063179588576697442082490901161067605147179586195497295028018889831953094847320034237306328466682430834354065930673887368618247220799295657962897574188524716947028934464527951207624561573932187456067921569109878235537158883794680910506967237572293206208984208404349254872873220301501394378110510492200991258701230415809639,
  4152301624996863582392206856669081761789143264655384168487295875678992510886751005304721796226430789108799370888721087340857036025741836467393440781663397903362941029477925953492018,
  4246709671719385250817288630868079897044136149598691493163456406058695280161666683846187211358782645690049206286546405899176881688291587164133032166832427285189626143531115060336865946834431502922560456267161588730028043507878915962383377038880981882414582031117105815252482113065383575307989511423995056833052377369688,
  253123621447049692321854037927886560225599059590223970245882260303431328874386788145747159180584228368998871172545754193862007261196897412512963110589416599117213658162282503455969350391344964301844992817864070311525384418916921894524769361179267648247453106525447374067541704910500668443820910511160644692085846,
  4191940607672768184077740026031341067167492241846194180545712760741207028768295873307805279808181760925186889930743548370505481327186964444199,
  161498977708461639240862197050822386343803462559712679949570936444919951175597817777421130801526874160110351833205322785,
  4699235390509272410039261355481754689778849894447852004797199404151243567353993710622860248305440606923004958,
  579236890572912937303521936563423023197595827916553351274445165586,
  529199478112545728642809192376441521465550640120841841430665523875848477794053309315449988027800028003665283404831
]
def atlas24Chunk_33 : List Nat := [
  238723774046402519405920898165180068780110765472966302748195407974509227606430098063701144735322002096117224571610579473184649887764216261186426914704107153788487165470457615990813056804070760680706472670417692767162182131777281418870179177690163747419702639478994383539701999328959223318780916341234614314858014001760619971871476008341581003644994602784629981440238469958616326431118309840390903972276354461312515554816003832373586293710184066914403509554683756170429942079759820155171888401105351708523831464836605835991969203185196875538142435391014114875539111290862587764502666191474327848571990027239106182151311045638700322894964303365291498917298083709695340702985349251012920813982672424576118773730085621300408113380255732558990026072702015615194890010273983738903970307052094472202685867342116632135523760438535591906434267098861321851061582752628715883884557570459479482044489979488226487831555740989543478732710709406749407326129166136041872934238424622100135148309443008114038002279925618065082856198659257078488989679318489389883923270707092403875007523125079323417586746090903081546863461577187412751134598843744527021095644967897027924299716637464754560688890293510261998045447055559375329665147630855300207579474521558866179331296934995619591700183750267135608927203145013144928036263927830650536898781471849438576,
  254005954853389200480149746354059600497037273260641982294912756556001151290873052350165390248881246174821641316401049135938157971411325517472622494878101064910868872760351960337585928172421767979403372778244989465452422190828895830355826231516385614326394797428834110759063878941193459205957150829758878686877369790876513826040716335953792546689606107291731780642326270428557963469792189028485381519842365781970325036173719935240274586540567071600214552622787981870156881897242280170398084633660171373048335159627708318160540818,
  40465483178565730094868310049934304277104592641145361732299743448093812126186178512608743622511533685153725371087181029711311639240380729462513241216724270058003965329638057678192088482222529877197538386007547888483658867111658330102154258511216827785321146493727537070342302471210737063455563168289702975323643950875233387776470621934878072063909522034966807909795761769110617395450098683929532648809616376094964238568614260381972267108429203066436310143911174669864066,
  26404959818481409468014123073996974208224577684040147516036896677267111823352953542193208321903852945379691575980611220994777754035962692675682970509435446734812687249751082103614962523447960666828717675371996309234515705352527041156058578095914206595033166472616282170749541988093259824973955437947850782237362025200308829158543860905299494776209500129629049101258600644751848827768244655092595125831769562076587123,
  81366564471608157187187166265456768235529310034414442803404048184885362953997441068114239548553878945655354278598995624237280397145725027309995599640516933801745133411711973140991412970707253153052717181686127222496409470573058646143069682096031459931694407371901455024146273592704686245758902168420068222220783178631954637764031788219172651207911171094072038744232019341082389122154,
  4977382128825069260161281728028069537637015455653904539666553618340401169446717805521763304898266965095707535653963878388797023261899561165713025263147084554761267258809115220345482457635610467335031642761117300369261206282586148417113002256870611191682679888127408499176581391926199280164705529441021886316990798674379795532578318820074458700570888882882730188583517366886781397978691779646484531643680156848280539576573529255256977304023398363958896580107305794785249473343195209846092355721921117689550111531651847757277076487644576044307487772336977325857351578541589909754184178362515216127292278043532546370049871352471513874275335049164945491534626239090580788892046266369937247081057917728877950790202156935634192737242314,
  17388954344026792677790918511160293716704964293614100330697722847839381908836421338980316018850071217246558720997709243193274396498186684005222386336084698510965794319126917091132504898030746479028536888782666339206461676179685420179629699936775981783431800363215442510822028565102630729768622314466976914104945233554272121887494679644,
  772621725179887599437273075811030402937582178107416449603237800507063218376107481589693636092824589157723793955703593077937070697406135641135338329831015023437059183852095318223032006466179433257613496725796036729915701451970934999966038472323690970998190731301784538607083003293811479754106544308096944788972993795160,
  1594421218941943463520036177740147664531411921654030584619398855344561920141106563382746408481214490336760431105162399917056254465388751093156585434913518163269767011754946574628593588406615236238322983289100038124812092411367594577218430289510750553366157013522949623457127022273655638756939524039120957372202923609088866970686227572583753664015585449661640614675687208611968294616861919673047417732142448522020682391671306892101871682837598043107322847904990397851806962288396321725450327582608511424767047805775457252841437981930948030066388018427616586868765669367957902007749053602,
  12586841725355330491644052335535438610641635841310911877922169254419564882429280071525550280038563631070602314004969273083870243296489347119618474729086901808483517598297129370205645713668544069799627289609158875925116966376128930606692392868682283588818021470295640171090050058733692597150913529191357891525294837480529566864030016431981886017298343688496144905836125818769080713659945419639213968215184030294112375566027002073327250906177016309118164308224041021047370938632186178980534404149437676014891711947289688140457214494338151389262253207,
  123085742074927946133478585881501903993607192817519112924977573634214505603628329829334628378507182123136749915112005580063185205185405843334237186275645064458651277931556801845231432001450906286627012609685432063773021390366769733665418958872956789245813460040,
  126466800104131102823456546920749116243045152332540320513619383378910604209121760123494408898310366552829213716368841688439281441264912031390585012521035925298503759873963272565297232857842758884614571125181771447491373799092239131167254208991815086269847907358962628292404437892461033967879018583377003998524856747273398888898302698428012842305821479496822093023560147253642762458138138995170056996052395579795771377518464222181176234167324590961401067150415778091891594942130162821,
  2411930750522955065659779909583851329847460835435961264182403128299253940904732723245830725282862883266247798039669332909658800724350909649316092448904057902775589335303088693301364068415880181686540087874467210576900290338428085249488362225721086081769349208547438768517592562075997040645590632410776161403461062842070365355626366511841579337274137605536185172230682609268645332089085532156042546009027267723383929212405562019276745648087422642748566981106994304,
  6855114676418051961178589934677509087240432132455953078293220976057374353175694740642754206987339423665469043636540050881592677737362506218721693043649826605624700796280803667175907621854838312108678027017987180530228434969926637889905432886878881036231972527405977258848282780425742558715293066903775194796308009690800721586459783147525451831229438534749526345341800444141533197309764509494114493360738087070675422281441932055408457813113,
  6918616695731040608050834416769606106903299199312681328179275608802348138752334715510887505092860589861316732637441391130656025704144578703395661244212363801961215577208558768790639395263566858768401687703193646966776418473520282394579818452261676976952301342869246847359550853239030683905475874580717856719293085307894523924983642977638095547872021123105815573376056478044879400189091612666192516768508327677216357573748,
  125884258629812434521305376310945493018874599687426291470617005391733467365737118481464877789748467984865826331194674532690294324354417216040833808751130713761117438217950688534251278191857387733903320548539289995915084784978744769230043244507254951658763158687666156688030005258104790653100371375083240124411820570398580137513327669441923750196470184890368094227900124624903746881892578792661060718,
  81366564471608157187187166276746085091432848794255026859881732911509709134092632231354045952549768858235363972821729558505381467212263258684462053838495879815550359351311494699585806753639208752823678486186226111483546745036319969715324528424348902834862132945934986545117491472383765259838595020570827746585912316655228222781173414810578301780444175911202981915731645235142613552234,
  1378136080473627072393333703958725869301245523802599211435072068821402832786574583270499558518981810097228110278821869041461499453910656192997348232507422229224810682056100152643831804175939947842665999932717493801847368921951140494184059366646474766076559666868282995134390091725585599543045388998016932458360593639993186052570135056241730135550786657,
  217473682246665935970344259024829996933128246546280698606853817131368967728227945606092072194051827626799620306863281049148883738797025525841811306835716667494234987323529290546852377987631898559779931307744760619671265514450302427464948505857031271235224941642514897857903736315707538314025582460801255885727248155139943417612602460,
  12795267251773552317837132567270015252070677281304832908887215844673214570600391437413563441700980029580240598561662489987326243388867020901593799721,
  3194869266360645414933707210686071463761265984232385983861532528960313717975785143406846170193183961965628168238001616029071704546334980177118351438373341164190262145983209666407982678440535900481218808288561023411705290213399057104196470158097380855466914192468503418710037633174606,
  3635928891015216706040485625600760713453231947168318761326878841834900510232233863161149994863946286940834400513956583050274,
  1068176662335925767392911515328696659401894062531416961378062921377926159293835926131537635673103032488512492883778557287811201483463093475778753747055763288490187301572321999966281205154899989832322229304,
  29497578624756260308878887717299738617504826777015222357368686546438981586944655621404388270351162395589193510561356523016720033810836636343083040646441281689451764782,
  2000253156931979385479255350658993162,
  2001876066080847782969510715749061642,
  103184112643
]
def atlas24Chunk_34 : List Nat := [
  11538835254099748808924674826669652153674702828798143115494850881438142864105296746240344883811488165564915522055070285657755154788463949403106356997267720238178081917584735001073029871821360905957154802044109592336521190732713850360527200025058966847383585885287984476641774252331637388735722834089993349530870920659382483953108933327342946007783164090308453880515472950143909028709369428208057741505679653949112310719649435794182868339801186522972752720700289769310315154003843014726751580251870477159527073760646854181759701968534477967656161033395682982016055216353102519689306677748560095858084715780201779081520941177441597420842775681286772630898959666359,
  1319915344261584666082791533069524699432889643634350123206971718928273341751013650117571642910958519718896430853682936655257607313842712765960365073394122150734625267394634418550481505365525927364251450858938372972704124786425809545595203254895292991142824687336723150686112785726795564718826556348537108369064079737460973847367224548143812467419046071155580403851112369392313302230652842234080172748551636569985620120886627949348059534093011979965273543353689519353716573513424692066264948675711660746640849576377026374169473212823284369328977772665887108939633281510238973171631713251137322304301938387870927980472248018198804694233096730262231207401747588031862397317179173124811911864468931997630221769035995020317311067680683709782516287902194203839376627941925229737927206599949537219858204094402283109981882968180527607106812437507662734265696620048771808262096831905882639162878595410554514463877468479846172653418907625301369465274149965952462977699241179617615512148622232771766181944079346590321963821794424913372700509813229839482939072819981817125,
  40465483178565730094868310059631971950295272781226981029483036363160763394442709084666272996237020422030118675937088733821218236143403059472196259058185943213543860508298775991542409122771536835739952735449818483480188389575623602100031418176153006752618824950969443827191490746720101564983277326996568062875964931271435309426036975092330905971504447573521295851574278343800923908660175279076690554295184777603364176400476521279089555048238110686873984311274953603288194,
  26404959836148794798039112839252772529618228537403042984817938481034368394322680572331405238131543708985418678681974724253754420668742921173355300047406236652602662916342045633531332120208895342564533936367255211927046853529081744733615273265457760562812494170142318577832867784081966070951859673216749787439967259169432461411184538910305068506426931664768874015532191436371618016557474056433240499430100789232839795,
  27099445967997245726945091199789079921974863811307227223401593596286014819116626417250137557932221683200706314639230144771178189803452816682635112007189422777306879493731598711610386036041276833031745091187404610331615528081681455551452055531320582763678802973453606969559733008422305782548894827802558656477073057649974544905841601900575022354251599820780839151001861278243322249015323030698950021291753584784259258619989662878804560294400195163369466139196089600507693223679708252798218204567902748102202194269551968997318958467982578806854265456713945341340566270431653385338466370191894631096614748990464707349458578949232198957442194082669937121553384630062709982217430148912106663499556940381094692016075975559071180967141239515598085618757498228744836774405706965,
  387910821155428923239929820456369056574864258608289240625924464052981339414724894228653096488532290029297054596983770524647605109370270793665476514248548966503149787611440944420280325879133075612830578516137935184224623427028913438083005214521877069311316651315745254974930588689098891007325515072696380689681304422230504218423846411116795546593851589163518439783525,
  23256803989520139546669076681672326200272057712359236785611327821063534469534746125453045398795737393119544530593771311413961976252104953397013667688440007258448731970513026056812844143056808538199743824290665257390108092030920397018991512441137140257376815796419242409161195098397501155298359170612811101075819486868605030035777301596,
  772621725696843725367359422139763569721282886413436225605396657604325639319405414716720176739298692846159294940694148991212593164316501555662937056438827658442077633515685824773379183343097265669843021284981695415070958870213199436059457723465531114278539393304887218599121279477910192183608990621009322620654796690520,
  4471257335306246164336818037485347395593576658816720852893606407872477753426990416569990104923988871478814812898091206284577475719952343958528363935629993751680750918330771623733301534976895639902440282968590969842253042322084159396348823728158246137851471456666837440112840355424435763314429009,
  292848927452725026588043687105510047330519064895381234208404411740596277417228973310775696978254777508285252729087863764966040616843819754906608390385463978507089739782563632174176247317190884606575656929554776616974377101682822322137005486689811541553221813862884257434937693334092054946825019952668174658057926792977973200143389708467145631439607939867805574144196371536411958454633172659811196239673197311560536658275060732998864771900785778921818949083738412751009356185948613803911786962490895882347971760794823302512947389526332668716397719,
  123085742074927946133478585915655978417906109388143693583775797260353198540012451127191316249906788279573966970891571754643153272924154431689031077487069237842954402294338550288442487982322215430192748248341298185286657812495601775856569499138734638790638326856,
  678898151831163823999306129322660674764381638176269763584166916760965597560700253428506777996534491197842119528214123833838196133270249206817428744998567352295015946031070386376040341230598690317619557430204100997604460622170232982924284371845209101595602933198613237134026090027374145417104834934456827087851290102748945566075394339740817466973867965816379856349978694281638251632165520643082518181606512096215950798379091836471541847875435388542316185265836148121596715863172,
  6363383720380179380507073229273475361885955477486778048953503941462886600245494676888151635921383772876369969471218463398969244878321797260960214741426019033741811461699022964622887122864561449608201801502795137219111947799528684983361,
  30442846023376032094310981834691583096581301206545859778494442708276779714586505166848901224967684631970416896853953762942106243499706471742643881943548875581167555223022057666221068253649264590563351047536814806247557665410182950947988910369991886208154103591922735702327012285633643481985111578419825096311936663017941128136350443077359854477310412582678514647918116459769167621858244777238653470478373821921088362587364460035329144,
  594471603674320129727317976778137549994534219873969292784124697034545121535766316786014287543602400906954761222142626626394249477116524321965105649628122259912679112008916969486328176677756031810584560832206819410763762083644720331867531459356754606042842114503662084786862319247970888381022245413468596637881005945743990272505921269453904300140129335367333592871118648111516670468074263632609681389648787514619852754036,
  22902651839671995966802901687972844825983033819096415353490167043494923853732550409024100181820947017595529817335305073062183948413744407159881874608750870623525134172791492098629730079958540943760461725315953286858831564446393649328741313877770060096157595850074901232142447969029730079778299330317808502932759238179793556407017006455800469911071576492467497147777745775986974438707519720418970734,
  81366564471608157187187166265456768235529310034414442803404048184885362953997441068114239548553878945655354278598995624237280397145725027309995599640516933801745133411711973140991412970707253153052717181854071672569293262757142411639445778543511331862841790090436588747004612176256207812558007212052545350254123658165825740423469311275930186435184498379813704192003968676726795424874,
  13784022491902114850333831153150527552047168412345903907526517764442024037024758856725519328830208052092899111281954227368272753641557627841719698734187517168931624690373649317955178006977328381119142410505256299220515750064754630198341692193325803464504848562499535680126205094108836326806268697738124381848625749043279498719511620064528896671799596129,
  81083923758506367312712704679618021895031333879971183319274643709251377269103129732111892507694326587803169505131562474394336895711748702743547784862222567630748800046,
  12795267251773552317837132566059585621717438873848960760077209250796043681709295686094939979704308393023872144247138816910860500958238428836135087145,
  2905074435237647662341591332413311802211079984503597983502549380149701884284127097251740550706765185886097828485121741702745131257509194277566431094617334037177286714088721130560553607628026154970751739190744316579855024812829971923886501674617085987250977318677139317925378365871182,
  437288399827493664405287100557253353309932997062923587319443537508302934344698022213654543583612369630131212271449916846733225594310337210170771542062675650619718573236841087310474110684113203953114053726010214241044080131838683401206633787821124,
  1068176662335925767392911515328696659401894062531416961378062921377926159293835926131537635673103032488512492883778557287811201483463093475778753747054998724370666633511480408977473566539241981631655513144,
  48339118983509056516758240257878568709061672976078329371577016875818430637335248486301087649395832141852181948342672991112390010317788764496719495189729244165164,
  579236890572912937303521816754782630635771404743544171879632753682,
  198317028333742149815054113800
]
def atlas24Chunk_35 : List Nat := [
  2817098450707946486553875690104895545330737995312046659056136326924228809390078146539683796079572309941216690626726933517588436128535040838747863020650629397729593236593231133103400429940573262490709710600721747281716927405845376009907203873955701529826965172926982679179593147697286886345136156213267689553454754821882162212505174875107749691032789421895555971507395108466799425683471848812137631659793377431919565481301911368117467957164463949751953256770074205506555782797492763607265888235140976812268672934392652318902162993258261603130401600283931264173895991932863442315064663492883711978091965535285652092601292671841991591636936792078552618982462646,
  1040408391079482165166693361066228123635864671275589559479962650853380715687416020606608078482065720594065917060571879969822867274948366195518281595446527585726000866417786297680943343314146435659634152558360507596985687758150350173676787931640785121682971512278861887911831668884103952784685753858010023033798879846042659273975240527361824325759300810011222274880614013118397304131759424617124721984183252994100003024006736224297103420857173378020708872459056674461769119266336028842081176639558011276938594541425494603774323500179,
  40465483178565730094868310059376770195447949326575147961288618279561258018305020482949217435669747166273881844041174226409043512673709465966026318712855610683003223876733638258988637432627998855611464038425553462779107620334517408931437577147123843256654053090463298436341642044810802937823255675093601070920693309282988021491632246137975065788413413439465632059969217432565824005640124557292210098962704192152653357395204592312075122207387700203331604538196650010610818,
  26404959818481409468014123072331705057078273830928883138452653451194978306939976668896543812019978496979450542436430020404685982334804612741406579449114189300930888115276148719445338886127032704985813682626292365809533986101348365592981594005006317581176932490752302981156757137627698648878529913590462635637022817810912562164668726532438831462454272335641095783215686041942117630468476521212930300953513392035134579,
  1365104427318095920491391521052884846733348653716556144714037567510707276239845054953988801419863583430553821042316391406171339383833768378249439255549228757415424626027774503143230018896836410865041691888574400432890380205674332473283065928731925270803438876806836052974963626769223593981849800792968441176872523603456196089935419797877538213567000358413546706562853153732070476943202473068,
  23121286699499423696990601944616237955990003047326781259036247175968497536516293314107195465753672718396499207240622563410276174669832184714957903045928512765554999474320064931989860028632521403902797163273131551147189118538911007361160299187350921295192339583843010053213576768977571431421037279322953895804063242643522973814418338475987073238851616262761571,
  4358403875811988712475617051411426275265984499627080897811817275381056247802023983617736461766299198158739146508445825983124968342881914585521522871192236267036486722637953479010698513834919309481132761329447084578867785649109560344674789832183163172408082577900247562216237264656912470515766533836203549884112192895530527723909414840320216049548675583324183719941589431855894451723127686724083315375317689520293081569206416564255602581965155816234373234341604758480373247071602434161692377346316740817219583174881657002457107092082022096446278938780113862968611904813924657546837418702497080549197109975123150154967015786625685752449950959811922944755101217309159168412858,
  38160683835344107596877568978818617879235739012732313724555068761282559438922021741882510295476436906855644676317994442182080802819787083180180018853419353753631915978189132594602905466080360272009775590717705160117463807147905098685527591925269882581423082190840303819046451212488580158672740426944785156752608797842453686660981029271269190468578993297664796373992159713943235686634617992223901263376701260381450555169945251541306154507879727151761093520815444913326113250601132735626255227807887804360836187419240859989989964453418371669016850180815387928480779024462523266961740942497245948704631380601656372988361112007714400743845040,
  219549744224231759977482066957055424191266499388067262433292794015635103614430502332539295455815375565354857649509872618699673294538128520695142671277889551835926370525463237703557605426589703114479907626603796932499800297153395040770445627170605792788090777410077073329719435206598955742805073,
  142962112200094895078531979539763181046136520583000501142731667195575898927225621914486082991468663478843881152468175491821920400232357618347738011422658500746401746441837825581940367152133673720361952776552902997230626613819887985332095127303444937083335714813551599225285632203228081197800242390157001366617779292860739808009590721210590353516664993442689206180636739155156114878611646515263828050929340052808765784037607781997805467957422150338462052563987797492207581491381055102523906144101154142514024630629135392789216382227331781190806,
  123999866104367458574778814179229141858911319113400064126650063074989905938955178222529443329374846774867149512961719385313181032916595591213593598371946972967057436951427763767042868711781214534664891776174439582221461544405446951234383366153642255343254626962598215927651601651917554964589739804681386778539997709000456377345647797023368800944814223238378206125156980005292644829623492741588048532173690259591101479918352578841506696873660037185786418418426653940304651036239939010671663340926493717967800680055409739846801,
  678898151831163823999306129318379099795337401916098721916462737648144580908699505914668382979891743136556020130700313225692737655512410859093523929334236239594291839030102803115912226519463265897633845410942502132680287165646323949760506432712318615316681716281667498713198270540944455936854230308584796818747087830645040768017748288175156847868206501028163010413830114771029536927193848550513609402363826284456467240554628683166874759335927524357038648232082520152603287882884,
  6363383720380179380507073229273475361885955477486778048953503941462886600245494676889190723228661257320683549567888713798085038807883100924359368792708806698585579172876366220209481163261632811665791443112889100627911362753971834256449,
  167328880799375582312091414435779038191377345717829820147185493329228169033239114167084517038989289773148305635102080252865690760199871516096537572982009515767495942902521050898163443384247279718976471554223102860973378341525327266860665249000830181467998832364186164610978070921383504094027125028026257283084737021863175312030971870870321541061545258188224390959715854229866125138555357487696553504383597924171926387087948721862741112,
  594471603674320129727318080167262054427684890929934059966058376449420912207269008306322497352985565395436151519422380659824589864707230831393252479486264521949761206410518290359596652878888001152562879108962501600675392395457810111584860628017247131524490430652037700547166160895445309980366602647227374243852839510531083207602548553422585864311449551386727268199631975555689434689356012260506100806192437983813058972788,
  22902651839671995966802901687972844825983033819096415349638890612896884166753474107511839219934211507616610967316751802225040392764573064875036076190842829764197994671963118001231057910211850100660074661772647160438622850848460819485992508645657148330291039958452502915269966750181424564768950131434242845120607211102412157377996399376634830291207867481236339623060247654526792586745180780901698670,
  3700478923131846432983449400607721856180149398280515892849179176233659606198816737565424606026593331652640741942458476974979821106033937397245310852196883376538913033319055528201825034938361655208765231836933839005356251572803665782849762690659551682060158109095166323972628231529994296955849053586321562329685957580878479936828615015122571872222901961883993996799894412647290684671082,
  501353110518650025651117319189175597315701226114294117941480503454804442014901209348665170683335272124704464425800809033274703079530620280087778437101722424228145249526107976276568416391119770051821604533755194312095939690023324066897062184182674260528186560991307995701319775401448512292717857935826746506178502619166595625661814400664847480063546465,
  291831666490266491863760059383539558186611512227693310573505040862379170163758787217807292206805886979193822425574071551159624158835431295909045048828654452056548985221697702621513322762936467221473929334889587503567937689789732011833977895291270092687744787348392754633272380823352396893000521779334909810686340569133858731836507,
  2744903773421625194001760740078177078420570358762677645257677164964887615710787173646554310906149475384109866821170072223320747333199819119601961758046202317805218121402728061328530593495799382478524404234701681961960856173679393842804382528341438999785603299710294373627305410029491313838298998142667860,
  41545498057319925193496527526794701069036033269404370438194798301266016940733694532527456310687654109024928168134991369612559767091022963692583,
  31803721444123444633451275330381976560190290175228784608149305470776326504658607911718398517874045248479147919779687695283486683898991537487258250800981397903810225966294022448931699209773105358143575921922568949118047225943603957398593,
  2084749469845428768116401610028430739654415978124904737684127498008834360633487202003625814379143537680048741502381634445284166167963086369072467214607349396888803280971099138780866967379015426898055639517347980377248823692682303,
  3306127164840909533136901128974298737065810855601087040225518920173466705807111600477280166847538210557517532546507835706402,
  8429006128759835516444901245463159622143578501452039183
]
def atlas24Chunk_36 : List Nat := [
  2622382225052780656558308967680161288115814024545225840790015559691837180885539086009381363095273492056838273244516669207708798805446561663073677701889592674324862725570274780742833681334316554818875512620648784282713725889497212621632636563179798466353213772270634363601819492925567270866844616346967344049976298385353591983086035160911574477359702152209853267468407094710877421965836852434922847346959399375716741225419625891602407702532154785090287914457771219819624322193003709709135063793365863500767800604506047966614896845277187667025066094205981417386139621360631799515739740666446966937070288642891466456015844847985697782498760784514911411,
  99752031381792764998860821853518480841922834196732639693206092087086350134117240303013437886789822721863837524594654327721672180720100538855532951703599615715519131607734886562844119385105884269609442002032201751166387208450225304613603437597188509432873505398159979219442156827535543910700854821381415485708706271597400473597109561472531033766748342747928140089808930575422725547849806334611539550696457139483341144412007086015127533511784261386637250430227583291525252591498715509739219263950685504130475434704555408150696098690966052870042431437351375718054829987239552852882120422527112573569171397690748607664899358258109747313307763849668976088803503707012710740899588991377517513277521374833429956760653301134701663828283106558557027876416504077848991659746243817600952830886388583177056394335766905600801799121116736071483707860222202957538227239629270977719736784443957319170635770850154828582361866073267660460808265923061229599220375932155624142994529066492483161464048830313053049533633376450975606640139924065210226776106603199377374083752441354964676119848,
  222418232861887097063317701168471474929260659718718398351225067294811952032661732033436422104091953368229819002261041704561883234199997058140935855974934253448792113186860818514007929738486750867076491797562169714587717693078997862046887895336669819743944799011238714079686246481562369168804741704552314974586147280105064698479229350553951639629513701404978418191977567821514651985860612497544808158357755923552065008307530837238373052581084007524079552753392189807023234,
  108154715416499853180985848104270663913792609611484705335102068536094631145222647790437006027057685035492089423643928649542290883235942487221636098089832807897296629190473146430376745902846554075385779385966147355991145451752685939917874878461114894776449288078371159888743912828814337026575846268130642966146030904347822510045351862735162380009168868130051257614144506290917525799894811509637578551246489000773989436532,
  22902651839671995966802901691439382614507382158360166143244802149497786460934917135244197618479261706145737646761309532108719233912226102726081090288908151688187966226037986953666602509209448158511363762151327301929654594932663503773685192019186034231703243187729357950186503598774944421579860749257083111921561393784220498104478459891214770276803647645364956268573324297198951649578155597780503662,
  1054001664252621102601510904214942384246956252066089246985428499682324233735841043164016255161236168358022444448265726314025911614170692098934235129862906075918445330888661684213064921927421247492395391633293856613424884420217676592431718658502536408771725512624961195679019784001407025776728758287367171148050487234491650109285875322649880019778898119587808630587159794605192458430467779508494093855593585354119548405376079781549534340639468471624901536887536200723888685335576775263020834532492632447241229733989242580329320872859487583252546670373830588003669380230183406000232932266059979773035169116524914708384209384662004617431287982078871423409054271543768980126828698806868536495180421865584738700484,
  5943418701801079015390933898020056410705552669557631839378262593090581299367006112584537749394700801049394934617968420011944586559777459840925871824888072384264225584445518209375318690259569908861167972519237654032375678146792379741970075036719530267200780341046979497741048615290468947489577355885298235742938038744112661026829712710438323931484294524706758633098013814285054301026758977759374572744785170718610656409107364090830200728976508575787044660813804756201807261994755966340808414969436190035530128089573890249442214954459589766751575203801682548236424563796969627028101585143554869431322152917072394561867313235507844898855961783614822065477815566254851581990074,
  38160683835344107596877568978818617879235739012732313724555068761282559438922021741882510295476436906855644676317994442182080802819787083180180018853419353753631915978189132594602905466080360272009775590717705160117463807147905098685527591925269882581423082190840303819046451212488580158672740426944785156752608797842453686660981029271269190468578993297664796373992159713943235686634617992223901263376701260381450555169945251541306154507879727151761093520815444913326113250601132735626255227807887804360836187419240859989989964453418371669016850180815387928480779024462523266961740941732681829183963319760065384180722459422432979823387824,
  39943607020855782233437068354079109737047763780527356287440692494694178574303408555574833363815843498790233578255523528486725775186787855067575313698887121952746212558075345518058133194942410517053821601671115552996625730784514442419848033409670692421918464190510130762735969953061467213462609,
  71496320178887945944346603290931029297893878608879143782280895048794749403284351068778207974502964019469518632023545634500288661399805174113077731520094569735271875652715990320270608372732021021078322654542466704534838565682246667053774723848174110185344471522849909769797489791744588761078279348629953882710489573172672136572806898060455342328631327659674730269464823118874268620221198615077847978117355198854412828184803263917798023548150336029963133413477166550700787068765919495588479541658839969850245878311857405025757381239641764531350,
  62013172530135615999636637753358463726253510290533043762522605869206747084678192891159179068143815178360595468200548881417039863781161503232232741359484414904497067283213183627201218613869162404664742137629333807368576188697480111551591580659679687369464652278580497467824461045175399651426243212761624647395681969793128085975731917498156268635983024068067805123029247899781231451120423032636671268273217764778965361846003392837313597660341741585418531437116430718852019337886064184570470120233120319438927288442285442698385,
  678898151831163823999306129378321149304866536403322772828108550202104324336134870133544458934687275745182478519367402964888814961314169914785172286318136905819201433470156333153748820599108904786874252458633356978854125505856141055425936333783328305355441190791230785717953343079379988599278701881521812647191173588823978750062685858302471054875377790741312224161801681674186808899899085549875216923864354099434596916306130758900603805562172433952934790536219228003237015604356,
  34976292161482245055302780817063880395790640152955668081006401863052228538511665158773199382651125160360592385425296080386337640503805142648455749548577367520385942862576234112223205244021637141350956109454172697160837202462748495488065,
  30442846003006923617149634912715947185369932023805767716237716810933892517399414230475034871221346069812349375314234598520029933207258422712185476779757448123125956193038890202683311363496792554587795805378817308886056585637495626157290396441938058770295568191885324625081053072622575615388722490631383623941243587429052384366756032892783545737073389883167882435343023791598699866545407453373518388713735259412537157863022141896658040,
  108154715416499853180985848100860192692244979269154355407912208913976899244600155577966784190456003748481170757551107181342437731101065959337096972986662450904041876473509696419779797919235848818387764699547010525599178925082439754693874066198368875185641606126188287215335768113815458129829853049241850207076673765948468942920062316325704251460648037209872722394837272303006860794993484200764594017488946959110392271988,
  22902651839671995966802901687972844825983033819096415349638890612896884166753474107511839219934211507616610967316751802225040392764573064875036076190842829764197994671963118001231057910211850097960293438225295818198227216192369237597368905159158241874010201555639402915120686381048768722526973542505864473175538483081471970204715122718183808290348572651549770864835063080461365134818646488330013806,
  447230727579794640722729271672008463921529972090936454674794270304131731221143228524375107367933767623715198453087228254197575015635136843826147296830565116008712870804329618286107916436647124871890552660893365352257717896935048608324261029546145953182748107622765525192433005627145553421051091086636428955320097603526769259342410926381469614973659611795112353615117326310017620511850,
  250730084780455582023775981710968396177564289603320785757389725480384442775828230195548389758352880352125736705646894642636604500813245289927291811259127753838319107441545756821826329049742066481168396789910024261629099507480377841077105058009053825497487508845351876352542120286900475474017764927109723298257875548984592524592134531975116070269088865,
  3396413600991300074764283960524960707726922731283416288316448448420004655657531424421159128555357470758384956789218645851878147317583652316318951205657440381337833089952944420343461817763610773439378595410272464033526995167513952189601300480170974646169968530039804101367397385530865332825842625487102475498909717844659742533768283,
  2744903773421625194001760740078181192278644880436773070206363996868866407971472731019045053536011653234964091598857361756278632245021190386756388953343696726103427041364195808234337967070947957764945157924273412099855736857089735175987790892471733789806885653719033533283714798893685899136677748670483540,
  762657359348151225914784226735432615484160396315612327972092513219633223752850164024920848943651376176840065921227058771727025256829909511207,
  12724050344536183887823218811953318608967099217572140767068103052970641084031057738189625735935280353032716145102131851064119824908237546775600345119395591762558810624877969271459637352191852602627710318895939914589845693223053538905153,
  379287226222764216691677166718859416955891976673570589337232972717914620929180202060263746992021180772218301678293904359457904078610402593314835056222217522398595010820707109839778112685477072061969595953454420452310423030686783,
  661499813136464057862106159472589107145977922705259054246242126026128711843575132725715162328032908076033867962189701188642,
  1533524484727720244302270046316266435577813123782110223
]
def atlas24Chunk_37 : List Nat := [
  10008344200357820193949989438326381990871773536298571581882157767310946985908363208173398817810571496547324711031069594238612765119978421739584350884408529083063987496415603358963696388074035388852031463666120834610057541979878398956002060212483702930232495869155923902312670376963385885703577662916150782677371538149596163897302203650969840696389528341399616348569177864180665830640556557360862283446575268041151132914441270606285297909616986865544932493191002910637952739684997643806172052222090238591978025364004767216146720547849498172659513828274706206773027631650801241551576182160976738704581127108525114770550855272620646863952483996850,
  148639182236191037422230771258076915246346384361898920184774011138488501635671716841795618519787364160157611909128191957693021730567490163973078810879669871530765870791102602529715090561242458514177776899587101769818600475683099691520497259095712361766979849325696727692103592992948933185759162540566078470843904991644316007086585826283097035980517273825203031053701379481683881034582213099877834733482867594752736556530761119003596912967580701747067512267992604053917257943326679703896077786225510559863214205894233219135349348314182158681029165288487997889838382723418498267763348595437716421201856756553848110437606867999394198389972296988038694671118096758598506836293101652061613957779988537576099001574709012806631090706476292803496594190770659950698218193756765545384192595155663372015003659317441587674966578343209472781651523708013531727054184792247624811532826096418283977264680106238179131742316766882903015609774151410681957835751492304273914629782658957899552700685581168509559591122523774655482763778782984899724445248533467100347348686276990085451024814837033,
  40465483178565730094868310049934304277104592641145361732299743448093812126186178512608743622511533685153725371087181029704229840482452122074220323716480627848189089196874108702832266180660937929467995026924296729070656539360855191186112021196528560312637233256259337205234967329816202807507929279173070506802763968913336254968567460314547789987883084565126518203783636276304590189971849172558979699192100042482306523213325723739156388265845986517097040015960156651129986,
  108154715416499853180985848100860192692244979269154355407912208913976899244600155577966784190456003748481170757551107181342437731101065959337096972988855609848828171058080112515089591774149098727365224005658970152716442521433354003262489188341755291333420539634339977729326464075330988706492530179541375807043088211621637370853304518110473209064899434214305738307397591396669248794535682360182146519133170626848461163636,
  22902651839671995966802901691439382614507382158360166143244802149497786460934917135244197618479261706145737646761309532108719233912226102726081090288908151688187966226037986953666602509209448158511363762151327301929654594932663503773685192019186034231703243187729369742427903214221573835116032398010566533199233533746986223014634589269659711116323080842881979079690707671298830097362185544846562414,
  1054001663547395506486586033916579146357866247720890714915257150385231927684428610695366374577292150756782382998091968695080878312981245542190738705309921427245422612438670198670451351655030230429297812091181709568073112607532310649259037397018115439755264297602782706673514977114396052504170213960791739536583368061696403709526272539739075534185704993518650064162858914649895823292185732565033772539587779594712470270744704716633403310500141964007490208058132567511335145697677178680056361657332402739010735983618034728964908689428325034386531676571196955330672915302736839758226781426525368856745716962689840054463483719257865430925567496476000808408233188493919286439271567640684348674454458602435723136196,
  3648602938926423405410255970766225570658296212078549364724502506612165457497530733233263885556165110811034305556127707727101582306725026930902157595920822161176688411374065777059047263768276813627951264519910563165976418248756002285182359461312457047655108780720020498128387886038301002441694758952012201970601317365159734718166252029760606,
  46051843475096678700284545179759988842884435681107645427892448219500934973933769393921165131266421540627497669618627091426324883775373753924495997269295722435069496644079052679429240825067179159640997856372910392651941361361418569646628442895589822435737844457943665686532378684412405942281748054428905455488086,
  163609014357425284028158231978308033492820400907752999266976087704140935959897456122048168676960963874254048933858420767006346676613577793784704045227953632524979742046044191047517693416560718275477227091457516393135214500219035845229883009860164797320146044985698967930847451190969905527794979922,
  20124425057250089204422049607483773353191913743405607014698918531679552293473071269469207582123431692428608761430449445036246986706539328061814189600565928227736715944221589368717563905395994671980943064340653126785625382560909073195401950351719710044638534773399328678889390808296919885047810122269821740353618854612512813875895320340300552192347619319135739958788881357858334004725122857099869721074336521905926111440077392901045566903547070188861072663794184033528787826415203873118672978012723553379232881829976149267878820429718387238989135518789293210,
  53787853103913152441291204710437143770019715458238761979768504656198595367911675575909474084613202566398023655525748298466833777654706551591649341533721587584696342355402780086786927883043320092538982551431383627213159389474833660974925488692400616585881902963659996567485628919795622557495634489981002595084261529495709012836343275912137609480236819205240272849960853791373429741050134818789795549575279670393939173656590634286771177217637934096456416274766758197991781652935395041904223845451232110972044,
  2403552495502518294354930841312269965756332200376330408905699853900106334247395330512937753044763474838633843984944427956380167411641557327416149255392858397269273333841824908576393713319133118200205642734683430783763230107319945407138268937456708,
  287463166274210299370634706292241501326834858663540916072222843779391847501948614514495236292157546729152109763456217374615107361202126231270536427198056171228405370461597518439993556840246432370212344113532424503588288811603077031364972991848457704692553667490015477819903545911385030864535608801696330755042771840856581522967917126325595340761175795170816075190322409494120168237094056883950882204783170513321144155982205353806901953507744825254501948542,
  510746203047183807020420729267882087560971415138120384437537706610700522982394495643242852162394815861811197103298271981841140508182045022581805036874976006051146081296431617725487254919282116472117251940246827706814804536506509740349754713898249073457287452751680107388833049076134785149469059696244845595156717778787886714839658086760357777242549266581394959133707866792381465157514669646344831610854414805009033096587877808235971912666234,
  594471603674320129727318080167262054427684890929934059966058376449420912207269008306322497352985565395436151519422380659824589864707230831393252479486264521949761206410518290359596652878888001152562879108962501600675392395457810111584860628017247131524490430652037700547166160895445309980366602647227374243852839510531083207602548553422585864311449551386727268199631975555689434689356012260506100806192437983813017013364,
  4787277837072839641263683721529267751967358978883985553789806429857384376587984775147250861276131315962244442283164813181977449806165410554875171679936997350112175267118276035738205045440653973218359,
  81366564471608157187187166276746085091432848794255026859881732911509709134092632231354045952549768858235363972821729558505381467212263258684462053838495879815550359351311494699585806753639208752823678486186226111483546745036319969715324528424348902834862132945934986545117491472383765259838595020570827746585912316655228222781173414810578301780444175911202981915731645235142571592810,
  250730084780455582023775981759987691898794392658400498324934316641013010387708882236781724356179740405454940881422303889961909965405863241067595563684353049115240278866565489875416555096355746598510615974059977068742157521713774845344768231547399085484459783682285954091930123499124652091734329060649343480675644966958220257421127773989256559546639457,
  2892286191040961168114329261585206823993287273132959176795362922334342073449608203295189065443627628292451537715001767236239023353944752181326389221646287569383573947493649403555463306134305354566715652883356066514513300528511123136648423764548146954920478134148853837560970907088183038237093835199658174575427712884242228967378011,
  175590467684463632448563329410012524087691858606996434069446516792066797524559366755341598360889949572816103139563048747857833933685974173996940363509509752133138526245531196761731971118871966715241601653936601216717745403864739414845378124411983958167714800731588536989619303743607660818802545818872323156,
  7730400462901255368822729006320427326490105766180016342133057604348132251649768728714040664539821716536469947808822290536194075162907612011127078499219254616739193248991522175161799794785750518463170460505707381136458029968801586991425951541792260761634183601053289968797738880077,
  661499813136464057862106159472590098552805633221812575902890230593124550789494249859663393943050185954099678081328802190370,
  140078033988561729447001704074097866683928646304953793627899717394713687279285291297870379047750489116,
  29662677513576977228574630311803605596603175299293638112210721373753410209207318,
  210721002759087215394213027013251010758983026600798428830189513746,
  198152649852128857567971537928
]
def atlas24Chunk_38 : List Nat := [
  596543800852168810006975498242670895447419402051339687015902176541537333287074578959786537642356598560614536031828443189583371287804291893264816839120832629607067061031135663100580140999517164475409132667619274918344112900656500617643764759823458042590255755534994432967028129464385997752688549230051616306090616164446404072074820704278220558223885368716724987068170577875620911522401206910694867563370157488738496853432385405618989734257135392826882458078807184013262851218192999690720750421351081813735246799522822169038442145280852141503853302236305100045320788205318441794840849314438485013952822018470617141704089087707597015878832,
  392979001885220402019107502796506705031504903474573108380702352445394114606112101108122077144791866154864064725261026191406211647226832596571043624510084757048354144491838259725364129050391089905765705150189710456985975214445711415338746114663019403507423595414052546352356801003966229633145321823307744831371562880296405248447129217789445084577023110564471265859735899623464926580162137757742634181232269556880034179129818809615502480890400308677612810073275250545960904792547783790060952846768829112517047257841826010340771910202474971008150,
  7040819401438359353724607176118055511117265688302970060158906262009526349242267141545898602693823446823224819834200317078069421031355295979870184979632047895933150443107382230238908271804115303385442496278335882532780945728226907269713001692435035294120815921611823129603950389787658806183257465976799475975566988349101520379598378139156842586154529032953612683945513517330558102241700948788119710854898697565914824693037197998340521169252786348004314397006180423423125116035,
  696754090802857188330657733551156328934795263187668451257515887204974798695421449892015410183895183513387657337734357804083463538440599423118742079816987863059589172781685990916242145578307394348955557489404324744678752860076321103824979777814504681085945399716197442957447775286831229812477452557165561951587457731655918095213744155867219715801729916661588504437267463670345584234073225561471037426086413493926360509146266251176436590408318363993654168499927993189047231338060869043378772515982702215103302801700713235739414913795306437089597530010381546849469132770262988362691663664201689187144474905892289578693301952060029951043732414064929800998416067015234102908399829360952424590127386198910804937074296285582071080813885631588894130007241766173515331705027620363128340912282943237736631447161846642427583973572925030665446,
  2147039307762441319174316513243389732238199718219153914004261868496953145821470458079470208846835903050943591363975909860855490550096149172452934041550202408688501740951060664495539958466277421856073402865594170872128310397247510272958909869239905324699934684781260699876845142661706470960091568880423973861808923833572033720655993727526823385733825652037302192896112848276166830978198828679391466651263460371402853096021711574995466231702067726884752814756683687705641022047223459239026836000464885372964329307842857518831971290321108691475300288020275062251724131617369763830537197147849620567537942009649139537086983510090814650013097791566201527921819782761630125341148340675314398671956894052245820723204102156383186932022950260567774058714167978799710134896807250766914975390094510353344031965,
  117984153765929840710835012264043156397642171696768793048124774120467988046050798348961927909635848309715741023532193551275289002678169843069122522049606039507576753571647245159573975895721638185171717885492096494795263682376059274944351540674573385699667566311259772780462741527737660836529308541102260216509566873287042654549116403139501184293795694973263147488627884113506244645767749957003737699069822491407652449408366861721318852905860579387988050365408849070815043054939348678230556573322663473730932937462644008297497166964726344664401115494267172424239205573614037646943834062714400695057028869307085657176347691565387749175660567786608158651073372198948965347886590936798458018387231333502262419164356,
  6494399953382649479470541811241551037455095596594362899239495731253111084677119135249765869244154680538491683890538691080869414515408260664942632556942182158183220669089874408110918636413966899249140851777130690534134196121227649154686843168702405872553309062385763015052223590503537609762282876385643499597816972513139737052718196646333906406269582714734733137307859988671394181708202451579435538575143875377523582097216233205275125297614896329118293353966449233473420764862469705194865061510107329286747143018706234496828149371968937968619953016433371302058520955431482395752076532923554885312815009881782637907947807324859478719162534313587979554972871462515109332198100155,
  772621725179887599437273075918228875946162242393660071145173220696615627549498101968868499929060710245645959471504128328269106536272573354042580240700578735891371400273685892517638877848277989751098977726870764990991695629704230284570698712522282227498816114581305199305063601272662827398608059558010291521676654939224,
  389262992905747915898446332431541272771768087363162906551773724387891248482865766667498713584382386791145796722327509092922078494879840876596755357420961887577546274206065907989533150228421635374092243722174239736565481514486331362601474651841598794268965593596958099265927659671941664845290892707518980043618528770695620047811455144321688600588169842647397354112868623095106059152497099685745525922448642102337236925504355611723436883358169126917737270274395558472825673779077345169169328326089685675610113553763382448836838426981906086718927132893950131621394690940540425259383969,
  15175772698418167696677275822386389093113036008996871789366178247660605963457848315376229167152018758090492633422117330679355184832208580693640199395497170995219738189415950055850605059584165104829302124112018073456428868907956509101387455139561658025546338790442871191915198417997,
  469312005455618488711219069798139416607663962005056733382185129300329608640647078885557978184156122000346612655841991698103985254698803440023814296060621945893008381687811080376252515231982910043442150967796118762378949132252541116912198236116279577728070,
  437288399534906866014262710662506984312991098520284415882655783251043141532976403338167162348409271450299230093546587987034723021073977132986437735141849416284546867298193840326618161893595174597264312680899377104412953014464216783071020798989380,
  287463166274210299370908574888412572265750675773341357627235178197054208619168148472873139067552718029896541660230834605804765846150628400876087031113008217290554456984719639352590998288105725445341131626301294903431264069910238993019337093381463519736919350343215237036714759895968601334153917673307314356496319149783857917573581106973084880016942965509316578074747506413983087297195046724017435250154285604241904905257110742069970391412325062900836303998,
  2807312776209376809575736412050288057624574218148412434752509281020896002221485964268708087153168333221606540160098708961082086211304032765850562833395455078131230155564057946655150414086122841779433067762667740502602056328497089343240633908101708814333016808575501583642369796505408931455041329946543049184383750533407193292682015883448625195024006925182139647451807065712822045579344931829926010310774368418305638700623580037394920101645434,
  594471603674320129727317976778137549994534219873969292784124697034545121535766316786014287543602400906954761222142626626394249477116524321965105649628122259912679112008916969486328176677756031810584560832206819410763762083644720331867531459356754606042842114503662084786862319247970888381022245413468596637881005945743990272505921269453904300140129335367386133317343228983794852412610857405174929788568170774407195677812,
  45795524493996758677519735264408804233453267622825066230119367384313167223488518160311299958344389453067009436097012116301029068134176223305558054983242199319633855994309171043045161115363656932333703566884721741624268456292369762620970113142250776589552959630218928800191021782170625574186176364052665224248938304237973835714116272427494349868155232225210961091671205589658277843312442436416711790,
  3700478923131846432983449400607721856180149398280515892849179176233659606198816737565424606026593331652640741942458476974979821106033937397245310852196883376538913033319055528201825034938361655208765231836933839005356251572803665782849762690659551682060158109095166323972628231529994296955849053586321562329685957580878479936828614250558452351554841120293005189161129983569093788634218,
  250730084948217436315471111838485612676636397985978899280777493551975527652384279164841145896906968101195942423828222494512282028041309077577836806270166147400759124068583280637356145477699910731208072026713446432236322493764631010031968092837569051955103950604612308514372087468836813991357633110305632167505926897711220649942586652604287516872524897,
  53094160669227471304624573831841891078905726204652716212952836018351271331321775506725814677118305128057304357194426801582447437766888644757982584404236700782823385164243301723837281335943885054361492630335077696876977077394652723601342789922440125414227542901539883879876290403199175842912117706181357700064410418752049815979099,
  15087343540611844797244907338740329016862021964527630410826104287303633706241359185809084537408023408994919325641582721026014043512127785573155154322624897358743092742088706299802386346643081632993492880923553566504419177135391433131401355847181574818936718482279540793722987251093239227607390048902712404,
  141908198948676218714727105534079467816431745748193965488709743434015855201304067950587716560926518935972674768030285805565888646192591099866992333220596086262240038545817213767390762952118128615011129080230003476712285400788689101634512298819130851789447718190207697091318664269,
  661499812693858874330571559186918089336747423032446152663787495857563256906191969074552177810980844247216249612596708117538,
  4787277833869703459489798284942404884159610121955803374652401296734317794908582122380724495007022072041126887527076042905528236858129935730118586373795739692786320729404611943966724868396832257981495,
  73729099497057575287579630644248714083660029028860009204172350787684717745850715786330856459230380446635250070523356328495785478101781726613926134454935119586534624302,
  71277508659263827066191185184049626477022544154108890127,
  2615090471057977109624838622216
]
def atlas24Chunk_39 : List Nat := [
  596543800852168810006975498099707483701215597170506214015565087921138348922133222674291088275348148609725451214755521801212476910745524628832023666886735478386577835704273086790113739791259571985156802252001003346187482278446248232860977243081164307055286964501866514280155958221426074728559982813256282120036444574394028295889431726086032480899995277085373804735950537059996762334256925519806970127068346083296135615445169861514171150166075920841303511250261107193169265663609660285680173727061726356654560664171322028275261967787329367455430473224591549537420626497234703739950889237403059638702433313252837436900880716960850111368368,
  71496320178887945944346603294989151541661074739324731254368778617787673267171569138729144596312928921775398528029241011593093608683886021607929208725982810296540914614521088556562884929527266439218593731269796410745756385377557112861681724343046798867822781778417821481552573707745725544505470113131694098562396032191080052214957124082659208354073716111992643485208867195014504168012702832091297921262767160109975810061121293696662305526403406990967963347401149078297162917247828174106265280448371338705566246000235620439129719980301450480790,
  40465483178565730094868310059376770195447949326575147961288618279561258018305020482949217435669747166273881844041174226409043512673709465966026318712855610683003223876733638258988637432627998855611464038425553462779107620334517408931437577147123843256654053090463319271428746113509325289900901634726208201682789657555848336145403357681266181786037175642792339508646979885353145852503926996253753252337646004782849397355260854987858680173218483293521429547635555765849218,
  23401144155381873797687033235102999366489211498931671533111784123106046264556403362701595953209322251281237325048329764993963790467127647995509943520489640662516335051896671075768042035365327883266810847426436313916867970268591239704240762688110614235267970735258935966242826218932168145533146313470263159717965357556360824148397411679682234147589555656297088412633908854555214662637569247725812959346834729181972497446004,
  125884258629812434521305395245176445099716782001750038478497954405651174098577220152591285176716125849594857689509317785236341212235555184527682268614414130900219001886430979806235880721343309131649654139802417662065132117959524428496610709136112574840070876146239609938517935187132526440534382232783536372264410521597738709571337468314004927057830977276152695203183525849294916823552998087887686766,
  336351294121503308054626414594145015311928699508097223894532612180421380917969537941605623608240897550698788379818287630254780231578028098755046207806686882637855230581455036314257781493861691009857919944380403089350074168395176448023292290168086678013488428382194821845050875425170407720572662506772584269156903535346688534582087920531300865861802282207695971,
  890772201886333839211488274169025950175945470768639204903979132678088195559936290495633107807104933035497047044946671526981681059701342642012205630619843057335270636847648716838668928268530233338135145336033644761120142965525066826001448948301798478771555327963686121520250287033686618797151988351686702981223020705051352994074836628573,
  772621725179887599437273075918228875946162242393660071145173220696615162911529404941534292145005918205962649620474028003579099920565032665036449097376270090162740541664896966864299222783562447696156897495234764837352773288064375715514689574776309078225860748802198640600048348105047196684058624648324529338744695688280,
  41628085931667027189800114296809868861550181581699574356486841106300302397853703919964909675935170127616564193124884189759256648025324644096195454672854006223615434696050311196490842841005940120637163375571827332720829260598551377519587238077050614043483882579775786877007127704871183680450138750779381997181931399699823245643746430783203594462619075117225676079441782743784560410314416968534143845150923932245088083238035930981010976549478461048668528517303349961221043885979421179416586721771551999171776692989109370231662408769990546744481215258988630105203963572203098670687587489,
  358441980613592808785390779926642003791360454789088528440717537249924417739840923511988857086167244189976776281616381260634891411534432908041351794147737347634974184131479117107591221457059656930832252263490065552344094499297787752667903224935759437933360136406097953040131113651322210120642757255837819412253760937004754104500255938494847791178235593417572136885579963502789732077250183231560837897441779829397857608062488521481189219177126491681527726548733595627211640847721167806847427805887601598342350793842842195949840584269289435934330719599332505,
  1804435539879595432643846702635111724434285528656178180032185682128566196011514492517924040043297716261632376419366511192153254699229336815683078393438393091968109614641438998712192419696833494939929658282499534938868178805257445484884927867283330573469379172188516533511706338313603411269561634177199031835417374950569855593241886424251231244562467399252637417501354478483054058778699305686717658336920212140902730106969594826534525882779957810261523416696909886127986369002855180614642849287270421677585793899662,
  11390020935272231006622342782704039639255995732410409277456108018187547903921801131944077341843582990573713309626871265335276379382385802103295463507288686549576459114273259441155977608516467598722374248453347617873631095611822642673033216098711945311869623689432734267522185678545260563617330496473066381739075983776515598067755143476942209489805806887241073641696538030393899181905643043869689199404178792718638480832325717308472626414549480267783381365370488354578900270726688803974,
  2411930750522955065659779909812019479003426392470309016781366960976198793548644809899081296349935958854450211668449989353098736104043876823595719566512394008995839840822823215335801888616882565112501695521205248346718795698742010501657872329807544358241312039622346336191385804551154143250939595845357592774331731276716660202152076898550004429297094227852536578951309783197344559613042998110324536736745642181255824899324861931300714386456511131813020966269750400,
  9097048988495220530682679526300407760667278607892498999795942570039115375319094034020144862379030006310863510135985862882280518843033203045701188449247161319195437307872244918448836682854423530214227881112124972968039980812217405103071577975783097648820440496161266629649244277337888463477685801639071306111936692385022476804893689105904138651650393669719814483613176360682780700186184334913965972812977510617517734559797045442533606315129,
  594471603674320129727317990752884427408104292345276873093002526171348913924463438959283975724907203083164792132454018063755075609004756095163319418864110278939635809556572124717771749052444182997181938429930479519425752095921490255547584332721990393710979250056076703113804055003449931260688033042885843794591989458121076533176114377815438103434236380787318476862833273982832623928015779157391001896056941177765718133876,
  4787277833869703459489798285667005669756322335374010133952753638032107399032435828935550077966927229269029816108288751568250639390605055063596671657605443376883652903041328629126670646280481344322615,
  1568391183797158615389844949281242240040948712487736903077098745845605827274522949652473504794175898393802719196733039722443146784595062261390407743726331776529545818599483554218682656277855285,
  336459004021881609471028736318048307934877344956162995519313811481656682363422429982198157409667404449813779485112333308212932760519028496312685166736412209138932761946442008245698019736368028552777902935667077023506295528325474169598906551091554246169153477701825149409728761432561627050441714967961080227425340968763701046649695892094738745003104,
  1195342505944131550673961023443705310986670133505210415533338735003604786457879038862213549601377796602482661852577969156504897031206435697821112174389800125391520217736670687054271569849036838761279421354537394424444231581913403958951282145730697229823676955225102452497299616108066216261997114680918598775238258550950550636387634268,
  150902574610321657163677640097768886260800859252981836534554147018161856134099364020619517188299568272636554204459526927947647875080448420064546874554690749989455422639378337862379234813118120137045452529468832210496575386249277917241041323677800713898264033498106199933998708932274901595536793128711486548,
  7730400462901255368822729006320427326490105766180016342133057604348132251649768728714040664539821716536469947808822290536194075162907612011127078499219254616739193248991522175161799794785750518463170460505707381136458029968801586991425951541792260761634183601053289968797696920653,
  661499812693858874330571559028387785347175726727501543662689093837656939769067769223206652559403225019949743262453679000610,
  263183197161301291132740572522430088287209680196898139508221580019054387297154876466033615503414058749010392629476050268258659584119187901297273726771102563859670605765618116554408920836126914176355383,
  14751938781631905266039719239291640699346483913982599019815046368307008436192285354778899366593409519109386184626860904933046494004732490193063000262631899823639385134,
  3066394168986694645634459841141521039520492582244310031,
  198317106276431044883117009928
]
def atlas24Chunk_40 : List Nat := [
  9316573201988307518768937738969389130672787844905350030408952334297499863018071714326784740106551979212803876054197861860859571000924580854536137415385584412507791986862581199854224967304775457033640551503057680387747033597268897941150941346605657380853009542927034529220342701046725055671669788068706061532112326364227609530072306258212843306423199377387577009259196575178494310395057645871135315669333684059780984141835875248532846452828741821223377690775653475843384159186607950141137594134863423827533146413802283358006241710018432787627890057978227661231926185871304306422327117039248914303711655729034568336731668543092583042223,
  85702951931756028706415939320270265248681271918003754444743094606396832993067385779174229541370936050015435058623989450104897783396888503265925354896394236905338858130741448903863809358085910286404978919640725744068935087671787994110074578098534133307549615766431509843699804363224316552371672770592181657379960967555328841246209641859824479090072774281831049759878984144995103939456930509982746189777296996651531480394086715387710964545914172707915537452237235673768587609659252700046406406309803441140517099081848024124777535236100463841452834130604728909259336557681148613855157515856646018315752294764493069822137251281924883364911719706197875682066558290047537441235434415784577719917103074630194237226629844837380439117939972495127255462399123932557776652529214487532246937154362616993434547255063859562298600030829545846141059523098143502499568464186253868673213385528881947876107246890850904612895849482085438302812776631035130527589035260511191928160249229990224082388915028805442610150183882001633079267329899907037608234180723423462028206758492624569180543066556980181824918523182,
  40465483178565730094868310059631971950295272781226981029483036363160763394442709084666272996237020422030118675937088733813952875584460491049207487936730291218664792267681476437580326822674638016437403123104179315903305694721172462079808596360319061207749149527623709721086397400926060425123079849209042075804682249240049649185058343906183406990551040617387560876378414024610538960935794107258865672239065534789093591189446322988122061788071333679476403423240757547371650,
  11689593880283148465776124216678641411188570642294241454357872200636744614620192867872211633834375501232641726148336439600153718208017228861884568870394013370015501994037261591882418854036523012977287625234572700906919217538935845083743311525997370906717794762572758731902461892369055173986925344402845819031191406891450272812005121496474540569082251314005528010109587133276276088069792048838234326427229240503379820603282626682247496728359415647190604593234167363189095087177374363252930597667673760531649019181253096938599608049943666692352925223536195390287918966180540254010997715222872761954142384179078825567018168156862424887479975781872507052363222066978378685563937588114139522937935276307033680872533928332567279145746389645363177511153208344960996766972417658824108482199192701651648546485840481077679569685829250602703754628328,
  524179518847414851047937610848934720279186757395900295057814533648037824062734055293452425352356636109922131631336037276848914799348741012530067855396139578067642192729671210166954069238773712341411401395393454766317740378329190702281527740900133037268126102416027068793117215062856186902392380562655748661508211857844116281434925645041053504339081618505814876364770255939047015814142883058738177688462239685639474750980682516275106909369468255169354955700627568797908199488057632198842562319668703252321390722876205444564986131001125282687333448011572925327170059841978481270724104623205882591273830779979298152871567728721773519906533475795361045174949159016682180853199039488776297021939472916658359071472986267431719455030026265817098574100277306564593793649514630283018998449378551450832092,
  23121286699499423696990607812465883449336871925484951771068730743061916281652748227712168689906233416721285679970002509076452047655641780777026123733508266683824391265601417287298607511570172554061706682955963188048064335650615061884050759217143499822166636374281725069046160196518374797329590529366991304028298859128118749829800397174975841088212525746662499,
  890772201886333839211488274169025950175945470768639204903979132678088195559936290495022269972608562527330937799517861818486624772616970101973157620928192212223258592197640604479569019572645478105286213927764724874218196438930423126056369571570564651299184759864497894753250227538581755257121732979209055990575135778569081661449671046237,
  772621725696843725367359422139763569721282886413436225605458024046502059889817621941877436629745482298468428428649560755327613899739947021775820617109845139083228464610742334950874709393917021684743694069061879709127123589596428246880901695815994258350678661154443915487651503404867584097486391618494620046870576125016,
  95034910377379862279894124135387130120827967240539946380560553262642383405227039009326855261996725595626692568700421546083686506107221928762775801897966446356272680945886919129997655560670396134219916283999410205916727728462018054924996434086906387187406932831929764870899015953594086994404020631268764046793936503166272536728110904579682876206704493098924851474455806886176760402029452215259640630169023001901214413208547930735091493367456631666471557849654310797065061753607422578028519522376172833179259340624740441985701569836099949471019202222061720730866173411105659964576,
  779997379482579447005299677968833540466763220723670674648648086301445505381847530396741218209518990713578388792325860009514497288984223447317473974239242648527203063785328123586802639005812063583463818160985519565335614946325806029237950494523655602635523464766008757549533418573,
  165170869798440050558338070076447443623143787288448927979844608327886956104240123483778856867375736795588839061220609813410913422456860217763534781546431764345631045705692281512989182471804053478173852382356251545940115124511675630689289193819997151924882503,
  11390020935272231006622342782704039639255995732410409277456108018187547903921391321362424233150378317628487401534787102900980064589999472521052429044773227586500400217782673532021969908887314381690492479008763530360986829641089866776453613313845930743804868470783244462539425933326490969061685347235713749574617149840833567475397649027029248477110257949489877830031617962881215697549756640854165775906338721511987996509133114433291722548953699303112070744710776755925241865135361887366,
  99380682790724702079237080399838258529021019453938635316082376759933249415629607229371128101019247840502767510538313878565234645192204793839611429991544731605948010934920379908068192091011607499141686583899066127941923686449148904512,
  124693897228316359135844904614280536507770377439885242232864645199250650833470522470269248703707344564603153147822265943576456541439353390625134917997414188154448124660687269132006860264805539624380192598521188036658791542223445908161798430569676479902501791878168831702454448344254304332228353199969837984403700064584126645824787260737102336336640601963184737474270409809900823710394495457391885671250430957865871658201928366082368013433,
  21044678161093067499598976571171875887984365905929975569632811594665190080458601122059854125814697189278407721382157433468919000035747685443631373128889383113928784597742642759338064743484948833633876763317351482,
  4787277833869703459489798285365088675770599027194100900072320581874015708966975549468832554243845095332794541735717399323243818508244085196679205228521705296813314572631037005021680305687403149044791,
  18253348625212283389342649504691915615648174346938629646092826573169553839150039736888487315867090630731498878963371019160143250260201206357078081403272467587562775991987979937041015650849412149,
  305940046242616196342512190312072724428520038507994044491102457779263589273876702037785549907912215794438245220360660666721329924327631383067767123223915840358264247912341406817784528381275932479094627640387215528438826109030628115157243568460013890854518426257879994020448202181605091065928068502389504904560504464802200891102814925150858864776288,
  1195342505944131550673961023443705310986670133505210415533338735003604786457879038862213549601377796602482661852577969156504897031206435697821112174389800125391520217736670687054271569849036838761279421354537394424444231581913403958951282145730697229823676955225102452444759169883485343983815170144324833533708961272740709608504446044,
  2744903773421625194001760740078181192278644880436773070206363996868866407971472731019045053536011653234964091598857361756278632245021190386756388953343696726103427041364195808234337967070947957764945157924273412099855736857089735175987790892471733789806885653719033533283714798893685899136677748628524116,
  34645556383954154959650172251279100047863949119646762492551588136345251544726604930575562061155654334724483473777243461278166577991642621882088473862741560701739783808822224899126357192616171637052748790116318200367060386476764226984083169039412821399483333110797482980281420,
  1791133284494978523194420062704187770223518488874582625460824869222470301710980664838273760353575399182913315356297282708170784108351963212108901387922885210939501349699436099922798043121147795590547741413909718636732663639244989103383873123624592453,
  5841421076983242612434363940876968620305095163508820764091131382168452308002378992229225191611528802422275402587625459815902043317344430491648875847966111496260844022104501008551994196022911849526,
  3321838962425986576948677085537584943115341188468854639763832310830084045142389261387146807414153811327372069349973470368803420075392084968794492274094983628536396726162479,
  748631388912767247469350547153691660039182759336974,
  1997168328664250196029702334253632522
]
def atlas24Chunk_41 : List Nat := [
  145640576379924025880609252465748897387992089152955618656143820293246667217317681316965597723473669094011591617956154326735753258060227512057861810330377556465032852431418575746052508376829724874767055621141175899580496061704567772500885234994553925458155188726162210201375572967726441541691420693696198606236368818446309313087366938439394098888413638558199544395965410970415770014576006126101233405234129087054822509155788042659126874726928722923811044373777262160185351642145358136481432876858416247225897789818104492042112493888169026177661076948581407870332921976571010025045662259741078120087265754950275954352898758152027327663,
  5108294006094695848608967024007458365188305907442115356712259667946372773142154139686391223951264178141009244306929629630124160207918866639836220941769017733732482039930386079850119150985783816791560419013301905262528495549968525590145068138635498373545731206424262467532391326455911720427483229035986762531212443368727279630757950969985665349063055381725508134329504184939992918142691353818987545779590506993169494999536801930717829081086117705481751604733112475989097298080411589828594318937560341054683540237051901480195551640716973351238590450913471795563842392926451433909331309071272029791410918132859357427381311636988615059211474261249755351311832807660041675190488710507308727740370945391066183005800181984781027837031447826109033254509266996440716658387446577124505830998461324943130439887768862418446434497634220295441936938048421709636319968523472528973644787320737658457751606923467507695061927728647348399817245709380126157169983436959375424732499971754200976872552957379612285681077934576704048979943740551171132890417650647708562834636805338678184954447295590533434668,
  911025081802289549571348982828203933959854548445060951130780292713063658222638236238249557349790304412738828937266470900624407562562779171653897492408046286927958709482521287048438739998289595387271746219466968744578869235932078824502908015686696504848444238596928948975759866273467725466542740801753928767307261665935457431784749250975969554785584561750564129796893171220168317927587562608509165065502756448910952523016487624918152494405416800635028348561267346091965367427,
  8647931052153423016452071873741977164449779081166606804668551977168585512373370630259960078014043664703843719030130923472222499393799309654346223401811183431677111885998932776620237076414256484966238954480998559661907719836673432561278218201125081100261911954686850228422117786553384657588891272069679316626892303040199810829325613688585460417940785514601339062789240633104484854249603447798430323546477434742994198074484,
  22902651839671995966802901691439382614507382158360166143244802149497786460934917135293428843896610088570722033405117462756241974630914761330103860354712394757367012464925920493146535863478678070613825449272988624013549499137648070801354766108071272598834508407146643401218992937425395647733123554769013053372950373451887630900039794506085741876875967574406610410116423239019171163872386324394693742,
  449852013194358597773332273430429477728104961257881068593457757210406732154182216585094901563654287853123596683984050021895726388660508838395943618783402317046911564325281649504430615118602681320046866893566806565636755929271554807494192492952199431471317316080710252079221956461594479606963776291844534219094849612763552256383906105995111295964740786008904803,
  4896122904347162831560544236928113994241623298142089683398262932603249085115163622044530358982714680707620941371455279834986282103661904615125063468356393771402610485114172101442813051287981118424538968098096210192970920698639945083142621337195669821193429216655798950407405515532688732919632828566462214183869934770498145331664867501149,
  6186726470706719915641433232296157808188221381002004423376936265770330646322799356237563346127913605770388653915756845762024768980143337303466592585614023486850056679133678609845690177782725299574662260026786196534483081133319528796607316769571155558657963581469472556394988359772442450911948640390596439795361668741167687650324388876109477443238860017435048774061372950014559084191912961056236459730323688681668850013130308124699138199286145694535506288512212786967670486891200027538516958791174377208253068271111691889890419951453718775601244681025864129745081924150226672473071207130325249139527312389609355453642615178241230507183,
  1594421218941943463520036177639593053273162085839515265236065175092802553785818180270074730841630256296533183374653477244608833515027828230540309943996259891517629539148045959125127783335615018492281830286025685960972212283336013261215640173943188661325683071373140374593239694016273059206311496529997742258661493844769259715835720271141636508009143675483739562446309880197554418288628120312813674178349638047121061149130495899583615778653031071863940665366409285031784283506730574488074204641060716605423205559009330006113468257328627368344189115359687860510103148408243159906593541282,
  4913189711242697559673351956315414673223911706263923252119379805979673665743546557125399345048696365511578552538072212482556639222654867208405820407498065360134209254387435862886032025618918462151794284588527709375348689761711775301686579207005666093622430540971414987086508788563940176713234514110347028631947357347621756351740176226938437483157100122267079910188856960192860191935780903514036988638571968493400240649513022991203495918152927249832816422024326585880130010271221513849218519539726838779919373153272170851220138461102410900246035584556185,
  1922301974346213329761153309893179050424991588372712379933430289614150076992090435115245478642289079189277187209903845428074005478773622550538071153984327230767988655162307005033400116161856210831010656162453827254399892091773861416029515736283073479394219079,
  62605166914824933653304242261001700763997254837225836892292539478079048510271689073278843735295994710621314831824484677017609312959814921758262448253701626805373314518316726590003722674518747163280233201592270628549693010233731427511027396331078573358738483036883695021556507074370054597765945531822514673990921927002769480346528696956530028581256249257913739306037474992184865574146695709487756121505466233364780001311130167356491276299991970589300096931313958693365208462576215657606,
  1553560478608442231569109674890245938482697864233640760407806150728350413514626617644018644839342586591842713989731964821714765371454175976866879659741653569623974644771317962153201808693068966320033288310233977662717337260374625344,
  124693897311748227458297781594896724363963206301024247696548984202242226488966128758079716412926286737160381428295380495434779558989290370287222845189836532397010034747807131103760278723663169317021474767587441299136746885025852661800930303887323956269652856207601921171350904704159787229533492946540068093860641435332416585223658162542267408079958825510736257865515824061406100238900705484322220621848961403715397360301074579997230111865,
  24000694640316758360552994869842145241719233946512275047841240421591396715658280758409406456737178230891395678046094201579503954950437218525316282974209382449837611380902267058879686633018352725606634361614640186,
  4787277837072839641263683721529267751967358978883985553790186665358870865334602639194749908936989895677949991372982212398180541970213234545365345925441688064926996971270885896836583839896058623910967,
  22815789242834478342163750721063263663064427423639880954942727372232592488624979682027050278449468982376009889321816947861916898416517410672926967558140436819791943996303873892711080646653529141,
  305940046242616196342512190312072724428520238085018195200727271705624687492729656990507324616671813125988993949553788254057250664118447204965509886381197070439201747979457824158296688082904090815119708008854990216017571588465123260410632120739355619724648287715973041050402389013369689462802745262410216253918058406077630967603843290240184905389152,
  1195342505944131550673961102113367999546075797056811735499031398012649711274315329426791824863824602864119766412586661304164198187006563842916354071861960794148177320815456455156670826541073994607621610468822400092017343800115055715012999431395633126303021675279505814158927800537192766036121356803268266276209972644266073088979915868,
  52409414663264470293860894987605310846659393731103261485673013519436357778136669460404332403224620920078745532066469273837400046679207391761711780351018,
  173155929758408526321744402194816577566330431968188165635022484073025100486524528101190361422703575246697534828491314751073427871317219393108286270204666659579166109062025924361547723576182300600450418029572643845470124622100721955585130563500415863824155874212300536986733644,
  1791133285693414049404055963882509735178448024436640267750859244898556550331236548694787300751068196444378661519213902894735368197886905448751441472279291732537540338672532051865969221756048243479882112935219070256927646813839979000967487491800978501,
  6424130288833161688636804368798009827579209328300095263686929562168189856971080053817307429418020928570804539289526755615592662050774023458659311516615592109768831161436535301689066918721028641846,
  60423941249564283969698690004138650863442070608942569583101599303812534457269223940061167368270535335302340926976540089027273140029858967804626738383047161030419705099311,
  1037224263698791431178559856874822608926034956,
  1997169437858525395730428643835401226
]
def atlas24Chunk_42 : List Nat := [
  75306678257587827670990229315842138327403468404233700081858745342419561708329743742150853495192057745613673216011763529545688916298264245388821296466247104487451506815131340137247868337462746839416074673492495870208648326356139382508265622099068023869586696802902817456438353667622932312308223079756342684428940866873731471960783384142564842461586912742632776892203760114238983649092002803022893097985181373316695163227633561155666027546869448533715248566053010096879987935249402088181698316862778015864825825584476607598954708599888728303081161352686100678720656571143976249379746692249366019227954287402889252418315744026848352984999687987360992064185479206504831129315992852649965166585879701268040561584157737900261231894786256958153448053174786000246255621016724342831526200016167782595833888839627875859028379969165247178311277189651524148102709518304259568619862530222297381473118544126211920274059250299006046923096491309628072640812552896299005329663240947799002219811309432223370444008451286564667991050041273768020785681719022680569349933034918550787929921735704219101551050743481917734311006522976766432754509786770980824447689003325110884994167745328727412627614690181779534525522828112682271551756448470862401191850288509132262940347738,
  1609641991721862766670268356021184269566332210539549164152342692914586274081232176959554946052027988975535019604981506504720256122879446683891361464205995893226020810248302424966662161663916967315963929601358612955953537915224060873767351662609342245983532305273908836079460824906318363675738165945146939317272940399120564359809103880484036756244529787137942017882366987230322487483273611506572554782898489938303447292016153351119011917255112543034868726246585994872603268515386932802430028972558950558610400333376636307055593667594408989135338647,
  7193357121219403812732647316810993873346125666938821510662099429426372552717569101651418552125579344470969787455930630974764588732950738227143318389884481617763637444909772275815413811813972369832500502329352084490564828595002759766932644142386887020083474081476115566189620009765460367287843278403291667654515558460747434605854681428982672649370896089018239844956340674027021548448869980596639015913684869078822258417152493975002397124925480733828748701773788636217555138201884910200593193554842807033203254646844937315349849408166587488208886013589188207739588884411137787098670248290363891235852382354215632562737556783204663479865454966176572854771763269374379278508380568626660899705867897660903788804967397968952871739371977029311353034386755778672624766722755802089226630514552787926919345162556995085252328029193916864455864535260499731368989728305986739889114023115027968700319745294126085373443282906872879343340859988777735485027267526003975,
  9973578500710462469583234562712556343548259522811094808135310836472169183513951688914813053894231671980514388154535723628759299018923956110994158084348258048944043305139888003811221884665939219258886733105077246928056248717553894655402609556127104249352124492421276485445617920256741757237796206509426212481241495159566274663202927581409777269583815631118634700732790924411513493827156077094392996697033452659244960919775630454,
  10231996549512056812090877007007005611078681398006667112438003616150454570641375737939903344599163116140437287829736816612611058002086653486763248723818005233382335952103951831785043966837315029123482057839721554451322580755700705834260993053333617822506639030169478757283454165246304121620758665848329916294790221903234520537395462001329717261748571600946223795125396355581488939714601997420,
  70574244774239539348947817980159812309628356708514895483699951125441352252087711039713445071919110268360433441999275670438187516564648633072934891446632429173694006676576634532838132112527496337703793609377753894263966521612632096596586372433299230615465157740191609137221777095223889255838036937927069007064095543074916399647625661263261069103793607387692679998565,
  11538835261820307752974658426795264226529216137459291712307520254337529697741174996891923454485173806687107657268002237553090475418489482862651135349954667841658558306421662031178422524027286047313991809688707003074783354459268895381135727896301359691012791616365900488816127130461404359177570389633835489270094947464881499216664362597957510202964682102637216282473780926843736815752033001199141179196427471592896259667922288141059285595993576885406096393642570444780927486441368416285757628949067177112681728051001719354553888952161160402206955669551017790443519137479024769524618549385944415464330176517767792072186200037547411743030992488908126717861673305271,
  145640576379924025880609252490548523965429187640673628047987376239284827593119348443288053373608981497608829539888184370670566054223953105875998064118903021910802792924055164337423656452760284753287267165387575121914654411293830764259487962251963984187619657178391792247188186186220672258319527829833140941976930676356295739945917248182378920143759081920178614847877050279299759610760625432660235466992212463427786449381066115623044250109467252054820472465293802180393666752979568357177149074031327692424279621907170446924773874357514932876066030067219721063680524373154150332935730672940361787509703203483652442412057988427817702575,
  1594421218941943463520036177498816597501295549068394859066135985816285495367136853948427974204736922880311318382520691176185916272234796434280615255814495736852452929978051241889159852570175043116455629417043148260323285046420123271948431877886557008181287980931836317094969825546430289912003280845396239167712141121825349858957507392199329499082886525638402956625805466714264977230204714723307694646801571881900290745270072113852708902109152354696892368120018940686397550798889321952368578071922103338804908287043199336057518318272752057059890232197705780399230151124445668653177769122,
  4913189711242697559673351956346400455122868702503472714613681561193885950618817544700142883159961767616595669202426288815981772753451617135815774239833530907671405675925571069336769347763340714763786926522841075714570880330736220051210825278817841741161342267908064082837287845084047631554134942267976991255731744398858980812543497478561960805946364662320550383874864056608960949549871693573971295771915952232146181464594068539489640709774218547325544244678824228299649665941117961234759551733277239013391173206358775514880159272868123508691347655183513,
  1636975971886814490975798631375909689963562309848119299507551123353112543842527280257230967473187399685389573383637088042073462680240891418312058815130250981829987835286322996352985080177493894895222435410253702985291223923304486693943184582110776225385417799,
  11390020935272231006622342781770211835227779850117123897920502542552740198844941263024798771911906410276295973222666449811051525578239757316604674619449884160001578250007610583434286029539460036775811920830939126522625518421644507645114291427075070854586775876265557015236715910583656348292207733133156707132856941260767101518360520028426548659189370317438518563404597931830571496534965358340111049937222607850759485149646227275421024789197369398604422973889397963824585045563775407238,
  1553560478608442231569109675017616904559791500256648613756581199828210951512775245164313465541768756372335349364258316126714175785691213960148153023893080188025773365799470606873316452641378694817819942900643619687947191282600774720,
  167328880799375582312091375115530971147096087209036145848854429278085702227082358391414978059876989683913921131806710100728266525541439646993793625085391266115714997188103314087962496503084524252153053125999580581952276988049654414384214210657999545400594287858307526713745678152202456582168626353531949508414008735259356426865641108685257515412767544882936940243734374363272470136672948232489994805894110546204880637508561135921532024,
  1347498916795914484693515926095709930704564554882108636798317325158747908732460073809094103368739661473003922707681595766800892693490508641193009903221423538255563370199013407406885037993992972034961477916284445755,
  5591467734294920890332739670232616332219796085623013968748697876523857003478405345091538130615718800935682376542815380670994112666898671779074440073429297114216564890478890311097574156042501289227114348041418062631729333056072298761549093001132272994437384969445860944382846363020043196696712792181298844026234574852238328596538355247975155732793475585001731990900082498848055859482309211415661,
  609874519676688719516448796213090754215638720870415396239638544091609392800413116093868216550300307043816881646498251951492491841440597384379103703726411177717586514479157437788548705985386075325219753851873967316823151385225855215824716247801135116901310539386337397623320008160636248209671525269361246876707683394816993064946993446560706895771871147275251910077733696308962778852458,
  61213399645560897537956814413692684790281230276387603903531147755538942724092854240304014794356266928025377713155393894734306222989375035147425536810606235681120422293196158555144656122455094778510074431225932496417989765344501080102239249942418984849362465953238142121692149721213714740782712878490538734113241301139966667188021686433351754339424,
  217473682101155722463742254404252137721610094741491519650802477824924157455231223391533363661737421900555781257086348020073479024957425746116010056869156048129447567174867957766705618381090054484668694762676363462010716365872493267307499544433331354033274342192859961476607159456824476134957983279442855325226048316076439685744823388,
  52409414663264470293860894987605310846659393731103261485673013519436357778136669460404332403224620920078745532066469273837400046679207391761711738391594,
  34645556407135269372102548026264639526937211770382104680313696278259690831873893664937988700327339171022732297789552871824839629667901746480229849024851837707422296420306470640451593774250684019531089137738635118586617294223110819623498498046685670939985104077889354046919756,
  24040167098076576526395895682119117143587390162816822279833707396392398967529025828113937655811512059210819538181971151544612639745030556376824276415407199231485299274116281067433150060986582507767079485771753430418913338687155802678349602999012420,
  4699235390509272410039261355481754689778849894447626029132667735010309734216643640252567059401608712907922462,
  105383000152332958622646082999820313816949882140656169993252113426,
  4699235390509272410037271455289051452187790949453350722680301405983142987540444217052352568095165351953701918
]
def atlas24Chunk_43 : List Nat := [
  8680854820008517854250028878434513183094455232295637532417288187845349169616799316725665009238850059273426135913007965569431041710289540740820221751826124840384565693163908539553678229775471806115225398411935947268367293887513258647074014948662490038103447079222274745504252356613752312992205878566867723230132368264103839619242219941954004182865006660790226925824894501712277355298425977816378051363756610208675183411734601266088768233116827195959786509357638928118743572676187622093814196090696405643628040734791299270335530269114069078829040450714371424743223733327294316789709317793403597713530367404236504001776363533485,
  90433283128458332770236031405603616727193719577346789141069343656424701117419252479015521953292951712552138266047309134991967274637163331253749138976528898423761114272608048843854568311253823991101656035424353433816629915876819029738046456178894886955432799407067112262833655930493853399874633295400915894027240234814596163364137430627439229225755950858091402618299326178973468423005539985269985231696226035127781236481615044881077867910585112093690613299096566657717729105583392277035927449147219626838548222778230592368170926173420971349199836311,
  27453509003177380553999824793642058057016913013983560573307795720768264940722662013858276564090232992684471428813034604536173405830950955859763321761711116908069640328229936400601192288705805941906925783818809960375241855937652526955327220321233283763026314089165621630454671336536036431139727142713735044042636940992518889355960964819126779528969261201179495436713418322180289122731945183153217172243144037727509344011671669274987245505539871182712994341210358818337865720282359885807175936661938133784535392409135618812215455920982836553261982382636313913129825044011269708618569129944646418027623541209567988068735769718735509609446126091714671710352704954811802198263537373807164642536539082430967432886257317674039096349635474363184215885975173766867281664645613125803844517251311617053605683564680920673844430338661335253137971748156068722915113009479015297237022739251567500864438258089236743035520897748604002616240330752439484923594673414,
  18085264738153108928401395061810832891337292674093095392007020117529290453708788724555971660394319831316222147482866037235891064080768762834263695305093117440132585766236931295033207150320341612387272223263816707489398025595886982620463414482378925388446617737695316764855041765590917165792044241375943031444146605899296161527389372857267404932090685352786793304139776056572356860975508424465199431806994010083701320344984524798909197266688296481767417263461131865190583470198850446292954841878749173220459526666200677704991567140577456426011102027512664098747167454560138838699962997850533251486948853752240800014239445337696825804642794589620932764570069507817787223634909928775134069600997060115952590301581977610528883527405290817439424489324794248843081506635098374130574333090299756770308284056735009410335880445545947230119826866122914423851977964,
  22902651839671995966802901691439382614507382158360166143244802149497786460934917135244197618479261706145737646761309532108719233912226102726081090288908151688187966226037986953666602509209448158511363762151327301929654594932663503773685192019186034231703243187729357950186503598774944421579860749257083111921561393784220498104478459891214770276803647645364956268573324297198951649578155597738544238,
  1054001663547395506486586033923226368960849272312830493398479611493454373516221505452775291374296248849637637045943751355620615333295729364957689128446361278485586279009137610119940924338245531970369211804835073940240746966808059925441486299569518967410420958016015450938100110083229678990000459385601416173344737405213443656913575450930988055641669999954157205033872258899813535194360792212345641638676535738853895474130863095081941984862764565962540077836346396861401327114005838948905573038106475912573689854026953537734204946631087182899284585193714434419669517369461097707715233657306419828259041542717943101870823292061110954044396868554637700085434787556467325531805600249071134968087028018191053884612,
  792942720804644336898342900992700601025308512371149452433935450657732698027395732600648480351902301115565634245239046737391001587173791028125513346358662969015043676314146703579342617624165275650514513951000747140605734831414432224221203138609813520140514923577548262527184692873683616449371813134609986172592223426216082583826675186297166018796569711654398717323302806370589485116755523827263099105908623285038497553038172098557442609827499967616660457198378340246822121157419320250827465277474386246567813965595842304295352222313540933222619035476767479928025320468503771758753461334062172405553102103735793578830538637781428945434380061636252117758575608493880691920058,
  8006669731365824354399480637133578418318581609617939115141833628005730603293373436922931108434937347242531785446076680249621269955944740263983048141254179562643836477004355921354708175691695760722272639581901824139477897518673120157183174977164597163637648831713640451770350586729394675052960617504192784898053634207960696268972099053555358080638341890586567565516064016641464632765230011852448525914819107495880614636873578193866043065338750420026929534784613823799237932447863539603256592362991045712250753511760139200335521455183404321898912561911664764869438050708062748861695464722049691914853485773658591109833439469816759979183,
  4471257335306246164336818037485347395593576658816720852893606407872477753426990416569990104923988871478814812898091206284577475719952343958528363935629993751680750918330771623733301534976895639902440282968590969842253042322084159396348823728158246137851471456666837440112840355424435763356388433,
  1199509206846361708904626942285825607799778357083190584031873702349400923414907286568963167937583428009004179642111988910061556616980152003828384546469502212033550344789707728719280129215967079015858158135477688347083330482160185461321000319214204011915307998422765317654861110974551611929715724366615780059920193694488526994403839275651289290961250561910232184564963709410206775959912117903568551783583859829811433502628659250843336196978009539647874850631439293112445212198426552036013186313757721267572239068837482967372711599771278212175711177880,
  676539882694410447086952633274874546567484132137867413472688795974948687268288272490417241363762718733094869113624466056735746006719622310776980230586566471199287085417481433327482658908527346848437517468374758375637258031554790646195996045042015155383944893512,
  678898152285410122069711449728806701969902774777780775865892493653095105976550675668942175563886461870756881684603149085784210918028731643134009870695941429290776228354569347877765810745463235486458747448915010836429333692682200443649710445159047996357572663679027595678225340829143047845286901441924550967894901451263311692642349612063604898527249416358173412220116467741759408346715410259943846711457815967971079526555847519721938731453862074634556782025958251240419972107396,
  305305022528295466895959461922204752215134019398397970981374274252321581341439966465919773787983368183031201155926690186528323818601443961453374338009360010289933931952512953641990936538637494728183023895726426968508554793060675979596865,
  30442846023376032094310981834691583096581301206545859778494442708276779714586505166848901224967684631970416896853953762942106243499706471742643881943548875581167555223022057666221068253649264590563351047536814806247557665410182950947988910369991886208154103591922735702327012285633643481985111578419825096311936663017941128136350443077359854477310412582678514647918116459769167621858244777238653470478373821921088362587364459993369720,
  328979227733377559739627911690105111598992244170137003347060602777198011336245485101107289298467401382311107338915370493599505183855666976867953141859016994596126583682573304925520789346585556449978793385266234,
  254294975270217253212130734158095486357730514400142310300727437157884615408322508187854613491806445851836377898880554759128117470565540950196479529592632061685770962391896029235757507401189130959073195572503821495099748309349444921060063495003899826311522703730447032210287664857402264775870144657052841970330028124165061540461936759150815865961709675976095884193854002537171876378676664276618349,
  18155174669018150238021507722359214127024587739901827293122545329474449771769585896923991073040809872726881638768581916711445370714923468933646904305679660326969122279736072435605353799727744835391839596507141024308029739501075645155819421177257178072708041177596496355434947218413491195028454935236292823492384775261502719540322733110906332193473840152757710405466604302630955373314444395,
  61213399604603413580023433031429928647527258977075220730771941466938349188846236225126089989413691109623682625238437246452416801639571819827982310041872204164867493164672447813267154981132140315791471067137594981464049393700016788262626897347211511861952315169389083337715566950371132245590942244011603761936744941145285375585468384387714110215264,
  217473682101155722463742254402880606703004882892128153743550405374755291629626829885041089148222163676609617939626142438897161882309134669086836753861857981802033511025244493900898043720397589665103901371212470516284001795332216919877538914219858866849287019803238385871020886745888822571158948209930812991213498945593550495803247708,
  2744903771585028094070228646754286287647633768291876596489970165117348606620449769275785765515258525391238283904043803194757639019337940437687071852002084022786465561132425305538181183752001971524137192159849957244764665260822820127358483059746212951487463594064505102492030323618443569751774865561488468,
  34645556407135269372102548026264639526937211770382104680313696278259690831873893669500429317949534123843833514160900919241092706369153055330130648087890483630586223720464816307665895339953575405158208051398769476642337763700640030380949632429450089827647702099266036165528652,
  27973175374008327049685661184676850831965444207492872082125254231711006679573481016490338932523286773201502906302686394018732323875499751746801065077078633923781870619311041155501154079128991155172271190712546045752240637255801432509273381368243268,
  73404541297331778189380130248936877478969374704464237146535605426374593767518588113997215030546247542025386441972186119315385116703050740823371447603871353798124282834681797898183854062076193127688903973680866937915,
  3811705105309950611927293358790046721412254368928138525161206223871595069102898419568426877719955868827951940550948190092925636339855876383783,
  299516290154363394027853881869294783958027,
  29043745706125240834302983
]
def atlas24Chunk_44 : List Nat := [
  517419267893345228090884022498659424329020201415671986410968187816748087936598274320259816248623839717885135666437621550221590793445798985889896650773006536628769717593424737122319444027653072890062439742436684526172574577869459893206033638130976754306204515120636908009148250908014536419515596938417465407366201640584596513576796592642755264345239993816364907394455695363916861910764902198938719955010434626362409593035917815434031720607534089474158152975936525109903221628063410551209959741113203513715900557228520464200176133589277395784485246519525709866678361402219335191526070060314267607711559786700944050441387,
  351039291112472693581479687422618762270298212797927337649893817415758557961330471685408814624505867573546972243021904382184195962541760173877043902544241492220509179701396231684928863230878970207236436118848597147341699356332228355990212889783782047057518440524918530825900833457450051529921727992803728708733507856088825323283656439411908862372911367255621538499481709371691345191251268250700385097711072231444044798484716622624250775337377064739768849040273183481280319356127132819261214329675455166028893087979431411447354803643741105389806251945464005722112165512709407775222017525867619411153624411290421696795019956166843858094665711606380593896460004893003050885221335404689782629116890897768260321332704588157917085672257466088367334054442316776882489590311713375547500787077422515164124289463809744480246381094312288245928054336630147466738879129804278351381728274638016296265265404096111839822260708041306225378976406772670712076896807387011321008293954070825947255038977596163729675699656354978492335834406804395281296899403627184505319048082026857985372495253850839645227661356840239,
  112449572877014550749183282358303771898324697427699303433872066182263087914590056917528127997228183414052433753886585978667477712520371982696828363830745236097190466431627676983012444361647494687484866290292803727727877990035841505809584578244426247148483688726405046561730725091335299419431352832491471631389622056078466735633402671424076645107856407968107572518783089961996776408255795856362270838410299836654025671559806907100977638278826550034834815821724859756753038957067842879395655250882911355997892500454223483820245715712060504451020230232171629229006355800416910686740001661875108047643968098361314285108066398487822159450573138560481292426793454510188727472194066620404934239653740125828059723313337863145134054049534107565173859929266092983689269564359002357571241698153977636757661042744753203453499285621738200332021585638934346195986807330388579142652940376784970808126463733280545743829244640548722911751830110121911709467556459025671,
  124693897228316359135844904596193310691810949863255412229083290517204656291939893799255698648331880110302874635702397477648486923104783544756525701641194097804893405791238347867837773868500314836300505682349510237672987264289811177357064415174815303713644134859811690572172580714234797200521255700754178953655496909225619367240577974283189424315601440934237962907765648479464866264619940188387545196835623809011949854099869973542032997497,
  81366564471608157187187166284443345228209601879002001621347524993758023231773240749807843186746261525040047620667555828632948954147660321219262372788394070103972710459053702767372356644694797262978004856652307182733173004641173771749701750295256181208102972637357316312342346820982279285273962305377355378816422414607950166191237048777269379273016560911376100995294229394822195580010,
  4514608043702294757186728221264651945357728499810776183894319235329890831350773775459936942506864999527257039716699005220685923372658179728612943742664059205949320466224353813362064301596377024232492591188402241335533292795408704017014369202944076646806647659682319855489073890953357821699453436102508154293524241316360064527298545873205441558852328918053368836936805,
  217473682101155722463742254435797351117174187199374805884760530438986375869125070922103774816188590622765435505649002954318981167729344608186950908126580777974663927012149207697806823363364997701411688305739741730982520651281129173706485374729887390380340884340108867785783301277309371136725981144019330879161098779370275723655795804,
  35556781342754889131008118289655674420455185022638227872349855536485047900001172808553471625641926753609537480579310439777447059287477415406120540246401026166521626021367229799735914998200512055481697075567214366250265736833021414859325098293966289971192082283755987822781357783717292547193589949034647451173914851240627949972370943782084137022272988560916550233794337826635137913319581606962908658991696443552900635265384155463240901691052929782276401599006036998405209829888238753598194211329390525554278136632230820408039239232157800066246022738080216281960287478371981029655438660864757875683062659648988469270519824689138862,
  163609014247955566291226664005478102278645862388045079526550467432958182363947629973856535628727824890058000670959185502447622140547100251348291639572744388649436168077144811707650193634297099555586703060741291259661319183163346466871522711411651618866551696471162515711704690371432726753443861586,
  8458387794710759124048473639224765509922637625740263709813698462225088222888203649164023601022981623730445759546564594790752179234730684433759239347784297015501800504668086621632311280626524556311418188487283380045493530855226674826149230596219167763851939130766048623691,
  123999866104367458574660678455283870044022727147264811540780230798895971245329833744603357176051527304395387096863037703312149949780616990756486565128392479389275237192507579170334150915876452358719282548854041077473877879291502294605202546284891393804981300159352590472493784069315273112390581036057282138393646231944277931786314226278774280294395369411031535182604056433994968340137653760698994741013969575896948963725383606831927408468244602878760712606945671022060244296518482318219917369829469093196936479893900645895313,
  678898151831163823999306129322660674764381638176269763584166916760965597560700253428506777996534491197842119528214123833838196133270245355540998146958880373218714433770108499640530362311748671764348720286648422925075879708413427978834881864645075764204462109468070353699920348846417640551478125827979707522775720076042325931997676944398134571900002507029796170797652896858911270765636548249573020264982543056883929951297316779620260417474704266244224498698945031900263608224900,
  19754318367237494464371927140603875511471395874782664621691579665568096330626926124004563896874082036296205161666064886339549799838230632754118948513962254012018010406077952235362929512812869276395813724377317895041848828800328588252887718821966758916858896143376465966537912220135126571547973368120086834280964881280497409764281667834682046705569764800577902351095861889525875980642873206400367909908947250367075110052061740795554507283533978668803176907753826290817,
  30442846003006923617149634911180007493117907681458840876241038030934181499107169650795407835985789094043082388555004600751674869501123217356804032149040909787873278638713020318350377925152179838735657098857585136124644512099085089414734576700575966646548662466514504893595930831394111637203951966225467223680732212925351508092148498401924694286816699408260331650603127302154260585032151014390219586701855049589058470347994436646997112,
  1347498916795914484693515926325161576534813600653513720459085803289089662137314452520507533259677647615814524689930720536271945081999507949807652702406759514614389427515096962664094415212760204666866464527382629435,
  41910257866801384702324232220700694982978279006235308492546062811752261921347075022601844099478172123711231130950602000845254893576546932681782266772758549435934048059817786702991540088165642359289782508911499487032452893043234331609570847244571315820292250019271024512222520991878172809802844030949506338323866309322579857904098253224072956735709876068371303423126384695107056749634133273087085,
  5204988698455423638853050927359107591286671088758358571682005209261755204974424924917518704520499859989426925898026350574118695210564076843645163190219260663239440163003234779166849222366760288312178698736809713094976857497862511756258136332321483446767130250396970124326279295611376056417118271660365312527888559402431690327707905624991542215056372786108769632270260786480996122762346,
  61213399645560897537956814413692684790281405158149606188452340300400143645830232650876479120353136713366834620189995392010060122101869342645525940019162920103151042752714557145339141886652548698991167781360139895491200995604429268788586771587858742103164103477328403470605645590516435497263424568549355907229620208982794302910094315277821826585696,
  217473682101155722463742254402880606703004882892128153780120461629146963349676853117124473120518115044403666847608879374051642236194836569850900467464328628483611869500693273285446434006232651071114045276777897376035928522597433212996736778132129690509618723608179937670306589275391287142152142160252445470139489892366567491112031324,
  52409414663264470293860894987605310846659393731103261485673013519436357778136669460404332403224620920078745532066469273837398982545790971070291382391850,
  34645556407135269372102548026264587602748436862968185573911759044479308886133724935426440661272465834421823656926523145643678993557193568664407436616245001995033496878219315985623578638418019964868945997137444723820441293304530872135164406037170936440477346873523533240077388,
  31902395234194017064399296474423216461849818022203948324356546385154688625359641697690583277314422318209298671914302226416063478573163382470965330063892999923501900435837306732717439824519769936404122291598122577556034046017568004018645325569772612,
  73404541297331778189380130248936877478969374704464237146535605426374593767518588113997215030546247542025386441972186119315385116703050740823371447603871353798124282834681797898183854062076193127688903973680824978491,
  762657359858440260058750746833109428051672468758219710487643373223253230310828473922766694638091647228962396007685276468970142645359340643367,
  29945845372338324055920470973515391300619,
  29029573993723632394789895
]
def atlas24Chunk_45 : List Nat := [
  694333796000440829223100447229688136048939912598987953646698224085302398749762939567221127668159083864559022746267189612070595959904174830315945528635380663951908684872911943910644842378386423954670572989320415940574979654895356629148426372884963722013133602382902114543181424283385201704318157423906716685862936453931289668322433825025384779559752533800778549770860014845366338679507599495685662130402121483598293292094485127852380740589874967489606167213853527842073503579875352682243366530203939924997464844283345083438961842086902225985450246891033962894367867230336638156985189181494740252154698362695259786410,
  20124425057250089204422049613067938501525142348857029640680979685292743334885566697980833129668062800331376542886095816121172670344917845335666739039256048580069672823185781005617200688575132385790562069284215318673156548045596899295359793082134298769729744473365547907317627982256700517357537015623248346996450760756588070040024155054404024573119772771996741628157481405230901654250618942345726175296692347685774530126628557372872602131440757640753665164686225507865866929513225772279704002569414325765633801845632014295556583001149951625258765865254390938,
  165746619099405230468580597979165203799897860882878360250040751504839224400326551731538377962566466300188262261152830052207769867648780598915736565539394936048795167208199533094945521716283683982269748184394374522445851452055542309968678219695199489363276563568566226169146345191624130692656935855935684091321891238826380976368209577347722023381385607435552851872847404469150145705564775061147178742395561562732532710293209338174804699980052392719422749327914941180967885955,
  9973578500710462469583236531671471615737025795067944589807514050301247719018388922460966703750467076716515427277060323190245562551814471558457753066675038176208980521178498319400959056094639861753818785700613592041488588716595433624440362361884470974456531768488311959992228855119824835747154887396409895516234847681688352200462841793069627628046410462580112844918121726206820071919502595239148643389676815844313411563114484854,
  1831270631689374098141279587938473090491951112888190373474897249635628436942296567841856480136732646007708233982323520791804144451871385980060003135113350486960158853800650167011099823323443672768960703227021281417197672164283778490470276452483147555400708766421260416722040925502075066674418703906141981012450687022722855430556549159913457823506247334673702616331967296841027893020281147099232361582,
  1026990427260746063969386420900308303447295215590024596345380889626458930369986348595323888878918279949801503185251618088082896514629986668184175551036494933107010543795563564670821683479982765247370906363594121082706012725071373560516067622947004938108430684676847141990988832352468347476155214996487509741656853999796300716822051044191062075045708827746,
  890772202482343673734530084965703667458900622137640010457900622717054773558854331586253736834588417699709095036500307257777538871534122396647858934005272884220090644972906350914575037946649417887231263692844679567145352671409688543674991273999945112924838012857114266090202213939254017866671411767339855450452969404023383585033514308701,
  35556781342754889131008118283825323233747360263836334972653168027169147361601403428537122405666255248439655649386763762370743665582019801239257339872779058083692088116224405355816322376162178894845524210299700957498694924632282901430539053284170894577055580365818308654098678268120311832024070239493485191763749807061393910878367232380857969945108296487851794042321434301008710663935516841148969388992330714475681696854151861360911565386206405437485359217917286636428918508084656736451966723994967304177299638459668618132520663947459624966618793298025729831618328548879766294075209856665146687427634144498452598586411022137953454,
  163609014247955566291226664005478102278645862388045079526550467432958182363947629973856535628727824890058000670959185502447622140547100251348291639572744388649436156284903412092203564220760927906835048616090105158230604218174520247651018498134271353985635670170724390585403903981377014390448999506,
  71496320178887945944346603291381931769834658925723468305580240840277591976545070423030708582430183936602702596534512477392552148795921497112694414859136328541233275124795803842101131580867504589859932436906977991989577950709806119966603246292539906621983084874945649154015636310137901089062868372417092317824867653600114496748272569909364228843876876959574088483256831197257336950498117159405424198236366084919260397932742922748923285844143565927180857218925651815851104350168883710229419304325153224738771042794719882757967312064664175643798,
  123999866104367458574660678455283870044022727147269697785392603714266295667849286156712327132770529845363174980735051945726659212050373088434041625606753909132725617117250292253565640944912097528390069869820656507162370995578577299489338040212814930864126540831571700131009068099405415093068880944758171369855687678765874341382665292952086711730066804941700040798627448332605645962473203509477746626284384968104949915624783863141385306902487173749328260509622532882860568403216818101825027462545333923413767056522172591770769,
  678898151831163823999306129378321149304866536403322772828108550202104324336134870133544458934687275745182478519367402964888814961314169914785172286318136905819201433470156333153748820599108904786874252458633356978854125505856141055425936333783328305355441190791230785717953343079379988599278701881521812647191173588823978750062685858302471054875377790741312224161801681674186808899899085549875216923864354099434596916306130758900603805562172433952934790536219228003236973644932,
  54301326382296654556474031802923994643753270065700064358157099252904764390277543999847487797698998431416528580820692512371432950135970379396231218766066705604401009128951190875179303511906135957138463553375513467764553886456773141871501408482581504346814019792831059792202459947152604935202732750848038127384432384422476862928271840222170203587611740072484404091293777031338021708437480807412266846784565660253645507949126901363128413832687112886388985655277981719681,
  30442846003006923617149634911180007493117907681458840876241037723926918040024388134583906157201912881286237782591778690905558195403089432544791563652796020519574778169785844763541552018795763380332022931148564702386026009526604191281767507998009311604718831193671397119650981058463887081202651683922021635754432446112235802023138445340774777038952393123752464152854296666676079348855039956968968597183304320835143568796532441819909240,
  443001714642392938466378572552517043313491949475631717785741423041106436530162567022240713106823449558633499658515372002409242917851453983521366780891605081959604187290368595961781901658868201106830212448735499192287227113463341675947859711280476563974877992240712292160751910560208013435101468354540631776104493571177903270334612494199751730478933608367822034441194033563878570695905362235109139316847228060219236476583029,
  254294975270217253212130734158095486357730514400142310300727437157884615408322508187854613491806445851836377898880554759128117470565540950196479529592632061685770962391896029235757507401189130959073195572503821495099748309349444921060063495003899826311522703730447032210287664857402264775870144657052841970330028124165061540461936706610369641380837397794151347600085551261348402856643978072181869,
  1831857060166838848400298976207639396581720206994596686426914026258360061412344198928110967823136423028566442825753977124845468269696244039235662912704439277311284069116673905726220665264662060274034164446337526837525144000810465793329687505425753649015141981183349805186007946876704091163997820332344273984371401753721586101358518782099763487297898753464223325542117885559910018955889771,
  61213399604603413580023433034904393598038156641435738710300225947359519911979933238332801922375939032116399798889219672373406628544807900002679564217259504244906518048203878474392153411561598374666366711616010378991472926968864617333392246918370453925148969555541492609902978961089332923037204401610888261706518832695964325123928213292991452810336,
  1195342505944131550673961023443705310986670133505210415533338735003604786457879038862213549601377796602482661852577969156504897031206435697821112174389800125391520217736670687054271569849036838761279421354537394424444231581913403958951282145730697229823676955225102452444759169883485343983815170144324833533708961272740709608462486620,
  52409414663264470293860894987935838831393543069815004731411052744991347090457479466628697077948907414411060224074734870455326478364961715527869007924266,
  34645556383954154959650172251279100047863949119646762492551588136345251544726604930575562061155654334724483473777243461278166577991642621882088473862741560701739783808822224899126357192616171637052748790116318252907506611057636505166027705627667977034176973534593291680502860,
  2185535095897665377400638962455714952221695375142362539227182370058040052194727484210467215964993688468406764440896211207263417655052716434895597010470410846247977758411244875136568372516540287008895963364647944230448564379922991548837183694591044,
  73404541297331778189380130248936877478969374704464237146535605426374593767518588113997215030546247542025386441972186119315385116703050740823371447603818813351899701962403615953647260303848387387811090352834231684155,
  762657359348151225914784226735432615484160396315612327972092513219633223752850164024920084379531855508779224330238251213475210167556778710055,
  299516290154362184773740420212799744005131,
  2885893718869644293
]
def atlas24Chunk_46 : List Nat := [
  126323063450523737326875982066490236520470740951364688831529294156600038198840592353828703012242978759386910653565148464314866734883664446687285985838950543575203695821221557658979052794861286352025012274227433023216923235781727616286652752431643541701518785788422483236982202036143338363655196168105304467407790044135042449411525413916726255880029604715296753712264936418081185015776165329306126035518256390115921431907694086549400969966191693292890688852057505074790208678261335638203495978105829185187465129654087147879715336733756034344625242065125953491505897924754097781896088513614455227496016627585553271978,
  91979170468134473941489398991100626002293554131345974518850082419758353310979424294710634342187088082505930776935587557367102084094638631003588844635319688553120192417246665154666608047336099852007674829294082373556728945031375849204688608259945811178726370277746356081560232077552492505096566758608722981535738777159532888813928666026507111133174984425574943579803178566461242240496468220625856157326616397281188958124933146881778586345781565028606791625418741735889565267324897618423571724269415882126029799998160710871742222264602798006240556618520632655899824457607638550893606808166609933201670370995325698019787229095894714540794859355527356540449542880498870534337224492792476728875619097453816669844563822559238497665691106396956200378200981438471521514315839684881226894980398117296923416835429373364101263124003297090748708925287684462123453635853893778784255752256197167347745923073253737687169049149374733190559150166155645085740416928763016716113198425559067047683605735207873194783992282467355847226294581602706459045733109593882113816499590909167742677537250055057156023354877981445424,
  920990232572300517136845697211497064055236085251209743346735071935761410421185020409491584103828679545239258791875402726312759610877235832009150791532312437908048221371928820506116068482888580990339146987270393319403414995567830735060758805825110780039888272915909862670689263975231292397778664534195093830747012940308942556222993482225249549857034458653389198428675707205808943823711012534419026055661762080166371462142947638325718918325971173229053524532462716975779064078806076162626719763203609207984972056145324810813889542897241682706251028191243445432636357400773586611480498627420208363977649187133315350607659317773506954223498321296266369142961472575196465919038998915032593494250427977037782567725877885912429918550895828564105735078607318380424127904675179904202463547066022969008347675794264739662940730157286570190671788906431300940985854798599725847011508452761515982620846740937014247999311207895134391948609872963486013434758076301319432,
  5670967448767760960641805012671094232764077725521479866481407601989374576277016494753252644973394334134324536933398296021421346235713284737517400302342048047296957273225166132919868848919316231054160850157818346222548614805097228353182056251548439655448331262517542164458206950138461873223604025235580537834471408380490934071760436127187412966292600667790707927725375290903488795741740997618200055471113685956364546216191899171272043531385,
  19864883904201210250778116768788207007811210632019445391061929659376562615978260981964680505308910794591634183698995639314767137698206326237046348258706140324546700692904089295957456088710316542713470134067145533159232994879960299556400343699930335735956997600071622078702670020066246257193016436594022298393329724745657787910434635717880284384152250696918467027664395843127137385,
  289072106595285153173290262455849978345975277639097078824557576663419612722126330773771782495250728318507748713657327821409370392859729295403060573976504028778285045915864660804800332126783397861177900580672074540667959652035890215190667128947046711587678012485819990066259169675390767630077774793502551851482531184554623873527226174000028555289041500778485721874828390,
  94505957580733949427238866501161116138320293926435448509284407646236811483353363804777703906353485661944311634441527582834087872694483094745994204377961900291603825012714869926435038162365772575855092898958983867984122423822229744905589078097581017537643624562562952852054493130760057971380343608116432727515595215854987866663114933854869834704289426950486568054589733782215541311717278608985878797468378257727069752541374083452321433252871739810773482225579926067052594806045376829495436126455131005593970520111997531739007526949993014111823184305589112075664466180481866405928689825283871109609244884366964658081237682561324308614167011016804893078702610546535608,
  13761389985091703120866526156202483413262320149379677282946718702443183068631271609951971019064658993494246961714654170583529903886011229995088428225642974212911521897951472956552091051744280349207662362255682132980229950738507672777243692260821570187986957382672441413187864050377004858630857714343270457021520958551,
  163609014247955566291226664005478102278645862388045079526550467432958182363947629973856535628727824890058000670959185502447622140547100251348291639572744388649436156284903412092203564220760927906835048616090105158230604218174520247651018498134271353985635670170724390585403903981377014390407040082,
  8458387789051307363195842835051657112438228628003390230946294867828258240752026263120191090170768501500498209308785046958056904260715443115346609284587193658035927375796282142264549558535205121625373781513969555009032910984341586672596194332250082451684776980880629605451,
  62013172530135615999636637768611190227511679455177957723209100552086665721774081727482009171576568035064439525637697552122279998499166601278414693626045439847728611686669139944436026894496686831726809694072894809268007484578934133986086494063819892616794854675739153629106215081233997416302578433057882548689030149572421937369888363049113361996408194603990366812750492578655274620359055758959809386640440767977067581174299465905009751014834750858178158521481967471708942612504513865365724805335885738652793117908452370871441,
  678898151831163823999306129322660674764381638176269763584166916760965597560700253428506777996534491197842119528214123833838196133270245355540998146958880373218714433770108499640530362311748671764348720286648422925075879708413427978834881864645075764204462109468070353699917061043667374610146088128858743944622756184703067621471075306905673088746078060550126373652559518777538813766623753548547908629503849725864907899963005322507206868421932185525834589093160670138400084331652,
  19754318367237494464390747247227181555786172373382410234451443988113281112935816262653799607231981739109043147107087655083464337122475463545785144753281676375075089959302553963972687208182497225249523134377525680843020117827269346088992401786769341918193906136218813096985245520538840079568848707794101237099887614283203123595027112448846033790477663404156330978266738936089721552617052131405549154131363769991401287053140305738253026796868086343683757058893402885249,
  30442846003006923617149634910988015031389483218744725930620872988870868551530125210533750103587745513837890312534661944498417350794255191288811858896854939331865709411741397743461385819062088053369751836844225445460121092902961346929902292855119110003537465787939184492623615765921332819865102325670921025633460136195880149416855800438325880236169103809769815142241429851200854894213159844628359120594498874173519709717176133215081592,
  443001714642392938466378572552517043313491949475631717785741423041106436530162567080579190711543628074990870049657050609056875070802330829742845949886242736115701458802495537767737796188029367019627510689697718185185203442085968396147223085674692193494046445307935366801739004294720402773667843853936042837744593908673498317636794692861857221474000761322202071017717813271878569423857744857620893595470621549151687830404213,
  30733461579544051396803072266298712939945635022726750309046171622440677829534810974958092297930423546399970111039671036930249707252791940283229462819508377043107610896743909985866592941898623906418515796457038089691569823540476657560068970520205905687638071971868297284253343883349612771177878878595335444616579643710304704971121797585031166339979222467897688007337925670989581082588606202379373,
  333277448075707011838718633052737043190381653006782996921669872228080059320640622470035903214374503096896570537700963393470222985795790952312411778168482168232966750925527242759872046648869057357671572223780244593304392377881027075724354963851441833523296867669250098033491160386382634918458205578463115168198544286522858487755023514430335244613599201721914796079411821152149402850425963,
  3334578947128551404307734913221634410330699776319400712081534043013260214413119106176291759850100312139617703408818819726003801477696279125853740391700955335236137767034337079015063522378952987300597197421685649881697281794944673440822719675550025907060240555387223488879220087756658807095600921984985295025976335144862208964054263771578320291247200,
  217473682101155722463742254404252137721610094741491519650802475631765212668936638821117269525878891435329674176038744220558964794955789896706364581779227219483213125508028977056998400290896114495840643011148100412147018082980922654339661836132333501097278705350873811568015875602094299483036880113748622201651648757796789003025929308,
  3349322788869074976367825965964783171728975725616827500760588512860652944036751362708001889216931426547394055821945670745408866444539755546757936094156071479133911027279720176059851877233579130962171375327829429883512226450410685989356938143531228502493398836683020402203400261277242852259627720625235,
  581255983282692355473948822387014659362232718912379650501601546429182972713384908126235447085350994156715170606166174943463461509571644855293396025676328788810255706836765959610265028391848414440682322391076445046354641977379332999701919203385011490164389369550054600487880836011086,
  586804808472294505457746737788209909356680671894110932605455076547133473702477386591775909525693892192944797988621132071174552080994406075675377274886090383594584256563049965146843116139005671915583704852675265039494466898933978109771811736643,
  7406517958391947218346734941896670456128063716599300176103115447237346766383412518248223472867948803675987980335613015087492037899355655474490328864365547047731955616251557037302781998476805581852744047501498344507,
  1023422999920109419940854503364378705359141912712445451355447471109681783362105976824063759001614103729649100902727854406231242324421135398,
  34198738789620855155319402129709925857165710397932738439822890271016788695266827996687245597348891
]
def atlas24Chunk_47 : List Nat := [
  126323063535045670077082804713004966545106497419272383307301613914367082329379364052574672533969399814463612647477461082639764681652271891679664531901709934218664279525214355082768344752722590020814490114580046469606734728301577069549533096906731983543831687456261024405274657805504579572818465374821310130391625568426967075296761882323709039033879675849811025526271326948861442935299559318869951260584428101512138080857134047337932509511158004105278431943859312358797733534291970562379247352718064124493416853411233453728731954748151303848634872066967799518163973911444057238349637628268098924010156361266923328682,
  95911425380608512047153786079964591288267915082331176244394915487231744341618644812647770110930371120373993767385061496629659399055451034835430159432019597667310962903066083693130634400161123596251248702038307322871512367435476070742379729876129709062972305573469494790184457234937397947487901622671099055222096851599292008924949100879002571571000700352104613060214311972127045209665177704163193997788392238941500998586270256644880814694833410399666706201023188934662329338421366520674262931178160024319824167424977228849850831695151849582304915008664,
  2302012017900077147429435296230243904546631723927033827434126705719873460840465597401620577212406847775940768598687560789493446323071010964181099076138846256077823546620681777405537113132694048774400193671998668143773676555405866095164902539455277677228923506195622813777936449836000472248192375964330888900776449318711375007648649491399672872305328370154432753822888781972100269523868168117120666859071457318742065121361265979266505552418316788777947087354484991728005077662036360148851669881827434843431379896830368004127877324764386504770601386470576384387362184457742710580732355734449797456612867451119492694068647348436202490461047544686670314969865513950706569144753793451313417378431131239839671051693502569256122652140317802487528708134170624417874589340506125124753485236448894093487751536319380543879321372759586625697032011592069988805095552377289564001995313235570221423078356494530090158607145489037753877961501275017289860206508758668414216,
  3793490098883883606417083075855600932670662623374785948486635714918416332762538207636792257307792934977165493574733750737720376664871695238527545127311495656477544028686797333498880050554686992988838310468779720258511815347467587900498719368379650439620996803413159721689552656919210048346418919316363633756560892876502977111709884363945530661167217684343740004566292607415053149045543664037945989236118312336629774547254128526470883290641209800819436653714690455523517686031559866142030637121940914666272562721869025472651114426398096602535617526672550650178466707095718250189264384100356813405144606459772477111512009676444811331673144881555538283409933593091575728962099174406477562135605677943687541073013915175364168643482961214062485338780220356924775862313231130426755889687965499183585702599117985338883716458891158236005603982132866365054830250582612836547761393,
  81366564471608157187187166284956495903994718748751648321789663884806400475046956982127331349745298614647333616431086138633286196011853112266941842467660350769343286038135149756241740139357456558954373668967030403127993303343525963633941308244571690776137347142506765476054718113334369089800114132884799454709983087906083776734210935586264766497712212650567174836693124232775603342442,
  289072106595285153173290262474080752597450334487668050163291599807841774462862505677779760797754480800164342164055494884449863672130371162639850772722539184992572484516734425243640621466541074574464022468149628462463084922171544650466558403845931863434714323047507428859244056073017994461519916805349613018286868239267693859448374910200715732037044575567296376051076198,
  11538835254099748808924674830526538132876073519370244218462477698419215298872888485223099498482967139360700744394250517960774868573699706525728829183684886692991068932179460373684114109547459252765412012809472442783817129984638750426439095431310179888919267986591103780825914807403614680466838207268056422067406985837022711326293292041350897782628604001389651400499060956232221975298982230205146826311494280279050133725918118337619461508730988801823613365248719080398462361739258308749667458428098987955587064016017698444063503614610386199409040934715173377177949125685776155798688886674446511209177964052429472883518531879584031976122200184292435691064055631031,
  35556781342754889131008118286067765997954888631482931332781212417414550198750410001302517753018744615633433723065107046784236929253671764218784369861866026028919701558507904123868059274187585789981627160877666490569069954668336928323417757885931840675579075730078289028857482517375084643813847815412311507138782824929089146076563461312579258543204160978841418366609262749089519887109741837385614458070293317466814720549949413441469035981040292624981011561070308260598657776599692343028273919534105071052408459538637900012696629825421551344695548700118104288973210795043604608499254922889377573783172445863323621455800711520455854,
  7440792330247583945576534265672862617824192244471303015593323063965363546366337970116509702688089919430557079478656794929106357884466454589571416688593105106775162480614899716451559794701166352428040791279635810688666285244021692781904998960503524408153217648931759490989965113811364229122238182482,
  8458387789051307363195842835051657112438228628003390230946294867828258240751721932088722637478077866352266898344284416177985901914526537176217253953118796887804514763365204989643731549325092582060318507876018273563777167075661304333117697886125862809357926773224005346379,
  15139934699740140624911288513908048870734298757585287102845959798039313083450273524767977773849829738068044143037587034404952804048463507969837648053735940602638563127611368829451265983985637646128581368477239242237244668027766702495337653291151526868028439322271003532866499025893412217006609850108773540829153056028652685136673597150102415322117567143439859701177859084478022756374181158084977163137009609004399793832965827759403986795232120036823890010610276875747579250337665963471861388814624951015229691217712254096,
  830959499472824939350230791207769895582921893773627815961050594956634745026016414719120277122385094582903811994363782187432062528618033554046673239507998180203165379582512726356258213882293207537226088551110519127988347238027395865773337278554484104159190018463550701919005387335572448188677608121978641514319103554696940404355641480714368913064609841536920936377401174554561020246494746115714700675518261447119511459087907696970607639127740285315395911857126924722329638304152562744454,
  32077417074493593973970560059936696117875656856424617034800825055750463387198515796835641397948128245193389417687160286858930564195542345145937725030655443068829933663398902942206648310658416475776144324206649835514429015150156764495315565899921296191226668010086074042672769630008295686951331013562298159411649901767694138629495227848342576429657234675884341347163738250495945961752485270676776063900918583090102060559100607806767203911234479997228264368114815,
  510746203047183807020420729226007800593657650639894168490325157958470272171785805001751263723106448022521569105903310921519785444847838477121397738380707840197338281506581791340405543194572582116720500432832598101906073743445901650018693528998801190036500782200393574275684930728451933029430294258625937915415986146901010961808829390560954442399074333816153160061616697078156004947846079328958672827020109405814230582924032697084812560698490,
  15783899721904459897450736227874311308321425940769030900640942029860121134656791077027563000701819731318115607972514117270304129790287782985606194326853355174375729957105733540315367868677817260939900960322729018,
  304593286939846014463738247703688564999342945823284775291412257462384010302129044823247533814477444049671402260054472830361928656684345461769083781267717688112191589817544510243797111454453116296253337547953150575262728554579466963189673878515389312711426428743427539174902340543144014818785356486068878648131466752457516736531311291194544577616810220276274325686916636754426397937172753384756333,
  333277448075707011838718633080061290374588142311405952326461955076501441618775785153211939347224488871441983524487863871931174001691854441259815598246052295983585418572727024137985845656547469929691612170838598721479016435434608917514279635839204500845696594540698711940634420197860455880860884138024373356315375241937817518383192212971119207569236343120436859149190330561563043975199851,
  61213399604603413580023433031815980309047103283407595186522552598152382196191575332150487731042206637849015062653970235798963135050577567560568274537316247131482645796389950033159282524184103546485711329134989530353999930208805391414898070136574198521863191974100311490971452867746587729210504477853114153077709030887556944415843752849349382507616,
  81083923758506367312712704679618021895031333879971183319274643709251377269103129732111892507694326587803169505131562474394336895711748702745298805442238840588235459630,
  670142522808013963379336118183148700786272060244794346986737588586030757553342451119226016018241768399306231221358545812650077256543873795432595864364396770191013363690442252660630154192319587259957233985016444091073668692411864925874297631070859422033742631134649796759506219371830123097056141974611,
  55639702612895968016998664633134885496276730547721719077866977075703948291547502982674945498031841413588215020966860205773821759733226669100071,
  5869181420428828094536808325780889276208940219311326516925222880398892455130134223773719315235089514801821135692665110753727267115144016523306249954713656237602836583671351978967741692569534591770210462408431150828627971826333459455063072199747,
  74079484291613267212218895816206152868820302662224861582528165268900128377182488380606672628878708539871984797722250883408353061014933391688594350138868888334585671882225156175747088692773985475803697715220469273659,
  1023422999920109419940854503364378705359141912712445451355447471109681783362105976824063759001614103729649100902727854406231242324379175974,
  2487253635437180718379738103371500230047266943063147291546756986762246471553748521995288,
  2883500562924499973
]
def atlas24Chunk_48 : List Nat := [
  30840591662725521808319331563675238723101497954444161324322551066662431543423392514304968192245049107474934174579345713487409745249186488325748533696306185591085713657704689224039207679252682958247168437580171297683645881759820137258550740528526485165399529123703804181069375859544353222404954909676364299914703008538260735170021918148163774040311208949397859428237964388382254932413730822985940452532496773031679655873467696271970861389482179313718397626008272170540476773695159631438755284982063493054534670781318918528948156678990240426652395528320372434284507449857312398716676558381697501974703447455599785,
  20124425070715209942185609128830932126391925717843103584331849106899814032502423209014431323903655569250439074407315651043114807872912024146964166175814920744736710821341294337731112595009232577645819147645897768580913202594164300323093269222629437291568691291159540811932829374481609705463031285030612606537710109427239013417856594485112871227558223395692591804254009760339278426599310192179526901332727538995495899824526037941664642562760645846061685109933838491482529508320437638407199818280107334790523244529854332751612095212936392016765139980375839898,
  112449572952253822002473169079214320991254466404937840438409113328782149926449638291154263040456984391873550666754715631958373564876181373120828581935465046771539028647846068236837915890508277614422024902053122504176962629085191723837062658016206324228021473130214972447377714553451742234978327623304958272296875383725477190903448668882881892584135711305928033564642243475426754785619727640834570917495518558844473936552481056808776840019278396278586079464030254242143079348745481777592784933083971092924559550236541182386364084153151553296339370607742899390588898997210407600779799912778308338116299256314235853471837979943482053812322757394195976500556079147850120640957577600373517389466808492271384130003163231815762468129995472988688137589111764797762952862432470243677152267905782427617517963575218285959426200430240120870174479124968025154850080108504371706099556108286353959805942126411476620909064409561322066787212573808395438205358299077895,
  30442846003006923617149634913675909493027413793690227534624201453369887052917263492609055289138718201145401235292694950624728495712981983845012271589548358371032403095330561634119664573587648876385235176403472499153229537663839895034678052704122521568105655389328953617399290535531775608700470361544866094722158038126353662099426812706090993694872441794070367054569586280637713203566033736158419430255699502868662224645688256121277560,
  81366564471608157187187166265456768235529310034414442803404048184885362953997441068114239548553878945655354278598995624237280397145725027309995599640516933801745133411711973140991412970707253153052717181686127222496409470573058646143069682096031459931694407371901455024146273592704686245758902168420068222220783178631954637764031788219172651207911171094072038744232019341082431081578,
  289072106595285153173290262474080752597450334487668050163291599807841774462862505677779760797754480800164342164055494884449863672130371162639850772722539184992572484516734425243640621466541074574464022468149628462463084922171544650466558403845931863434714323047507280020232454707698928248710924855499817996002760356800658129214244881402036398220240293958216999107581030,
  63423123731801587745949175607695743023446768342212903339704167961915027230891049601162906936461501728026474978955896600136838509102845485693564447446147624098179028407873607342636365703000327768402825478252592213959255396171786710978991902552416477882188083864461042135608109887935460872770149345687292951102604171254359647339288710504773422865381516506374227464280403100651084266764922165371293018329272883715647644846560674548608986980473212551942171330179622723959229873021867157683189395848847064440190780076688053704232255289127673261773873510248287682313994516355518972658863912547488588449735979886073658350698538815747654507787775271174753200628201438391,
  188628351000205987638515483920840715263985079690780328516957525401978041965287505608411602004898803133409195790263685620396690510146049007889667615569337621102046909970159245609595323827136645807485737834625527622461045571590908266037988924654105900830709504024912063710679418319201453761615121788700190385096621143,
  163609014247955566291226664015796354839889324230884204257694180346085549646005049772681712560885965757255685176196876662705697319482325460562674746953419548153155860929151190009905359743030478931029389330372758438350813299952946947760060641941092297134860921438173390117721653911380008134271568978,
  357333323144838349951523634372734536867447418025671541474303906520485382201551582831278906555131961670754794826633644906081846430589850038927283327729465108195558192651957376486387586241559111334440470644042998635477449649382493333955095797655274721464194637426474539687528494492351094567091270054798303509165090070217810521866936148858544488937937119070933295221062072898864221557148140033706413637701253391447798188238230891807506541879704025602072925443130059007510985935156201256275295032100337708731250907159608747935013803025142787345558,
  643135567709584377283990629020380267673083045336248716623397413823842730890148285514349017998430537074971848053926080394729334957019743046071411225941869599176482285218431666092243453437635844610693571468360550567928946314626757458021101326142000546579553759766590677190624001223577228783357998534863278604924023505652057263144317493393623969306485933315640165673653082297551749378745771784242853128155525127657181168850594072027602841040401746267130850815507349583657259537365740514550807044678865746526264216694781230224,
  11390020942893219266549916049773331461196684351446180077349665398796605661511481628893463452376728719070884644982798289854765527733562715835259122262772427293128925143558572264280438187216833745459258949931986141057254434953058317413675466222124691407146916118032759252992384753327923653549628863053482791060685193551718837832971178544331280029082728779400709014442889013482456074227689483478083111320166497507512122710879777289545467533624359943361857338062884610518056643403918085254,
  588850281283389185146239863778017382582848407762844668173172769283763629593253758194705354721872112940293868339587624286833772191085352827542515287674534098738146140664649645999626265410070164987166430521627580431714612717652018561690403730358876890836326921364738657089305874369790976534309033835159808346342592017999480516478951102336223744537108395234693802953890428952980033355904741755516505081814281853439980702556017008089391345787483395570041690061951,
  2552671767747155988522831602174612758544031222257889532052652773898399259398129336282492045088732481603553099517163892602084121170891917085077484805664463079012904715591606858743874487498400392952488855968861092489542687484243164575643365610358572537742272795365993383920062857030839058982754559837010664082902860724479060269972864915020209869515444898846125552403245588756998843959097465615460740063877512930200358407052107826914032462335098,
  145134668865800812921708503387972578844897411257689156308444900936373932970435756262394096213873623616924607057317290716949095141810447851370645214721869286441412308284788324145621806949427234540386651012692028583486957366686270980304421940809451418525099814500461689154337776379340719995184660571870810613173730739767165436779265131413473325891569520610923964106872824306778166057099845949556905043909269719805260915,
  19608690007530305370070213776237077212273612270959437092963493035864711483493178194827275830415928446192211350137911468362778763146572711068404964842306126974805586313939252274350281764406594742712816696,
  6508063635262000617843721841418390244375226025694279271297557320496925048763814563686162797278098565642583467070456700347265807777046417184367087413865092056643214290772210236763134958243362618738320642986870830533033091634953459668613314651654851005441315662989562584966972785174012584326468088642098344235492337625218704937720437271114775855910044890263219160337069284455,
  22823095551534186457718094121098352742575176721557124522381494919352169988245724273105068985291507293686788720379117236941049473424314884020690971940620651145537405803683106772749362,
  42088303468204120408544684492301993654011854569150588603157126960786147879110768601752192850743123974715876650807357032845015395344595194638916134450762436177987135030602831568282482381082714899320623976718867734439105681515981387499659409679194255322958381860168535304115833920313602333248272753605281745923262399401048,
  253123621447049692321854016514552716356367211516054779873372882972031078938572680262409024416710745548928463774885247586940060407489608201661586470066081985583728826385982060498687254534191492141038407941741979559596875997667764804124862445723362066908293305378550423844977915346610568459877733667151972373892182,
  34645556407135269372102548026264639526937211770382104680313696278259690831873893669500429317949534123843833514160900919241092706369153055330130648087890483630586223720464816307665895339953575405158208051398769476642337763700640030380949632429450089827647702099266036123569228,
  23821135573770363276355763538972091773227472874686926654358847348384916314426333414408596108452000767070997584722311705149292426747963862324902361386716910962914851045424904070909356064115072525122314765241022220890451692470236584745799654728725572,
  73404541297331778189380130248936877478969374704464237146535605426374593767518588113997215030546247542025386441972186119315385116703050740823371447603818813351899701962403615953647260303848387387811090352834189724731,
  1023422999920109419940854503364378705359141912712445451355447471109681783309565530599482886723432159193055344339177799716714345602761116710,
  497657147783623879590877944861275694815640056838822254957991148875423488226825745746968,
  9290667687828484
]
def atlas24Chunk_49 : List Nat := [
  448789675468659287556064832662664988724744094594535470240989022203425098227795818147817059174382046528726548673180275305970395309388883786490925547282464352747647135945231479141170156625645116947000289198223318854922174201227258366228206559711474271572117146938482885935371825466627215253585295837617656668607324417099202821458512259523480011873415823256768416664477479017599359340880500489257893588259502589005775017046566164273900566061726972278450771432113862263555952814091277310936593564159248299865519533938322782643007783125493718502971236542342367411474695627595834542254455479946150695406758,
  20124425057250089204422049611798760874943863782882624998035414348287671152741468597015015406611364680861464472168433964496521199999229961392681897135756297943583957384052175219632965727477481407592836368994456662567847489947183815016915446347333770956798481190580438798879627662878392122707775993000067773916137545148258491072503227077041298708477971780949151487378154225816730055378753197471207792300740756488948022856226600434872332309920292856661525599925522466432959312739244306121133263418371388736564504824468092096287060249139148732861314028311415962,
  11390020942893219266549916049773331461196684351446180077349665398796605661511481634893227875235989690838185250737579392604317321527138873571910266045209855309036042153641348352949378590860765338242078793268231777224395772090379675205601316851435375716308392438748041347853132587641367375884546361923363973095298185312080448615341939159186359551243115205623778433199358353911025790366499240132872539997717756073895856936323331433278316929956319001647329557793731074304395487521716327558,
  30442846003006923617149634915787826569873873655756036581240176803092076159865929128481514300255430302900064901634157051626889513339330883118011866854958956221653898165179470401746724163913687418351039172548966392492881037822603014962521508806561430973217746671443336199101609296557939975172734966246252298027318512683575057640260137679516108002002398766754337631684022952214162484913894599965073916053841588781891664432836104048086136,
  1862259745510249953742637236831034002787290226037742787328997236729052848454600754324510446716843777645235061168164123971019359166062774261786684293621115285651229737149714543891433762561022385467652657227773077344348719761480553472936607585535107874419622987612973243273063791834178384257678496551736167609014986206503707819741995030142298701695420594714311074685622011307448086059039831831218015563059734489108122131908114479066042268371215512304019173755716496108514279055152469802985204657757457637609836525399087788867046986149812052960275206503965218506323977727941977833042167529808981220220599022576738090458467742019328726510138798034522133969393429938878096788231156665554799185526655010659373195653367022063826619198399973108925095904338708909528431656604665529459805400,
  639019878315784080637842038157570248421732064174187476424999665593715650881203347657577031489343271690498277190926987387737113529306687975633400270327052776155719585864471002443837498747363052554370845872780074062405281420406968584795600254699198144088216365191889585409240400191971353492930433098219970974024485925956351823239892139572887154056641170829757539,
  10642689559935145479368087483012056294037676378590458655345872206387224553315913625393676537872517260856859498549441109532458660789732517677481329083321928617268556703615389606954681159112590991835752718095984999737813657438031583906650257567108620995268819943957458778490591630295524983988026054649587910280743111931704249188353622549902602713028209387297798819834794046356556258843856595055013086980246819979268673901635528532334566189991455364669400924396563154355619049851658531686154356913077592716473999854531747485476557957925217212225985484455547279306550045098100842130315089225087948434081691034214662013160531274476825732008254383085980225612604280424001178809,
  143925855462828911092439677038086609218756133980247657737032762842328266655735690778968905495039803713670285976924443102291155252772314977812136793276247351016419614657468220389956058613803891562527935900407555784532127009174399489763070933914034663632524852811594715187411562252187017643182877409963076180447645782593522777,
  95034910377379862279894124135387130120827967240539946380560553262642383405227039009326855261996725595626692568700421546083686506107221928762775801897966446356272680945886919129997655560670396134219916283999410205916727728462018054924996434086906387187406932831929764870899015953594086994404020631268764046793936503166272536728110904579682876206704493098924851474455806886176760402029452215259640630169023001901214413208547930735091493367456631666471557849654310797065061753607422578028519522376172833179259340624740441985701569836099949471019202222061720730866173411105618005152,
  87510249173240431832370795880527832956875111032492316513847054992657328549765850466794154562052549851068548896878999331209690286019148659189783152868099938387444869172724393825095513051039955305378967837766129285240257446117623963053687310775331894026699252052270008066438260168779836455235048158163530129944765853760926295044007797484093699018123924174211947481831045777048275422244013907935918928960809426639770369350021478903927542269508794864646996693859730475911507830289018449388489331430240509011678424910725270225050768534927350342887892253848,
  123085742074927946133478585881501903994561887453725929644827353896177506308889234014381205394124817084072626821490912901445491343074768703296129219473203337283375704141656030211862382136372420769883048124660207626166193518949673337615769823515907349299157011528,
  678898152285410122069711449728806701969902774777780775865892493653095105976550675668942175563886461870756881684603149085784210918028731643134009870695941429290776228354569347877765810745463235486458747448915010836429333692682200443649710445159047996357572663679027595678225340829143047845286901441924550967894901451263311692642349612063604898527249416358173412220116467741759408346715410259943846711457815967971079526555847519721938731453862074634556782025958251240419930147972,
  19754318367237494464390747247227181555786172373382410234451443988113281112935816262653799607231981739109043147107087655083464337122475463545785144753281676375075089959302553963972687208182497225249523134377525680843020117827269346088992401786769341918193906136218813096985245520538840079568848707794101237099887614283203123595027112448846033790477663404156330978266738936089721552617052131405549154131363769991401287053140305738253026796868086343683757058893360925825,
  30442846023376032094310981834691537470746577815095976715358232643606900312088753735572959622940560043886058764653489585070008918947364980080273589125036149715116747180676308183089168688697734750571945246618735174702084074466745779449970166086537074304562390750363478773716564677358134015816911842516078745354026767644418774430293488023892240815843322965979326862814929997113216231505320422170832652434018690270620948283892318945170552,
  443001714345983398629318033821123349267435435086456239750808407711649379305882237247351948044107791353778875422929335014778624946589966169444749201353369398902955526035495716535418052277190036760116284209344555112854236877137673235226108175148518912760388018692867224434015306194188116499783078089694618448186055735930758459105242336139266343879066980913406275479019371756687057100199103591211732052667522589467343669580917,
  30733461579544051396803072411090809458850943665006613669523354265838712701182754088942609342515926488656274415454005853042858723407951225522244574500998024859498958532011250203850580851861395468080059067845080709569956831039018651011891278259512814270919536672044601812368248494270210752776264363363799664712180087620368259422153174456327522491134430885246152498072567924243193854022703210746989,
  447230727579794640722729271672008463921533892644316273356138179454700915101897467523560180307190261208689108250168004495831828148336364152923076209207120044291747338077110690075478298957222848263000259800088313727528251167258044223019858996642677099325625279632430373243954283074326644279531927265922651357852735364796465126689271733783538802143576586894324861827161996834928169323626,
  8411309427443263508754335905377743858094539661984353104233693766250000361443472807903774880231183460854945735835976146126000880901150395053013157799398011083319226130673411157314864060571756864029742252729390186096004992902494352908330462029464509526519366523432358294896509092593797578508400517841445153652755366156374619894489472495920436188829150095608931,
  4246709671719385250817286355532218065697505682922538509768029506164487370065484588461372882988430187595411405299425173979572172509501242540311075657164823816984897038705982393326617435537691827845284857079457197286915452260159849270601749638117181376290033815754545561013803650667977341549676514069664017946803013964888,
  230163709471043037588348566247013644964913790418699540261382306955376891446822091495601537153636003815276672853962875952007640847178380426173713974977646883554642990334259773098862767657432171149015900759357047165781420599998692963296811083299338400310459913821024429067201561909931794922150456328880812409752662,
  186195644372107232889351617831846804823747964347048046175198411526826523761212128786070023723380330845932111291797977565767756573772352550,
  437288399827493664405287100557252697934532039620322929438307066964204035991143799392915238481938990539850627264575139360493391550179108301227115574222170222820760230943193349481773298753542964418118086331898750000295044746795717573518042727470148,
  7406517958391947218346734907002935485047657870882548315038205181824204574899849269810750536106324438208221542021127115323807878752273432955179782818104248309825277661996875404713829622164011208333731557890715110459,
  1023422999920109419940854503364378705359141912712445451355447471109681783309565530599482886723432159193055344339177799716714345602719157286,
  2487253635437180718379738103371500230047266943063147291546756986762246471553748480035864,
  704563896208388
]
def atlas24Chunk_50 : List Nat := [
  448789675468659287556064832555111271680300424731228913647936618012952362351301560073340415108336722939129922548931429250830121537988386935299306810494118513882901717532244103147281426759698235780487164897460088192257973695690835993526314647151735187650040808692590411205379160435763775568952255310260885690826617659759094666260103783773927560662820844725545673576558704978897323398618920167430304961494153313913546069727201669702155679494698242140476705154087605343284558493391014738023455603757872458766015814413473840773048646878645693398941975190906776753555220431742804118055319975965859543780518,
  20124425057250089204422049611798760874943863782882624998035414348287671152741468597015015406611364680861464472168433964496521199999229961392681897135756297943583957384052175219632965727477481407592836368994456662567847489947183815016915446347333770956798481190580438798879627662878392122707775993000067773916137545148258491072503227077041298708477971780949151487378154225816730055378753197471207792300740730359363285758556663135728936342652155728474160554334992090135703066738785805959211906170570425049051142844355726865142573244547225131176054297055988890,
  2024750028166663177260527033857171108611881423851253060145973320488486840161664710489731384828692697550417668245244680685568557705259483022271287917901855179814207192032115005550408109552285107111736551368827799060899742310949354355341412848524174762344802967224553030411940087503903320171179874655637393331024386478052889811225444801968807973992639606066226454958675967526872951742475540550039577615853163088680271616313307107653867088980172222553951865321611551216162600363875102547472847085125490352353887179830659340867839066544566998255530871682326523506221930448877060996372852957270168203537569101710401263027152422655706697121235664890344509432197060108676157580991288245296151278211528570895236233782303758249701698154900786055372167089348528204527998811039993251965508487761953074530394497332604255848129841214895714887044057549420865628728798307250268668140143950281303846497303571902154501831204986906137305298633063997297268975392639089602163129385487627,
  3361944470518077705317538973237053590822827109709934585632131127109810748827925449069009163371646515149022002722425834265392615510366792619286969933487400970470926042425621679318276106499370464146034094516302841255907584148368096869689208907414258245330768452928890414879283045687563963266334860976070445232667383267859773201980756543673217757228833096955180648704594795351741657769949121119738164189073457616366612564686282107489647346081713118629329866085295481001007576180031969714460351291119393028634292502235699081290202065938204902568523768300832220221021088631177488514174270794791746039893113195290016155458311522648100280403287298051546687568766989268224151265644994958317747798037073069450803064924510897762776669206054962636016786330274898058629892600891263746990653251449967681828155879247117420800813862153311214921303414826686433341570835344513316092752570727666,
  447230727579794640722729679434364083869131107863958366213383271933977765654076106118702044426553215830627830954522454868213698952223026727693415575516259907503265210106703998369723339694158068970990100787064531722890282316436730041183303416434591106866199383157308623020007639206452533551833162429145700162586854762535658039619021612946521098058933905207999314947492983356535917775978,
  112058960004609924385525633776573201986156990631980215159714112737277031751648913299615457382766241915649332788290923592714852540559041062645585583185484784616669630468414361599264060820307491720375693128109523287259820281672985879434630659432373868279044886449402760235493935158750505625956131977238020263926756954472836872192267485315617861897437342629781141358526172440252169902800816171274283096797323609627948593437408278963038805565950358755355218155264381491389327208992491898284490522249096873469062652792694405010550774099555865846125173966930952507965524834482940215100987006738405780886384584457557313435731114853465678737290352415263911295666361168961239680098203390165178845388499112027762486090310471579822329806226998475,
  217473682101155722463742254435797351117174187199374805884760530438986375869125070921636296380031387335774154731826649345824015154388903262783754423297104708331654045481496647605241891362697741046008193229225421815838376159511874432406724440479845827161503434300583081369143368140966393737342051985639553147278571896144221644345314396,
  188628350873995995956365497068193049568276913052224460606819583136604230486359458815491093094273723891422587666521570650052255046354255567708566746710622312059984743184880846491093329426454332115802882620686299994751713473380068414906123333562706174626139789330025780845662672126367412635186560929061273943921202263,
  280695950171382790803554985160727538552901434449981657685185786973665002369007793285994282815971180864242382794945028735404812123632958899844451375022345247926167445989805557555993099399854326122714510019824238785007236910711832405597766089482162138329279878220477828639042633844825135902941839183802157717321254620893792160576215101790373643641245865069531287970491884134519533246285203846278244948803955002385906079073417947816081652466591829352275394421604876238450823206007622835076240308356550828549941728078200294799831629368574772556812675529637136774270709763725480637169813468220579,
  1199509206846361708904626942580856245990039275311930205124320369960758465462909424093241498640384133887557821907219824345904608824198229812980703052970462753806447530205997526174192108284098902635085959147613074210839439794058757807410806345219427572624513058350524142216026649010742241750156764059645219248782492369860347563623470106732954017066291190186480502157671761797423455028763606233276780102777068036393202961273184631374224946122171106830074853182732264952160429632712713911923595199784200106936829363520742012054750786764330433314543373464,
  3696273120053745269753732547667187803594730346035932851210650009239995752595822646506010761926673075318497801730939617547811839922157968326649359597462583761869658177545015131222611340724424890854921538487574238562876901620153996392811194904737651948102545403902581992129872884267396884782878292725445128619103105959109228622767190700001980468775776880717969429337707883654428736473210568197007891052846611512454908651626373852138477802281705270207774410160479067039714366691869959610696585279770079029032524383779983,
  11390020935272231006622342782704039639255995732410409277456108018187547903921391321362424233150378317628487401534787102900980064589999472521052429044773227586500399396838442355088405172936499503132823298337022894839343096102857743413348905874130996177862193633201689797839818314764863214807636225665897859493458112608766460557015557594892067855701229462954440158861980005583930971038741380099144012059206506825867289875288351920904598016738130231557005798158631076630792410485833600134,
  588850281283389185146239863778017382582848407762844668173172769283763629593253758272250492385537515438621788669392417582397240575691678031124751159356988244713308026400116666720353670723236589350449087957697402118740184464966056953985997100902258079103616968582620042000232629510189111949539879276129475001918808506777814705942823414723870146092177486319346537576419956006067769348137701577430001061954682903172258025568203680279017984939537851879157219458175,
  2552671767747155988522831602174612758544031222257889532052652773898399259398129336282492045088732481603553099517163892602084121170891917085077484800244935725017276676958909293747110838057658803809638449422448503482056872688960994628924122786633138626189817716462068276902303437908865588276599599443476962289125886291229279995241032890589490830501162586264722315929884914276654585793919616633131695317452428038305734342476591075878337278643322,
  1451626997033147961200681356429127330318641038936839594355856729797935260751179427470134940542719249714241860584486526299534272105797474770059054909288314702142108448154374205830811170430299739327864921023350439483211961217226769161517525034236831069864613664137796116258589146222386904239564543469994104952385917746176218770165572487525254596333749434209328659358065298925037532508962637151125309239788593152624972915,
  19608690007530305370070213776237077212273612270959437092963493035864699691251778579380646416879756797441052621405007277117228753357006192794499593955359223969548011318897330236615924596036307173716806712,
  1184039348614287987397796914981824885638093820223803440747458559220972662065361979058857046075714880982346424903105501413016193942345318772778585172469260284787020054519401960709158545849484053219547473217043823555047081682079005545752072480163026234875173147097448040514682237297293108128922104087117299009491577695811112393583948357417514515406862132821741134331847500903,
  4206552790060015878018606780909612692572049529394965485328540332024853163197065172833060254210497609004890904635556765590495687920170540287866297957434775134972909255023043922326663402227217413280078545300466275997326264936864381173115020250400332261032569525419028664046877177417538643378633730971435333231518011432855362196480628169087574355802607410230371,
  53094160669227471304624573831841891078905726204652716212952836018351239401643694969059689229204961734736969157079084196684166481727088210200052344339196791099391071106944925822268173309017900787659270714029722093098894727794222093452675064500102304105084031328916200204081976426622063199433670757183260704663989068595131757065307,
  36505784045164878591966422804583261621177171931838964342960657736407912333293266338295369371639360173416897918311771677924069432045156564438818358508574039316188441220599150319437652801003303409975093215810202849919713239596919553413712939199904895445400803093823059650263044681593471633706058290039891,
  581255983282692355473948822387015530505563420309442972756233830218758937179567998777696263030951039977509320670191651074025648632298395867476055906737328649214368670259508444130221227678868892431817036791304007824531081249282371354113766135455728683571122471952976925692984559668302,
  106759863167701871585513357088605645263056924322897302442372031328489709678982582466865735692709115689820350794627581744964268431026221899414559369024333027185057665224739235597105809886818370840579459503230626486827856693462122973248727612483,
  73404541297331778189380130248936877478969374704464237146535605426374593767518588113997215030546247542025386441972186119315385116703050740823371447603871353798124282834681797898183854062073339226653562096189666513979,
  1023422999920109419940854503364378705359141912712445451355447471109681783362105976824063759001614103729649100900338324957009840853676479526,
  497657147783623879590877944861275694815640056838822254957991148875423488226825703787544,
  704288934394884
]
def atlas24Chunk_51 : List Nat := [
  11997045998641728364541529081960284875595866940683435915537273731078542223859216554245319967297338344792444783583714911131340210473956216158403736913477874417442150180849002494524957779476433673672449439594246956146630528402539708738130614985428426700039172231670578690522339137296132984840225148529299011814469076067925106977886620685583539162989401745320921207254122913404594340193613911304480352153890501053918466785166375094332052388521264518338012978117890076981987817150404411065524504375493103181647247818744332074750425258456986715567006953413065111061833067713430864802666565561171641897882437911388700659592650503064644285725636348157391676724723548508666466927343544641536977990851629545499311063185605110548386134865008157381671262926904016218537563029462002172544023371869470850025956995864577491019781162578204406332944874593428902659857895493533367571827067883240621183894754579278556156394893257787887009645725514428213472263594890601886957310629515644115770124282457533890560254720779094836904849132022805310437789334399522038740011205941007127675236321262682270942246332388859722413492586693438062145886160372999572995150585770761001058261871532746840133960543324960611896650,
  25889834865383609185655926698637563247000160566361237030155743364367428596103246320414886479993766964614550153656940603469740593478363689064767536912080772060974729474166070522960665860280088578265147200819722096525718717703542601562086780589848836554412587173524736308246734794080786253917380119763693841024261154609510844471196244368474394553773199114446682762267840876367000231901010186147683686660050007927033029665941182745385592859410036775817279863171329429413295049331044035964274450841434240237849080057922919684259479235384578924012974544347625236615618068320468728275066736387267279526113995860184139824048532003801876060065861758487615995670479298002757770483942140200767803425507965542165450985006810030797859233694835796919572553930955655659324002542338667047389081218763721655259125675557631129875292224472681770052769619971400291133228744478273186868746962158853080700806098209748299114964448857665233892393463001362570119940255934768997707659613673713497305965825179946155911214240101020141356917015433610711772066110133542596490423868402734561617968873649476301629317986563886771388383081003695412,
  191092841475584238400000475274594550110676217660391538438443842145216528141787935452215910802567859283581713216055244234800298649180398214249670016094413551984008002450588882324166385908727369899432718081473309625115264093537197993664081439154641085725828767506334146175772119435181580986695250594217511891508141452065250950584800964533227141725033790174925204642138769057985658935115094121168907808860717054830547429482992984906656150089892737134910366987780310106077902514800450634833220744,
  3290328165209726116195272541689252042306174289034216864652192268765105416668440922799670461288031968338617553432398520589306087615047266930081411867381348822054585531709118299854467417847778305322450168320842493749596780965783802528341718682661258955971810389133354593601353249085644398906644162908001983994747230695884475074392145798658448082031138168431311682944479566833648185662936943686653800820321297040183732724921401913400688992280632666362109060111120803258622073804558968304121860119196503155376480898650973904802520627586729116157793373634809877408737807235280288223441929229262801616758604701239995789921839833335190071995404771434226126626603154609224486433482484019898426500354652165246509433828399259112225119843913737653113675569749192153480811204365371113898358560161665417239093762753525800849237484307561415783237155765916977181232364,
  22902651839671995966802901685084309620189394611497467784325926183188502250671131542837073220293774292386687595113836209110565506568580237293351524845744829225317184999267329243635035210538361146646939983247292202511156192640853057169335038162364336464908784349321898699357502154023766962824447898774143904668897950214136831589535796995048839306604211903732662679031388885821565212930386083585199214,
  1026990427260746063969386420900308303447295215590024596345380889626458930369986348595323888878918279949801503185251618088082896514583819688122574831582459016034648764260237975750027020088683965811184941733374458673732039742777445528492109466325193415301386109471566866562033355968036635536517921042245260335819592405197291564367168087872066294288790588514,
  15479204156013622531952625676056980896926108381364534144814351990056686237473755501799274035502229588647248783440710846204008639030843389423511288439780032398160835044626676444226339896770505536614653068319578122565464112652275066896894751160465143256651110919871946936430401163438551490002375038192722436693403975734564288347215460045785860829856990824877398600175723006656527197438170206098205187813511458147497686954783097729179366091073215936484818482778226314064081843979292200611397667183079051556451012888100272819076279101084776109367386511386274274981289686245127152178251005252420815513682197196053478639472184674094072509967909242695900610162020578671202421945,
  143925855462828911092439677038086609218756133980247657737032762842328266655735690778968905495039803713670285976924443102291155252772314977812136793276247351016419614657468220389956058613803891562527935900407555784532127009174399489763070933914034663632524852811594715187411562252187017643182877409963076180447645782551563353,
  711447187340578460630914823612898767457663535655239084017187134759857830411392038341961209057981129578199021456420371591954904578417545981033502565226010438621388639492430357347171271774281058504158720587510822730995880534120898401959415206520420288037877953343388941073271360379261057956944,
  1199509206846361708904626942285825607799778357083190584031873702349400923414907286568963167937583428009004179642111988910061556616980152003828384546469502212033550344789707728719280129215967079015858158135477688347083330482160185461321000319214204011915307998422765317654861110974551611929715724366615780059911161575980075226613007647249703346368664372369520509389811396836968332800243376473486894394216757580534938383500933053014972837451788428802004367835790914918217927244182884431305699474741700515420524616763015780536295386465782806082343668888,
  7390967971346822892109196093993414945811180930557538660786156468607075365730899013052533372564302149259113653823506925173866724014998348230812060857422398805915464312516095362501824492978605275832389226018782885889196178484170700861589587466946582330449775043899094883193882066984477562866231149390681699586791500559568457399716846916628431928264362777713245229244333085469748835075260378168255421885262389658928730976936851675828197318058666440151904782367315510496341151635768201893160152343754003220395700806243471,
  106759863167701871585513357088605645263056924322897302442372031328489709678978741269218198927576103247625394551549296017912158164277621978324226825620517721385451287851121456954713521911241161593297784401739917867019182317563279060878332439619,
  32077417074493593973970560059936696117875656856424617034800825055750463387198515796835641397948128245193389417687160286858930564195542345145937725030655443068829933663398902942206648310658416475776144324206649835514429015150156764495315565899921296191226664006828625278687935667603277778855691352013039736111695093049007695588393695864991876571585759625916351987426623960912531960131286523538600206602326396297997801786966007568516231947333058059413367440804991,
  510746203388920739669187713412696982987315850804590940959272444835615285118867733208175920561783112636878261236721305299444684093444905126125923656858442489787713308282754491851926200806082567706746653401530755792542486784129642809723078816457454631129469865375200943957515701057151357034572851382738400998793272675110365235798371034524289391663691854811982028204480271396082467909408021847737338887894133556285683492412529518344223479303290,
  1689115404231211085949910746281642115943188281082197589887518459180260776062872532121169046464549063250224266219491841159744209747662428428945794905453483870482934729699666059904948315259300408375586493153807559064907310535209078129246495619913620529808718010140338481026744303300664868762439728531309195868647241011004411758405356309092967641448580737950235240137125369117723484916869162309970207199652774587240811635,
  384242736886974445486181111067694589750391924344634572491629174756073791899524947190396006357303817496817440107119193659963363995405906192591405716238250714781237165857098490632565549842197501172292691860644035719471314838395556118278314507813209655700040933816510911979008000521018069157114826769896512854146451129191060907515102183681674047482491530301833685567994275593260622784405692879593215782554736,
  15747103854402621917978669539121146000157879431878063606067273448476566559900412503005671134085488819329552745749317280078224063756302486654549848120523674744269534177036680800206494730317020206033922985223942801365468039210774735251787828614179624431456404261873938327590288764855678923823992522649484425036672079308807592283264179860528493667060663417550688996548672614,
  86114467390997413545312562175782445737188701781969260770234714514454227978255998290724568542547881082299761077077632243733943478784033516134693803920435515004277714869322588603090953392313125777638439607923228947468911002980393770590201260554749728432615478406651244232580002449117691571320862066712488429046482923567322347136947806754282234896135888309162347620,
  291831666490266491863760034695646484264178661390823177612068212405432058416580890973337847867144678433622989846822915357461962447999649375712000505825674022008832353714711048622234088511004393214751369743364843772465171826199964774173095564359793899213056603514347822038541856079657914774476243767382272318135890677565991264975963,
  899275752342453288867766102477331698945881245406128788639670865971066576614460896599834235752107108175451715328787727417112233848102556799242263981376416652681680066229709271715963108563018463889555172081997192820257851317670763075950517793070821328304163211822399681964120073521048392395151922258,
  3123844543890027421346956192984146036418095299569285877608839218982201367311369019478837632519839101367499246277467511443590218934531226316311592,
  31803721444123444633451275330381976560190310922078243154496629286703537977805935722578829386693450047000176919986496958987313230391776835820864445193790694438881565803879440808358100865586123354448028774700280872935666424180803190848577,
  2084749469845428768116401610028430739654415978124904737684127498008834360633487202003625814379143537680048741502381634445284166167963086369072467214607349396888803280971099138016302847858347366056464650709709337040538838309350463,
  3306127164840909533136901128974298737065810855601087040225518920173466705807111600477280166847533624973981964630100512101410,
  1533524483701649076126455591754041959563301916848071695
]
def atlas24Chunk_52 : List Nat := [
  349085448950374571053548934928944299603257784064818479368669328165632733259243477140900530107029942763462475062749870123741232009888968914997959530014972560262777977413018629352861559688435679630226029242862615689739282178015498138239684439562862631737186232171534521776990153221500626343352554262677660275351261452703048415989838159661246058372218129611643285061435962497823696433461126605871189073343842261358544775652724460865984610728621799075774199838283239277277056283859653343236432055070344473785195216254227269521689516580851408019759436908560125276342003664934424598083372453585715297408943092066178014848329677016694169240299558143220026894958455403090308457513848386911268848652464755457083473777917242553193701738744693185636408251036668324875281194653757505137539812497847007374424651876112170493161246436015318650919595733236957963278818459895055523533087012853910628746765708767687582572586134327375679596181039509623580104538914887587423381300729766602063012425240235685557138102589374483247809338401925671128780034109402699698969438609309118371279618091563260870318825855602485522943602489219586547776415797870324481682893172129274889378744509129658163581467757895,
  6790087403601351391824424472694957842293182796758745128025240713625157556491266738536357291319882842600264790805369380828828380473965891962458436470174063229434328355164121794562188372578348842258890184524825554871314004010033992031537960151177800654466036349151796481254589534080602359444971718149123163487903007707386109342852620365715318271916801566035781970088636536674977360363361732789534033480438426411016018076992462322108860021211271325314859922593418317056548366856648698763157304263377715876810490087965784172675593204605643804764731824937575382444969006783356536658970710134551654662715907235248567789578701895705961257182366201824074970400748528746409845593728625531000709802073579793014938307106214134408839625505631729897853753106328202636338162447052695219499154650476199053341478357727539261372943984914365146497875278695280048382545718350453970402802419266219669001550939643848912441491941196745511919880721935918048839611991689936887390798423356722325053074447991407441286025163494818233395988750800939209823156153139322252898548377450361769676362503447311308402882516943295534507630631296692461243702,
  8078073915443025953721266853384180418318052608081263200263887231060434007188879894418101862637828411447893123411207219354781889367933714690846334708676948634303293001582395050458770637328248817703088550202391867573496672837092776098776953076980058958023434944720717335944950354624673756919704344466254496541145614174785955595774145128788060708210232452812650584075193018909654070205126617518140747231571367738208135073403791023386023946592408478113935785675987788313305974603299643469454834253473071786995426309176828273971099972469485735370314247203870281811116758946153194554157802978266331623210599958291531798995895365900355529576769386931735046515438155789744818241184635687521031417783934484042369372552639325284107356716575244737726043808676137995697046970909198649349316920846410909674716330491381983717185729408033217755076786642096989989014545230535784292760453651822435244807093853431464344555807349652851857719972329128790424162137521321375050304503792579468238367603969296,
  1608114381381547045636242051008519383529278107595818690773268702735240106338123462243004493216639764985248134551953567361159041879432156979169842596212961800836790913818794640667086057981557738735165731710633435745595801520855995368348972612088514178735167745667555265068337577678799971639005310405403912632036572709848259463887582943604537973377785260399484979076531068015351481636608528318683024566522122927257419348824537065065591,
  7503286518443371923047625735114600962383555293187501339822885656693647748147083529984431575340993753051451306909878121960377284628533671951164681452716621426366725567587283757290312931330105189710022149551894737036992961185672498208929718089196638178460078906447929061119745026621494279852175827751205688779103254675751237086521318660618830515002722440530246704170025612123569947346695378028,
  17230040239614331879550578626864866250281194672144345510265969355252975445060143085224495981206942503385817360416261621891554086242652993289630782487116337185581499465015809749049697079905388800785577592230113901702819105643849847257130880063745168677698462547822412499592373867490812433875419628521057890050428972348634753152114482086020205045915460482113754212,
  15479204156013622531952625676056980896926108381364534144814351990056686237473755501799274035502229588647248783440710846204008639030843389423511288439780032398160835044626676444226339896770505536614653068319578122565464112652275066896894751160465143256651110919871946936430401163438551490002375038192722436693403975734564288347215460045785860829856990824877398600175723006656527197438170206098205187813511458147497686954783097729179366091073215936484818482778226314064081843979292200611397667183079051556451012888100272819076279101084776109367386511386274274981289686245127152178251005252420815513682197196053478639472184674094072509967909242695900610162020578671160462521,
  188628350873995995956365497056296914300454648549816915672647467907075829653225932628712308409304267183024044042384503443874460941086642299004905198026385082210070326328848949910632150015795843150574401649592581622032651452840755698852316566538118572358715532950729626579808541253682331259803584594906341446607086679,
  6530749312786200426578068183282275795993273273342582521333789971092576581884346843903118819343747326892725500480263191251568435560263780087475545228179949906354336018541315372840101663793815509923270117584428542325345239994609431902921706331709725424755298580213288047446759542923932909571542975385344473076979949111486131462332277333885557966715665170370989822441643095852126747731178281281334828515428443870721965362528173284165960485755630946712746842397402315696981467150544556446517571783991050444680133153871809998045987088708342316743774327936480348781042133391087991335331594769571,
  1199509207648945447336769648124631173991675717702096914311161584073294045478249978648184163514425066345200198616704632008273151199126152347162313457956853036224854088291211311284341702015004466333773517315199597133517930586635489375651344013851023203655582870039867562107225685431263346190596227485634901683126245147212321120286030729735863189217824358983912713123120221034723900351220222493408672159122891654507232747712582649355081426670933426434875483927428319924152253261658958491453300424238589123712396807824937302864689876337894958897060383896,
  902410429700621403748469860241853575816654524403962052667718200442028843558941929554748663363553536180363025127639306113662693840002664111244468552309196242398473045820514663045516279298886719624788824377424805414154080024861432408357965298291050012174214940292312625883145212001112495563523003647915825323267616717796030770163249419637889176024609140030138556026712388904784945752359373448284447610049103649013976731469751289940100657719392917157065459694323315599628930189961788007710714626866847401304408478862,
  437288399534906866014262710662506984312991098520284415882655783251043141532976403337227173218739874105105613921206427417119134509795321897596263997944989570454313611772724163651332242652845204215193260013164620271102691231389357859474299292765252,
  1683956338444596108053314756708537832576946441045910530699462232875497732277510607477546307766585591781931756103921634859836087520750998285425128824922487079267709396250891838305921238349755283500321025692288293354285017661470734564631909364052557894526132770804640992977325970560200037611056712858936098375420428571524154585587513941081573886864922853605261390971649028914665025890482501892871741479524411829118826368055085988465752778847626902441561213,
  92599420464542045090741495789147430930125206724205530509744954098952469319863280557499593994751164352194172095120591763344057374231934798920254045557808841673690186274968064014579496748720799374951328639108039834391814360126,
  12890294190400014047638419757807286809863660082585227925087629678466440668581875451824643670037975204233880038575968676926499608250393730678663732342449443577852124344479347621412809948629420583900737816384531889018397978768187951991773585718600458651745149050670189937752339716980504837029288299652342556903715384814717883232800354835989447567508021854769406580454607158802821883671894594308822604578817400925298,
  19608690007530305370070213776237077212273612270959437092963493035864699691251778579380646416879756797441052621405007277117228753357006192794499593955359223969548011318897330236615924596036307173674847288,
  15891895950898406709772775176798183100445738039220490458824820515675074718484708828354560661864820479455820286341920602304623000520246636791534787454198873305596931154250794105206525499149043866854667079745333996783063787683420537342580258979514982512809387834091424262225466771881679331421933876146893289384407986470227705840991441480691633173215229465018874266908808294,
  17230040228085825036364213377431034529085536932736202239611130741140151230811486873211085350404458248627180017397155346757759775793834783792542193142063705805885419726621099629714131496253280966756261406678444573644120166595857165335411798387133352736257009394282442037519956127135703445782030963775861292373963249868680905663815121419538182057700682223732132964,
  2918880299083853442141045706432373891205355477557965066398684556701559504610383062955397999416353249531070973806335601297795866408781952219003163919865727854432948565684710223077619295146797555466566704113075912153440227363143648447502781860355035778981452653735593669852568269677177138696550325467858229568138776839640290789708891,
  163609014247955566291226663992064373949029074209444319992659697837671554483202086047875032753661783062889473670962083530113556326588268570083617213257472158471872285125806285196145208164319932381324972480920924381584649682564222451693499428743780782708649719920480685203914785790162225913109957714,
  130887119380933330713560232368288740890938849682925204423589646116553531057530444116198118157788951824157872537250982734448427588507473005724661463614592749269161804762081933506681947869431332566510219173694484981053266606760177384471767897837503569752348003504143797123477765496466574415,
  106759863167701871585513357079852779122880243019720562703425584647774585697174363846914506393587449336832200911388487499441398206571343644532353610946528158247946081865605896768216735876525363937515777808268463181276877104381626342926263424067,
  328979227733377559739627911671432291536899102686571952824615982997470184480051128405687701869460401436268735182640990700549385518563357850871059370835262933834341354383354781614529085151908775968449933629983802,
  52409414663264470293860894987605310846659393731103261485673013519436357778136669460404279862778396339206467350121932685601733474822128716522061874351146,
  526696444348332065025339872218195531656546807358095505789804366866,
  198317106276431044883058269192
]
def atlas24Chunk_53 : List Nat := [
  349085448950374571053548934928944299603257784064832235164927655498313156967267092150425787673966091307401119531088016277707332805559695578358028534418316651039292148076515789275061431295432574966582419670714658839233073938650173403251710477726764498884080424125843370019299387678470341440605430636638347178014160318597590006386654525536227665473487984114317005399986405428951619529729845353375707682872289932847042465738105886771226292732068042909076906320576649022432952464169006116116031608314986830130837022076766593041148429118368019749475663673631538877651281443221221520509353127619730751065460110743408994187634023527129664709883322971069831670308157105320392823228525876981544545337435028531916781118659978137753672144731188877901303048877560563851675229555607418846695963201608820901189987309747964098877916833767763404598424913917799022510635616781550954160663939608283130485062306432564903564389981013116605024721798269347313469744091811721120835214661740214569500585757678725144834481943069956279918075938628728321703067031592487932153659729896745305881356647477654898856612277859887525884701782763303747817760288108481447083347539781522571653633786788128888462164102471,
  1657736182519861179644634881029042441966109081239928009771655615839628327999477829228646674803451750723378308464217197424251714184558556874190033885756851546030621588301122176691155527010648116625118530601743003865808824176169924689977448660309087996363688169622495034331165988924585193902093675966649118363442092653818701599355202637886409674696608571257207266278424819426776289322680735923962431733164959365623254464911121901697511345030644287859302266342051448382857082647866641969608523135845381380559878395959210500131920304003241996678728740064528149501881742740017220636687139092739844641352654489712154416797918800887286209926445089106029388412350609357793857217894420215964970147891966719103419385022391686304183144902037530678482341385557066160636025027989514078704055421982143364610180463789105229727898917578125855720403987678538549701621384310799280967605782707381250566764705471565193447092309070576609075295107792977613731292645218556620919739123428038044296332658875953586415189699380586373636172184490946802534014598261146510950812595459420770324484131228545529788992245544516272673473608835635524917,
  2507709274091793449963075126509365403649182748941321691744659223100562116746218237166161088556303188675991319102241082680951291451852869112646614926556571351698054771082132890506814440535308308287328224816289775825613515033171448277121670544716323795690274061607604169467050408892363271008577037027484366225597992152962912564699951010168762346423946072794808419325897711968449840083136449830301132397073258167998406260349813242205393259730099659992899740963258210102713940614723916154537970441817840906633296876033395780541481319048872058337697151439930738385393925954486746592350726634737873180103461259744219899955376897784872446966005856084441757377756122559876094965949613198688785798923141031374524414265381706155774423775098686793032861960529080901064331294652331661284003823001441083180851958752862094367131237713573980925000015869294933245220730425879970685495464916010366985624191848759788557791580317629824941251522756469441146049994809479060805990154316885766145633959770646576237843,
  47880576533639776115819004796347174012133826749547979338272012955932665742416297475569742692285682545314449139294425849065098556676053950360531043659740663454498070229734269376123373772829338927439678348613124308024951911149892876395340407655185247945654706405670070578363858644816273574639405166206444613559102154917265216854752300404047827498741945141683560838929836854129799549452392147019473498517200598728722728627637871445050244689346184406343804732185101649645687922086784504122942746023130940089707741552425052283834093069697397239474134019616902186080374045345237947526648774936079303977874292486230781504445474032184430281564779163952714976426841961936217360685732041309506552357265204267554646268085332981896137350761473319334817287304747037029022048291013504988198962530611103535034544806018323300657175194756730572891496642346217,
  22902651839671995966802901691439382614507382158360166143244802149497786460934917135244197618479261706145737646761309532108719233912226102726081090288908151688187966226037986953672489127475882793309487214411335477555396788677720771945838415579649675154992748928338401964971247211341171531561393465886392535290119998588211879217525331423812000107750569421365287711567945171422174808681785495472067694,
  639019878315784080637842038157570248421732064174187476424999665593715650881203347657577031489343271690498277190926987387737113529306687975633400270327052776155719585864471002443837498747363052554370845872780074062405281420406968584795600254699198144088216365191889585409240400191971353492930433098219970974024485925956351823239892139572887154056641170787798115,
  1064063446243161306756744019467101420925225979220314366860781766033384579473193632498904806063576622122761708424068662909874198193853864939150839510322066048162472265425365488260493984968299192075264366904270598539703242804414126326567709988951598774802674611889213901621945044467124599860837296414576105172333069907670296448484671923456582165921322284190516821946946298592307148248182672402120655117107378328676999921532528326807849484614638662427106882888915765278907869521712740652378984299518313595335375835290630672578869979520387610315669386097092857356841910348922924795045788699670470121041020198504208990991666540080130254692018172624549996442370408572133203129,
  3164658586336819607295070519260441522305688518090389056084103219312766681383437694192377261331359843067074998914029069633119808368200806456912364191419530730317061580639280579567815411758408355980842298546395605254852738882739252781830396495631153030011164165231200923713028831000950090885945024198161355213380887612001369,
  9751857182826118709335221766132595150789196142331571450109768786395413644673284504823259303237782483163742297738174556844873793055270179418298258907794177052696002892561300850570249724313463302297757682364716700909085801523407907761790585817503398361543830265694983927851740130080456707152,
  34645556383954154959650172251279100047863949119646762492551588136345251544726604930575562061155654334724483473777243461278166577991642621882088473862741560701739783808822224899117959287236558462038433070705249616408908639375632949008609961449969188472157414980336113525197900,
  902410429700621403748469860327221415452675090501410689307163832614049573384053650058742287685535938641029475965409282025788200477703011799276677584321277588114448244283033867891236149258566196525774822885074436786030148290348890682507874610396948299156134221535721309407769861974723556039237104488748544758918885756782299039603848682928031240539771881592018901345770546992903344435088398840183484084344724588007667032453064124196894021585681715026976517431844162194039799152286286875901551717889204417269317241998,
  437288399534906866014262710662506984312991098520284415882655783251043141532976403337227173218739874105105613921206427417119134509795321897596263997944989570454313611772724163651332242652845204215193260013164620271102691231389357859474299250805828,
  35098211818301279936855715778757446101201276296379183381497199987068039607992781694026444469102308950085143427044582391564034353898552695815929627738314796728818484665218013740063713219070100184938597847274367526354316377091533360146334587371298952698994918827703065835917503018342463684117880447834348168308539889798045026056808288464174196590985106044722873041615801183231925549028834826900414716690706126872831503869958296763160422651085940158889085,
  694069209446076876736202434515651711902651052749898331822802481133546032767307032940439851749000616970530014411855642966351277478411069985617634270291296538657633597626476667903189315689730528771021064269702045760740471350334,
  6446523397497264354990017783020686756577888255535674867536572952170229475638392635928007510588415874892469402045554589574304296523292481402917078660962387578888476047254704230052294792315238125276396548963481500251318334230152485012633191636963512452218749326535104177329714068925274498919984266316520880060244067788693004085059327189961565573458067569047834236499339380634806605206727554881258243057264818654322,
  19608690020650351170616048523383880712287792024939521507990107639280942440084385878725087134102877122172860262418760095314250063915061929288223551706841089674019742489529676893193928333095068884619234360,
  289072106595285153173290262455849978345975277639097078824557576663419612722136731527977303350904536488995224631321137711403473728738475668464578805564383348125162097540795157964233336661855877617914455046028114383350817461530624350812914022749554527498697940840335500930686535806993891362039021114956433115072155913205958366695848925128553139173075136149380881700639846,
  17230040239614331879550578626864866249802821642128314223312276100137372279349346167000430634598080248786428659171858987771868652492255638803595775637687221497161213495170746422237354891701430622282529854815147052638446164064452065753516013972045614692622341250035348669252647386462488564059460173579671211584696798589382879099892383209304449829576675488413256804,
  2892286191040961168114329261585206823993287273132959176795362922334342073449608203295189065443627628292451537715001767236239023353944752181326389221646287569383573947493649403555463306134192905140437215606837170474295170780270445148312386039809953103600144669350892256582157441463668154811321476120879941212218259713258511057030235,
  163609014247955566291226663991032548691846377100407270265022061588132878643392558598585727616209086846814080624515378783536707720149726216285502738803692650957384367666948344593259160289529963892691382434418249045630637570368475564648648513356653694795701998392680189506801574875183387978842000466,
  2380824505932913835440219030600046592721323747674531768900628926897065750137001829685687447689441368316903734680993999501712916049120664976124203723993154686058875597166571026844688577174673735590840405797948542481530598634915403842656806646028137514202531309572524117595673099133451343,
  143262892693431275746520198980381690512268911488421076023500582115875979168030358000641896738876608621208848903018992416856361521888497582246234120652332466254123747845573918755801422966713121523306043163445996805950935043432642822392532034,
  20851521115719251378581618630579758914965325613308910228259210837631680470242998359125206957275974752086240908809507790645286700826191576898390100634820869018841837712894108905657717169315308340201523979243240533481881114249268287,
  661499813136464057862106159472589107145977922705259054246242126026128711843575132725715162328029183479154513853784480830498,
  4699235390509272410037271455289051452187790949453165548177049750267174087034344996513764044501722474162953246
]
def atlas24Chunk_54 : List Nat := [
  174579996363052172303163811477657088543411307621171525370610553563226521165291944518205308569991953570583395587270491991670469351236739939677318081376281625753868002053387850552964827196822042129231457242376647136441527990814946981183504166541825393159955819174445745611351113111547283763534232875688062418548879877261712498086958570898701830039586789632829614215953445082789628266338222181049894645240754109216047682343118632413622326109270729719352366263939138612076710503333471820104884546549137104555710055861329298776646951219797519953844811810173494990521490440175624286667120480938131855007748256815035299552753879344907665917330348185141377730820016998145262429837116725128570107917172927886180273570228881145417125837314350917674747766956841440809606649704466377391020438841023924740091958292848590052360718728056395838571482425267013969466122683889599796850814297413470962780358655978811813088222418210709958712969127820243505417276324644349834199351732824009098747525060287602693897639790172214299150566451407040300032030790815589515429469372901060822540553971617709334882162974611987885541936717019540053067324815313872142215021631258283216059611345674528177491806494023,
  1657736182519861179644634880631761269838234560235700365967431795410552961773210486221228641131492928122258820439326515714136884001109398491501470546833633591913445515763068405263390434608638510437864106868224823932989970831263795759940259845780350336416775809552674888393362712127427788346028395345680604027365753594286003475078557550954267030477932796099796572211539895019643536174594203917915717865604966045522487993619956438194265760631409478605255833101194511932640547988409828917706330667318319372713075653604026041966067662573408741585194650550886728662200879509362645713897461709698311433704365422785823725797062745918012286586336087328671647767589240565346001147425755170766945422109200691894869575837843091181782409778150065332011237173632750934306840138720748049406054464812969468411533498678431378651207099285916911153451642373938519409278754640130158763104875877554964729734632689511852871682437663641350604664915589156334538529917078027816035652388950858279848552345867254989737512005540738942857946997413268804449426124131993052657996512028106698714053217731273113352773697976379685792124902973417321781,
  782716278683993040486401946843210953666416978496108815012390618448241662814859236472772623588248645063026777278456833997361214855159749529056622246958372293067467861532665040506106722083105367307054373488323328688666820670114055615489924812698791799311816548939883386537900245165695392159084430881274395713256988201421667399624211895767909685130270302823562018803602899428778488833558734293145571334730580719628599530700618660522742707306653830791774737586605967781263377246608917059161475282057,
  1814535021961148000785686666531321238599415542114124758019311237986916014928916097209915824117890628769381374367554643434914195326137605322432401713035907026791359226019433261358413413637839935885861323334645247461423037632463555488171868930490903782467334983404718575905075686017143739862868109496104555624971578440923251543026484738314387339429190100563976127235288053973053907467110766171723175597142821349491029376365515894,
  7627815917609983810529842121338325470383522451169092143190162390798125876122066053424469376575828160905756161596883337455407636263146817059254566265558858648491386634841620180564589611784773459590075371983154791422977007177221900750506157852867891210379748247238967095558042582090175439759930387425953220279271689582756841192633578883170824929514088992864991897698278447253854434670714202812967963079462716879899503496088413055084640079720826519117341649278980171500766213248217427266804389669820993997027723228640659937231373753111316040410219474501582286951286415996756630913662468498408396231189280153464365477957575393943101635947239676360521779548082937995182758167243929093471636950589457849592718980926514745650011739346384965563558515987364408401535397477987679347407913123033,
  17230040228085825036364213374062454177155360524539769405200183380234705139669851328055040300761391423036496051690563056225309176695668702781820104755304932547544304609173588115797007716166030924353217025302638991780216480868388397295378271958369095735181663579677814275996675675520864142584062997640690460415800363693884338885855186322147432843337195530305408100,
  13911710109660365106234507102310239058849475507336873116944172844728339069573248714429067790562848387951858530731671773248300703558588895385105479769520180994986551006963614644417689142518482014549026874237683600444805168187990014570301163151443926076571768894684772140535644314194839463571898167126649260987397072586881269514209766492,
  3164658586336819607295070519260441522305688518090389056084103219312766681383437694190598214918738628850757300613437872560848644584815950290805163516927741077624658753196095839278212142021322677122380321179160443872895480780842988565685237890222670441343121827919905612061835732431877709997782452485512218032139812045360217,
  9751857176301215069963137150752327134602625622205984846216093322401377537608447657387358698897717342213135074150376120967012484042783108983199283299053880462238541896888684630981880884032342552318531428778989009649417536578332771107099808440968198187829348605436308845120129880410715870288,
  34645556407135269372102548026264639527612947229849800140060933263745690865404264916546022400075592472863643669345777824584293896210390855703675809688981762687393810585688009483134307073435433881712001676532460817199009906485537168693876666951603622013509521319847249978610764,
  902410429700621403748469860270309522361994713387678918752600099912108338036089513307131533673504168778930127375717680065383749980995597735998378807974263613737709516002200959771145346856549045618877328732317929336639868559607909275588670631039465807642222998999653806672332247135594942573944895684923127104273219228298151519230271166992671012884711152519035505209401338782819515740529923876222629651573879766076435298516041690348949236422079468806624405108038437934151551976927165652412210650946695500253737538702,
  437288399534906866014262710621139592339726193572896148794146696587516900527886616488325035043116106974192323540883416722351750289880188957302987649853348325061341281478925773955751500008716880859867095435825358224937542026273452615185226520351812,
  263074952386202261339851558660232990606929268571187141071714258477316151855322799528203207437045195555590894761041539250624447426990097382608217286240306365548912503281361786098323295093245138098647568507771540261778817690564899696829420656307104886972257803116583906573818520490158384160920399577741189591350997975418974096164962214774906144442280829728961834264377415156270011021936494417342524168665717842025189559828347061712948408467363072560878717,
  4442772806626387564697644293806002711282548544090211667664323966198158178906887281714003966597132503855845442098895585317635032968267390409213466599021339938771182379459976126119595378093617833338547263639723372904271366011966,
  6446523393183937858401885515705982679950750447004121859973792346483149000717767741429820266606440062739123667587019047950362788655958157407603776535811576448064049305585977347947153875508002193408758023662048150486801409829864363464478877514870361233316602131721326011373990630746423102052764525058725150737616905016959608476468639639319163461877815776498500356461820217090368243143753760182311067562941947579506,
  19608690007530305370070213778092055223321896285691945508670478901379511906436857155320013119352533931085946126557468041549896446228655440629552325144465843191582104622927760926028207396120624453983949880,
  289072106595285153173290262455849978345975277639097078824557576663419612722126330773771782495250728318507748713657327821409370392859729295403060573976504028778285045915864660804800332126783397861177900580672074540667959652035890215190667128947046711587678012485819990066267567580770380805092090512913620487981129156236627429684643918177745407872114311601714228050809958,
  826669905690505353481784811511824633679831321990765151905064537665711280460395226852671550982334683001642334100599543772886606854736371857962927121588012004999704814310642084721580916074099629810335670314448608362420556143158336746630980253862616607045079131929061776276778019305215428277256979669520023293214157519822108921263429532720974793635985293090798349412,
  712617260518518894691578392503754244729550026700001061348804762756735660051740093348853016548488462455843018117567348479329808783896504251882489750421815927909825363571970570981791421145449374894519627169559793611915114745062983918151644098755439324426296757000809046338630061326499820940202322013362492129317149495897230605402,
  61797759142346116289515140750623221766691213749036811492522676506843525131487470767189703226736021862531363226290343649155288185422268616680391651711613286417339943563361628815278781047348338002415910262490174460790937107143627380262919561149009349441260682782759619477080352809492177496859410825646558084181,
  8458387789051307363195842835585098267068616969930811745455393366872694162213574800402161484182020993713704628798395504284808082003517470450825870033938314255567425475315794384696715987207930907983909432219234852826862571869383038148440170765089606014581542687862818890827,
  7336481933291432031004344576419935304492781813219263488850799523380506928669919151688976850033212093381773400441460785786879114494672131417519177272747040296810790316939085380492467472554214663833719290276724440622377646174212734832020168947796285609030,
  2187680528706808134594481255832991722578371216504632030576172288013708973534123515341125688829692955,
  810995840436035139668416037510435232826030153944916262053965218692734013738975876872030233655597032658171572804122903213566435011611722660276966989787287149164404153390,
  579236890572912937303521816754782627387416741658706330544364325906,
  198239657081286813547872918536
]
def atlas24Chunk_55 : List Nat := [
  85225939685150041761120345441636761021151741927775402741357986638423957081640233228155838452823559155140502642092520867901877533986449740547962277285292055024795982386209643108706341534858669886774864396314327954037161569956196370810294635882010988056769794604430670164001025600716021309797087028317719428529500410565124290134041976983981199440157365184701154746442298875279938461556802874258758264244212216590910107490029125662107492699512645803060990120053255351783847614891783273049439212760021402231826099688631247968621177417525884521198483805455353985287076099738008098756833931996428918918718623951419284939880791879626846345965939632728241357239981001336729477873068097314533534690636482571030639999825886999058036063630034753446173412781606683309560193319259001088259045650513343144565597248637464322503354818971703036142181030686727271114198100722456733697355141152483455025660099435883779822962608375675213042617708779277019986515014352962319130982961032651371340470780266187324309184239904128007290056296805459829316243150391560165800464235573773747991445084047162806947166085889768532992842085427990627553543867804941055239445310604495027433188897794559697528651078,
  5664522074304810898297674901545207357278266949925513833377171874036957011196578771698076014330304744449764133038807220271344086576425962161020959039057254472431255366936972466340479519774347074786345101396744979541861803840937577310061445489729840969303849091489798199412516420804215933883331475186229878925878580225039242357033778798142572364832092415412401468045296228967354895306107628921914139847494929979811240128072542448255398705289170130727066536057354948802067572407938473192726433836506411541880787643764384005389384758344799385128177755387392369042023719636126,
  15284464578814681067701239281992759207427591391191570387329931974968000449555325570038265380600043799668001587467879046754464214885999252820558537135640831545371868241572874080193239466102774129002801897776319414714617623274025566511049191599366964000217489064131550633816114148354189340825325875214149544394590129916164067043697821923801269789649435422429327565227671175407359798447635095137142820524426006279608956741305918361551770291497317751543790869427242120358525761494787205,
  30442846003006923617149634908492112287641834000447177617034794921923474637348178003754592605073342438107162448532018167198003972668590750263984911067532691469830295762570347547846296154372332297725220718162325557071787423431226008661825520001214457795776388258163098030412452738175886190584508525030031004107431700365015914923521438565671877382103945399528507035170936794140526509465445904045394717659445298171605885988310265972657272,
  1365104427318095920491391521095931045374313030907518780729188167993349904870512784286241128052118256095788906841443259822359577988600113562740860594516175624833013997172571446160781188218143896730646384735063247669274154157298760140049571838588567191620879108347196616210726843707024326521517663531310794743216797232081013904461288605007782057275576939968409577106987824053375376111871986796,
  4317190813890131994569056396011389133637276712962647445108466689087075030728505746902940933157006034883094154935743452385389262065933055332129908630427415967290812042910329887664940000165485150915534449781027165588354214825642899339325677779170573401290023016629135239320408692988744499989723259544047963631011523642518955530790070030163297515266832493137419416125364932334421431329438586843535731488083391645155096493352769292988879928300945474596625485930367303720485504579522061878456146973796699956738028975939949889557854425612228251245459998837295568314411807848531922793661735867290598114117789888378549749431043442851650759370480229173471681822203583248386317515627909546839196572033750749788894745205957,
  3247893384415823203935612522957701727547200077201679824966414943754440455265438413071772926486628557219784801805153940626209533685673465236104503222784085786544162842263866034498615166535088246871358793865439874788986876409957734851710397317942286624155501194553721303991350434701260278593086736011074145643922611044721617278151427975346639323919916923199382567096706175643733901603260915492806614942145415932130921219042476385141942992086333171293217100328677071732906041875008329072687195180236038273055818847645956165018407981069319505458302747030992521654705069281067306485021391262637960015182462654638620579183449752463005014008497365339912632800654183863021021926325435,
  2119349321291142054260260956341633059995026042621090879299354574013453401784066408653275200164062880765836597501837154479735345880216395721847963159826801060101535439054173227674689136437854359532398493346344008125785856357776815833685802670335787671861392992383080400936880751327693485485342388515942513620904167464223885194114145933825515958680731763569790319083053347223498818263822424895512056997534975265508772265003861886678962161267222898570108047017210510726798236612070683966783691933682741863380779774317742209083872115060483635009388912168521716641182896023682125886134093440768563661133694447479159499939384492,
  670142522359625999528864415808701869424186672049701700639515362697566411350036683868904294649388915741719286481702406810442536220599605086464715763521206469235326406365803274280572353507452841701496378697206818563484931277336533777643350818940394892106292503079850062410330932750502944592621197241427,
  17455156293673814927818994946716964993612150558504663607519730582778811601029454994905873892636436883348873125989343479895966876905272852157245539244094577782583887619649359602952756722583126468435190348985939967631071176021293124242413978233676865036807266097339006403951020688807958609037152492186162890533109352544804538182675117592660418648467768755477464673436063549846367209055786922120217065660519223128204153872514153174631186233990700149422079389624134919131241925737080565604862258035417828802001473624893011889415841297615271061,
  504159199538904867362728287910526887599743424053836568919145665578406701219890999816893306381570714930849497612184699760919450656053762663347352145794664760883088347754420410393822175865945239717203680648465144306614112968638848681640264247108002414821132734747721,
  26064419718677214742556971943159053155954942629148488780013790927300856483377057599032073831442389509695706097294947716800376420901331309481353116287429345455887653675588260151435374919047584419901685114598432112466599055589267806066052162,
  449300330644075184322107030683742991936374097621397256267596927795120380043846922019292864896692544195492806538428147037362526252710324681738232088864876080331014520204616049757707802064895328742773625397368318514748515465456929729154659756999788151680689578025474262874199517243528965934299245728940533689854166067595282956753176238456140371826338722987462077378792638743277829176606637218656893076390806774471317130165160605181987809300732315463515774008783045397633,
  167328880799375582312091414435779038191377345717829820147185493329228169033239114167084517038989289773148305635102080252865690760199871516096537572982009515767495942902521050898163443384247279718976471554223102860973378341525327266860665249000830181467998832364186164610978070921383504094027125028026257283084737021863175312030971870870321541061545258188224390959715854229866125138555357487696553504383597924171926387087948721904700536,
  443001714345983398629318033798772485069900106194237609106363928351884795702417441273921666393317178608940416344438253012857722866510294734977528622443729844520199959075920120282412274082828129471920298691090497630444966628079484687404825748491614045527793570682437129696217117537763244471674026081000079542626080196598751710339333533314021724487157673565763142318141905338422589303031019046025777140323111581919236021550197,
  307393973402724208163588085175663121499231898417639076824373137273719064902864363814127493659725428891537253678111794194576978180576666334550911005646448375807755098821524664364198746043432100876711091824243062727653390389720886709659966637642811127052609612252928991231461385244110224326432768993436476503994373326656817810045353389609580331819065564308864713305827296158383989993291803271386221,
  3903838255029853073714214285987027166802251568770312695748008363386411222898440875269660680834841429575583113628872567975447650803610564717295742371757856821323303309954391830445896354813853292567153000599158364467267476075790494107269874542593702813761445866108446132663579667475827610211106582022800921613522938066559306884955042017325855638051984920266783459877555808775227777967210,
  5644845385619976488523094824820833113519108850757061902282637096559783856205261418503632204061742366106045147465580022079546976072414469688717348290705679230741047420590496928314770328091885413450912629871265339084805951247932002669740420240784189896699640854878472853155453173547137842604241769737863645402731891988217880518291921719308227686940530445410,
  64785324763000032818001071484398014483009316614279515035512321282211368957358906512207974574205066050834795406134394170164522524857148222589084305775773065965663481160372693960359692894775243841101995851234458156196022922215484762941548220123684627106596002398253642601343599114059776457566222070011232564785331252753837608026,
  618096945603877507742423613840461358124240319500213602445533786186390962725270995028457542403275031644719326021466222296873565696329516728584383998176013311956809411130893671884305345794531820081338173560704336734193750699392168690846589998919360784485324395155362861591990782265459122299747660428069887300693,
  46491466729794707715827207444240661887333585067014138379612450975265831076016874933048559320540368003462456988830915689825995021283468679979848181225909697469485166217673414419278327835405507088154083051736385965979221100740779363793021896290670547981468644338138230803531,
  40324919384384777968344251978416782961121086158408205288583833999473837955654461541161889394423633761959224674203945954875818467941443904054686098371382689939803550677890152294127479000898664449223283900556563292534881428380266824637150326176440972741702,
  34198738789620855155319402129709977111697400075373635849879137120794930080411413356247158045764635,
  73729099497057575287579630644248714083660029028860009204172350787684717745850715786330856459230380446635250070523356328495785478101781726613926134454935119586576583726,
  210721002759087215394213027013251010758983026600798428830130773010,
  198152614422274560247294073864
]
def atlas24Chunk_56 : List Nat := [
  42622069424573284253702102407236533602369337511715794970829859193936742206205731853322835542119571185130363022925791846364802650277274856358646659159836296904050654077811348772021349980349615182478964999706421477882530031959633740003031811891249642426883407856792800395319134353862953396253511320812390948290047981285517630377921416479396092099512458470506548723710777540214777040316341410320695987009475989815970591386329014311682704126123727791278681668299605782150470621004777235779603069390952344280698941485257858777660018417472994924052794937674136655791416357297998049369489725655995968292803442507219566077822303829865434678436563305190105677732318534789110267674737533204650193618886137897928592072520557297208740914482063492707198698232647201610919349576249999240014257544700252940457663978036370002482108216494163911064832404456810509658624770547040928864719587874993088139270810291080140884070706543697234292726951569624964240990618519137940265732536455299583117611331908911082209912239146693974226506834048433090495487967254949370005440238076773031073576816021816084092105650494516962961971833442830740102931534785184987026236108936555730030107921248287642299141446,
  35178710880945051890696533779810842572201481744841429474848775073553598870698371881821565394788685703322159053847947956947354967748867189596473909346495085961208805763296037202889283918979856765827222864473912034676399248895345396879013984660230014617110505690343688209951184736435230309630683757154529429839794087631933804583839425058748252533447101109051737746274924845766490489470172326681443879169470536956666071572698439162324634279161673942124178022954955308473771688167941641967833672859911903488181951254872548377641577428178927459744971044138642745697711147832786830742622092816869168982863223965556027443086412944264486293612749586836363391790575441288299455009640393848334356877180643591264197745983725656777267945948524935359579047345897055457494568559701396797318735866501036161704613142800494191080533389333643008205356893157903802281144261644837358987866791812286541414947082811039265615078465790439445016033013582606069503809366689469264482014288922170836430459429759421373685331438658632295611471852361375956945575256654597247413105216451999891560617689140394222019697099115256209863834294176336262489370066163000,
  11955372202307925075873800497425090403148440725313290711777964797462769505575459678716621688732644922090018295099042934028721404298871861186956810802915494272196724753483364110218932480577942629145848014342537081098546476616511168467444026943248730733289873252914860302148390049323341628038625986612964051684398448546776621083020399812250274067214446720342776864312531209550265484867801228604216601999333298808145842916374547686291306011926645052995870888333077916417588083926803913209442868370019637318885003383989214745534017260814255812599125781180838991860605491784110589450646867375386191115391607904047298287709105617681442407828480536342903381473356573848177614261598776499318950177235708153512624597325008831094418102396935931310079770457378067887804692865887740292914974869517386399704228675631534779891275401545758082789686205223354934393659895677580296921630014884290008491198032018042201668198966720155445100074480735523986570419693623450072968593341851851514973454,
  926145043672823146097920672752059193373473982058766590349784598776853092412654732903474977486481645865269039919901178614857978459514583259577172481562470731999466926842374972576991764401440080942130853166158980143875358870933193668909128572715435140758556963916305818629962361925944888531171154901968338272444192039882646113096804340854461926424950379637967794610553944323606695095437687685163002602147767287997385660064546221795938683844744377774551877999188303494990924459144950583044764044679406575378922082478392888373609001174298323430411784197038193189156885128866965625765565993417432257286500237072304378592665150183607145436998246509684048058100857337196079726253258611960320552556289679643324172789305242704980783509916727486078296850303580353217858993052141430506894643694110665503957632269640326324267225112984281308612891900277017672558385233410996047088,
  909112384324285371401792181560050854043449306107337878267285022093939364719529656850104186201283257160483264160759303982409037126487477728838412097115975284660890951185411060552940311025057523652928967263246075264768949061895276265948716963610618719624777767797405954018624241292576090403787168490612614731186436206438938613884975574164419972869226140386597020339472937822668949137928501058619596372263598665516682122752153493242476418828872137466634190312963826900752289571130530858929542576491162643788464398745030617658725140665756342507042861422901942320633500297214047320664543080299265855181111480579098864870137673651646600189860658087480317984550449713682216033634916971018754351480254773126182129011299991071592256078881176723510612955112941667792796247706988300995799,
  72430442797850544741395886053792867612842128740855362504817421957355598892474526262133030360760889787806111762652022975130050694867361629840880174934199905189579735777967540944310579790677605017362850290815661001411908870180424920030081476042140379732824294432645806780113724417160311940750559561262770361225212182440271427411654787375395036681621327005863903866364490500533725613550924379593955939088518058888739109379532357169877955794043986933575920621824056593389407231421240231305777931317214876169336021200831706243701283705839668871563158333149008831849135024215878630322288064156704137603283594498215510602601455944364183496027118064738053293626630553007462443812872961949973625267912707265349620112456684004551,
  14123333141184693643743199798815440506297559808129194199325340371003663469560983873651038952677213045086084463062197152711567932950208701874249211684103135606597198154601185916225161769557829653724844768603889113110572763325272141648942688640088450397785612522591164990462629164209021324167210716402676260933881272086472025894834783959892347564134458286048847990669688247462588692667666482542656179926193760819043448807454453269758588194264656764827044326759468675777073178495690673588686935046909189440843294980664983168929413590377315430787057058020065086760294046480369255587089736627230252093196650375283144282573099409159307319446266487282892422181505647089805167801,
  3164658586336819607295070519060857491352216536924365154693791860930079122471388118758367997213370248700353212143966975851725761670438185639208299201164280871231107862355140400221854679114840663160790609921146636768549830904309605340501676797978321015227549943700178058794494258924461194344036144270213299906484073036106841,
  46393857879128517403442597082326252934646272632509181128972431895661168916386779170442739223676423655779515092236391102117951188083555541010565169818259264148298808482520152480689048284627318808077320677461970999697316029208386651703326768414744303597505704071943119200190805374279890248203268381162709542009210151597225950740046494750975507049857741778408671997053552420972589876764208551868149389250479569309575908935748740663109744210623356693107930172437713366140705095797888123857938972523709699676533098006498839859078566452602324698561637708467183815127384221965880479,
  9077814413606702403354238857351449634973039538302870035913470517499767762970983962992232394890016077642538159090087116932743044671568939194476674331541977580279479185139196958974928596385764554664131176263079717580605935123664165246085870275097295614444659966991026920054572733517,
  220315046313628272399528774461993179039089022419279628772850564179488042827437485340024562205996315279181613775707222946980720705955866034856543725195921065933991184533671456432561863230536269514433705785554216331578118785818816546223756278733957314022492299012087704098748236863426795833569269734516725547009066480772532109624719671707837664470670177039122441153036242808586590360856622797747089520083758286479687991049405228845336976860534918505379127996359032079652185219740872850116389321343404242254050445,
  46653525750875058203125116034130787677092986266079739485882378414296023854468879413349575769751168656491708306320041778426067048768470045968812747241266725519366464512031172949746835576993628310633725627723526662236674123455055903314388137685299490220387433989183721534409588369750656402604882874913409872416099706426054557956919218935847965161940755670384598146854313981185650012485565223717904568955225546847064296488085130743383704476232387625340580308782729638461245680963902215738503,
  588850280889393326577094704458535559154689525779525497206779331670905423095404654921814957890582954700769042634586374612910664981943334109566597031093649610134478597874589644152500419001411676512436653976697524708748249079393599760218779007475619993757563106510506018345801847524613408761328583840081874388476696318438955550414658472136274659387097823480580519260443695223660940353649423507238486193723606713511739645364751972973916077522295134200537784188031,
  24504789885316802364152896286520085887997213882712975183668637078888390275497085640054811778341326742984991231117188506466279614262035440848923882366543505912234968800489031685078534622876836270738873655388136006575732865334004375685354307120033742023604758590294528301126061277466943103515320586432587855603493933035121220536348321781865872426204774144647837834369406175605618422421430323343836665728659308357147185132709069708154897363385466,
  1451626997033147961200681356429127330318641038936839594355856729797935260751179427470134940542719249714241860584486526299534272105797474770059054909288314702142108448154374205830811170430299739327864921023350439483211961217226769161517524829304243121878774963572908852654765252583639280680501771706687374929313768125367182583827908346681369891156306975337595869593577044110012230194091619928143279519267628317155527795,
  4031984486412672384163205166414674932672087156100060119121000595896945400556200855986307652042461363922946361637537357429858115408271703562995857601634653792445160626454986170500376628972349386839925798284528343399607122542755233377811130834293314343218872265990873131645356229705717633110075596296802911947254729895509184097215033361181051086169160864879500921446408818323120984480352256383065205525615,
  22815789242834478342163750721063263663064427423639880954942727372232592488624979682027050278449468982376009889321816947861916898416517410672926967558140436819791943996303873892711080646611569717,
  247496463192617047831730286978443203285126998662747667583923470988522425634453356166176435510178468578474197077963407732318047830817851546169256606281439246949129856854527024,
  943676006059191384545766286588927995160817846900722091836692485811649577793977474078615809532898462820597079160581060321808247940416356452635918438896277404342426991662,
  7849700092865057346188928580942382697697279982963293397840912914558836253193467100411333583810054017985185400092014645959499579218952245453077524738272572034399316269886280722887199559878172850121925123407188980026473882708510428681151887236112926291932718499322341255779941843151045014121283517522,
  2380824505932913835440219030585031559048313314275689048591041669542506550255239687955847004431548511592177683262203627724909277751426652194430101936503963238754431479420576136810401808027090212165660085657411386573667369817390507736834821311009781417607184243281956725794612064421866575,
  143262892693431275746520198980381690512268911488421076023500582115875979168030358000641896738876608621208848903018992416856361521888497582246234120652332466254123747845573918755801422966713121523306043163445996805950935043432642822350572610,
  185159301975162581770902307645204107523999107325975503293275004441539074236513373590272760134179848726965663737823078569841452188967924256221163452128466331670043446136376140514907272186128140348995079968822245640183183324222,
  14892764737598327627941827862587214700166687728960029946108224555932709821530530124787237713486161428294859083001616154888051747,
  3066394168986694645635758311603352795641134479883518991
]
def atlas24Chunk_57 : List Nat := [
  277422409683168703458809914246370257583378110111269716479109296460686149013581844180737174205345298869555117562738277232031186958878045217978689555929810535580275985763044054147151641689886373303520671717478590703855205078960135526563756117715183399987128970445304648244011119069990025703375904938634267282403334803181273227554843477379838134022898194441152622316307120060950433818462954589240967216819588797134018197461057675358042837919373657506099185332573793032917992121703879799286153132245512220168001535371738571427967432463408995578011715973936354963336885446964770104879999055039651,
  55612520501688233215715947983622542571429994567255072702639103978041363100590750993224810642307256856774573165967520411288655108567966629547117631251304009016924578643052137553765286418092356393472619078720149619739040157269547099156921692110245307832506187467966282574632378888354045465817442821768325828686482836582765015586165544974677280478095080373387100367732249900262465903496591772923316648892793250853362916700224748451146674000222907567362830114788421202806327133648175662493298813634787116088210214069484277139184267495230102745190522551738069113702470430182348986935950686793539354806990241039288743860026499922160795575741383741988888403714527094818535550498268560149358657385368710945303946334035420631277212717258073266165027260476384919398346102514033404713370704687406879201642684058251176297163860663482720087887146897982334709598588420991379812980743157346661447764178398970963410026401605612755324296779008753727488085797694973488044940420919865273417676137287070977138418685935165784967504864548976299836619171371539523665994588626252574155449041858564939503969997037638192587020658898946341515087056183,
  1050340408046071514087154953837270760075270165011502996551425769510276041237654737055150516451938895611866279613609983300705259919002930546315754775218862199833877028095624348402496717875326647343070707893056432151186301841715012070925265609064304714939895238682922505824132511119746167094985156521397588634049035637029054235568536769106532123997073991107166508222786471881863836992603908834494032784537716258284977613961402427105772115406165865833613364736854578534617023046297704796807761032,
  7432335449952862211218172586815389186607025709145381583742180180504956891147525457770641298319013808087697489816957490045060259380375339615767598475460786785061837602607743027926792684503768565885088140303370058967880585780929893383300286781931051374385420823289595199682213598189574162275930493576920870608186137472962175705048601434437512283591961558494481837566763004242867746393068177455296499505897813924031001252531861228663,
  10235897095270973057017956972525391044745560619600478444897718692943372467435368323483153587240194760619428671363683802127038948143470026600124209041497097480164607990384340335597072700990156597772841442541004491362824074049416055472403300127247149187166439619325235369316741933439119379887219454601867482210663218666540764658565442056759627767736836399924679017858055836033017913395872478410851461148477772412321828758601740570986288697641277291936429531438245232463042926271706355550654782305889788925120676589935036544685916202157948453387727269070676235685628712822212147861729801026702965772683072172402882555160957835941585308825110881226767414114493776168599072539689681583323926591119901953239601105260169049598414638615193878098664494908028770232079066806801497162208251096,
  23121286699499423696990598467372003589562431490915372408981589320479711259289079560557192354710834624129358207999692590513682669959680485347835809841665563970991956449236926103847046248861138558822256182930944683795801198217043518736038514695127833851407748218438591675256063766375418010888025697057254419144366107612607989754858646296005791594046918945320035,
  56982364609168855475136541091062739185047451678051832287003331972007276828962216098533830300713486589976841214504693742405621082206378229536489569073818965308568703574140337660300244179094689781418625215124691203112599010032312309477409610640188077042856231194569264955572205443113730975804298537866025019687875963142243167295887978269789,
  17394522815362601987347603358557940091492438121683824488877202912118665825556588878145200137420242046131665394779926997994530360726848189099502887232362957701790444123141455539790502809040550568029953268827001303240006253853664280069120527149080394555346022459672635386622394248706373548854858869697402973684567707730146393,
  31135004226055633509549905501468343896872148905132689847867936527288703317785016916764275754250890036385620764855599740039955768977146777364309254773310053295299783488894124900305658169723692554134234207152011732885707724525355738462616239509988683076831741143797961828306047324233316120633719873026403541788328878551133091938754131581214286246455220482482862428951885244342137581132562966373773890840620472507072612468086592275441508560294809631671017156767867795056016419400520480297761074658840454746023220238153257586821375877920024195095842731300168217834503767348382,
  40240257202027900597584607578846444103862101664580667889033144844391677454188348143710414165334879087035719225362702028545197326129082871683827654422173978467230208564046691317267525655796358838215523211170783113048697642806456354884846945630520286703948115114536329924702428455070864184042345567256594078239226487556196308050378061049006720045719866893846879647859836103065655780918783433729523158193165594229925326195898227188229140077598014650808886969985612722938732951190728566990813256799399086205214323274691872349743060093721103718243695295162305690,
  4960092338560394738508938842471004820551498111865930270188738216367373963549336158865992776246441981530736711324471698604090813641609774079945261327006114599448469271954806083222559200530469400287943168905670812122011248713567101674502347262875400087494340273443046476483865702475299680489314340907449836741717387964333509666920024064622014022480619902982828370097502133939164850489284048470727623266904493935561563619762937019819929301582906096910476919290470646086111931416690158359493160145752352530477780831374,
  256430763683122928243934147369369697175215738879238762517846791039478367782984267299710822849172326967580934542124510619599994648040715746615195071992887187184668833563659076337459052947184085114906516172139545841514605488438561120487611654751559121017344717045984838410996372104405140988907186679299305864894761064104412244627662369226901770711581719590414938736450292468701681491268015068276281525705116008180982474510467178024939004900939407292917271042689066845975652761895838235018375,
  790188298303061376740137862750035477454980081961024009693841286198986610786943441444202789624622222533071751903176021318709346218294046518821531801041930564033502430054796312195592638848160519553942288232599878560134549421603133476026421981881978863315718156002164232982247347819902957425566536611607151697628479725194220106759422681153948985848695445034482715776311244415473311095571458894747256871265862352921807754166271435843557150068610469484833016958,
  92599420464542045090741495789147430930125206724205530509744954098952469319863280557499593994751164352194172095120591763344057374231934798920254045557808841673690186274968064014579496748720799374951328639108039834391772400702,
  6446523393183937858401885515705982679950750447004121859973792346483149000717535796860410400198758674720666670582690825004670469498321176562621084695633323486274638784843050852220019100642745986149949701409530890632594425142023478837334685971939812259340879095534143937783195885865553887984839226633383960328508514265043613411289689111004866888971364382437544071872484746535314367139690522602270783470073938971762,
  468851756639113156193783079289473948911150081650755677573017689658667569900625145254936318088309106886237360993923692580693437266021935121768499437856096126799374290003795158336914216119373086922816943042888819228721712174174448735602290680981638922937686056475486830924203081484057821195121311181569116273377241683778261568083638355114169353420464033799914498318730553695544998683319567157841165986927,
  285343994728905168741333382440455566571816049268228192420261519668051910284728780670857616014542244337514459350568464682397152549776455166203953470617987098660494831258217603850293738593410101,
  61213399604603413580023433031815980309047103283407595186522552598152382196191575332150487731042206637849015062653970235798963135050577567560568274537316247131482645796389950033159282524184103546485711329084673958827757105471419687597651611532129154601347080993559054155387811219789609985599746056430347677396673186724050893331581203572178458512480,
  1195342505944131550673961023443705310986670133505210415533338735003604786457879038862213549601377796602482661852577969156504897031206435697821112174389800125391520217736670687054271569849036838761279421354537394424444231581913403958951282145730697229823676955225102452497299616108066216261997114680918598770352764577080231460704638044,
  163609014247955566291226663992064373949029074209444319992659697837671554483202086047875032753661783062889473670962083530113556326588268570083617213257472158471872285125806285196145208164319932381324972480920924381584649682564222451693499428743780782708649719920480685203914785790162225913067998290,
  129694598332594347993898590248503174468827026302047629055496208168591153982494526311680862461768129539823128191897338289791965707014599347384441182770587520071171866702925807439515479726651933187392089043803060368309225813988090734170280278403524294929642999562666905077891843897679678543,
  143262892693431275746520198980381690512268911488421076023500582115875979168030358000641896738876608621208848903018992416856361521888497582246234120652332466254123747845573918703260976742132249245124098626852236676079291788103870401344457794,
  52909728998423331446836318727593762937660095444419403230522276743939444862658767133851506439735331324348726783007,
  14892764737598327627941827862587214700166687728960029946108224555932709820765966005266569652644570439487220491561715603409019939,
  7700865944389744671102514146717170973214533880248809021296118209660176621314215434765384579729316314140
]
def atlas24Chunk_58 : List Nat := [
  6530749317155881933233186347314087643741971135506798877169844608804127453319188381396259361129565267529668445687700460995000845457609376041840672600220303602487458525332920445384421942853155390056075873718409942817676683083899538207395449921064344703236868366650031572512083667698096899155371704137443761451996206781779317295031534880472496237029524166782672206435900572936051455421462873687673769244234826140852790939926844435266856072907422376981291765194630654202317852522059069513709772487709992026099324461296060432546659161990422746595091187353681136435828900875886817420133445926051,
  82429645034496365381312715209927724543770066054687231991953057170586301041629055373373503105480149732856408789629750661343313519995588288827310919601202510555998364599541098071480832204805388741190331913022934962835861625184061722663534770452725818856695547452321254168413870300405016161478139444066430988395001767132450173740151016441634617835894502381546042813255708967168154009788761293335356110035435832829179062727311321577572515204784731834996784998811912361616612683924769398203503531553256139173112093043967287027039796943546415103780429786764794068123,
  3365138112211847343144716976761686949322162723134839387666967482763959258581086305009962674075140202689796279205368069000609395910826292248093081217465158818251424064767571455734608979828042548585802867394985047161933455045685687234489125203594192256564599462904100400014033800455492679883901844670278166879151393992969048147162347477038495648037139544972111678147641413992298127400946182408354531461522045808461884537187987960588771449264742495264273353174485408549002431670840594598420776093592267598226536052757823969610273009873500965810415205637302238044678440745091181716295575235600911316458715098692821528403316033236500248049881195176899917275234658317127183259404566762737896216266088884000206053333909859446805383405757891494716290463351640954427414045712118091866897402109672927966872423763879249388378251336350166942528408838966058656830712111651069432268071763837836968790033767644065373999561823126642171791988971087854424566210569550934237828089442182973113731425881187945746,
  1814535021961148000785686666439772098846310834971597246899666654270214534345091843757458749384927835388291121992946854035798710236249646755679631372876438188179786114969821657277131360018358742806655629117210094709027493908094514259458846256646777844693645280609776540263000034705409655977005901776019181893603276282185430175801191886889420030699484301580778226374270379771672668380247016581212613410542351512449054014808544374,
  1862259745510249953742637236549162985184139496684240005743957037474653260120688971923359558222606840210820580089539854639158376546264907430597401396647615295753425731908113169200905153983550955028030721606367785100186227503275486983361370355843546433365427806462544304617995498067766694001444567422535183563055931803402171326901681602316119807784764136879597023614989069499786767135785217083497356241789455688775998854401293328222071298732380515452948892947183636506271920149887529434072025964128779967894537083744966271058830553055891515811116240155228083012516204096045561989028048358280923888150103782219590972340360127100019177368159777661359884445832537924172512406867900116967719900996621857418741641214582301528578194632518785732755382231868337339023749670129208218305432792,
  756117011014041037436558546687822188909352959107732974712128597441660552478195534046161335802321967868795297550014610442449117851533831936371866112539731277998062921380049383517495588282434345730331969806089029258521625577752685447344892533646559902092327234317148404557513049019179836635598826781847088101131357849869480578550669214394427336526193312888358156724928108235524978386937170691830131724386360644723020612532413140075111918958509496647120247655230258956434987093039107443022143654670904072094136834186482062547317538644607729351259205969894713851617888148462274044194877641724650707038619148132293607614861157660188446931081720913974731729336855421824794390936835964994533535536984730547439187749662947398582639905621194,
  217473682101155722463742254404252137721610094741491519650802477824924157455231223391533363661737421900555781257086348020073479024957425746116010056869156048129447567182222782028154410406223112130744084051660703368670718198242326578661757315321650221574787849283480325295469156819721565373074399549186688656401774250913476905025932380,
  2119349322709184776747954864555902332810528499094409170307707276955797354130991398365111733662491801440128028237039507493356881494312450063386933418294801806186225618793045394844169880038625158294449188756653749922621093339806153045032594997211881828065824788217988865108068465224304550706467760724439398895911444237466465777896324140682439555544376415625713445312795190882629309192416773150768642626544922777902795847948524966067533316383400244269449463533096422454571273309715655613565528220691841594165677678582792613495045584683403722785944898847035278542902877512432802014202031068653264453133070966592358523600899244,
  448789675468659287556064832659834628038537600578917209703978021085821551145976882461399250048665076784017839107836060920226101691750721117971531946392518465915822914995954850480588902149763707024107849325729492305079245409625938155493137104365452359573277709846583599313969153230976747492281243978814608932983384072298363092781756455443542062390779021924119393451207177490525937963389078414525574140185955822170430944564433773078573192195340243719890609376027625401155867879517960146486576174857624988444397107948449021004598182666867694557005583370583621857364504448337815843403423840675487903911078,
  17455156293673814927818994948478302772710438516688448800768242944625067545900083846838118896126749079668047807459076638710461103243843969728633281963563971713395549598586476730622119914683555582233907758892936897039754546044550920595222943596591759307550281786105539390934087700017585910247824563115794724563347588553156639152780846150314813960959017133958412191098203210239057880662783372583752208487961150769743878645723229148632162048629413865711465087700813673322560929703653002971602766771454482032813093443411955552506708580248675477,
  123999866104367458574660678455283870044022727147264811540780230798895971245329833744603357176051527304395387096863037703312149949780616990756486565128392479389275237192507579170334150915876452358719282548854041077473877879291502294605202546284891393804981300159352590472493784069315273112390581036057282138393646231944277931786314226278774280294395369411031535182604056433994968340137653760698994741013969575896948963725383606831927408468244602878760712606945671022060244296518482318219917369829469093196936479893900687854737,
  152874165705506678598956477460169498330487660215754617698458943045700677835135621957430808020986701932598668683908534435957980914212274267658584184140654780365563762615782616301189603148447521085840688591725571332895984261626651374980810676186392712562534365627562945828582486125513081659847523244948883153586517112202119401451720730433222446363270257228290799716185587856461141470139889194050495462578203143141092084061329366831214144854775266789751630139753915238361476111238433925,
  9879268354142023948942458509966980626702811225598601927458491266619302395500342683714471916532599072454940738962139628200221558819090858957281631393098169149295447764891379238597420343999822286232290970781954194227788328220138516268721088036302947226146951882273872407938373261704400481529282142313922124553809023765264701070012027896918459080558063444060276730477950792907894485686834167425334699857403089109496750698688713002784116623838380240383191129312315432065,
  152151093944737672121693587432778642090799384562288404860444720173772074926443428463785644115038476271256484058898830161889649907042305122843299378058178552496582556878176658956937965686597087605060277786309462139025486051542388412356947827246725730170314097580328379167129476900847950209989296881309384755361264055813772826783793692852965271211349908225506469831968588427752923298075560440546176661669666154344016517717644662311750776,
  443001714345983398629318033865825077662504535048443890718664548534998579589077728763869675179582664375067140799315621982195524340537078943476391336004775954544204973020854889552620621911087895485045645684306998351811684619306805511986269481264829858846305275752951635668371783687024828049035394390021318666661669781939164854937267387029463722902064858326203708504070610284392977219618611451064662176151867116830645825385589,
  41910257866801384702324232220700694982978279006235308492546062811752261921347075022601844099478172123711231130950602000845254893576546932681782266772758549435934048059817786702991540088165642359289782508911499487032617290775350091082736503403916270176034626107656060517156688461376659002178367885541083106176280561185462367775383105429052320265046952973192178732304530194341763588159479734097005,
  4432415690678259335454469658779105011480612241186969553984996418328723088810934056866208758066603972833711337589985819509630217459698112532628638746503823322013945869076189559473963330011656453953085838991001227627024179012797932419775663271362854178171640214618346932910242184052826121024341339660207660054285884386120862219444773879772275649423417815934239745210454176931706302561386,
  5132822238862360331136736999498751505445760594723776624812764794495953796998023884935651334676020209926352565114357009156581370758058638342302631913952801589325702593428927478793761728051507838888879407121490083532013458335142481406533465838247597849879074933787985403441304222138596900212164481985778897534364482695667915620266034645743984051868066122850,
  12962441569635613111480608846890768475364100170098233573720486786305092326946560795432554174434458650515403479674399075169502566321453136076994122940373304387265352707111183564503007525918206480108916488227410011632762433110636054969204431084109129630766875125721177052392727197405419618600378839223226268723949598350789053530,
  11243125848412275073311656537034650142448124344037320546993075711682855560197383312831291577723806135522480103117521750198427611058875356407328609524730635912715443759192406444325247083957084612615383788191090892050079643069517531985799282366301788126918528571491416139130150857986206082012215905504911948885,
  46491466729794707715827203292200861649369811737116492674853392237294498270071447166641675994450000505920990364536758222121374616070740910917488682001944121363275255626157086263927038060461281325495769584245622559487750272439556626435394355196939503771497845751857851114571,
  2709503232794045949258021106002419086721603478606867298495659615368087798091956713708302291876078186933938475253665454444725283,
  2187680528706808134594481255832991722578371216504632030576172288013708973534123515341125688787733531,
  73729099497057575287579630644248714083660077125323521095490824472503567505882889486152015773332264704580116281570213710282111865317962942291722088645066301734167532590,
  210721002759087215394213027013251010758983026600790125318284276754,
  29131130820173848192910343
]
def atlas24Chunk_59 : List Nat := [
  1594421218941943463520036177639593053273162085839515265236065175092802553785818180270074730841630256297650527894730269332219299947689279139099640764257425885682833190098627788472668299152702317766544690609372414899283145341524959751809087241895601817915334074257966938745925828511434761182322324521522176680142460960830788100758175107000150527985388169910128597244564694971060324758471113475971779467277717813113132483668459279160978728928735368867362497412421947670522040195989507266140394644337643100596462268710579688891045811973482803701125191033667414314021370338700963062260716706,
  31135004226055633509549983494700379289138828530233101322918843888092050855924554396190705784702560878069357472180550986907900330113296930879061866717887608221646906483016117188272182840691567642788052724303279040903607668146915865829125493996345964542841300635091142516498948283331436439779360374894232036027138528227659063324826725608686627601018776172264672726522869586701375164178781558424016980017723759025196530096301490437551141956492904676865391195475967094509670960423464888200698408187480230219798245005064983957794939572069665212413988339822574723476301830706334,
  2780766829900447023101157906108976738104903526846487746881531032443894214675805317236009730373939975624086280945182480962358855369363915116268996486274865239721293161739198319172176343185813257075171259841518348269299050577548251806961903866899372412559130468226974739261372693640005789258402156411585813228384801200889409318435709280727469875779794016132235571452201112481818182095461070972666063820230449415090949044884767953372675580458136818640490475141168386241878147945493637,
  510746203388920739669187713412696983001543027984711987158302852473858288439398509161112291604799803012164164436815774015937200196719885914650564196939451108400520953901799968250414004491982635310531891297523701426713074859614302199679985855578450918754278035646979607402425603199308934836472210038172626968983662072802046659592845043616907609499474931503140286970339278363518770476191892722623071443758428502484621612387298541442075501530234,
  19864883904201210250778116764027531307502272957620713575049816451388028064940781510770078014783661851966639228173582916073554784459405524245604394443485579541441682961843743442624856682301575476819511030726091716935862616492594373578533741087909836860587466495795016655079905311649369527889218305476741474716882813465462077348064196863067990898129499733465126223609610079958127721,
  289072106595285153173290262455849978345975277639097078824557576663419612722126330773771782495250728318507748713657327821409370392859729295403060573976504028778285025080777556736101809774705751901548524971894033320957674948673874722802102882890386348027114424581288079654046161171808198252716442149325260272997809078837521826957821702327226714404795152882584626332175462,
  217473682101155722463742254435797351117174187199374805884760530438986375869125070921671808012311942118145810987798939307008655468299211313088081560780587955871163576461415446609461081625613347882750753506671297447704154399297542402820074359793277659444949103954916876745617398550326783805402834307879802900258574597612642824257277020,
  135573983454208173771169644008760065926948851045822812453973926811850103884616280474100272696618805336952265876668357841275567931020116969805329243759996962217087158742107293799260878110432174537471097120252157566673161451646141623987516282757574553064554415694119540415295159663204245812098990693587499680293038287865860832898267422561634953370127452734780591377700033156171097202122576664823639756726721318677681983448558070454522626475842188088550530669697747189332594753258489715343249007411880138155720906376596013748758546155832105436806678229200722725093691793201249162319897572475552776082500834866040915996983950508,
  109567791862465646375992390786783444512876976219369011289312663057169306708951025873851047224825427077093398342472437342097873569824486089708999664343622265812618914712916836005056372909339490431693226340611870641159550055532804186536001817927858555828699654496791638103536758422612858831212821333494896737717004655673420068432149952162990293821708935905046852330421895568540631364171924692137265694655350647221930588285365047249149419984593759752368337693334922579407469349807608663410915167685986350172121009183167896212870623763107862735281762237649380885728269737054290003962576605421284252837,
  34645556383954154959650172251279100047863949119646762492551588136345230709639500861877039709078008375095983719214382556005567905427660875532144547348745628906894056465915403121690328142555829046386824629640418797207995697737159408047247676423020895322398382524672558571195468,
  4960092338560394738508938842471004820551498111865930270188738216367373963549336158865992776246441981530736711324471698604090813641609774079945261327006114599448469271954806083222559200530469400287943168905670812122011248712029520736085849343785821568537165668738947099110600492856665327580304691619591232170923729031684739493963664251450767857225712602326963543600992022983847613642993977684772269707797360843422421908644498464099245851450661577043192887969499943952906398920558412177930974456174531336967200705678,
  256430763683122928243934148578350870460677613421415337478062166571305624058770533954961136054548550752828042938287333193583054943434168072034555236501773633574349060177133138473434424811815572282798203917436857543382054684328923575527653198851976262786167885800019302326366500980353057588257239002083321550753502421730521361964649461425678238347435259964220212625515894598373046921018175622477013472709319494860064109283320790816668851849473573214929372808789123509070990763042369673139335,
  143762275607762042621361011829790499230520427709969135106437677181069913715676794418804153839833972449434153364244003955522669638403409414133468961127957511464761797647441442066081676480938309519303673863552602389280865474552679141358569578944622886140221421109171332748782606730123271367706464037490733113693672560678713651280998213909777925311735025870944551301261253039844808213657027998495244501035740134366436809875526098904247500672047984008994247806,
  92599420526499709632953788134781468767795700572248205596259506329731588346536788434603239240128912576824694496141728948255353661776510560033323731691945186761884758557684882876569707952475882244244140439641896488398858769470,
  6446523393183937858401885515705982679950750447004121859973792346483149000717535796860410400198758674720666670582690825004670469498321176562621084695633323486274638784843050852220019100642745986149949701409530890632594425142023478837334685971939812259340879095534143937783195885865553887984839226633383960328508514265043613411289689111004866888971311841991319491000206564590777778896772271655239991450495770184818,
  93809261998063657010643768924938729565152436488070450541804500275906022225366798170260263004288075533876972652004836557524748736225483028144183898416848206818227133004325212533182563381200279768038258028732983806568057250553865524309122580408635439412591940003531723863688461845126935361218755600522111008846180553846933266427126810109737184969641874683324981963834611023354437863349035897358420978799,
  19864883904201210250778116765656183840048904144702873181176575604045996548939262423882999039123758830412422493375775954060714855951272703841922989180446450059543019786806604049446288670451057668832532540776742333347982266624823123557770081916343188152764228737254972265350866793171512783296648491853170649684165553340338601562576994558160881037947535283493118232932252263876328553,
  1026990427947898619148169674090435530346462901092694530411985228622592038493734219646096361872110671205138215375194084937038718113236910669675950074987491906969064446824167282449909807012151575399535676908754614293823840578974009033108612032027299788263271640337081253376163936021090928527642771358138929251652868914022818534265412246684935993822164290658,
  64785324763000032818001071484398014483009316614279515035512321282211368957358906512207974574205066050834795406134394170164522524857148222589084305913317518067484312301744943341908404097062033825846678296332316497036131324860408206169138618316125987856012692781916018712756467391588753589703532559701162301078123221990368105562,
  539427282916217347888735975878835560750817152559724516994871007661027903604561868113898014243370513331836273694270052722385107732338577881707722740856186502744788006142756565502012172907237538168140448281514252168084840646899075072967804276604505036941128612519140279747086145263304210479165648279246588611669,
  460767773562744579841061175246264179139739618669749280341449833175428643921003861946704427274454934390572902429629700868190289877953344967609585519491924860126551591023158547255206887592946601062645055163893496790656917948798477958831966407225525364424713655563454722888779,
  1791133284494978523194420062884924663580844409526881402521057031311251744187317613493557274686321862697969697175043436563591318765397598649028141359388352649054873562602655727440681641210382689819233448035406931857754103241594600364567363085941505093,
  328979227733377559739627911671432291536899102686571952824615982997470184480051128405687701869460401436268735182640990700549385518563357850871059370835262933834341354383354781614529079589196693102270868566856762,
  52409414663264470293860894987605310846659393731103261485673013519436357778136669460404279862778396339206467350121932685601733474822128716522061832391722,
  105383000152332958622646082999820155876730095429789886074633341970,
  198152649852133079692714470408
]
def atlas24Chunk_60 : List Nat := [
  1594421218941943463520036177508872058637434494745821285603773410964914953155196462794741308959666092056600541024450649123329874185993723055106851146518134432113752500418561732521808385696635681895915087322731223972871242412745954461233024868606041839268067523616308932386255302847173850231669192487881463531089959985706163649909754134876686506542184363160103200887730100636674760832793717982869911526766094043650406259312192476337190292419504099089383223404558300054992969362252709425326770246491121781971267605118057383971353738228827901341590708406704390751430206559967476713101724834,
  2339324057728419875593477510675253025649073139899550933013098770713977291336126340165371543863349630513998475847872933723147411267429296476418463983881255053002435762288540242152256143402820126450741811044862829744010447403856132582682446373095320399729804050597777570464346125262279631420452617811570174731170680636136941053295758949526792867111941152722334679792054225510309790173010654723583885631676669447058713441042305494364820870881062229662512620219942268698132073436543828016057768890752184367616415806354404079978924685102374073399634104535363721884636450951009698893432009190339696801474529049225625053661657653904994419553899745713038004316802922416400561237540430038168392542837473140502857640620736996109048454865064124684925988538557907931778756889792733661579778130053396204185683213407392297924253566044552761410126283146748672516783680287885009382200463383026288080117452378549764899139714467809717449142548704888396748194489617775626889283946464107024222302639578808993581025782998243675154351063934561915876398322211032883990387479105011918829707787239800669258948248930125629748214508656403168394398985033310434199089773884,
  2780766829900447023101157906108976738104903526846487746881531032443894214675805317230486308191390225854273329554391246167317372535733531183611767712301245200974150369904212142934720198479344927403127391188502772538508696236597670347698584737013020881988071227439304019447875209769788512513899657396885330176619491032218673608242240987095462703600895114972068337211859372333562882560442833687613190654800567917889650360376474053975745411831844166739081111366416744647440390276025477,
  510746203047183807020420729300093077535827465993769952185813586736130665813895260038139442109790594578595651641995573691805953346491881161124838845370287346952609103366499032330990159352718392615293905920234844543325454872976324206241268163168271480444203778078430053826100294213688416216283878650647709419289556406797554525256129337773399826775588510005954244634265328868855941578944079371880546510705994357020549346405038586142672986068090,
  19864883917492673706294872661920961280244685275423628705117125120301155785318764030396318808476552012418691795704310854744343344648183882128281571377309016488181958580064361109202407447195190751023194115633977855997055235113917689960424879779768172065191716794122274816867664483307959316149675232956630362305319703763478082420366499160857917427193167138251182040853883711087891561,
  289072106788701402638906040547895263889716558887665740058548239284882271979475798993105955987223271121740539089614261679388681684861803437883534898420343753885710936164884549263320289592366076935214056216309291189079020763003811816347063199304949075799469763788441611332846703456875748973250588071343057627668495526889993577115982364431720517544925480112564513330433126,
  217473682101155722463742254422082040945189965491208396239549070990810719579311056925848954055080718446435588929422361119216774839563669379407296037430812249253790879927519904199781850801007557727572397263044748494981313839480638640235803095181067250503340041195260241437376956291672544583002748098958584792233396782903218578651090012,
  46051843475096678700284545169885762405297897593321171134580297975439310103107981130682323009283071083833962095614265476497435181237788343130339875660095352050897850970256725620422832799245307324293709392138761762700781214440710238271663832906023832570157601731724503476782747682741210971437416334497446390402134,
  602238568043027997312485803160324831904963173901692502449947577883897500690632334593518798037136093355624610982865794612669882945399072253097935072852294211303877626682912598319031544302466679060634732557024440383512296709789273642586189433812620661112253643466621073085540281673265216307053840952073443028802690051727799726674773270738217680553950349218067255295802495845988144368910802185863924255049290383095754868039692250032295572322232844713818659847508338834682754759300725815958866726786350138292549980378796914952188269834100074337697978324703872739035529940269052682941991431226571666597,
  34645556383954154959650172252371587532546984460301886385956023778624545754119178897816449565535495500294513783705917993155125105148267185201765127289120955650491390600506316414620039336802189217888297909047435575145742745110777384422201716708387922511327558427858419016815692,
  1636975971886814490975798631375909689963562309848119299507551123353112543842527280257230967473187399685389573383637147887257485548502412769000226284446760675388581186342199597299857409626926061188432451981811210905155954026467006100797575242551778693556997191,
  46653525750875058203125116036484608406508139193329214229467237950281427989985452711527054163994321456201995245705554054701752080385597645424705190366368982269270094809877710173599878206182250764412564383049486496738719622940580453874689185745612708618904440912462488894096890347998660143500031454370230019410607579653780779602288719101092350608891924740577508676331233207151560658324099602167302138992179216503341538867822233974121204296646732673242991919880778150302511011108782652718215,
  790188298303061376740137862750035477454980081961024009693841286198986610786943441444202789624622222533071751903176021318709346218294046518821531801041930564033502430054796312195592638848160519553942288232599878560125347998040721868185662544748906831224827171882396284799860688728546018392424704272230590385299113220686493778368574481389861518490714022565210762263132951021582548032694157655407507640048795499941809268535264660619912496833013248640396823678,
  92599420464542045090741495780971537342747064617570944662410393729959624250288135268619171686407115134226184600613730228858955703875847394376040862790337014006138156896065318171471248682258185681539832912570827449648432548926,
  32219247382994270084730210625063448441877809549089827559585245425769769886317421003939207742895434996841263275469180023945748645477849958584952275329535219241321287580615799955454707360295900824079486888123630288581084495231094616405346225766593725763310663216340044234940600174055462763412474059342429232947692102357250429639157950643969833061056248729100994219700742779788909804595185131976886310860069776919666,
  93809261998063657010643768924938729565152704493590897813085284957030380916344791318210699762696036830533370287813970352629591885350858605522469325610678923952872653611533982362093425715349420307726411934272552139858072571297566548520071283420000119519700764257474196798900468818328035297213629692765793334103035531679352861728392290877018576800445676170729540533869598986953709921945011781835168066671,
  1449243515874739274236116921736066293327749945568244848835651112881097415092590345015864612498855533592308807512695172911465565089962207445192254603021741746450132977787292164348875802084966472824144348229487107409989836605496917710140656454398477884566924113625529811020546764464405113511539639509134644472842396763232730703847987089241266218475570071390248361309649862202377655401,
  5644845385619976488523094851414941160657951149836057107034559987011034197854528607056214641663990532613886938198098400175882946916704013192793122582332802697761048956652038003811856747889309470524122277578720655311803146997827879864929291047032841310902415314677481083224078120205526603829024485445901781133251225442220457372918747537533553934081640649826,
  25919348316511419414474021136177732225609997669560965531340004050699669462542577163660622623691351766177885574396299325037015704833353561837853876276672784603023843676374989585978126114410385792747533485817692963013179457376829808058704599767652760406596025036097582906221439399708843965534441385298150277352699078467150609498,
  11243125848412275073311656537105556634204707914923526539222917796320659892717362254953618495550498920002512010870963417885727289423208204032766246305800536157333362938018178549121572556497754255428207986407951533452852783466382240913231520651596244261024584309181838383817246800287760623420242839884926248021,
  46491466729794707715827203511232385990461130629881313999962476794612502533357257829729441003192681265727561087085656123658870704040382118213432134338266640613295925809990289656095885998227981333638582266409663474939665905744172881593061467837795220191283649073280734864459,
  1791133284494978523194420062455674498081190551323448669972638070216375855872925518905683730033918406613740739391910137785659639138709391338071288340837290899232150648509145408076037660384052704065756798293759149453401523363062854704553852492277210181,
  1808231923435533988854183335423991810578140555810376019556424669735680362979406255031992442631443999904952608268244447169255201888900685711470040838145868909153475303276004309403562971300075632044922451955551290,
  7241864622492645112562608960515762749252463087816161796605394507477228387349,
  526696444348332065025339872218195531656546807358095505789762407442,
  198239711406377279369733217288
]
def atlas24Chunk_61 : List Nat := [
  151424009063466102466940208178009587091208996375389759329302807235888531615820500378287216065937675812544329200898956561651823727413183417817354261233818080359737190456314243251391001268234256284692489059792685911524126209966018442946283129257364494113051392120578045913112431099032341229912310515350662852283206200598229001934402265823588837671742506185509350699647539395012832338940155639943416855862041696772411421339941450770860708360099948465283310580095998920150779262383380079566511151791203911906523424208068403548768749003298751793546276542229421705399330075559926479753919076890539956780316916839204117787989216928824721246908885921283886497338308820478725275217656349174649920471534124717422327302438017877474644614780278497431270972849806408422010372990039234401212234205766772257018816715850425824104768828217835328639035404664302787681991437272775465934265777966833971025800497866600925793014417558633710128324589273619500453377749018622530516982935287728290761381660658542453049806298564587031124857327841817807335459204449651089901076237835848418080633944208818705704480048422208981847128706139901456298162413597305136159316943181135244108245241154,
  7154668311762715067153119512674282050585949849850621645652960100754925842016352844268094799804630925691081009787506882518262409416113474347656193281766421206782910051691429427208323096359416109739565483839093773048104750971748107113785459711763096963662671937480359542368253442235442569329368228291369339619214626359567719322886898811031963674381029712960843437624727684214627085606424789234760342730514293441215149762095855262158582050663698779956458881913448269616724657145760952330504371689861695155408910058227332997456114413616245349455457283794229541904514968590813743196235145618254576349642764467531622017083998138744016594878460358189614952305585618650767030171733566923905799472316154510743673470411037615460573125371556565999641297255790486829456442001050166843212320894694107305780541157416883690343873639487464118796041634346610084076689356292148983150242904496465328720238455196419215894578119199123393288518650296569932729212666126204367110767376409050978572380092271235467252132533862782804540618958964314060388438544435107150125753103976564020268705588572451616591434387315332435582959706557922069403663327905533389100252515011901,
  11390020942893219266549916049773331462176685254534248724622907871856310701012526835374693710996700663555076919529159646639364938682788163483351785744408172645059570838045809539517891886778801804247853480905289397912598435054088549328147141776218441722963363731956096658355733258127985638056119396795026722971338519039533714282597172190122966743394280426728886758372293816195623500053274696723966211073793060132693543615212852781565018216946075737549180725848371046133464813867555116166,
  124693897228316359135844904614280536507770377439885242232864645199250650833470522470516927520418531565269847729316896273303825704640583285212519925983235276658844421640817768660570637080145377290997825341179245184331435003906953134907531657664741312108234167775617195196636453925424225438074673000510479825890816585703045028954354458852582237308188647269256881129770988571738091405919665612688147333646801861723307771246083405246907022457,
  81366564471608157187187166284956495903994718748751648321789663884806400475046956982127331349745298614647333616431086138633286196011853112266941842467660350769343286038135149756241740139357456558954373668967030403127993303343525963633941308244571690776137347142506765476054718113334369089800114132884799454709983087906083776734210935586264766497712212650567174836693124232775561383018,
  1110594290543019686673850513442661508431794420149762468097550804201587438487796378254601056055693526169172002737314192197854638525451854006191377371216303841834786136750330639538521614756866286117858929233415168419271485385465531356863135664105040129516201805701204853178822609910414354272714915553714555054721179416680784705906468520029975596361343906895952501492560643788694150292878059766163183178366191330047071265069001177936976556961685956867941344723991200501230888825491101114894024605577907093872592942914815565961500694679910533510584428822969756266618750999577200085808965541781103912872866351149924164841785488238779289814191344501322097203817548785126261972060610305279361131928892165589352299356541392928575405494785543371,
  11538835254099748808924674828052309572367806260218110164823856653028224827865879793735431588071166378003807531449673992569949576024424364290726020605879101222812675793410280891171897622930540492752342700071086024650619366953801437007666457572559935236038960603259139877055928596199660302793695112877923253023608929794628686033444507986650945449479373671122338806714268535082138686882814400310157689699708235779674780814769918719004172669137239800432940306630883434185906573397201565707621557348140421036714938668040325239119984109247658580564204657956523415390597070803017404275030674660857829659157308178493395197093783009874099878035623080421575122115594644663,
  143925855462828911092439677038086609218756133980247657737032762842328266655735690778968905495039803713670285976924443102291155252772314977812136793276247351016419614657468220389956058613803891562527935900407555784532127009174399489763070933914034663632524852811594715187411562252187017643182877407051130172868764128914723929,
  413255467603281695955246571727517736457473199576927575913761929165898316337225667390174374297322734435480050202613662030776020361142313029304171134821688160263014186024582672918531489483361890471782110911403364115035245642130315858035755619815739078877237629412282895087337386670270907043712670755456103953863241145908262526558869770933979719157929686086111514967635883964773709632057834355664077460817593815203544037434575896021745801413762566823689752684065371244434663776610432105583305571708029218432699040015747129538925050553831590320915273638053977155091929971817630,
  20124425057250089204422049611798760874943863782882624998035414348287671152741468597015015406611364680861464472168433964496521199999229961392681897135756297943583957384052175219632965727477481407592836368994456662567847489947183815016915446347284861877990923743598197022660835850681641245600775675700116449541996455190440917487685140935189836440038168012706552067773225663212074155935362820009766742144552962894522042744008217930302595207045994834737576434363930370952553212938633456389364509965081224198809638472724816806269178473346747887253277673133182106,
  902410429700621403748469860327221415452675090501410689307163832614049573384053650058742287685535938641029475965409282025788200477703011799276677584321277588114448244283033867891236149258566196525774822885074436786030148290348890682507874610396948299156134221535721309407769861974723556039237104488748544758918885756782299039603848682928031240539771881592018901345770546992903344435088398840183484084344724588007667032453064124196894021585681715027029057878068743066317981096822875131215642727111117375829159466126,
  46653525750875058203125116037955746362392558519953036400460218442496196214462018852300489658983949589006284396686487973482414344560637839446230749367391140194305635929450259886442107588347901964832044229988445777261949321637305317021077118460440560344523545121594121411951895817276879727852077980327517632485204429245507422441535723908677909936951855644759024073126519657051846599373842429597258720929368002444316613575323868532923691548138387698745166801324412438365797996442479191352455,
  143762275607762042621361011842483721945650340430418173891062779390184767478796102481033021401567025880486864599846815617196334945796571305950025287101490578150851018410194967833806681610659662028008683215862609392277552541854003482050543805073686182360435463482465229535840390910166518666835031466062825505430647127463041885073463604803755313720475478277951884492521391874137317026048328528685554177527254409865442569233185629274034628259159028150273313918,
  2092016447681264873555643306909727951231621737021006514136371846997894234815634657287173176209844011100248347057779961534545041182096734534627482253919739616802409970439181708197833535225966012174633572318067729178104865926458847173907838358127598524395959421172532009174347050264020465055709558346723373399738287097308959046725330877205066950603474835069585334097879619172159945285584527617234328427053449043421778783872052138768340410037369979,
  52798645003878457539126967327978627646224430250815780328425082490191559159092688001867188989000753711498967134232734667763486092151183986865669711325457964552022824585580431744305034716652953890119366510107392720504024587787897919508734586718175919504524456805049293771542366207397771934857188757047488604992915251485081884084566434505101198735373121125856762606228665060922613053994450685550950774830401374782510195,
  4031984486412672384163205166414674932672087156100060119121000595896945400556200855986307652042461363922946361637537357429858115408271703562995857601634653792445160626454986170500376628972349386839925798284528343399607122542755233377811130834293314343218872265990873131645356229705717633110075596296802911947254729895509184097215033361181051086169160864879500921446408818323120984480352256383065163566191,
  1449243515874739274236116921736066293327749945568244848835651112881097415092590345015864612498855533592308807512695172911465565089962207445192254603021741746450132977787292164348875802084966472824144348095489249600092587930285244228753176133620453880259068846975378663024538121234595379572701274334387927351761515792876244202839436848875766117131293915942264157758610778882693942377,
  1026990427260746063969386421029834701784152689746330026447838708730181543024698095935965038987831209103436202119072313186177430403136250568767142059430405797022841950255345206987970973247403052433610530272091774698039392584459025299760047449673212645618630036477660990865579554475736892856202420082632455042918724585672931459565881289412541937669659167842,
  12962441569635613111480608844928777617395215206869134532220391132184682092051318473644523210556394758486966302848391495588519706499268804183656005108138499581996541075028308361352103334024957162217441918426162606467429149725632899821288034090748000194052118538365270807554343738627026132746935863203822456801694305644200332378,
  61797759142346116289515173861117799199479285010583283920473425038780191682769024684183928349503296277399192422840080775483174972589645580797995093843673054437234912526489862071129987406812601008606149935325980022462725806804940162144825110428515208803795133006018380041532249205416644331242270875722097943637,
  11350455744578786063434375857234469235952523971550348386796949286553715685343099200955123774203551417301814549612711593575038642155804118660956237526990388483085613365728536631409750086471374322141320623127094379856507903060168307927618184155503780204565282285999379530,
  2192315907118873027367374467888893042668380801102677758322965871483942520751725717277743582451679081053463089263490588433871678872507735535640572194788256401836338626652310060699872276082566252516795281311976192729638237361728217899457251960727130299449740359,
  34198738789620855155319402129709977111697400075373635849881853398197263750137629909635360612379675,
  14751938781631905266039719239291640699346441768879369669698769925681179950602491096564462432337970181703055247191845945671210614282099582089802269152856925016539810862,
  4358535663841225236361117013000,
  198239711406377279369791958024
]
def atlas24Chunk_62 : List Nat := [
  151424009063466102466940208200929074893781405374326991748246493647843708482791315993069273181087176525242380499202824080146645705857492715085696701968257060731405860078674518265535888634142615961981690830933768146022605022705880438440655096903055907914876568965663686668160336136897832612727516830557602764715714425210497619357717839520018426334843265582013052781106243598455354108980588882148892122318095040103620984742447644951470811355309266384705919371350052317901067208085092805036529518289979108924033625303037122819017253891206820040143607198104154734950803482392320579229850914736301962899331024947615669933464790739625464612163791508081533875801866106447002440100557070818980736468262175126459601199053010924087785767232344462262039607757475871568463488906326120812591230408589517641443410897856991867436439965854640156177250717367308034461262767775636142563783582217955932283890426127560533543058336329206487091440480250416863189994338156379830011710093322919383520506395010063369048858496258040302707717808934221485455968708441426049946790102507924728609317507883351722001125173013613869268004581268514621005274122326494391665772918842199875061469416770,
  4871055492318279608859225787280651111077202945053683005438768231236594653125257426200387058323420887692187563636572250406647719388893486937967920336277452487551968942917952923398231804740554544959930693855942272411289087524315007600587304477846949899031736507439608954709465387039054689251780473621371060265836844276954750291621197935001193112227638746204053144790600816051544121635773322454049090905047313169785209397547072435268661885356188935910992101338978041868128956072251010629843167065413213448533556969374861176753795642325014319682933080164796593344008332984087680673594866722520411215347449502017415793584749563105060730581671640985781901925458192859203131920588957179316293286958989008302032855851465610625983975779448526917048823518565045821170913833937969019364409628512252921927047460683496684305208764495750043117337452273686856832531048431931357264385160854573025597419538184768512116737428846325076951041545050450195758051318460837839423855267231924697614268152180625463526127176640294007692059703101846057952805684256699008849801644802417510467633271272963035736550398638160281428205410695867106488038880552372930340782169404,
  46653525782090626115788456139871565667256033442594930912317427117352041814056330089918793017118436337778020888015288994598430173512838509009328821283111873091822671183382128440329800361098511513886557527433467432272013547351789404068831668259267822561317255502024521085807695883934741639893160139326948131485146862887299739310961041176503162399299421227160429085044065022813113035587766096495752611211002604368428871748633451524305546265875256842981530202407860418690262278934094504174727,
  30442846003006923617149634912715947185369932023805767716237716810933892517399414230475034871221346069812349375314234598520029933207258422712185476780374767486032445349425827007713122922001923916556458875421943118886158086374688980179554688531262567056143932510338498755133364713437731247225838210631507237888714631479796196265482923771014554200829677216705722684098297193267024066041923805573122321360096753842768971915458098380147832,
  454653258181213367612948544194079105103162389656477183151750214268130296474490273433355815537620309629094949260847320657566497849181686326268986444688001240287056805717161618903493882892120914036487468198477206919482894865925094793904460631278879106745979128646759688774078044863442461778845610092974759652388532080518769863941323730559722033033559113207015917958621994238847519506338903692996279568362279994900767256449985734457953156981469458791263767687434700824776927900843145967929438555762999257372405457615603589434996584361742373846776507643723067548851580812131577185636661642056544797219504746174893330273834078489336192323871565939573637469332398347705609321557906392543567949545730996218588365475971460026823590579438268226426760639373171651875073419173307477652695,
  269091608744996473621531022862473246178491622198270331853289558609121491393493042913671549708060324163869442922872245622914190493384491189039525016705039692279655961169256445728601375768845585853866578525344921162452604883256090586723990089046818795726451100874879134645337229813107812121255159533709394362647182454280333489029676272510793347608484789759267939,
  792942720804644336898342901117720962797641221502506821006050894089464052655042696399818640550040833004737748591848807111553940758182276447389460887857519929469267755243204783152648370867253073887915013670855785923497638684270088392602317371815925860470091748545699118759773398092965049324573592437600830465625845071751730473959529486147861476524990503038124915051587378515033049819325649551951352779696269708292721527568266975854468579815544752413479103662507473859584698353724638992637472564491298267224919616795298411398307587906207288140418610284724753748196630799204131656937037838168802940842490301387215201293120000770318023878118603655462696798164773087381593001146,
  2443443408290483445788571640632470545049182013752111843264742576439749238052528488634066301301894776244996275824278466839761849417317482253650333684880482683290781891259949177962106710048450946261894005090941253076405663730673474170431815085222801040849872702895577340841436018834259777053711682303421887049216756537703306542470386120815365622990263767895653375550078761408951635780319325946512336287870488351499007507450912849109313177999817813030106961841448466423025370092858444628707034317112773507125931418752871626563487539071110546219655489262262699333645929856281592628118506000530586394096079787241459556967120412935079281279607985,
  474977456950977171759021063795367104522503226568654539895049372335813742424370690678556291266253699490538755438485999883201041764625412484319916816501588834369653207106313015839611526347959497907643054376283747285629479308422054180534718266043724041195197476021406636852648962916657088737418261876079386182063062479739230592769693935247845779954371333391126688140942201346525185943580503619785998474213985831446200304329405724995641177266013295229519827793810563452887089541090966611900959520183703134015175407698583979850359362597731227080991075232364045506588643076581237984416,
  141908199043626063348132036715579963502334819411485100770553628720413535218668409040659304984254752047273163874597964522908347300697872366578803061659845370211803621467608857173717877747453099156160619622332703938735670199716260096172799781928032333066195638813057448769937996877,
  220315046313628272399528774473108783158362920997061048014579638779792198134507307020202310391492562544033941681552564969155931113281900417784294080153612363866814708452274087657596747875704765533395709076519727884314960943569685646571768871653088381878470444407302887178502249023709105362188233312479449541813382987743171574746887065341281537115383090827670545904959079322457262146572112658272570217297144445560052912956536467926019120090846723638177831869211035559694595587800224006066794253524875885848820877,
  2984408594037869445886183248878680851086954965786406469386250798817290747345305347083390510142278806269663355390945000130906782377111572028120939031536224942576448529744694861423273205795802154896506943156070765233515504665263243544028739218555798659308252182739803944396842116245336115909451498319556642475711781573251051230018084551175167427056660530552190404082802368869804954708912780001825628375903353690232282562595681977742358004845129969372129977430723821531460851943762622309993607,
  143762275607762042621361011842483721945650340430418173891062779390184767478790929944290429070426021243546576282273448715571744233880466475344752418358958226589245146561690408034719607393034686303135759922675887057699881734172042685704283625738391810353486316335242364209647183553230400146961601865924169265385435085471870971147933010011979080142876332133520967139015756531079420683520121507151558715986830750064945728870855454696776077260646665599510908030,
  10455743560692350928989518242507213858996351886368315523287665761887843366494737761413087416683448244648153495622303304098136560315973292380477377764001640771636860038527141189950945516123930959703664296478757954326615370135622450178770134364472131568541120237716495403832852916308262728791539985877382761566612335512286319374383251720625842101537982421375130614915479957702223893728075289448356713895151987638518975689172559006106496011166088315,
  52798645003878457539126967327978627646224430250815780328425082490191559159092688001867188989000753711498967134232734667763486092151183986865669711325457964552022824585580431744305034716652953890119366510107392720504024587787897919508734420293818494074432739057132291582197548683443112363522438333745308493600677204708370713744123724427727671462182171497406036597614236874498377704612077318226448104564899889425697907,
  93809261935296495480024685314528394857049535376428435894923478625688125941474358150947598778470220948925414739409814998394325412991493385396846864768620146885903142373327977788912646324320927530191918033144259806437257106957971296690282173591532658847176228912409406072333169234057896966034923172812806002422059623456608333498238243020663656935806638389362624407014812251946792148989894692804870995055,
  1449243515874739274236116921736066293327749945568244848835651112881097415092590345015864612498855533592308807512695172911465565089962207445192254603021741746450132977787292164348875802084966472824144348095489249600092587930285244228753176133620453880259068846975378663024538121234595379572701274334387927351761515792876244202839436848875766117131293915942264157758610778882651982953,
  1026990427947898619148169674090435530346465835121790103338601618925318096377121312514007279521654570917685471659205513730757452841489435965342000129304540449761307324887526711571698176687017326473493803960119840816873305202670560399188220653737518010697868534232448771523337020815408389102242980925648694646757824026223314690091683088119590252223699881058,
  64785324763000032818001071484398014483009316614279515035512321282211368957358906512207974574205066050834795406134394170164522524857148222589084305775773065965663481160372693960359692894775243841101995851234458156196022922215484762941548220123684627106596002398253642601343599114059776457566222070011232564785331252753795648602,
  61797759142346116289515136683496986012776512829980432280753471677337544738673255742380699227897440811079816887754418956854710086741877725761731872557846728666608653772305733366669608248835529591541727627894312321098283105904145911512321037412558945114357580879632733014959114588280427323421159257996222354517,
  10320897684002430815800690781761203859229709623348007538021950643458720284759405654785486167092879928240289800904273448241296311580561657678993580476283679718314606198328136703669304832303748038247729809286843329192638291916870276657403933785123254455754689291950754890,
  1652027703625819261126998863080296185974199285370178883744569959289958560993876359003562215328238787672498744151092956043951393876291585329691669648144133624772167511842521102845235596766746130426246430368700932872248468971963516667165950443430991554190265415,
  1568391183797158615389844816601076618064983848569653848961262133076277931537957152378677499686289769214330972404849057360618167745779282189033701475930929935908289906670369799781093191380413493,
  497657147450644748143850307764826939528535738226209097531192653444744160755373075092504,
  179707648788403939292084619386594221116427,
  1994897134717681766367179693254249482,
  103133764611
]
def atlas24Chunk_63 : List Nat := [
  67650241950010673086389377220297323538336751759996285101886500196297390602918782641179828765728949037114829708431905376122001409393479634643561797334756826123367992434796319779502557816750171520742322053723549943898553503051971688473203755012138771144620350144920810767571975322534856691761714581791799179682829027067863955062037085138221057376700971776799136674154905607472092586183720232973033820058663152091200827061040767606637573030724636794653218056028000250469875874246753769724728286118138263745849497082638406765189651725579730439845728977087895450361940489168950062787640966295014620985787990328918405504395409043396228128911804026128403633297268274080164130275026266738004246854581970943581020750178027968721427180378328900229689903064678691057760440503835800586119779674471852830928938623498789221491119405405922551537700253093256768862096436190039013932131654219281156452437542200747850572961551557937460419786638842929590937194632128948445951260161691246679261872030189288208645872605137845288543162767935257689860501028503978328286256357838894201184739813971062598993839380479637922070852228462683112320985860105778035954740333317931395779904,
  537966148298587052305706664160315266420942511780108190138472205203588119735287027068999300060689137647397419445409493470522488015082164875961839883847928176852931884614695372846618636107615249424541077721423169023851074851207025770005181859002484952786769246326403522376948537246395016151823362775892455157600942108431902508596091373338896118169077394251839931110840480335405227424176390832959470113376487996715846065226383259375659903147285777020132583887073647518254754252810831304646360051679343775612675616728866339546939463129957401327531263255052081382961544245414039729389533419237432937548332762603265982158614051158884768114525233143560125542990192265077656690309693729390792803803905226315591509205510284774105106017380850915498850342624059302962434436377063493841257734535878150647928723562075270627826603432372141838811652258716899878591630528592728968867650191127859842786648562751005086186287355878817746633354904030841094742242881587825076643836509284522519756969883852391637578238653317890193650286851596788692321257898857896450364886872856775574561257621855105543376830790660926347751255259526284372619953757937556986075559155993918,
  46653525750875058203125116027952509952865789939687967165754227731940689683950798174428880809577107836281534196945151414058993025637288392965825551312174104729863659099948702519569028097007628164605903796096673701056817117615348850283262127849178065525745521482046401289894533208280260080019185011778977472884604947272874022233066397623009920421720594417580559573902042555831152476619739520640760369972166138294758640526415250025613133153523657923972150534321545029891522114254254634126471,
  30442846003006923617149634915595834108342377304659482967007970019348303426140264274963107234823143159067371585488055568445083698421232769556333949885981520828760212860494794388472447356743716753440732116713216575582352571068783057108001003454224555518877731447126272548800724399905706418531172195115548933702084803986403615787990649805867661642101754818647507220269684647659481117086271322852451465829082818860068841221044045118180472,
  333277448075707011838718633101079942054746529296392198641039462374432863157343194110496517074050814060985251078983267246930616004279379597953536581028429670378507089132297361410260819090900595743898357063172840599576805760918992801070056041050499104773963964365675317097142449329475412692115944071805033482401069978138846608700673967413819195306912990714262650996873334184040892426538091,
  780996324606239508564943860516653036938823900100962257615527863117800784048313087183346960155013198035280639332733714597242017458252650070474729341790933564174225746273847848094936375276231248965057914494404527704958359731025822440874586826642555942773088174336083606264432558308729540510697026661809765880781799771858691825156918594604587057360952326325363653006336262580983615252233971876656993270075522601927694499265010173403556754852531645713745193693796956566361400102445938512719755808050190097590383775877364136210452224151447179369135021333066446072292793522239094334421167507405354461955274086428430895332986685674239742365070012431151138697219201864909310942820938849850189018130791587474623061918495193954646342974149834,
  490162970252453050295501113974147138172192868955030009837132979492761288433354912129683708115140142695114565271988144193630106202982171897078515436647712126587944076921793509607959691709059316728281080377091326079468728129159726847558606848771834785853460798892427731673372734520942461510643432717506913282751422006516550780032085844210276926282989368291428884719957841555230830587121118207159760565655253447748451991714532812845259950659195219432327774163067528855652682488194689291269614643997288135315008035362299235191367613404245310059496281425859922385935565743916474382408946016055318605520661541281503825306100268591616016689476648253313530390090583379127,
  596543800852168810006975498182475780851024566168959612438379447684901550969287024737841223068716665081818280922290450170927263916063383685319968862501861675306302083747922494514822235442696579131189687623378080918640487172439923757112346435021962853138960963535224875617663679080087542176069540587769039830659926770632479304865732033716330749013618595215264685225938452534458793617057463005400181657000981750935808247288413335187855164920691656270325168329361804769496088984865417329293095575960794295812973842870477265816064894282486871253916213238065490602713233599587887561904388050461661376722669356530067681978608068953292427758768,
  8763724589415185580037147750508657512146487907127910962251252948494510675471580599937401939823071248531754572246870373304582643809260170299875592521720196801091189374323541229221011815617723328429032846049276434979055745462345586366357956183150834171876067048299585405649148750419354760100352258898014354165691209987866570312949461838359221470316981515217559552073271430206065673608696022259591786854947567254460536464349906198769092536732178037637042278817843486014050585330666779508858684574554875242344377055886627705698041795568621599910668470944141813910403733515541825068489247906,
  34645556383954154959650172249531120072371031676805167355642027205570277148755875964498954238507450912102703800788643995499484532761862864952479194092930333660608093445866994833991172740565870998992474135563658580825468680472981762632382227505810675596060591379400752254422092,
  1804435539879595432643846702635111724434285528656107075814801367216510279763749476763817906264034206169823113259379718559097818066666033566529026795300778458320932072711112838738105360474967926838424792351056255247005579866403456174960629814957667168418721123589094938833932742553810721618219119206438803498075085109220205512047894099360190452635220854587264114272024838050055671776319704960027516659668902515796783900083153375190557685975285172444429373818939653895507861984056687189439506180198355187850196378766,
  2984408594037869445886183248878680851086954965786406469386250798817290747345305347083390510142278806269663355390945000130906782377111572028120939031536224942576448529744694861423273205795802154896505683389171042975491046916039557701957964719848264996684390323585054343263684098320948698141545448481778928528929961431527602910106782940401265592064361312966511848212952869722153538242445036697787318638152812508227322144893547834219059622910487347213576661058440413002319054374147583775870087,
  143762275607762042621361011829790499230520427709969135106437677181069913715676794418804153839833972449434153364244003955522669638403409414133468961127957511464761797647441442066081676480938309519303673863552602389280865474552679141358569578944622886140221421109171332748782606529244181369463335545643421667080846464525733708141696286498050621595155498521086286169239085891713187842995822540602019343900773426804757087718769018438377487394541379804498758782,
  2092016449081019349684992874138403706957041734716101681498257762058420165125654251898939094439331147846639154312334376642436770836915957357127464320393144285506978335406479148934162556316543609327827554069281954499684762286033628196538403054970923548982186742033318734070562667083532511568834150089714922370924676798781930597186012423858202639641063846271075212789232530623578507649456861355524515242899305880080371215323382114095164766040685691,
  52798645003878457539126967327978646773201551698269093581158931162998540978511361850673740472475546436541972638007167700690942395393612720859806647674672920894882301314987407857306869549586106711657422095911042617420141605510885421253049132951105347157687633291367698941071405250813611385381639929299654412414496808714486316425642594978294731817128297191223576261529920004841128618689922620535538713850819136148474995,
  93809261935296495480024685322219486696860264739430885819802531426585468590456523770414211324514452640442565761371091139221541663549159079595426515088668725893871142541219172595010882660320872472220067013543024813881412048678953998566935275040156735621580142404624260056635770682850181590545096356558263655875758766561100687413850233293558512944893509592475952695130905289775027880964488178175390690415,
  953085511481897723074759347164801554395080949406814622985353604342385552465439666813882002156943708392476346100798966790880774121975235526683530852479945513018384597156833942979955164749475901505652588036903897575016473651316038600407684214500508556949172041914208149043826749370666140197125485448969362071044012281401676664274419533508448166906980226086700624930881146559460805737,
  74924133699985645006858722541982767855789220611203275323984739581656814139410662945480494603029834953305750646762892479436005552717574581836355779721748299586741496171169925124767015284550651126272958122550268449496792525779470244338238066267879294282860575616535961104272506581007417573324515712908179389886834035243175184102155922987768229045507274146914,
  12962441578308697698732868374873976170999536378652769764343913073971329461431284395483388255639911508933005803877552646383873704278799102729531481871789588319962234497977206116870150476448166443897231197261352852059070249408406961197676211590630887688407296350935732184682341214966224579692659589185924627604951848714223244378,
  539427282916217347888735975878835560750817152559724516994871007661027903604561868113898014243370513331836273694270052722385107732338577881707722740856186502744788006142756565502012172907237538168140448281514252168084840646899075072967804276604557577387353193391418461691622739025847096917592168698121639973973,
  113526479346541991488593805234825294482365860909462225110033063467171394898764424336889722123325595207336366957321559967457127548458874472410492837649799674740379823374657911150167101343203090362810047490610746352367183707869288327135707299438028828015989987436470205514,
  30050229998761705598993795385016055007202434306946103250332874847766556379831988845318049177736036734491743848208223378583056852970177050286158550099777706724641664226651675448392606935973112984900250053448381056203793814576899839218842370014570607296527431,
  1426128192622861965926358384003166167066672693582615547505096827002241288998328840313808000794016058944731592193820326653548751151219979374648529781956945893864155342910155638049395592782627893,
  3321838962425986576948677085537584943115341188468854639763832310830084045142389261387146807414153811327372069349973470368803420075392084968794498098008262700543844812852271,
  71277508659263827066191189146492861938219484296203226127,
  1995871007117160374633776848805319690
]
def atlas24Chunk : Fin 64 → List Nat
  | ⟨0, _⟩ => atlas24Chunk_0
  | ⟨1, _⟩ => atlas24Chunk_1
  | ⟨2, _⟩ => atlas24Chunk_2
  | ⟨3, _⟩ => atlas24Chunk_3
  | ⟨4, _⟩ => atlas24Chunk_4
  | ⟨5, _⟩ => atlas24Chunk_5
  | ⟨6, _⟩ => atlas24Chunk_6
  | ⟨7, _⟩ => atlas24Chunk_7
  | ⟨8, _⟩ => atlas24Chunk_8
  | ⟨9, _⟩ => atlas24Chunk_9
  | ⟨10, _⟩ => atlas24Chunk_10
  | ⟨11, _⟩ => atlas24Chunk_11
  | ⟨12, _⟩ => atlas24Chunk_12
  | ⟨13, _⟩ => atlas24Chunk_13
  | ⟨14, _⟩ => atlas24Chunk_14
  | ⟨15, _⟩ => atlas24Chunk_15
  | ⟨16, _⟩ => atlas24Chunk_16
  | ⟨17, _⟩ => atlas24Chunk_17
  | ⟨18, _⟩ => atlas24Chunk_18
  | ⟨19, _⟩ => atlas24Chunk_19
  | ⟨20, _⟩ => atlas24Chunk_20
  | ⟨21, _⟩ => atlas24Chunk_21
  | ⟨22, _⟩ => atlas24Chunk_22
  | ⟨23, _⟩ => atlas24Chunk_23
  | ⟨24, _⟩ => atlas24Chunk_24
  | ⟨25, _⟩ => atlas24Chunk_25
  | ⟨26, _⟩ => atlas24Chunk_26
  | ⟨27, _⟩ => atlas24Chunk_27
  | ⟨28, _⟩ => atlas24Chunk_28
  | ⟨29, _⟩ => atlas24Chunk_29
  | ⟨30, _⟩ => atlas24Chunk_30
  | ⟨31, _⟩ => atlas24Chunk_31
  | ⟨32, _⟩ => atlas24Chunk_32
  | ⟨33, _⟩ => atlas24Chunk_33
  | ⟨34, _⟩ => atlas24Chunk_34
  | ⟨35, _⟩ => atlas24Chunk_35
  | ⟨36, _⟩ => atlas24Chunk_36
  | ⟨37, _⟩ => atlas24Chunk_37
  | ⟨38, _⟩ => atlas24Chunk_38
  | ⟨39, _⟩ => atlas24Chunk_39
  | ⟨40, _⟩ => atlas24Chunk_40
  | ⟨41, _⟩ => atlas24Chunk_41
  | ⟨42, _⟩ => atlas24Chunk_42
  | ⟨43, _⟩ => atlas24Chunk_43
  | ⟨44, _⟩ => atlas24Chunk_44
  | ⟨45, _⟩ => atlas24Chunk_45
  | ⟨46, _⟩ => atlas24Chunk_46
  | ⟨47, _⟩ => atlas24Chunk_47
  | ⟨48, _⟩ => atlas24Chunk_48
  | ⟨49, _⟩ => atlas24Chunk_49
  | ⟨50, _⟩ => atlas24Chunk_50
  | ⟨51, _⟩ => atlas24Chunk_51
  | ⟨52, _⟩ => atlas24Chunk_52
  | ⟨53, _⟩ => atlas24Chunk_53
  | ⟨54, _⟩ => atlas24Chunk_54
  | ⟨55, _⟩ => atlas24Chunk_55
  | ⟨56, _⟩ => atlas24Chunk_56
  | ⟨57, _⟩ => atlas24Chunk_57
  | ⟨58, _⟩ => atlas24Chunk_58
  | ⟨59, _⟩ => atlas24Chunk_59
  | ⟨60, _⟩ => atlas24Chunk_60
  | ⟨61, _⟩ => atlas24Chunk_61
  | ⟨62, _⟩ => atlas24Chunk_62
  | ⟨63, _⟩ => atlas24Chunk_63
  | ⟨_ + 64, h⟩ => by omega
def W_Atlas24 (w : Word) : Prop := ∃ (c : Fin 64) (v : Nat), v ∈ atlas24Chunk c ∧ w = decWord (unpack72Word v)
def B_Atlas24 (w : Word) : Prop := ∃ (c : Fin 64) (v : Nat), v ∈ atlas24Chunk c ∧ w = invWord (decWord (unpack72Word v))
theorem Atlas24_inv_iff (w : Word) : B_Atlas24 w ↔ W_Atlas24 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, v, hm, rfl⟩
  · rintro ⟨c, v, hm, hw⟩; exact ⟨c, v, hm, by rw [← hw, invWord_invWord]⟩

def atlas24ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 78, .neg 58, .neg 66, .pos 1, .pos 58, .neg 65, .neg 85, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .pos 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 96, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .pos 1, .pos 72, .pos 66, .pos 58, .neg 79, .neg 91, .pos 1, .pos 79, .neg 58, .neg 66, .neg 72, .pos 1, .pos 66, .pos 58, .neg 78, .neg 86, .neg 136, .neg 153, .neg 174, .neg 202, .neg 1, .pos 11, .neg 10, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 78, .neg 58, .neg 66, .pos 1, .pos 58, .neg 65, .neg 85, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1]
  | ⟨_ + 3, h⟩ => by omega
def atlas24ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 110, .neg 117, .neg 129, .neg 145, .neg 165]
  | ⟨1, _⟩ => [.pos 903, .pos 749, .pos 619, .pos 514, .pos 85, .pos 65, .neg 58, .neg 1, .pos 66, .pos 58, .neg 78, .neg 1, .pos 86, .pos 78, .neg 58, .neg 66, .neg 1, .pos 72, .pos 66, .pos 58, .neg 79, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 91, .pos 79, .neg 58, .neg 66, .neg 72, .neg 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 96, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .neg 1, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 92, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 109, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .neg 1, .pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 110, .pos 102, .neg 103, .neg 433]
  | ⟨2, _⟩ => [.pos 121, .pos 112, .pos 106, .pos 100, .pos 85, .pos 65, .neg 58, .neg 1, .pos 66, .pos 58, .neg 78, .neg 1, .pos 86, .pos 78, .neg 58, .neg 66, .neg 1, .pos 72, .pos 66, .pos 58, .neg 79, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas24ObsM1 : Word := [.pos 1]
def atlas24ObsM2 : Word := [.pos 65]
def atlas24ObsM3 : Word := [.neg 58]
def atlas24ObsPre : Word := [.pos 3, .neg 7]
def atlas24ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def atlas24ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .pos 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 96, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 110, .neg 117, .pos 1, .pos 110, .pos 102, .neg 103, .neg 128, .neg 144, .pos 1, .pos 128, .pos 103, .neg 102, .neg 110, .pos 1, .pos 102, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .neg 93, .pos 1, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 92, .neg 109, .neg 163, .neg 188, .neg 225, .neg 265, .neg 1, .pos 11, .neg 10, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .pos 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 96, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11]
  | ⟨_ + 3, h⟩ => by omega
def atlas24ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 58, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨1, _⟩ => [.pos 309, .pos 257, .pos 215, .pos 184, .pos 96, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .neg 1, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 92, .neg 1, .pos 109, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .neg 1, .pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 110, .pos 102, .neg 103, .neg 160]
  | ⟨2, _⟩ => [.pos 204, .pos 176, .pos 155, .pos 139, .pos 96, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .neg 1, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 92, .neg 1, .pos 109, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .neg 1, .pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas24ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 85]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 79, .neg 58, .neg 66, .neg 72, .pos 1, .pos 66, .pos 58, .neg 78, .neg 86, .pos 1, .pos 78, .neg 58, .neg 66, .pos 1, .pos 58, .neg 65, .neg 85, .neg 100, .pos 1, .pos 85]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 58, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 85]
  | ⟨_ + 3, h⟩ => by omega
def atlas24ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 58, .neg 1, .pos 66, .pos 58, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .pos 78, .neg 58, .neg 66, .neg 1, .pos 72, .pos 66, .pos 58, .neg 79, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 91, .pos 79, .neg 58, .neg 66, .neg 72, .neg 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 96, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .neg 1, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 92, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 109, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .neg 1, .pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 110, .pos 102, .neg 103, .neg 513]
  | ⟨1, _⟩ => [.neg 58, .neg 1, .pos 66, .pos 58, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 58, .neg 1, .pos 66, .pos 58, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11, .pos 1, .pos 419, .pos 351, .pos 290, .pos 243, .pos 86, .pos 78, .neg 58, .neg 66, .neg 1, .pos 72, .pos 66, .pos 58, .neg 79, .neg 1, .pos 91, .pos 79, .neg 58, .neg 66, .neg 72, .neg 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 96, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .neg 1, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 92, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 109, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .neg 1, .pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas24ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 91, .pos 79]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .pos 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 96, .pos 1, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .pos 1, .pos 72, .pos 66, .pos 58, .neg 79, .neg 91, .neg 114, .neg 124, .neg 137, .neg 154, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 91, .pos 79]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 58, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 85, .pos 65, .neg 58, .neg 1, .pos 66, .pos 58, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .pos 78, .neg 58, .neg 66, .neg 1, .pos 72, .pos 66, .pos 58, .neg 79, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 91, .pos 79]
  | ⟨_ + 3, h⟩ => by omega
def atlas24ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 66, .neg 72, .neg 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 96, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .neg 1, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 92, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 109, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .neg 1, .pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 110, .pos 102, .neg 103, .neg 255]
  | ⟨1, _⟩ => [.neg 66, .neg 72, .neg 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11, .pos 1, .pos 309, .pos 257, .pos 215, .pos 184, .pos 96, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .neg 1, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 92, .neg 1, .pos 109, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .neg 1, .pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 110, .pos 102, .neg 103, .neg 160]
  | ⟨2, _⟩ => [.neg 66, .neg 72, .neg 1, .pos 80, .pos 72, .pos 66, .pos 58, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11, .pos 1, .pos 204, .pos 176, .pos 155, .pos 139, .pos 96, .pos 87, .neg 58, .neg 66, .neg 72, .neg 80, .neg 1, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 92, .neg 1, .pos 109, .pos 92, .neg 58, .neg 66, .neg 72, .neg 80, .neg 88, .neg 1, .pos 93, .pos 88, .pos 80, .pos 72, .pos 66, .pos 58, .neg 102, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private def checkAtlas24Packed (v : Nat) : Bool := checkJointNfa4Killed m4_1 atlas24Nfa4EntryNat v
private theorem atlas24Chunk_0_ok : atlas24Chunk_0.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_1_ok : atlas24Chunk_1.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_2_ok : atlas24Chunk_2.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_3_ok : atlas24Chunk_3.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_4_ok : atlas24Chunk_4.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_5_ok : atlas24Chunk_5.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_6_ok : atlas24Chunk_6.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_7_ok : atlas24Chunk_7.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_8_ok : atlas24Chunk_8.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_9_ok : atlas24Chunk_9.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_10_ok : atlas24Chunk_10.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_11_ok : atlas24Chunk_11.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_12_ok : atlas24Chunk_12.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_13_ok : atlas24Chunk_13.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_14_ok : atlas24Chunk_14.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_15_ok : atlas24Chunk_15.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_16_ok : atlas24Chunk_16.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_17_ok : atlas24Chunk_17.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_18_ok : atlas24Chunk_18.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_19_ok : atlas24Chunk_19.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_20_ok : atlas24Chunk_20.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_21_ok : atlas24Chunk_21.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_22_ok : atlas24Chunk_22.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_23_ok : atlas24Chunk_23.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_24_ok : atlas24Chunk_24.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_25_ok : atlas24Chunk_25.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_26_ok : atlas24Chunk_26.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_27_ok : atlas24Chunk_27.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_28_ok : atlas24Chunk_28.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_29_ok : atlas24Chunk_29.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_30_ok : atlas24Chunk_30.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_31_ok : atlas24Chunk_31.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_32_ok : atlas24Chunk_32.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_33_ok : atlas24Chunk_33.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_34_ok : atlas24Chunk_34.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_35_ok : atlas24Chunk_35.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_36_ok : atlas24Chunk_36.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_37_ok : atlas24Chunk_37.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_38_ok : atlas24Chunk_38.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_39_ok : atlas24Chunk_39.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_40_ok : atlas24Chunk_40.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_41_ok : atlas24Chunk_41.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_42_ok : atlas24Chunk_42.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_43_ok : atlas24Chunk_43.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_44_ok : atlas24Chunk_44.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_45_ok : atlas24Chunk_45.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_46_ok : atlas24Chunk_46.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_47_ok : atlas24Chunk_47.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_48_ok : atlas24Chunk_48.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_49_ok : atlas24Chunk_49.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_50_ok : atlas24Chunk_50.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_51_ok : atlas24Chunk_51.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_52_ok : atlas24Chunk_52.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_53_ok : atlas24Chunk_53.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_54_ok : atlas24Chunk_54.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_55_ok : atlas24Chunk_55.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_56_ok : atlas24Chunk_56.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_57_ok : atlas24Chunk_57.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_58_ok : atlas24Chunk_58.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_59_ok : atlas24Chunk_59.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_60_ok : atlas24Chunk_60.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_61_ok : atlas24Chunk_61.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_62_ok : atlas24Chunk_62.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_63_ok : atlas24Chunk_63.all checkAtlas24Packed = true := Eq.refl true
private theorem atlas24Chunk_all_ok : ∀ c : Fin 64, (atlas24Chunk c).all checkAtlas24Packed = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas24Chunk_0_ok
    | 1, _ => exact atlas24Chunk_1_ok
    | 2, _ => exact atlas24Chunk_2_ok
    | 3, _ => exact atlas24Chunk_3_ok
    | 4, _ => exact atlas24Chunk_4_ok
    | 5, _ => exact atlas24Chunk_5_ok
    | 6, _ => exact atlas24Chunk_6_ok
    | 7, _ => exact atlas24Chunk_7_ok
    | 8, _ => exact atlas24Chunk_8_ok
    | 9, _ => exact atlas24Chunk_9_ok
    | 10, _ => exact atlas24Chunk_10_ok
    | 11, _ => exact atlas24Chunk_11_ok
    | 12, _ => exact atlas24Chunk_12_ok
    | 13, _ => exact atlas24Chunk_13_ok
    | 14, _ => exact atlas24Chunk_14_ok
    | 15, _ => exact atlas24Chunk_15_ok
    | 16, _ => exact atlas24Chunk_16_ok
    | 17, _ => exact atlas24Chunk_17_ok
    | 18, _ => exact atlas24Chunk_18_ok
    | 19, _ => exact atlas24Chunk_19_ok
    | 20, _ => exact atlas24Chunk_20_ok
    | 21, _ => exact atlas24Chunk_21_ok
    | 22, _ => exact atlas24Chunk_22_ok
    | 23, _ => exact atlas24Chunk_23_ok
    | 24, _ => exact atlas24Chunk_24_ok
    | 25, _ => exact atlas24Chunk_25_ok
    | 26, _ => exact atlas24Chunk_26_ok
    | 27, _ => exact atlas24Chunk_27_ok
    | 28, _ => exact atlas24Chunk_28_ok
    | 29, _ => exact atlas24Chunk_29_ok
    | 30, _ => exact atlas24Chunk_30_ok
    | 31, _ => exact atlas24Chunk_31_ok
    | 32, _ => exact atlas24Chunk_32_ok
    | 33, _ => exact atlas24Chunk_33_ok
    | 34, _ => exact atlas24Chunk_34_ok
    | 35, _ => exact atlas24Chunk_35_ok
    | 36, _ => exact atlas24Chunk_36_ok
    | 37, _ => exact atlas24Chunk_37_ok
    | 38, _ => exact atlas24Chunk_38_ok
    | 39, _ => exact atlas24Chunk_39_ok
    | 40, _ => exact atlas24Chunk_40_ok
    | 41, _ => exact atlas24Chunk_41_ok
    | 42, _ => exact atlas24Chunk_42_ok
    | 43, _ => exact atlas24Chunk_43_ok
    | 44, _ => exact atlas24Chunk_44_ok
    | 45, _ => exact atlas24Chunk_45_ok
    | 46, _ => exact atlas24Chunk_46_ok
    | 47, _ => exact atlas24Chunk_47_ok
    | 48, _ => exact atlas24Chunk_48_ok
    | 49, _ => exact atlas24Chunk_49_ok
    | 50, _ => exact atlas24Chunk_50_ok
    | 51, _ => exact atlas24Chunk_51_ok
    | 52, _ => exact atlas24Chunk_52_ok
    | 53, _ => exact atlas24Chunk_53_ok
    | 54, _ => exact atlas24Chunk_54_ok
    | 55, _ => exact atlas24Chunk_55_ok
    | 56, _ => exact atlas24Chunk_56_ok
    | 57, _ => exact atlas24Chunk_57_ok
    | 58, _ => exact atlas24Chunk_58_ok
    | 59, _ => exact atlas24Chunk_59_ok
    | 60, _ => exact atlas24Chunk_60_ok
    | 61, _ => exact atlas24Chunk_61_ok
    | 62, _ => exact atlas24Chunk_62_ok
    | 63, _ => exact atlas24Chunk_63_ok
    | _ + 64, h => omega

private theorem atlas24_obs_diag : ∀ i : Fin 3, W_Atlas24 (atlas24ObsU i ++ atlas24ObsV i)
  | ⟨0, _⟩ => ⟨⟨5, by decide⟩, atlas24Chunk_5[23]'(by decide), List.getElem_mem (l := atlas24Chunk_5) (n := 23) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨13, by decide⟩, atlas24Chunk_13[1]'(by decide), List.getElem_mem (l := atlas24Chunk_13) (n := 1) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, atlas24Chunk_2[2]'(by decide), List.getElem_mem (l := atlas24Chunk_2) (n := 2) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas24_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas24 (atlas24ObsU i ++ atlas24ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨52, by decide⟩, atlas24Chunk_52[3]'(by decide), List.getElem_mem (l := atlas24Chunk_52) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨10, by decide⟩, atlas24Chunk_10[21]'(by decide), List.getElem_mem (l := atlas24Chunk_10) (n := 21) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, atlas24Chunk_27[16]'(by decide), List.getElem_mem (l := atlas24Chunk_27) (n := 16) (by decide), by rfl⟩
private theorem atlas24_obs_ann : ∀ i : Fin 3, B_Atlas24 (atlas24ObsU i ++ ((List.replicate (4 + 1) atlas24ObsM1 ++ [atlas24ObsM2, atlas24ObsM3]).flatten ++ atlas24ObsTail))
  | ⟨0, _⟩ => ⟨⟨16, by decide⟩, atlas24Chunk_16[23]'(by decide), List.getElem_mem (l := atlas24Chunk_16) (n := 23) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨49, by decide⟩, atlas24Chunk_49[20]'(by decide), List.getElem_mem (l := atlas24Chunk_49) (n := 20) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨51, by decide⟩, atlas24Chunk_51[5]'(by decide), List.getElem_mem (l := atlas24Chunk_51) (n := 5) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas24_obs_pre : W_Atlas24 (atlas24ObsPre ++ atlas24ObsTail) :=
  ⟨⟨5, by decide⟩, atlas24Chunk_5[24]'(by decide), List.getElem_mem (l := atlas24Chunk_5) (n := 24) (by decide), by rfl⟩
private theorem atlas24_obs_p1_diag : ∀ i : Fin 3, W_Atlas24 ((atlas24ObsP1 i ++ atlas24ObsM1) ++ atlas24ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨16, by decide⟩, atlas24Chunk_16[23]'(by decide), List.getElem_mem (l := atlas24Chunk_16) (n := 23) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, atlas24Chunk_3[7]'(by decide), List.getElem_mem (l := atlas24Chunk_3) (n := 7) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨53, by decide⟩, atlas24Chunk_53[14]'(by decide), List.getElem_mem (l := atlas24Chunk_53) (n := 14) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas24_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas24 ((atlas24ObsP1 i ++ atlas24ObsM1) ++ atlas24ObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨56, by decide⟩, atlas24Chunk_56[16]'(by decide), List.getElem_mem (l := atlas24Chunk_56) (n := 16) (by decide), by rfl⟩
  · exact ⟨⟨14, by decide⟩, atlas24Chunk_14[18]'(by decide), List.getElem_mem (l := atlas24Chunk_14) (n := 18) (by decide), by rfl⟩
  · exact ⟨⟨22, by decide⟩, atlas24Chunk_22[10]'(by decide), List.getElem_mem (l := atlas24Chunk_22) (n := 10) (by decide), by rfl⟩
private theorem atlas24_obs_p2_diag : ∀ i : Fin 3, W_Atlas24 ((atlas24ObsP2 i ++ atlas24ObsM2) ++ atlas24ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨8, by decide⟩, atlas24Chunk_8[2]'(by decide), List.getElem_mem (l := atlas24Chunk_8) (n := 2) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨45, by decide⟩, atlas24Chunk_45[19]'(by decide), List.getElem_mem (l := atlas24Chunk_45) (n := 19) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨15, by decide⟩, atlas24Chunk_15[2]'(by decide), List.getElem_mem (l := atlas24Chunk_15) (n := 2) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas24_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas24 ((atlas24ObsP2 i ++ atlas24ObsM2) ++ atlas24ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨51, by decide⟩, atlas24Chunk_51[24]'(by decide), List.getElem_mem (l := atlas24Chunk_51) (n := 24) (by decide), by rfl⟩
  · exact ⟨⟨10, by decide⟩, atlas24Chunk_10[4]'(by decide), List.getElem_mem (l := atlas24Chunk_10) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨39, by decide⟩, atlas24Chunk_39[2]'(by decide), List.getElem_mem (l := atlas24Chunk_39) (n := 2) (by decide), by rfl⟩
private theorem atlas24_obs_p3_diag : ∀ i : Fin 3, W_Atlas24 ((atlas24ObsP3 i ++ atlas24ObsM3) ++ atlas24ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨47, by decide⟩, atlas24Chunk_47[8]'(by decide), List.getElem_mem (l := atlas24Chunk_47) (n := 8) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨35, by decide⟩, atlas24Chunk_35[3]'(by decide), List.getElem_mem (l := atlas24Chunk_35) (n := 3) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨16, by decide⟩, atlas24Chunk_16[2]'(by decide), List.getElem_mem (l := atlas24Chunk_16) (n := 2) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas24_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas24 ((atlas24ObsP3 i ++ atlas24ObsM3) ++ atlas24ObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨23, by decide⟩, atlas24Chunk_23[10]'(by decide), List.getElem_mem (l := atlas24Chunk_23) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, atlas24Chunk_27[13]'(by decide), List.getElem_mem (l := atlas24Chunk_27) (n := 13) (by decide), by rfl⟩
  · exact ⟨⟨44, by decide⟩, atlas24Chunk_44[4]'(by decide), List.getElem_mem (l := atlas24Chunk_44) (n := 4) (by decide), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, active `e4`) instantiation on `Asym_R4L7_zc4e1_zc6e4(7817)`! -/
def atlas24ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas24 B_Atlas24 where
  u := atlas24ObsU; v := atlas24ObsV; hdiag := atlas24_obs_diag; hupper := atlas24_obs_upper
  m1 := atlas24ObsM1; m2 := atlas24ObsM2; m3 := atlas24ObsM3; pre := atlas24ObsPre; tail := atlas24ObsTail
  hann := atlas24_obs_ann; hpre := atlas24_obs_pre
  p1 := atlas24ObsP1; q1 := atlas24ObsQ1; hdiag1 := atlas24_obs_p1_diag; hupper1 := atlas24_obs_p1_upper
  p2 := atlas24ObsP2; q2 := atlas24ObsQ2; hdiag2 := atlas24_obs_p2_diag; hupper2 := atlas24_obs_p2_upper
  p3 := atlas24ObsP3; q3 := atlas24ObsQ3; hdiag3 := atlas24_obs_p3_diag; hupper3 := atlas24_obs_p3_upper

theorem atlas24NFA4_certifies : NFAPromiseCertifies atlas24NFA4 W_Atlas24 B_Atlas24 := by
  constructor
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_1 atlas24Nfa4EntryNat atlas24Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas24Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_1 atlas24Nfa4OpNat (unpack72Word v) hpd.1).mp hc.2.1
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_1 atlas24Nfa4EntryNat atlas24Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas24Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_1 (fun k => (atlas24Nfa4EntryNat k).nfaOp) (invWordNat (unpack72Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `Asym_R4L7_zc4e1_zc6e4(7817)`! -/
def atlas24SideBSchema : ActiveEmSideBSchema 4 W_Atlas24 B_Atlas24 where
  obs := atlas24ObsE4Schema
  A4 := atlas24NFA4
  hA4 := atlas24NFA4_certifies

/-- `[机证]` 24TH ATLAS FAMILY `Asym_R4L7_zc4e1_zc6e4(7817)` (`67`c / `81` AST, `3,280` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic)! -/
theorem theorem_Atlas24_AsymR4L7Zc4E1Zc6E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utAsymR4L7Zc4E1Zc6E4.isClosed 0 = true ∧
    utAsymR4L7Zc4E1Zc6E4.astSize = 81 ∧
    (∀ w, B_Atlas24 w ↔ W_Atlas24 (invWord w)) ∧
    (∀ w, W_Atlas24 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas24 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas24 B_Atlas24) := by
  refine ⟨utAsymR4L7Zc4E1Zc6E4_isClosed, utAsymR4L7Zc4E1Zc6E4_astSize, Atlas24_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas24 B_Atlas24 atlas24ObsE4Schema⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_1 atlas24Nfa4EntryNat atlas24Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas24Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_1 atlas24Nfa4EntryNat atlas24Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas24Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 24TH ATLAS FAMILY CROWN JEWEL (`Asym_R4L7_zc4e1_zc6e4(7817)`, `67`c / `81` AST, `3,280` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`! -/
theorem theorem_Atlas24_AsymR4L7Zc4E1Zc6E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymR4L7Zc4E1Zc6E4.isClosed 0 = true ∧
    utAsymR4L7Zc4E1Zc6E4.astSize = 81 ∧
    (∀ w, B_Atlas24 w ↔ W_Atlas24 (invWord w)) ∧
    (∀ w, W_Atlas24 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas24 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas24 B_Atlas24) ∧
    SignedPromiseCertifies (nfaToNonNeg K atlas24NFA4).rep W_Atlas24 B_Atlas24 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas24 B_Atlas24) ∧
    NonNegPromiseCertifies (nfaToNonNeg K atlas24NFA4) W_Atlas24 B_Atlas24 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas24 B_Atlas24) ∧
    NFAPromiseCertifies atlas24NFA4 W_Atlas24 B_Atlas24 := by
  have hbase := theorem_Atlas24_AsymR4L7Zc4E1Zc6E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas24 B_Atlas24 atlas24SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

-- ============================================================================
end Track65EAtlas24SideB
