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

namespace Track64EAtlas22SideB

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
-- SECTION 7 (PILLAR 2B): 11-BIT WORD UNPACKER + `invKill` NFA4 ACCELERATOR
-- ============================================================================

-- 11-bit GMP word unpacker (`radix = 2048`, `B88_64 = 2048^8`, length field `< 1024`)
def B88_64 : Nat := 309485009821345068724781056

def unpack64WordAcc : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 8, n, acc =>
      withStrictNat (Nat.mod n B88_64) fun c =>
      withStrictNat (Nat.div n B88_64) fun n' =>
      withStrictNat (Nat.mod c 2048) fun a0 =>
      withStrictNat (Nat.div c 2048) fun c1 =>
      withStrictNat (Nat.mod c1 2048) fun a1 =>
      withStrictNat (Nat.div c1 2048) fun c2 =>
      withStrictNat (Nat.mod c2 2048) fun a2 =>
      withStrictNat (Nat.div c2 2048) fun c3 =>
      withStrictNat (Nat.mod c3 2048) fun a3 =>
      withStrictNat (Nat.div c3 2048) fun c4 =>
      withStrictNat (Nat.mod c4 2048) fun a4 =>
      withStrictNat (Nat.div c4 2048) fun c5 =>
      withStrictNat (Nat.mod c5 2048) fun a5 =>
      withStrictNat (Nat.div c5 2048) fun c6 =>
      withStrictNat (Nat.mod c6 2048) fun a6 =>
      withStrictNat (Nat.div c6 2048) fun a7 =>
        unpack64WordAcc k n' (a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: acc)
  | k + 1, n, acc =>
      withStrictNat (Nat.mod n 2048) fun a0 =>
      withStrictNat (Nat.div n 2048) fun n' =>
        unpack64WordAcc k n' (a0 :: acc)

def unpack64Word (v : Nat) : List Nat :=
  unpack64WordAcc (Nat.mod v 1024) (Nat.div v 1024) []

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

private def a22_d8 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a22_d64 : T64 Nfa4Entry := T64.mk a22_d8 a22_d8 a22_d8 a22_d8 a22_d8 a22_d8 a22_d8 a22_d8
private def a22_d512 : T512 Nfa4Entry := T512.mk a22_d64 a22_d64 a22_d64 a22_d64 a22_d64 a22_d64 a22_d64 a22_d64
private def a22_8_0_0_0_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_8_0_0_0_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_13 m4_0 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_8_0_0_0_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_8_0_0_0_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_0_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_8_0_0_0_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_64_0_0_0 : T64 Nfa4Entry := T64.mk a22_d8 a22_8_0_0_0_1 a22_8_0_0_0_2 a22_8_0_0_0_3 a22_8_0_0_0_4 a22_8_0_0_0_5 a22_8_0_0_0_4 a22_8_0_0_0_7
private def a22_8_0_0_1_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_8_0_0_1_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_3 m4_6 m4_11 m4_9), false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a22_8_0_0_1_3 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_1_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_14 m4_1 m4_3 m4_7), false⟩ ⟨(.mat m4_4 m4_12 m4_1 m4_10), false⟩ ⟨.id, false⟩
private def a22_8_0_0_1_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, false⟩ ⟨(.mat m4_8 m4_1 m4_13 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_1_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_64_0_0_1 : T64 Nfa4Entry := T64.mk a22_8_0_0_1_0 a22_8_0_0_0_7 a22_8_0_0_1_2 a22_8_0_0_1_3 a22_8_0_0_0_4 a22_8_0_0_1_5 a22_8_0_0_1_6 a22_8_0_0_1_7
private def a22_8_0_0_2_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a22_8_0_0_2_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_2_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_11 m4_12 m4_2 m4_5), false⟩ ⟨(.mat m4_2 m4_0 m4_4 m4_3), false⟩ ⟨(.mat m4_5 m4_3 m4_3 m4_2), false⟩ ⟨(.mat m4_4 m4_0 m4_8 m4_7), false⟩ ⟨(.mat m4_9 m4_5 m4_2 m4_1), false⟩ ⟨(.mat m4_1 m4_1 m4_10 m4_6), false⟩ ⟨.id, false⟩
private def a22_8_0_0_2_3 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_8 m4_9 m4_12), false⟩
private def a22_8_0_0_2_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_12 m4_8 m4_10), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_2_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_3 m4_4 m4_1 m4_7), false⟩ ⟨(.mat m4_4 m4_1 m4_8 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_8_0_0_2_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_7 m4_2 m4_8 m4_4), false⟩ ⟨(.mat m4_1 m4_12 m4_4 m4_2), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a22_8_0_0_2_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_64_0_0_2 : T64 Nfa4Entry := T64.mk a22_8_0_0_2_0 a22_8_0_0_2_1 a22_8_0_0_2_2 a22_8_0_0_2_3 a22_8_0_0_2_4 a22_8_0_0_2_5 a22_8_0_0_2_6 a22_8_0_0_2_7
private def a22_8_0_0_3_0 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_12 m4_12 m4_3 m4_13), false⟩ ⟨(.mat m4_4 m4_15 m4_2 m4_1), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a22_8_0_0_3_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨(.mat m4_15 m4_8 m4_0 m4_1), false⟩ ⟨(.mat m4_0 m4_2 m4_4 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_5 m4_1 m4_10 m4_15), false⟩ ⟨(.mat m4_9 m4_10 m4_6 m4_9), false⟩ ⟨(.mat m4_1 m4_2 m4_13 m4_2), false⟩
private def a22_8_0_0_3_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_2 m4_15 m4_8), false⟩ ⟨(.mat m4_4 m4_3 m4_0 m4_0), false⟩ ⟨(.mat m4_9 m4_7 m4_1 m4_9), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_8 m4_2 m4_6 m4_5), false⟩ ⟨(.mat m4_12 m4_7 m4_14 m4_7), false⟩ ⟨.full, true⟩
private def a22_8_0_0_3_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_11 m4_9 m4_1 m4_8), false⟩ ⟨(.mat m4_4 m4_12 m4_6 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_7 m4_0 m4_6 m4_7), false⟩ ⟨(.mat m4_1 m4_0 m4_7 m4_8), false⟩ ⟨(.mat m4_4 m4_7 m4_1 m4_4), false⟩
private def a22_8_0_0_3_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_0 m4_12 m4_1), false⟩ ⟨(.mat m4_1 m4_0 m4_3 m4_11), false⟩ ⟨(.mat m4_3 m4_0 m4_0 m4_1), false⟩ ⟨(.mat m4_2 m4_7 m4_3 m4_7), false⟩ ⟨(.mat m4_2 m4_13 m4_7 m4_9), false⟩ ⟨(.mat m4_8 m4_13 m4_11 m4_4), false⟩ ⟨(.mat m4_9 m4_9 m4_6 m4_0), false⟩ ⟨(.mat m4_1 m4_2 m4_6 m4_0), false⟩
private def a22_8_0_0_3_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_6 m4_5 m4_1), false⟩ ⟨(.mat m4_0 m4_0 m4_4 m4_1), false⟩ ⟨(.mat m4_14 m4_15 m4_14 m4_1), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_4 m4_10 m4_4 m4_9), false⟩
private def a22_8_0_0_3_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_3 m4_7 m4_10 m4_10), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_10 m4_1 m4_6 m4_2), false⟩ ⟨(.mat m4_0 m4_4 m4_10 m4_0), false⟩ ⟨(.mat m4_1 m4_4 m4_11 m4_2), false⟩ ⟨(.mat m4_3 m4_2 m4_0 m4_5), false⟩ ⟨(.mat m4_1 m4_5 m4_7 m4_7), false⟩
private def a22_8_0_0_3_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_8 m4_11 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_8 m4_11 m4_3 m4_15), false⟩ ⟨(.mat m4_8 m4_5 m4_10 m4_8), false⟩ ⟨(.mat m4_12 m4_2 m4_6 m4_7), false⟩ ⟨(.mat m4_6 m4_3 m4_6 m4_2), false⟩ ⟨(.mat m4_7 m4_2 m4_10 m4_11), false⟩
private def a22_64_0_0_3 : T64 Nfa4Entry := T64.mk a22_8_0_0_3_0 a22_8_0_0_3_1 a22_8_0_0_3_2 a22_8_0_0_3_3 a22_8_0_0_3_4 a22_8_0_0_3_5 a22_8_0_0_3_6 a22_8_0_0_3_7
private def a22_8_0_0_4_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_11 m4_5 m4_0), false⟩ ⟨(.mat m4_0 m4_11 m4_2 m4_6), false⟩ ⟨(.mat m4_5 m4_0 m4_0 m4_11), false⟩ ⟨(.mat m4_9 m4_1 m4_15 m4_6), false⟩ ⟨(.mat m4_1 m4_11 m4_9 m4_12), false⟩ ⟨(.mat m4_3 m4_1 m4_11 m4_1), false⟩ ⟨(.mat m4_0 m4_3 m4_14 m4_0), false⟩ ⟨(.mat m4_4 m4_1 m4_0 m4_13), false⟩
private def a22_8_0_0_4_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_2 m4_9 m4_4 m4_13), false⟩ ⟨(.mat m4_3 m4_10 m4_9 m4_5), false⟩ ⟨(.mat m4_8 m4_0 m4_0 m4_0), false⟩ ⟨(.mat m4_0 m4_0 m4_4 m4_4), false⟩ ⟨(.mat m4_7 m4_0 m4_8 m4_14), false⟩ ⟨(.mat m4_1 m4_8 m4_12 m4_2), false⟩ ⟨(.mat m4_3 m4_7 m4_8 m4_12), false⟩ ⟨.full, true⟩
private def a22_8_0_0_4_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_5 m4_8 m4_0 m4_7), false⟩ ⟨(.mat m4_0 m4_13 m4_7 m4_14), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_11 m4_8 m4_3), false⟩
private def a22_8_0_0_4_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_9 m4_8 m4_9 m4_12), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_3 m4_7 m4_0 m4_0), false⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_13), false⟩ ⟨(.mat m4_6 m4_8 m4_13 m4_5), false⟩ ⟨(.mat m4_0 m4_8 m4_2 m4_0), false⟩ ⟨(.mat m4_8 m4_2 m4_6 m4_1), false⟩
private def a22_8_0_0_4_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_8 m4_12 m4_14 m4_1), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_7 m4_3 m4_3 m4_1), false⟩ ⟨(.mat m4_4 m4_9 m4_7 m4_15), false⟩ ⟨(.mat m4_2 m4_2 m4_0 m4_0), false⟩
private def a22_8_0_0_4_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_5 m4_1 m4_3 m4_4), false⟩ ⟨(.mat m4_3 m4_1 m4_14 m4_6), false⟩ ⟨(.mat m4_4 m4_9 m4_0 m4_2), false⟩ ⟨(.mat m4_3 m4_11 m4_3 m4_0), false⟩ ⟨(.mat m4_0 m4_9 m4_9 m4_0), false⟩ ⟨(.mat m4_4 m4_0 m4_1 m4_1), false⟩ ⟨(.mat m4_2 m4_12 m4_13 m4_7), false⟩ ⟨(.mat m4_3 m4_0 m4_8 m4_0), false⟩
private def a22_8_0_0_4_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_14 m4_9 m4_8 m4_4), false⟩ ⟨(.mat m4_7 m4_15 m4_3 m4_6), false⟩ ⟨(.mat m4_0 m4_2 m4_13 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_4_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_14 m4_10 m4_3 m4_7), false⟩ ⟨(.mat m4_0 m4_4 m4_3 m4_1), false⟩ ⟨(.mat m4_9 m4_3 m4_0 m4_15), false⟩ ⟨(.mat m4_4 m4_13 m4_13 m4_11), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_64_0_0_4 : T64 Nfa4Entry := T64.mk a22_8_0_0_4_0 a22_8_0_0_4_1 a22_8_0_0_4_2 a22_8_0_0_4_3 a22_8_0_0_4_4 a22_8_0_0_4_5 a22_8_0_0_4_6 a22_8_0_0_4_7
private def a22_8_0_0_5_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_12 m4_8 m4_6 m4_1), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩
private def a22_8_0_0_5_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_6 m4_9 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_7 m4_7 m4_8 m4_12), false⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_6), false⟩ ⟨.full, true⟩
private def a22_8_0_0_5_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_12 m4_3 m4_14 m4_6), false⟩
private def a22_8_0_0_5_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_2 m4_6 m4_9 m4_9), false⟩ ⟨(.mat m4_9 m4_13 m4_14 m4_12), false⟩ ⟨(.mat m4_4 m4_0 m4_1 m4_12), false⟩ ⟨(.mat m4_0 m4_2 m4_13 m4_7), false⟩ ⟨(.mat m4_8 m4_8 m4_3 m4_4), false⟩ ⟨(.mat m4_1 m4_2 m4_14 m4_14), false⟩ ⟨(.mat m4_0 m4_1 m4_12 m4_1), false⟩ ⟨(.mat m4_0 m4_1 m4_4 m4_4), false⟩
private def a22_8_0_0_5_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_13 m4_10 m4_14 m4_3), false⟩ ⟨(.mat m4_3 m4_12 m4_15 m4_14), false⟩ ⟨(.mat m4_1 m4_9 m4_3 m4_8), false⟩ ⟨(.mat m4_4 m4_0 m4_0 m4_0), false⟩ ⟨(.mat m4_4 m4_13 m4_8 m4_2), false⟩ ⟨(.mat m4_4 m4_14 m4_10 m4_1), false⟩ ⟨(.mat m4_0 m4_3 m4_6 m4_2), false⟩ ⟨(.mat m4_13 m4_9 m4_8 m4_10), false⟩
private def a22_8_0_0_5_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_0 m4_8 m4_0), false⟩ ⟨(.mat m4_0 m4_3 m4_8 m4_12), false⟩ ⟨(.mat m4_8 m4_4 m4_9 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_0 m4_4 m4_4), false⟩ ⟨.full, false⟩ ⟨(.mat m4_3 m4_13 m4_14 m4_13), false⟩
private def a22_8_0_0_5_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_6 m4_0 m4_1 m4_0), false⟩ ⟨.full, false⟩ ⟨(.mat m4_4 m4_0 m4_8 m4_4), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_0 m4_2 m4_8), false⟩ ⟨(.mat m4_9 m4_14 m4_8 m4_9), false⟩ ⟨(.mat m4_2 m4_1 m4_0 m4_2), false⟩
private def a22_8_0_0_5_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_13 m4_9 m4_8), false⟩ ⟨(.mat m4_6 m4_4 m4_15 m4_6), false⟩ ⟨(.mat m4_0 m4_14 m4_10 m4_0), false⟩ ⟨(.mat m4_14 m4_11 m4_3 m4_4), false⟩ ⟨(.mat m4_7 m4_14 m4_11 m4_13), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_64_0_0_5 : T64 Nfa4Entry := T64.mk a22_8_0_0_5_0 a22_8_0_0_5_1 a22_8_0_0_5_2 a22_8_0_0_5_3 a22_8_0_0_5_4 a22_8_0_0_5_5 a22_8_0_0_5_6 a22_8_0_0_5_7
private def a22_8_0_0_6_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_6_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_6 m4_8 m4_1 m4_3), false⟩ ⟨(.mat m4_3 m4_0 m4_0 m4_15), false⟩ ⟨(.mat m4_13 m4_1 m4_2 m4_9), false⟩ ⟨(.mat m4_5 m4_1 m4_8 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_6_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_3 m4_11 m4_3 m4_2), false⟩
private def a22_8_0_0_6_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_5 m4_12 m4_15), false⟩ ⟨(.mat m4_6 m4_4 m4_12 m4_1), false⟩ ⟨(.mat m4_7 m4_3 m4_1 m4_2), false⟩ ⟨(.mat m4_6 m4_14 m4_11 m4_6), false⟩ ⟨(.mat m4_8 m4_3 m4_8 m4_7), false⟩ ⟨(.mat m4_1 m4_10 m4_12 m4_0), false⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_1), false⟩ ⟨(.mat m4_0 m4_3 m4_9 m4_3), false⟩
private def a22_8_0_0_6_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_6 m4_7 m4_10 m4_5), false⟩ ⟨(.mat m4_0 m4_1 m4_2 m4_4), false⟩ ⟨(.mat m4_3 m4_6 m4_7 m4_1), false⟩ ⟨(.mat m4_9 m4_8 m4_11 m4_10), false⟩ ⟨(.mat m4_9 m4_8 m4_11 m4_13), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_2 m4_2 m4_4), false⟩
private def a22_8_0_0_6_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_2 m4_8 m4_10), false⟩ ⟨(.mat m4_9 m4_0 m4_9 m4_8), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_6_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_2 m4_0 m4_2 m4_6), false⟩ ⟨(.mat m4_0 m4_10 m4_0 m4_0), false⟩ ⟨(.mat m4_4 m4_6 m4_9 m4_7), false⟩ ⟨(.mat m4_4 m4_12 m4_13 m4_10), false⟩ ⟨(.mat m4_5 m4_5 m4_2 m4_5), false⟩ ⟨(.mat m4_9 m4_4 m4_10 m4_8), false⟩ ⟨(.mat m4_14 m4_14 m4_3 m4_2), false⟩
private def a22_64_0_0_6 : T64 Nfa4Entry := T64.mk a22_8_0_0_0_7 a22_8_0_0_6_1 a22_8_0_0_6_2 a22_8_0_0_6_3 a22_8_0_0_6_4 a22_8_0_0_6_5 a22_8_0_0_6_6 a22_8_0_0_6_7
private def a22_8_0_0_7_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_8 m4_11 m4_11 m4_14), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩
private def a22_8_0_0_7_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_1 m4_10 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_7_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_14 m4_0 m4_0 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_0_7_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_5 m4_4 m4_5 m4_4), false⟩ ⟨(.mat m4_6 m4_0 m4_4 m4_12), false⟩ ⟨.full, true⟩
private def a22_8_0_0_7_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_6 m4_9 m4_2 m4_10), false⟩ ⟨(.mat m4_14 m4_11 m4_0 m4_8), false⟩ ⟨(.mat m4_6 m4_6 m4_14 m4_8), false⟩ ⟨(.mat m4_4 m4_0 m4_3 m4_0), false⟩ ⟨.full, true⟩
private def a22_8_0_0_7_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_3 m4_1 m4_7 m4_14), false⟩ ⟨(.mat m4_0 m4_12 m4_1 m4_0), false⟩ ⟨(.mat m4_1 m4_7 m4_0 m4_4), false⟩ ⟨(.mat m4_8 m4_7 m4_12 m4_3), false⟩ ⟨(.mat m4_1 m4_0 m4_0 m4_11), false⟩ ⟨(.mat m4_0 m4_2 m4_14 m4_0), false⟩ ⟨(.mat m4_2 m4_2 m4_8 m4_0), false⟩
private def a22_8_0_0_7_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_15 m4_0 m4_7 m4_12), false⟩ ⟨(.mat m4_15 m4_7 m4_15 m4_8), false⟩ ⟨(.mat m4_14 m4_2 m4_2 m4_1), false⟩ ⟨(.mat m4_14 m4_4 m4_13 m4_11), false⟩ ⟨.full, false⟩ ⟨(.mat m4_2 m4_6 m4_5 m4_2), false⟩ ⟨(.mat m4_3 m4_4 m4_14 m4_10), false⟩ ⟨.full, true⟩
private def a22_64_0_0_7 : T64 Nfa4Entry := T64.mk a22_8_0_0_7_0 a22_8_0_0_7_1 a22_8_0_0_7_2 a22_8_0_0_7_3 a22_8_0_0_0_7 a22_8_0_0_7_5 a22_8_0_0_7_6 a22_8_0_0_7_7
private def a22_512_0_0 : T512 Nfa4Entry := T512.mk a22_64_0_0_0 a22_64_0_0_1 a22_64_0_0_2 a22_64_0_0_3 a22_64_0_0_4 a22_64_0_0_5 a22_64_0_0_6 a22_64_0_0_7
private def a22_8_0_1_0_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_2 m4_0 m4_4 m4_4), false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_2 m4_8 m4_0), false⟩ ⟨.full, false⟩ ⟨(.mat m4_4 m4_0 m4_0 m4_8), false⟩ ⟨(.mat m4_15 m4_12 m4_0 m4_3), false⟩
private def a22_8_0_1_0_1 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_14 m4_2 m4_1 m4_6), false⟩ ⟨(.mat m4_14 m4_15 m4_8 m4_1), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_1_0_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_12 m4_1 m4_1), false⟩
private def a22_8_0_1_0_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_8 m4_13 m4_14 m4_4), false⟩ ⟨(.mat m4_0 m4_2 m4_4 m4_4), false⟩ ⟨(.mat m4_0 m4_5 m4_0 m4_0), false⟩ ⟨(.mat m4_2 m4_6 m4_7 m4_1), false⟩ ⟨(.mat m4_1 m4_14 m4_15 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_1_0_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_3), false⟩ ⟨.full, true⟩
private def a22_8_0_1_0_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩
private def a22_8_0_1_0_6 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_10 m4_4 m4_9), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_1_0_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_11 m4_6 m4_0), false⟩ ⟨(.mat m4_4 m4_5 m4_12 m4_10), false⟩ ⟨.full, true⟩
private def a22_64_0_1_0 : T64 Nfa4Entry := T64.mk a22_8_0_1_0_0 a22_8_0_1_0_1 a22_8_0_1_0_2 a22_8_0_1_0_3 a22_8_0_1_0_4 a22_8_0_1_0_5 a22_8_0_1_0_6 a22_8_0_1_0_7
private def a22_8_0_1_1_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_2 m4_2 m4_2), false⟩ ⟨(.mat m4_10 m4_14 m4_11 m4_11), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_1_1_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_3 m4_1 m4_6 m4_7), false⟩ ⟨(.mat m4_0 m4_11 m4_7 m4_1), false⟩ ⟨(.mat m4_0 m4_8 m4_7 m4_14), false⟩ ⟨(.mat m4_15 m4_14 m4_8 m4_10), false⟩ ⟨(.mat m4_3 m4_9 m4_14 m4_1), false⟩ ⟨(.mat m4_9 m4_2 m4_6 m4_5), false⟩ ⟨(.mat m4_4 m4_8 m4_0 m4_10), false⟩
private def a22_8_0_1_1_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_6 m4_3 m4_9), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_6 m4_8 m4_2), false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a22_8_0_1_1_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_12 m4_12 m4_6), false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a22_8_0_1_1_7 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_11 m4_9 m4_1 m4_8), false⟩ ⟨(.mat m4_2 m4_1 m4_12 m4_12), false⟩ ⟨.full, true⟩
private def a22_64_0_1_1 : T64 Nfa4Entry := T64.mk a22_8_0_0_0_7 a22_8_0_1_1_1 a22_8_0_1_1_2 a22_8_0_1_1_3 a22_8_0_1_1_4 a22_8_0_0_0_7 a22_8_0_1_0_5 a22_8_0_1_1_7
private def a22_8_0_1_2_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_7 m4_15 m4_14 m4_10), false⟩
private def a22_64_0_1_2 : T64 Nfa4Entry := T64.mk a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_1_2_7
private def a22_8_0_1_3_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_9 m4_2 m4_0), false⟩ ⟨(.mat m4_12 m4_6 m4_14 m4_11), false⟩ ⟨(.mat m4_1 m4_11 m4_8 m4_8), false⟩ ⟨(.mat m4_14 m4_1 m4_7 m4_3), false⟩ ⟨(.mat m4_15 m4_6 m4_2 m4_7), false⟩ ⟨(.mat m4_0 m4_8 m4_4 m4_8), false⟩ ⟨.full, false⟩ ⟨(.mat m4_7 m4_6 m4_0 m4_7), false⟩
private def a22_8_0_1_3_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_8 m4_0 m4_10 m4_11), false⟩ ⟨(.mat m4_13 m4_1 m4_12 m4_2), false⟩ ⟨.full, false⟩ ⟨(.mat m4_12 m4_8 m4_5 m4_2), false⟩ ⟨(.mat m4_1 m4_10 m4_7 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩
private def a22_8_0_1_3_2 : T8 Nfa4Entry := T8.mk ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_3 m4_4 m4_0 m4_13), false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a22_8_0_1_3_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_2 m4_4 m4_3), false⟩ ⟨(.mat m4_4 m4_8 m4_0 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_1_3_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a22_64_0_1_3 : T64 Nfa4Entry := T64.mk a22_8_0_1_3_0 a22_8_0_1_3_1 a22_8_0_1_3_2 a22_8_0_0_0_7 a22_8_0_1_3_4 a22_8_0_0_0_7 a22_8_0_1_3_6 a22_8_0_0_0_7
private def a22_8_0_1_4_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_4 m4_0 m4_4), false⟩ ⟨.full, false⟩ ⟨(.mat m4_1 m4_3 m4_11 m4_3), false⟩ ⟨(.mat m4_2 m4_9 m4_14 m4_10), false⟩ ⟨.full, true⟩
private def a22_8_0_1_4_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩
private def a22_8_0_1_4_6 : T8 Nfa4Entry := T8.mk ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_64_0_1_4 : T64 Nfa4Entry := T64.mk a22_8_0_1_4_0 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_5 a22_8_0_0_0_7 a22_8_0_1_4_5 a22_8_0_1_4_6 a22_8_0_0_0_7
private def a22_8_0_1_5_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_10 m4_8 m4_8 m4_3), false⟩ ⟨(.mat m4_0 m4_13 m4_6 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_1_5_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_9 m4_5 m4_14 m4_14), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_1_5_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_8_0_1_5_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_2 m4_6 m4_1), false⟩ ⟨(.mat m4_0 m4_13 m4_1 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_64_0_1_5 : T64 Nfa4Entry := T64.mk a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_1_5_2 a22_8_0_0_0_7 a22_8_0_1_5_4 a22_8_0_0_0_7 a22_8_0_1_5_6 a22_8_0_1_5_7
private def a22_8_0_1_6_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_8_0_1_6_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_4 m4_4 m4_0 m4_5), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_64_0_1_6 : T64 Nfa4Entry := T64.mk a22_8_0_1_6_0 a22_8_0_0_1_3 a22_8_0_0_1_0 a22_8_0_0_0_7 a22_8_0_1_6_4 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_7
private def a22_8_0_1_7_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_64_0_1_7 : T64 Nfa4Entry := T64.mk a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_1_7_2 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_0_0_7
private def a22_512_0_1 : T512 Nfa4Entry := T512.mk a22_64_0_1_0 a22_64_0_1_1 a22_64_0_1_2 a22_64_0_1_3 a22_64_0_1_4 a22_64_0_1_5 a22_64_0_1_6 a22_64_0_1_7
private def a22_8_1_0_0_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_14 m4_0 m4_1 m4_9), false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_0 m4_1 m4_0), false⟩
private def a22_8_1_0_0_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_15 m4_12 m4_8), false⟩ ⟨(.mat m4_3 m4_1 m4_1 m4_7), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩
private def a22_8_1_0_0_2 : T8 Nfa4Entry := T8.mk ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_11 m4_8 m4_2), false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a22_8_1_0_0_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_8_1_0_0_4 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_64_1_0_0 : T64 Nfa4Entry := T64.mk a22_8_1_0_0_0 a22_8_1_0_0_1 a22_8_1_0_0_2 a22_8_1_0_0_3 a22_8_1_0_0_4 a22_8_0_0_0_7 a22_8_0_0_0_4 a22_8_0_1_5_6
private def a22_8_1_0_1_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩
private def a22_8_1_0_1_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_64_1_0_1 : T64 Nfa4Entry := T64.mk a22_8_0_0_0_7 a22_8_0_0_0_4 a22_8_1_0_1_2 a22_8_0_0_0_5 a22_8_1_0_1_4 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_0_1_6_0
private def a22_8_1_0_2_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_8_1_0_2_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_8_1_0_2_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_64_1_0_2 : T64 Nfa4Entry := T64.mk a22_8_0_0_1_3 a22_8_0_0_0_7 a22_8_1_0_2_2 a22_8_0_0_0_7 a22_8_0_0_0_7 a22_8_1_0_0_3 a22_8_1_0_2_6 a22_8_1_0_2_7
private def a22_8_1_0_3_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_5 m4_8 m4_0 m4_0), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_8_1_0_3_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_64_1_0_3 : T64 Nfa4Entry := T64.mk a22_8_0_0_0_7 a22_8_0_1_6_0 a22_8_1_0_0_4 a22_8_0_1_5_6 a22_8_0_0_0_5 a22_8_1_0_3_5 a22_8_1_0_3_6 a22_8_0_0_1_0
private def a22_8_1_0_4_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a22_8_1_0_4_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_8_1_0_4_4 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_8_1_0_4_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_8_1_0_4_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a22_64_1_0_4 : T64 Nfa4Entry := T64.mk a22_8_1_0_1_4 a22_8_1_0_4_1 a22_8_1_0_4_2 a22_8_1_0_0_3 a22_8_1_0_4_4 a22_8_1_0_4_2 a22_8_1_0_4_6 a22_8_1_0_4_7
private def a22_8_1_0_5_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a22_8_1_0_5_3 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_8_1_0_5_5 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_64_1_0_5 : T64 Nfa4Entry := T64.mk a22_d8 a22_8_1_0_5_1 a22_8_1_0_4_1 a22_8_1_0_5_3 a22_d8 a22_8_1_0_5_5 a22_8_1_0_5_3 a22_8_1_0_5_1
private def a22_8_1_0_6_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a22_64_1_0_6 : T64 Nfa4Entry := T64.mk a22_8_0_0_2_0 a22_8_1_0_6_1 a22_8_1_0_5_3 a22_8_1_0_5_5 a22_8_1_0_4_7 a22_8_1_0_2_7 a22_8_1_0_4_1 a22_8_1_0_5_1
private def a22_8_1_0_7_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a22_8_1_0_7_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a22_64_1_0_7 : T64 Nfa4Entry := T64.mk a22_8_1_0_7_0 a22_8_1_0_4_7 a22_8_1_0_7_2 a22_8_1_0_7_0 a22_8_1_0_5_3 a22_8_1_0_4_2 a22_8_1_0_7_0 a22_8_1_0_2_7
private def a22_512_1_0 : T512 Nfa4Entry := T512.mk a22_64_1_0_0 a22_64_1_0_1 a22_64_1_0_2 a22_64_1_0_3 a22_64_1_0_4 a22_64_1_0_5 a22_64_1_0_6 a22_64_1_0_7
private def a22_8_1_1_0_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a22_64_1_1_0 : T64 Nfa4Entry := T64.mk a22_8_1_1_0_0 a22_d8 a22_d8 a22_d8 a22_d8 a22_d8 a22_d8 a22_d8
private def a22_512_1_1 : T512 Nfa4Entry := T512.mk a22_64_1_1_0 a22_d64 a22_d64 a22_d64 a22_d64 a22_d64 a22_d64 a22_d64
private def a22_1024_lo : T1024 Nfa4Entry := T1024.mk a22_512_0_0 a22_512_0_1
private def a22_1024_hi : T1024 Nfa4Entry := T1024.mk a22_512_1_0 a22_512_1_1
private def atlas22Nfa4Tbl : T2048 Nfa4Entry := T2048.mk a22_1024_lo a22_1024_hi
def atlas22Nfa4EntryNat (k : Nat) : Nfa4Entry := getT2048 atlas22Nfa4Tbl ⟨.id, false⟩ k
def atlas22Nfa4OpNat (k : Nat) : Nfa4Op := (atlas22Nfa4EntryNat k).nfaOp
def atlas22NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_11 (fun l => atlas22Nfa4OpNat (encLetter l))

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

theorem atlas22Nfa4EntryNat_invKill_sound : ∀ k : Nat, (atlas22Nfa4EntryNat k).invKill = true →
    (atlas22Nfa4EntryNat (invNat k)).nfaOp = .zero := by
  have hlo : checkNfaInvKillPow2 atlas22Nfa4EntryNat 11 0 = true := Eq.refl true
  intro k hk
  by_cases hlt : k < 2048
  · have hc := checkNfaInvKillPow2_sound atlas22Nfa4EntryNat 11 0 hlo k (Nat.zero_le k) (by omega)
    unfold checkNfaInvKillEntry at hc
    rw [hk] at hc; simp only [ite_true] at hc
    exact Nfa4Op.eq_zero_of_isZeroOp hc
  · have hge : 2048 ≤ k := by omega
    have hd : atlas22Nfa4EntryNat k = ⟨.id, false⟩ := getT2048_ge atlas22Nfa4Tbl ⟨.id, false⟩ hge
    rw [hd] at hk; cases hk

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
  match jointFwdNfa4Killed fE (unpack64Word v) true [0] m4_1 false [] with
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
    checkPdNatWord (unpack64Word v) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (unpack64Word v) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (invWordNat (unpack64Word v)) = false := by
  unfold checkJointNfa4Killed at h
  have hf := jointFwdNfa4Killed_spec fE (unpack64Word v) true [0] m4_1 false []
  rcases heq : jointFwdNfa4Killed fE (unpack64Word v) true [0] m4_1 false [] with ⟨ok, stk, m4, rk, inv⟩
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
                  have hmemInv : invNat k ∈ invWordNat (unpack64Word v) := by
                    unfold invWordNat
                    exact List.mem_map_of_mem (List.mem_reverse.mpr hmem)
                  have hn0 : evalNfa4AuxNat (fun j => (fE j).nfaOp) m4_1 (invWordNat (unpack64Word v)) = m4_0 :=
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
-- SECTION 8: 22ND ATLAS FAMILY `Asym_R4L6_zc4e1_zc5e3(4031)` (`62`c / `76` AST, `1,888` WORDS)
--   FIRST ACTIVE-`e3` `1^4` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   DIRECT INSTANTIATION OF `theorem_universal_dormant_vs_active_em_dichotomy` AT `m = 3`!
-- ============================================================================

def utZc4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))
def utZc5E3Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 4)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.var 0)))))) (.app (.var 1) (.var 0))))))))))
def utRightChain4 (idx : Nat) : UTerm := .app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx)))
def utLeftChain6 (idx : Nat) : UTerm := .app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)

/-- `62`-cell / `76`-AST zero-Church closed UTLC term `utAsymR4L6Zc4E1Zc5E3` (mirror of Atlas #21). -/
def utAsymR4L6Zc4E1Zc5E3 : UTerm :=
  .app (.lam (.app (.lam (.app (utRightChain4 1) (utLeftChain6 0))) utZc5E3Body)) utZc4E1Body

theorem utAsymR4L6Zc4E1Zc5E3_isClosed : utAsymR4L6Zc4E1Zc5E3.isClosed 0 = true := rfl
theorem utAsymR4L6Zc4E1Zc5E3_astSize : utAsymR4L6Zc4E1Zc5E3.astSize = 76 := rfl

def atlas22Chunk_0 : List Nat := [
  88291382573819628387697982586841067657714736672389553782886988244737148734777346044779118512204296555670636400119666751149208933517744771043546831699138063669032259785625951033813439230211855424061419521828483132149650142930812089435302103959047019320740759033830731036844269919452502958796093177135669735415259035171540001640647697912642507538826324425886397264318426904072470991216770396804125929799835610991832760355811946178304521663305689053251208537609766808681122253341865892004156389481118061882308994704825752858070538232444416026719162973422990297588095206982391861133606068347057351496775829283606022229953107545818112184029170035433553686457778705317255485226220200416130065614477542637603603078970252235122241441538428501904856229741595663686843684944676170570618156264896209030362138151823349568498614130052879094610447091479498677803520488903751830135598182664248496752840169780343578805808350061172344221225916392052131167637997317106184545722278847439420150384671274826688126919313669324080,
  220738787881312036722125089717422279716436633741114988739143283852748652656700656910166692769819675592836365384056271794546847302349310983964852143688442503392845038982148186207192006826052500082688508423230,
  148104233671844773974439124446496487079862056763775041669730198971119100145734909373485503250453350949869623209317574973109685702859728344271003057071981159431477948817895733391439402652534538484366136852819435717961141108108203013855840252016131763152344131115600488478184555946618275820768912708353487040497563093333724350238333619641764438527349417991025568819938593904,
  2628673519390087756701839077286069979503023381627331198321541483785338721706562065703895720245159059761734451606362474668379064459427084621457362702879290635087425769619131561068184069068017383230113217696447077294072629997017062325441655025676586144881678874589673778407087576176224227339959263333737479463218183247471406311382772272047276952680,
  13812307677549893724475086375116854054865199487685632255794104662242745761962509536082181629692888449408309731217407179650404260228382793623246946340235090614420799552154761335949120620386493624851159504465784840589085380171081633800382435620502717182418777686755046069524330644707229000344060195134438449503800414,
  135367227066538061933450782637828369279715272092569052048734873093785278024822265316711446428345447934028448080208045410364984278741218173248615877207277061991722102423589379892418205357943884107475424936981204321491166299275621816180611219099410934671046678053005731986514,
  2461319731986819553220048235617080071349173094191161469218239573781742975820316020621496355871777968804754990570719810285450352014407916637209160188271562436186016156953896486158893164240860358457329886489982946607796383292559428000501283621457245259,
  1413299794556562588957710210233728888255344486341854009162484808994780064440405503095325340664321794441546436352237068939919246937360775013119116702911306140220513677811722817448568619278297033855909923091540794570443842,
  435548636699841833283337275115101769760527082204277590751703708354038203993369466665467712238677094737373215732215601768348645783918388982824815940477385885269196278163638719364520053901317411793032252,
  9666278889843878058654765925992933472945727026491276272286775800824715560269031491880334347657132092916568304894607617816502741325995026004517484989661929559088,
  191819190591323956277259748119516297011370335844437008,
  1608409335805983732564706519052184780400440805314499046284306,
  1551278537068258320468417544
]
def atlas22Chunk_1 : List Nat := [
  547066388472073681875240769746501286665241926121485299142158726535783644704051331055356344391127155740321638175275335306468720174269361763501816284344422798261314100758970991270997580665213502784233386333684418283694639163370457956373348247114860225517321221871694369135025572282742707121996315966705349462414116249258442498927219946973134281900541907604122256242484437610055500927542909389515051009439181686826984348312894328377169655993738383029413412746754128855415011112527871383213359174657521613090256090564874544515874574464578669871332722110358547601316938051012998417542978381772354000371104118993221961366316789396011600059376842600129725132954662476301383220281145647814652339386998573503656682458424663637813693166625459951086860590102428961922428501295791379918628397454924061890819183206309322116533354188940906591445722855965535113988206294053079873547354660812471388327180,
  12436823660170239133795998261754838312954986972594054618255964095278347876721507602809549955937667194551538446449117334604519851406825742023526271790873804458653809816972317272281436447926711921070360534524824983020505938577020046406,
  384336494658110441830335624841811439756536135574383309174289321277856959552882710229471305980888036127601839210966436456398296900419246835363742072465799844161062724848671887182019424453775112458138630628231577180567697202807910279302612186439079402400004611506516450173112778791189872548933962884504573626854321364682839041318020412953151845814074309993151011744281804501493386957884346368242198473874554,
  5548880671516365576323718924317187312175834024771445626483685040021875045920224379148694337009483047864203990654498350547708518903122024260947261555741942929424482479579955926433501631663114367196509318209480614241597542830685727681405701818433605019910449514376989926280549806642685567002567522012062046061295835093604672784832825397222284692317897275128746812374108867696,
  114095351407652075673761161519720532386353810134853703029867554476181168676337336911786377068627012210894004443818806257704978785422770503864558603504556365695666578294845836853077561427118913379050475479802242998240970969268619856619419636224365367156658314035467613476886498496020371084042660440728480750628127675700195959490351638533222,
  284006845977101834922785270534214173663778061291915931019954386656410898452691985372749180302161556410487939049885523440371896564980472908626388883034832877114988495505668600598372080316089658395955456038996603469931957187232057142994555467380422329097019652503456232394622127188,
  16143920176565969981376968270997195900471074424945071551425125247964798177958519497226075079635863700419425880228951969510313623616652829095525938271360766652027605244906721480831908255466985982995728373258685840841274043529309264018168393224404517194684002425900112,
  218790915631309598196326415786824040715965031724388160713151228241349814139101037176955249243897792022684659671868181420670944358286706532689616747255723731247322674753949560129351121905309171651979257866045871762260841186254420238700217869814858,
  4380375935650770181689972288710661044628492591507957295541082376559852371439300816244831296092654622,
  2991568417159193108669393115339876672306789683435256371492425835515474879637184611372677486171691580942390240497477080347726622338530208049926623514271775147594210849033795907502003457080,
  1608409335805983732608289260856800059071970504765794815079442,
  91427485574853547669974639768188577954637290510
]
def atlas22Chunk_2 : List Nat := [
  14217448255784701909542553773865925963237061831443137702256256525006099053356494175806180486106291504717773692820455319726075540573988848184255192401597596002799579485825825808065908689863012383645419096572967650494727018911310104489983001891321402563906578374739975680592163858055039754289409875714566185027747001333574472909813627692050081313127697524315032825790402903245676447876727821636549764023298812546393024360647973736041373922703161162989111021798968482134501921028369706370457751269487408033060411256357703587980628861730779976567980643840378620535042750529408239168325213904193303236155561083889836119035175269219351494766910564190901655972287994657664137506364503417673885789923571803489813796851859019326584429116624984301691276468013601899234784093908693439722,
  12436823660170239133795998261754838312954986972594054618255964095278347876721507602809549955937667194551538446449117334604519851406825742023526271790873804458653809816972317239804937728286097182185271805242061017256537517433022319686,
  1806669206060847183866989113722375569213675688376758639993432495254789599027695967282617077825241900021125003065323218204679632413258618546686974553881892904788654866231114269383939529015472642222697056570430,
  32637501788529797676841539055994225915827784836221358082579825352971614457151486268690481247374681542989247786778878005829856281392075563192795177592647518790197605344076934523064619650104,
  478550588790520731606759134806809907870213331263857425725354797300588221061319736770296682416940490502352191589811403028704840559135525333843069497990763761214358885384809820366551191421387156686330162692149946039998848736511431500492045780684377542998026460252204923909983251409642687167688657330058288139898874473707853046595232995291131233384,
  13627145283480996400972578632596478160708815999414423054881657198331452600671436982562169347587205286827148361587727131026259233900485848093002213197651003597162829363577853695099135483016974045928626147306751972643985467896401549508759081947075489400635879446054032006985952723131046703650595216055189461989854302,
  67712508672976931315132220290804854890691224468245738123424066775371728142033230092660023807190698773379276800608107312109282817448785654091055985179949130211120807898406197312565234537269091525739072346387559726951613131362173014316403681329141456794396141605813798065234,
  218790915631309598196332922314989997060905895946374302611896901169098645003493944492292194936354679397977797514119309162585361694202642628145912825831459594830886601517506545601045123076387821770363592464133454016134218193630358087302402978163786,
  706951579737635106079759746770442936433634399611798452968026789549021433617081691842325585349015679057277298715178634612208946156410667383526051015019182952310208585022402493691835767929956121532139515207043580663172162,
  52628228159263619595080635480266160897359045443800685105119534457385218776869930472392345245893552420059664628597384316931907672240891366604523580567766096176841771726920518529902410127291489319930940,
  3113736721164974154322673275253293932374834576877608878740970867288194575398620184,
  191819189743525249280688551366393147745033574345233424,
  59365164084078356209346190146956557233110274764919853074521942663265411794394136,
  180452050346263557
]
def atlas22Chunk_3 : List Nat := [
  192682353576525244289419788315405925364555322836910960548334824547784657849856128957754019134273816526658358204357134021572567976362893923321882740508153469084550784307479962205308431851596251845100815448766899978614531496822985161487804076819796034320604156238224990094190572111894716721504940188769095088377750329620383035857557840346808982302979306266883754705249555754067429471817520531900851722214189339812261216143385001737515932294703421601565306053221888516201245121744364049878052037304084063918161421093184674170501693356585034909821978639517684301745518515086719971525486427909294272017647833141804995579894875351537084082209046348450243077854095947040685785414966341889018377925319228728615843913211133200938473778640740975792362453009258781924,
  323941092442175041306333517514247974739896569581062147343201293706299571008269850137487235726589102902080968248817153707041297858196843008546462212781555795645147271442317519715293715535403522353164435133804021598983929282509717329502992631845361681436831469623838782542181305750748288068004678767813892145719081721896313757608508489684547325564524725865227281055609321480293171346891105195278717973953149476883782718117266421968142494810080616730020713176827080862600334,
  806356146957873482606826919118377164416152947108076075455574326757737345903003641922139111408539875825493464619139237310719228959948870778329029555072370018128751293631678348396810179006584584143318735279330815068091037127067008471434762828315519172223592234196115483407983335691445346034060360839636595166772505154977121653580093376531976280989454259680435340806481294196907691475448341918721333130076102855804,
  544615684252347084674710311987164438118257842289934494041927989394257110504607397285017160500702037013952255440474418749922275087754528058316067924461796232895962213354619811030622014520,
  28678380276532216926537777656782811843624142100257459947338457762739679583747395523556560611153145199233010873071427957178147236063743490321817874991501185501568438910892212938468548523906293181431567896561742190561607877744393653429026242207026603203151659876638245075255484359325015230137031070234256821906622665832160931453978511801523526282344,
  368661963542322626333991766524217687904445451149345326707431077320794620633211017714490810370248019886349926560411247017938356348230809091685408727687763117165938216193291125807033803106565991944802450900248497606447299534741292162050465150428459885912145691038018124751060316979432961488406935320310289380263006,
  67712508972251354156769343526916622754129429344844813388428608527497967553911913963885824336586074947109890005536291535266133018864146240432767263524087395403266941880398602132593988983594963978411160680275108574689247052675877848206939668582973837477548208817032971441234,
  5040782811109006444404635201707753589506636462923502694077779275289049423264953568059930305914731751741251874931394817286758685842656242875556559318965847786322544872530110268807764553725105608383553699179179154579526781073836340898699950274448057355340,
  2254903733303517880057720295753973987721377349143323618993665512889598915249812580516614012689372330991605373985,
  9580980482420041234329013673665273619217997467080925408463341234455652927299552989753188309803706331745134695084785913805243226945633326910568736428117654605868643272992482723771232237375018619796540,
  3113736721164974154322673275253293932374834576877608878740970867288194575377632280,
  529380043053653666354783602814463065650926367971947125073044340819834650131380719129991682789922496879726742126537538617554849879267267625,
  1608409335805983732564706519052184780400440805314499075664914,
  1550071309465991180143588360
]
def atlas22Chunk_4 : List Nat := [
  52281052904134155371479318266733926006780155462723437021080059540146972742543153508274280357429339460942758651440018681633319959765432090446880545744708654795803144185565832197156282396026479242933325911076913787701397418487406361720990071499449654347444740093574000542188148955599357799825648038774597861849418622581349757837651946643164708073670283398906467881101068017766757421280773019524282225650158203051970850935978202696099510683492880576352721087981291828038133906985624296486224097716926899610825952009674288361527767564473006897591717209688572848689303871794874239326329837198514,
  4127994614865810976919299199867585507748630415816942764684152259499213231376182863271202209111332936720947788959819523781791575764969827886632368195793111546024539363794410600254298026508400358530035874144421567441318342377496870277765411630064740279230081127802345440337,
  12436823660170239133795628408449260692856676993549985048269769616189173859964622834712156130555892980167857189946932360418563904439694519218873152936358209748995656353203776407145462912304747645379319182018968047118739069577279310918,
  254883814654951568753314208180619824606684079876378738320891395875203468946945012483701298303957556074913519109824483815378121368648532457617805624183163935122864498937860780049362933169163201519453655495027586934743992647704604364913686185594036659112273059372625541705686120618100124640798791832812039414988789887047911886889727496973154034174419642774781967931590246345182710692159626265867017748615145985674364,
  544615684252347084674766098541827301986787978417026336037784805760054680573802863480836904728878654346279595983641678971577005666722022057700669115991784962445436866999556198581422541880,
  233667279682871450979876756652188112545914143303279727050691793531486438822695680087862155032890562828767738582006095263512058849321138694426343459731426295014872377654683980345725296517634443482362555069324204793071685069377259400202596540038176563063783596938134496155352233953103604958179431005665734592814461520308841565815981889094249575,
  180010724385899719889655718576661789032601452980833943194519014449367788495331249333685313349165840927747969012006703439855910554550827624023814615462106011316644923306022378474245011943919626426191134930711414441154134374816003731723475311437873706222874698388047578841722879546116356815110125757545235545181,
  5686053052470262568351271912973147038256639778538918237440673829776911751542521707750875621124558425889283370572838531946011391167528,
  8743528541298184675880298603094837095941539434591982524284021226492413685952270521009919977498293870806789745859859174798612043024646796972549041270373665453078496873031023303064828525700465208812616847264867838836310461673904378564759123180672074,
  3531827359111962288544294952757484871434727623168970419970773037469145268415289980313680437365147596945036906174784179249775591376498462891594778488460537765655291181812477105597028063130069528053030529969378499307244610,
  544615686659428845037440036030988651512656919401163660830032193614800916075048827620239384315016182872036742578996351211615224461285797397175068877334214724466974100640293577038170848312,
  804547994818026927159010381398200814009805549415116442860562,
  91427485574853547666878583917014115006166463502
]
def atlas22Chunk_5 : List Nat := [
  31027392479428621338211309623173904920047334122976723953052820368372431467277325203675262594424372209093953411093101889860721702686232995992788650286302675205894880475736234658908183887322688304489393268343175726124879187917599052933507459483889086236510846365923959919431590303949600173087310681644835924933412468683885944193127668977006462697760236372117364235212492001670157781219183509332050255171750060963599715875833490648890721187136170153710697810617847278576648415569082005663987579883553444270251728084152849822878,
  6140501419690609430274077831637595124809049358806088918888854195769728868242411240623516139239751545461466623162881624972642294485748004604679499388494450341538405739695119865911934466836707473421218751038168294632552500794101006759586219254190153547240763976217192800968491279142784382332243762678787578538659341061925947212090673293081922453221787120966653499567136142734865317728386396295284124278116179645016866899516312813790677501251903292017790637713833328638092376031974892438207317369995203039855747059285036399901908500016633255075,
  12436823715138269351911665191321337430100347979930128980909575443562593781987397984376053548259635887670590649539820071500762392149542753831150810644318182034991242618597423980498157431423531453690434968411162201096617127049225571398,
  806356146957873482606872214439288354105707707511063626467059465775335824106705854286185757339033924371863235601957107405828453861793881145289505950678131886138602603491658698751511614520793682602658483281056128648832273140424536398691578556845474522202752205300638659949951609923485017625845551806595247121419724916117330046841970726757593171595719873908641837493660214127699958858198872918946099962468070591612,
  544615684252347084674710311987164438118257842289934494041927989394257110504607397285017160500702037013952255440474418749922275087754528058316067924461796232895962213354619811030643002424,
  233667280715629528247423823267480035518863411499432043231592398673931970321269364140927354779553817714322035623362587063904401636752262915552001695673707053894076771268594671768660791386926095866379980135015876962440038701497534322311877359470927299172129242852736562181382083162292925487683132064170528684803240173460595309181904061620532327,
  180010724385899719889637279559192724215138404738432317139700844493331321053034536394591366743955515377264454872539879532178412946098488820453085269022409829754405435733120733506826201506131856841324913707735576816781324565429834978818308724253888254886060760700231002739197982027455843283388036652075433507933,
  5686053052470262568351271912973147038256639778538918221656425241182439175532159962310116452497217148199831930267673856063737583129640,
  9836442778904924516911481744312732645868630603978929446153399327328629133926565774893071741325217653271640486765913312066216845228561718536820027618621911031825615581786655602646921495479433915859530337028973255882032329670484013855375426345503818,
  706951579737635106079759747860902514596272580841609488595909685528944190441146816402358964299883825554401433343874680288999203488763621736223862222063685923613819184249631190161795437739131049293833053653520881685630018,
  245374947162566680751622625415412395246520885464088598695505246410056620395405532444779908846982463615905704593112633240287388289122212879430405346897493443479963118813923712644652246551659902463035,
  859252047151439923286976660632428641847826279859040414019050756265625086318811210613588960406508591799036322330318065630545974280590948030516296571444685871,
  1053660859271009376650566148285192774508369500792966160,
  99995467669040013887886670996646922,
  1905347409758707737609052902409,
  180592873775926277
]
def atlas22Chunk_6 : List Nat := [
  3181032287216375508708058949969331255084368231656001289263572929153216193002315098109535202987825477219839451940045368191291698547800243235886708783517916804333985092439426987585297943681134098907783290762108063157367382606204126137060135131595256875277607063223071983455117488914908749694141723841604695971793342317023033423514444959887374493500447686408890118020400090611288870939600467616956437123855616922535201005432285358118929622941234394503561639586934282133166629117053757029832838842555757128218489595386660620145262410910510705592223314730944087829629144479572183455508990350525125886227454242000270464049858354211334447841069045862555703108514593232855594868032560531698069989380230879480978541381571119366916536841337775728869488258560013880386089745960159000042561963128465993545575632724835606332085214916382876015122277329801775004904329920413419178444835715060996343137527376581194497439977708926484474387742616778380387266763194527101513797873899315609547080371310008061217129981459416892610295642598081845,
  67712508972251354156769343526916622754129429344844813388428608534340414233706207192519171717477332029642640920976231336369576482721698168902514024090823610440336335259477217261201453675057343523823745007087905846331647444126645685204586779813095357776612143076987700794450,
  465958661086507694731370336976893259661241561632221693728881821595056997558696191830133284745996369726080287769909126472218102200631051630615659615672247397642141755112856193285982416703117828841572347332270558513575491198948630500422,
  4429306118006746195373842397356805233775132011216002730880761187246994300348968569522959190832797008544265321041094086571300726614099935602110991144391120317552229586480182001528984085281768114890831808275485182869017988928472560933025227319477024402403543655655084853179040663827253307526931026206915495251544794628889230343271826317096583990891192518176090188496249353760662554587937368278394149884292432399484,
  148104233671844773974438635067873098882790934798938181371980130951590539089359550024015673261207330366465453239112154661061038091418764758620583917484124128738203992655435950642637467710865126795013038242516874853272442181819864362672326763165657698645615634229231191752578851707888306899103220016890759319998066683309204427785423131869676545935533961544361535606117911664,
  467135132440823897771689280495292117774267734574616808105486780900087660242036842016450355608377045429675683050352400446273933080531697447309867750430594840637026705878211695884645457995353759415081536193358424302504399888814688277387651721021719306004919727496945226047056285820102958543971021454293837145968674413204774547520014146083619943,
  9441665223183027627058875989864451645586637653570005856843515225393458302398902225971929005031112572219106167243071688903543778136753979803067826669092783095486780542462028802573519287719024793502847554114651951898483575998655789668257438503068252891610651135823588629200376484380803415720663792755828845022301,
  2705991016476879606748118446317192802777775731549981752329998732169286776699635084601374816451966422499418798727041838007922417692661456688394585803624391258440549463153493689418632799353354390629769895687278571725926682921732561100127707494750235803740995739763390998350930,
  4958484711932441821591780468608537628241322827378013638439648243569535430221568132277393093365653034679617398381447557346341,
  706951576613064340437819035398400374213977841453080802123208978595120456685518056814370760815308979488306580329308511736815501615954902362612011796587806001862194796351101769466399009041104133644404595573468530855406658,
  9352433518258924881841588554431803789625402541419479081829893641721121707770126878838174062183625150717045888680699478665600745206190820988576818797926442626688110513628059549302539094201150764091,
  8791446245808684126569126463234280934008832648124863857695112787956260897892307853757403900643772058501911771249994902701321501643651915810788489939315526226992,
  1053660859271009376650566148285192774508369500771978256,
  958300801286241329923345850972028799285551267292662800,
  1550069611248643691293711368
]
def atlas22Chunk_7 : List Nat := [
  1763703066866845650691363381564196113234136994547993933397993962920078926531307684153674847176738024307607782423764427327382787932846951889177299238230186529443408316850322686315631920440562697904703849627510858453735220797127246022165134714109708843132896364411358312347355688462105996883447553516961356412598201186150390629803090793354187184392993743683109639730010745180311762269750579832954727720292819187286893808420864767559863965480083555460020171004042872486385557276302236508530085481406249333946563738,
  3551559722306208434863319139046629325772374213456707758649973066211732142294412139328555636407731873741666274891404552084832810636959076865386229505967455303092316046448777677926025574409758239108560271571678033015017642271152552327994117452577324950464636846754620804176978,
  12436823715138269351911665191320708125635188237173673613405049072568958357562478166674497812677026209986372135703972141641196042713872278003767636425613177409986511950129785592395887178841287969202760731548258883409911527347893468230,
  220738787881312036715324130953190372287464239107207079527043383651243326645120385700382466148689910850894211477002316031731024631652401067252910571727323789081788149490756467637614967982297003537682940316734,
  21764444677965418297954703417668546289567426750835756342438350090207577046855800204772587167486645892932945306610932233942919971013916862580373303167419388385376586647035841667157127613496,
  478550588790520731606771784947641620848661076275310582803215107065550101285603865976594160033442114722335684031507451202379479057947309794228224330119851777016148076973956941840025187406906995734994448659910898206592446649478812677253830038212232115031715198790718765948958445155577827153519296723950116004939770172575808484999657007528026330216,
  180010724385899719889649770509027877899104311762368863613806727652181807568004457388491163363305803748747360151400565153106095346005921033853771483987029410010673083859804003090342564501163692037031186718838616745672860997082145901706695004914987419549432830063466018359602350898800328168873691441500510772317,
  33062748375477017243717013687618795510355623123691874999593206337276329077147235613872859741342758274254145529926192136125924393934309611462474023635054525682019452421722776061685703308433384242455801819041435224195316756166299857110322213960261035248399017646616663121,
  3636049993114947654298916335866278377363709099780385948123154221667995553837777616705863198851864435736039905431007655263269,
  3531827359111962288544294952757484871434727623168970419685465932554583281496504099714283991378699121067665088919019663700478091518237440716951210993907479415417641330085695519483655138444275653522796437341930606601178178,
  52628228159263619594172897306838328247218055451052519624440199885801225871160296453571049353473669895161838477399045835934165967264587205498261727883540687666807256783777740300139963968050212191558716,
  4719862739181581083327522424801236868270106081032891219934278685846356534840100699219242755838815993219042385467334836738614406337115468065469658541687727151,
  1053660859271009376650566148285184358178817411609809936,
  1053660859271009376605110726856935391945508902968232976,
  1907824652610565880593044737033
]
def atlas22Chunk_8 : List Nat := [
  100254912619108495492167696291441935382627581835907713170285562874645970909544990929562440329884665840369657965708725177873734597439804066851834198435038477470661100648893757556810755818221382937527157483351136678748046297526715383929313053284941679105767130524582714421001047049536318911864355077360637733142965854823531777495735971587765972844385013439958042797752141705924094887148508785784845175580215456932228470574052506843379664698618382277019042696310429455110717395272263236966440199279766,
  12575746907526368112566095309094257442517250977806201747055444868506630817138902222795627502168670219559643772484267244629971549892007620719204748670481016477635686436609710859598738928506400466371636802246444658742898007211366924247245856138141410581012812850078652159386997226848717064611851554906035366678173232831161872251693958628243077292543886250551078199996305792353264032344824728787945475256954527364441226619630967815162118822708400510559904344492898372883716225408490781928615925008285294346715764669392505951937212668230407112625316,
  868850159996843398752847297798161999691513697083706131902577145605947757476379013094713719353842848998412794487315255415783205706062712223109494141099451400145180754610803818199881705838596232388103736732853373162425494560914296883680022594394082768188379485567449275822814860270000196644447059829803616093574205090422686086940512953814714481587525446267027921105973334113478942634968081828528092020409358096265744091698172958896103133812384936507502150071627872992397,
  2107754746641903778494983750185709303873666121698444627687326591055229180213106701015593268831301499031649813294511493222953684686066593728607164145896538808241732053183929310495366136431835046247611882296382,
  544615684252347084674766098541827301986787978417026336037784805760054680573802863480836904728878654346279595983641678971577005666722022057700669115991784962445436866999556198581401553976,
  478550588790520731606786016356077291129826297937525136379803643515486960401313251165056118317798955771456252644247259533219791973549010150481031707699234862589408038609995225782139067740797778800351348178728445746411740138870014657056202302961567214367802094156384963347089861726634038779585493258726379129116498306518343862491234079800786160744,
  2025056418004460503940327553118197660990807927507818324209650173403601033119569092607296063111726249742386115455246139024174384463265956531229337677000679357300681635186946288979574361156727411781088189861649791002562259700118654686880443818422615709209448264695213558761691945888320990738669634111859203504082014,
  67712508972251354156769343422471346519058472753960310738716296406503797509997823762261782778499667498736757617361164852474321399326352623616125313745811987966131617356569917992214090544911678079489382921628981876522393098168862587849345276158554017031652362196153148658770,
  34381680679964693116071707765558387936424307727650365188951114047526584952795403345920252523817387653643992222443917248131522931177239368190909293042681055793004138654010694806563767654488528734892743207380833415692896984219197444946445127989406319266892,
  706951579737635106079759746770442936433634399611798452725940890049692013822843617515596732267661473073466941488507862247566544908208841174784383513489990245693332017488503993961370451251951727341637435064796078091013186,
  47865186194911641842743816319147733485396938329510691045501452789603391152902814337349635592073363691685741205758176845402194149723955186571900591258071832275045091969714438564642101979939512850076732,
  59365164084078356209346190238526210397827755620615807908567595660330811259016216,
  191819189743525249280676510534285172459394025606089744,
  47476444248018603402684713271751990050670245518205101713905641264887543775937586334023263734812
]
def atlas22Chunk_9 : List Nat := [
  1358707425799773051548341661198971777908778955737798351572589924878990074818448516367358778126519985650855122759870049091686635450886131690692503393286489676224683147177029772164045129008387117491277435234710706172745176286701727123624577681689712559382653550512255249453043043347896853526303553367275413129964442210918051866225363626328917655024417338648703579751125279794274806014680134640078676181103744280695579958221284224033135071685423796531258433204950347033441802077328,
  67712508672976931315136247636669966519600843284352143053139033639722675389592726833600808336683157848535600434253305031639233548011887727189070284878001394516632457620720982932560766000669806103946388461619455410488543098977201396727358445260828606342920944573966583022674,
  52163819225146674679837263057404587292483437716546121367862160989326298941560942137457285041533165179899935890766200825961310087274505701108436883426648446118900154553798433843578358967264009923558546312532020833133640181774389851665366088,
  220738787881312036715324130953190372287464239107207079527043383651243326645120385700382466148689910850894211477002316031731024631652401067252910571727323789081788149490756467637614967982297003537682919328830,
  28565403442197325726927098051576455501667326952341082354018609785714258951531435880435154406235374465573777513708061683025139883291233899005503084847877435791301904108133599237149144353848,
  170050976587344456943412300037606414182542533312684321601257303580685386532219299770674686847599634544318525050737466421112818859596796992721070912108451430929215095222326324,
  22093020532439077644067775945795799670886134317226034072567284817486775978216357863724337410732654013735646398831052106364860151190213061705320043192387425419802094169187449973549042022105622553287896647623562781626363239830421779773012338488558672130921107516148528177079021865055906148480364371358796810679243870,
  371944121790728155092194356169078196877644786982516684626409736784474124396790144337759755581080850082931213024478022018909098390132998612694308183382502578897301712674117410259623463309227664765641176585777073425515046930516244676324862169574417566451178003364720532261970,
  41257031293332040520979895526097871787497380816791239691718987412211778490944730535897110376927325703987854780204217268452581578809537330305858389120896355928555691766076621136911178628365494632839449701757352845962109407754215792470230059764343002649676,
  1447836828903555769216691657021788495226842001260955008709544531876006019585139468827386300891447649133402442953658493590835975263409665640459822169974495925824401824022234180620842041072011367009205451427360903723532610627,
  430743505015575214354274061613649265578669473737897548673971294225404166943477622814802426772188247054727565901225641131453758937577862469990778289339874752154665685834638206912157538504381730760143932,
  59365164084078356209346190238526210397827755621908177676300236545515849376781336,
  131002507152743782418356022900808228940827148541302213167401215135233848015433950427574408428620351400717917101488300287897132677758058294314,
  1053660859271009376605110726867664608594588736876991504,
  1905347411752253908318590880777
]
def atlas22Chunk_10 : List Nat := [
  77233574972671280218672832320744565788897042065409241404310180338028095470044958827959063567538925371662164774686977581035000730843399865246167645803224293454948351806944803732347806581479919597622133075406595282658208070167805610488378226605740552254188418485759253110551349431739652080975331230668799572971622470384875193935110402825432806765313694912439778166758189340248470145796431044714404222942312864935110747822222554587496340777228481812140509199260648588,
  4576881008272119003570965672650790605880057454495862141902563703205152017778346336241822204726241463229427780074165641158219741153926171069128733501266732902879585449029505891207283370951778120589268496031846392706129742533623431885710966837088886217754764796578198681397258643374089545651461135463313082649850973832267238764249878555292710815801160583621303938819154225847574853655554701503739875187726389121071667516894344997306310878419906249459505256359271062979441482244704885169427941600632458895397099033630712392176380736524993052019876,
  6787904853751275086193538199159029442315542402135896992833178185947897522587701349473944724187134322209652229555744241712453549359377151955766464591824587152271819423937655851533256428103341277895712255181973869100978477385877581924789135957290692814230078235651207722439940711261886291318285980615867662718565744817148663458527329976012808202626140632662897605652809594951632074836545027902066316138576996424169369956991314421258000127810839406290346255624982551741397987232912,
  1806669206060847183866989113722375569213675688376758639993432495254789599027695967282617077820275407270069111630909155441933703231472933441961998911130921785553466466695766288500442041357542584763546012224574,
  544615684252347084674699519866237541034057784062747940321233376398618477060932523131061957187427487639979954186604977720781368836170515026770966320395923684385961137473445085507968044088,
  478550588790520731606786016356077291129826297937525136379803643515486960401313251165056118317798955771456252644247259533219791973549010150481031707699234862589408038609995225782139067740797778800351348178728445746411740138870014657056202302961567214367802094156384963347089861726634038779585588618784363897163180071396446542459064314907972359272,
  368661963542322626333992984688477689266132756333190708601537263663753638459330326431987524771695342853081126166017977455106690898419435039826307931271006060165727952430913761228699304546569576318677091320634410302881539380181832654700730971375777029804960090009807944388613080887109459851705598413479492968254558,
  338281854934201907983909866391121339963496667564422486347696832478845588149546042375673421320078181787340189889834803980166134860116026855882609241802280730889149519627586938641640354940033741016513782236016661021872600974220171034932383804412685092553794711738788706520146,
  917675612596064372953299251754543028038148246293070060824058169751555813292003650739035577767079653550293773232530886093685609508064371408687504476801243179759576142930478483998622988528838725418613614387796012769987913504498710059610258803880175340620,
  134795774106724005015486423133051783706673760253701032295706992368732262145287109604775222460044119576243786594606172274697465918022376827025314433739253552617056745026359075912374971108177550020675482697658402701582667645877316,
  40185544761336308629311119305523502038761010944817284125336224223141769951975137022434323321484160902965570736921331471639169516992374166328504382949383413861977121620269509035793255728555331534354867311678,
  544615684252347084674731906796976097130025367551926810702406088876204093412535758277057947726918658734155096935042591697999798351687281159335430138533040154466360787287578812447887379512,
  1608409335805983732608289260856800059071970505979655668898834,
  45733258663064300842449168572685377895265356814
]
def atlas22Chunk_11 : List Nat := [
  77233574972671280218672832320744565788897042063727879280154806182229789911368204082387780833299424008971733994760999893469473364405299574727992831714518850302788013182412634199196290686002696145537168195647431978476817785862199671537429326901599458680933764659088351434040218020678433467349755099479744235822018779456123230504260037497983803136799130491775413918433839867312906097006066725201891048879825862190842612211414530136165616724888879974214311240789939340,
  67712508672976931315136247636669966519600843284352143053139033639722675389592726833600808336683157848535600434253305031640051895663861762432275694726610855463132765554409561213012252530756522820515700362872685642084865035991924265452631259915846973551024077810250832415826,
  52163819225146674679831919767013267915091040673639212728812839873106169443777553915650585248274961334307458842424791875238385220351594837776189666709109773916124260976444938279905264939561159744228677312375962886519556479119875378390400072,
  220738787881312036715324130953190372287464239107207079527043383651243326645120385700382466148689910850894211477002316031731024631652401067252910571727323789081788149490756467637614967966866657253484541269054,
  21764444677965418297954703417668546289567426750835756342438350090207577046855800204772587167486645892932945306610932233942919971013916862580373303167419388385376586647035841667157106625592,
  170050976587344456949068719008050940888183159505842492055956082310075549977235167795902153041057024605917873056410354131557730403480645183420803623525086049448548494410271796,
  368661963542322626334002730002489093937365630489331432681076178231668341899273128731629902568050286077434593590068357433561283268620126277332523999205436231701858475744878598329021572098739723469759588312221566303838820417498431477937533912742280380705402841442545136027460924163190600591105471108036912109081694,
  67712508672976931315132444032243293205208316157320959811199757255652165043995853751361174655475987532255158197852497921078657284970396258503529759176929682997462390781800413274376888350508617265685031539069844939630964889803683633075233002439396616258731573722683283625042,
  5040782811109006444410872619250803102764853720804331572311869560738417286866198814167576713445964032259513133588761231314933914941923523759687153925830154834462310056313296928334045557811512389875344024544030012231190290286312125903600340034221026315340,
  7952952982787934774320806014035658347308553565801886933402163289790926935712878662202345421359992721377810757109251823095400034675301678043441011892525936343583030247308435894575001053969729651016383166636020801514385476675,
  168550391134651924629154145207627044668665870161839654493250571185530074003719923919649781571030447452863072459143923321614580821398888270150961930836988319050019941972460879855243471298960381750237916469447904320,
  1391807329421959587446578640589662442349025067692604998088998003260760517151840783789896398182844509141233630807733109336498910175635661431298194310532572046028570188979391540,
  119146313987441342002080759712060279376629790042205792718295662005425289310238656261629550236139511106783934341724826592741703747905559481386,
  1053660859271009376605110726867670366934614017828719632,
  1910611529520567615876015066121
]
def atlas22Chunk_12 : List Nat := [
  1046710122177403571982308269811378018513122851179109844409561817961864793745670351709675417603688783232997851434121502895092703800811029834760481637952528393129704767406775420418347083877012915133469032035074506059248467160745361156839898194804267239856564461257283796368379688081578901143866062774332547162702603688727098295567633139036752518591415797766947288298051331053530728705551555297772754144924065871182923715147021278039854164950582406,
  371944121790728155092194356169078196877644786982516684626409736784474124396790144337759755581080850082931213024478022018909098390132998612694308183382502578897301712674117410259623463309227664765641176585777073425515046930516244676324862169574417566429398263918865487516754,
  52163819455699303695800504958626151537796312010644085561251616231603879991438699732635263491689515718941524876926560987237362374784866114540738431946257847324439309964087842625976034895602539267041768555919930817391164452215334022353540168,
  40185544583725023837692944362148419188852252838154491937028751789193790201346482990951993223681481681857839421741191178018705283809214309048257354138264913732274686855724798782475256104123181199031909110846,
  32637501788529797676841539055994225915827784836221358082579825352971614457151486268690481247374681542989247786778878005829856281392075563192795177592647518790197605344076934523064598662200,
  170050976587344456949068719008050940888183159505842492055956082310075549977235167795902153041057024605917873056410354131557730403480645183420803623525086049448548494389283892,
  2025056418004460503900388797949186590032002614188965411883191487709569876366002066756607921868230225694461389251352030088736265430169820565311246106681069789486456935819518371610526837385724894311428893952341773880824092468441136753981386516997876968384924423590389892493712253387381659204616791432728690031584350,
  4996301294399530035689136984426795405509778313803373054150870404998813709001257104651027338202793044201273710777978864908810405855724147171494825406824200755572978106515637924822446952580545220433223768699200963343480413996286585370860115805262418595494823023689507791486999725840724366935128,
  3849010492614123183735285936723178957134406600075961826145434473310827351158038146232912811637487423773750197176929493259040260536993722217349385640542842009558672083267435784396481866296027436637408123738659755954342701998109428556482139886571434570481302606,
  218790915631309598196327138734402559858675845450866365795204449967737763012007867562268730273421999898768702606050609069260718672714553313509851633871555574217639951114515903672745223965214379023701049859354263295406495605378859412524883012242506,
  9580980482420041234329013673665273619217997467080925408463341234455652927299552989753188309803706331745134695084785913805243226322535944170587610123373525661376920484187004994802851600998298233605180,
  2720820827727927840143355315328093040841221086879539316527226036987678478050316603989224153796917772279229052728519987918860347819757877453320628215378238646064577436488468232045102005304,
  1608409335805983732608289260856800059071970505979655698279442,
  45733258865195263928713738469963871657740391438
]
def atlas22Chunk_13 : List Nat := [
  105932001646039164487973963795326163075983864857838515923166029870234931924692288808487592005232280392188196897780547334696147642314125209055430972079443907982677377109559572985833649073247865073877297721766447762351000819924286405862210002878304313787943877396260325685238246155690318615542779546236767087343596304135700888332758252971495675069432764957846158015398460906587229455405279010572181356392452841051357969723945570817726550697633532570747914450237969912731735981831380367413040011699138626663124779882905774652260956906920809531511998789368032086491356007176619482847629821028751265049047361223087889927881693339033095539164175770337953831424072750258340025845692567904728985109989133919354703085487651789789544091914017398613994350921206232198066604432111380802378717996348185080075377477927790742968736992511833631514008604809257239273588901686545668,
  280984077026776757114816540821869854124758033912011003007679505830810637535109015479391927226415785660604243599259339757464399640964231007988356670539096354945116647693833293039020086464363393710724977167815840796813753465515770216681040353444085801391918646317217203184500062771350076704379618004929571524492549160642680459713437138359245603673701643241769998632227994902434738477372525557051139331000712994289102850261804138106864544156553877892904784420174897532729749501751481229220892328749812936379138637566436767906099046435168856459030394021,
  3126051622245274203762537227434430420594528633757557914116176339116598363702111826260519331394113232251302812230666643758355871084867170786170312504744172957041295317619503404080607630365386610786255147429349984350364220446637252591342484552,
  40185544583725023837691749301664581462602055008130758315386220979070469761398216812125284542747724188722373380360846764328249853325541820392999781788121127033827287892174883901507378242340076052161849461822,
  21764444677965418297954703417668546289567426750835756342438350090207577046855800204772587167486645892932945306610932233942919971013916862580373303167419388385376586634263196468284554761272,
  980071610174687792846282731626094761993444421788046702401647545788957554236586361598945576841093572821284571331107621687389562565067442463273614157414126508912954632933316181013823719406319863727408769348697350662150261716124275984861212968882696794558219302995225483889210701623033074320422719107979427895686527765013516870339377213509481576377449,
  626724605414888323930359197582557652476786432865477661740804371343379385365609854068061825935506547742312166554324674656378753461152698140280813436748436499017620171728561194744244233666970843316271182015421415084727291412921236001980227050016017327116075493873448353170191893029762888951401679790744552065094604823388714336652152105077862,
  12910870171632511290623216133098104189298469031642074441841840589741101197168447143978739059201622465247894021596499801443140060668065279476968719326897929323162514700030917226157087444980157040074656043393869608186049210527396738643972637528549901730498901220666670177238674424916,
  725801370152590118529251136135524654376969471155307078185902788434678823504297368761182794095841676768739381502666266088629989988598903380112548592449732556972893470877544887225879480914476891033585047756353099093578819137597350825307150300578203650374812783247101008,
  1201816275384189234830054092814386746765765300494075463790364092657339435402143852248175217131312311110794991238448230202170202378721293971791404991616780724172108167077613197918995675452421606549317558967541598593792737879722632000310518290058314,
  24061360484626035683960811659958660592940691836222731496936606780083151280732714254358665787449805854,
  24758073590183007200001684118154899451868002247290498072836463563010481656788461785554807094402357067299080135007202218638499176468049520801610554297552918445127106506997233775495371295800,
  323214695326343108283198697807735767077259522635414230889482805929592224829713673916119858394294665045010318129864117284,
  47476444248018603402684713271751990050670340878263086481952323029773354113517340003287483569180
]
def atlas22Chunk_14 : List Nat := [
  59498581900777683812424826886136657919514780769639887140349575054605677092185120098707861324704411030157740025661987372907602782539873843286386060616355711036164064693500503327907857747115176265433166138722616833082508215825768727763045431266068412464387148461525651871098824179060042652993571934185084815039279929827502201711133164816710435625642212581835668227257861684727713456017643498837783543596106268707766555277173801550978,
  67712508672976931315136247636669966519600843284352143053139033639713220743389758626412461892478445901782742624935689706035268556776344477176879676136064864318370180794269750079549956924712599338599240749830131998803013956939742991603633705358190740422994805805662234217554,
  286535328718230541934345399193088498205827532464190274591754115023943504097203534270241224919417816839848462134660448845986400452814649877541378485078033586150637988503302972879412634125477165071702723478702598287277371125507359890370202696,
  40185544583725023837691749301664581462602055008130758315386220979070469761398216812125284542747724188722373380360846764328249837541293231798527205777757178630728124549599716088204409367723948232399902495806,
  544615684252347084674748102886649129197487164464853893577475036148392928769332939431412040996409096347402500258009219989548211931700271877219282973152950016412366303776133490721454967864,
  8217928157781882045336177600108171141466936477253665433433538423098542064416816301595677229939639073904913953091845479747660528104040322798346667956460216390456489894947390852892628450927308444774682914875241653595284856611766246296355172054985989826391806672089378095456226395443818738910901465286367750749911297379256549662311904385558615632790088850539,
  3603964282446742155986005880520800172380702150647645312384630081141028800352614087234173851882934221588772141796196358566898881784972608760151681433563851263339569,
  22005986345132020457615166151417287611744826806489549507852632707273755820021953252522196112690886448821604346845454357447738929863223064096802722017203246,
  917675616651989115631350175078591513537905622396526243359467414838697345838101952502603030468982509220379789029613730488970272189876401138267429391310336898500461435130803321201677332879963991526627702125395457076056479962505682006762418591324653562956,
  559137036981662988461691938045574525282781371741914963772239805583048401668211555198301524644945041772623454037665926083882981844382792039370814606453290291458668777826729882193543007979068314718866259826593831306786066007400011271238,
  842053260591497966896127451123591630800897508423082928582540972841878719686628365448542592854189663187900802831416049885863802794989929485945328247628115935463853361733332718864583610097153889727546111632533902400,
  1391807329421959587446578640589662442349025067692604998088998003260760517151840783789896398182844509141233630807733109336594270233620429477979959196352145549788315980683807796,
  119146313987441342002080759712060279912032587547799330499475928018933923906135753495935180417165023132330575946093475336446655384726717508650,
  1053660859271009376605110726867670366934614017849707536,
  1907824652610565880593065724937
]
def atlas22Chunk_15 : List Nat := [
  77921177275644688858219276956079308648850959380908213579872174325117667342566786194775304772822536186704776263955515818936825840633867025170752898111727827014429893014673545500832756394722395817783055744619824087846430942635131451392328564056574094952108294218690205226400411155655025940934791958239037723469605151674127943754057223488023391825608707817789605571330319259154361147375862917996353079508219456151027989755202688,
  19665946350032271356069836969934676221324789624185273564060892738466665822554037328566025833522077275056755446737938274076111969214029050699109479877715855338596496408526751214770729211339789946994536672318598621013327656631269266933078484442200383258232364312531732697749327465992401312185565030012491782447427201591065885715116863056728524267472222085140196750680558051778234726800881163690663790996177904384004952207803513255336931463357741703477929196798830389236609730374085347179985222458912412401668357321442282240381417792197206090606368835845287,
  52163819225146674679835539416072367921091531740754676487898122336028173847482572262289687237778437720498367228322513932205035568447226899342094389714490121644670756333427822887860374202452318863595069212501837908266158416327845557538131016,
  3382102812609996579591934556511564900778986260444484212745293385539257964100003093262848795528087031255678480088365002461853496895854027467952008915452989705663691728556061687020731211055092770620418842099138352896664009679140859009755838110436940600447201503126441555448524352755687660552325890800450450891669828865879276134549163745974932926500788228676843024020052010792128073916170714383391188482253818573564677246,
  2991568417159193108628821878208422681791012143247719867753368965619904950815557640738242441124233748435767543609604599687786362941622318973299988756376697165639596261669614681402129085496,
  30957817458121728843409772422109511166367773688469706249971641362952822162392869323823838085372052281467122198530307475486415418238341292352189138156714804900963827895503924,
  114095351407652075673764177548323064052739399975612302494815613523852849313164679044865169533119705849250718124272215653033132328497722099835449297456705993894612330668915973148351952411391018804310428776719784309051620161409094971955735692551668194511305028756645587065758626549737868847699820944518564627376132292913340916944836396846182,
  3220327817319956045045493210732873769761482898131910822455364931698188483186878371427757760777608597299126490967113840646634544102207398372353067,
  16143920105213387326034124842581319510560627477991743685752781266749126670081836870720885980348326083486958497580686213872161011288839545959014973229410312428997910212116550042497112673746847343438419346890490903479172942705829149286236082658177683688123482551356496,
  68315345935399661518178004885286539159039294372366576788104042690607603732824616600350609838473017162231474523722472158446241273935373372261000826767091926854933868745537048384224266691931039650153717721813255356159985791141786160198,
  168550390389696202382514159146070783603965718354989736920133624714626686455496076556236857406117691777442745947317579025203696961384218400777348393147029961031699465398414316687612223593429871888681618499503656000,
  1391807329421959587446578640589662442349025067692604998088998003260760517151840783789896398182844509141233630807733109336594270233620429477979959196352145549788315980704795700,
  11645036702927603207215730785661532356044464196154528045539364396432648665208998666650931338857427340979196959815343342173539290124307497,
  296579732897875247058959299310380073821973892695901193708012525731861327489043480,
  8399874
]
def atlas22Chunk_16 : List Nat := [
  5711639598381822252355045665324225213584860673652245686599789173178125171033230870741669218967744824391462353344528128984779668067212185228524857497030022048397950625987227759440839119141736565315030214865024141121251698080606200368994820923094109684686295914996454120351794688979788689616928485316342561588853265676156716591460963690762870073244901992939312052438045618608639617090055612722815815273471986197779749488487097308171544666204351974343796714602621825609866372678504136542182595929153031170060668432521404547845898296337387262764805696275312994023710111961535010864693873248986860053251798379510088878295703278231566849363386292343436219686086915478671438169868045898033224505850883244929682408737783198693447625553062601730555552816734228857006342413734921259705420898435866212296553226371075603278112022624499227789626620,
  35459203737825547148772401789340494572527844449449300594044515448067252332982372942130906133472256372368216463411869425410178116397703186399669633951923877744510790761923279991375878614581841218322357426314125225995041359272559888370713757822212219724054213006675740035992803871828,
  2782632795739309147036303150784676531084179745607078142251733758264092644669826938520731327869760445105960730082134803490291670672004015436077269499426646946124569144415027098198603284536427080531382996476680720621603478753735895988166123627508963323794383947809938939344840915144809851915271976257711974538365444909350520183640409124332623382425353770470002731374214716654224076361821726706078545889267160560936921123547856456505731207042105627343040456878168929301086336709901457,
  7234413354012731103762359122245355755465094070479278950284314579857719717570110825822660754142859683925922923539858451993870890507505691028455683366491896888807821318645764963215818452136479733705300596058838079,
  303317471900534727155357720485961740881509634336185117578684705742230325823320994595567318366704054702583585734654472158583374188221825174942979392445879373158596212719370539251303867958756678902032942848039367314483044208342266238466549888325913441729871294206533125826365556469599190778611443753055654622733514990160017681593659039280771486398143466521842184858547348436081,
  4110718256673661474122278943838946112501749679604845423858392967601397956390313704148591382052232960487926424270052081705997393159460569225910308137307491339441417285834482680445072015915431428738067841264503224659378220075383135016072914799569748720002852207534877437100752041655203629751439060888849140058433913823499557042591958289022791165549298469995,
  6485569850136248287172075921962633859308164117897621423186115721583340093341387219246892614883092042489961279686225205582168901429311182473352874777487272347946846518250138907907964517755261727206199610504869742142407558026151877537159451102404915792489775016449369319590929025808221149160777064952759318601735044419895168098,
  2304620478116006388383267187373523913337103228962225482025603033986630896265002248661506163354820404943840978227176483792815008916007827644070332826025006,
  917675616651989115631350173663094071038998641981340258996469500106190685882152216044007789827860210065334429517584260305791056415847823296562701621338555273118756211086712173120466151634640342489598198580426394368894642410574151044447641731979624469580,
  12436823660170239133795628408449260692856676993549985048269777854926150762434619012424871262974366598248092467384937747050532238113218998752139661244032426311002095345876485965239842444830339972536263254528989456178843173458584556614,
  168550390389696202382531424248488519031857031030225760700020972326656542727510935087728286715835382444874484785727168355272647788475108222699626345758904321574697804012020008158438642588329533828866886019112242240,
  15116121805723500411820278876900316898102698757890158529263552486132138045681513575180724979464894335293285121725974684563857104951521134565781899062021129351234379621427,
  14153758006500569593426872057763536995072938675251018250817540508499334166,
  187243490457300065616693640948760414077020344011791,
  1913707740177089256625014836233
]
def atlas22Chunk_17 : List Nat := [
  5711639598381822252355630725034922174062366287892321264141539017484761506266911581382315957449292794556470525766340208231955168708854465918665744514644820894242981049435005131815113965869763627472067856398681532626807826782364421981532008792523119964988511075811985913121433988444596092343965780315930235802588159021243185505861943764155597392264491496758587592677853626463596544343582125413405488161595672730305059519149423715176946926844103812296511742177583245103148569980355637959628219040021300583541948686348784005850112913232813021971592682943847187817082914611540568946370894494051051310956954186537446106059194514799994279353373953102299801565005743779626704676703062033835286439866666294111934239155166214305082850670337995577270666312473890659947962809980770909142393789168371936126528043263109578489055450897733180895268092,
  19665946436951436793655397572197387193438704098827744718263040590485830317806967950498745699933659708324160350467407681803783930469868373469882328501279834910215429636900790585820297744956131220204380749484161567798148336235740288018705401551799086343584854504351572961393412165069426685720012740899034404071661123864992676790783835669069199017177643411070948050938396644150052904384216682880784226888826202678373644883580371357912741430770851531689062143044213751269988516588143521024427447936531483316253326040389856083541134772028165177557693164991655,
  2782632808037935209571003722135541298481790479869837184111919426093325086823724997936008105945187234885699850560680685233347523548231564916781991293140011519212999538527262000034349366103195725004701525604344790517483804830296243818310188024325002368577514411909085440876280935043985296236612841420602151009415453118771471960158195772124091707025967165328618587736348450246043417836436979094243342283611187923379196223446806410764396464037953476651863912395898022560144929756290193,
  77921177275644688858315835665374045830327034830290647867797642333820515152774053506076254119472255817635585741430530192944215582356913017363704216454690173031577472226330233912406769317142549010840595951805542657143529938936001889610918163878573958681202958881994581840957532179029926057691283139579316445217407166055590150805844901095286116953516399785240258280024930012466450452874511855604725994031201154671755837210365056,
  544615684252347084674731906796976097130025367551926810702406088876204093450845184546674716332335784333724118935418326696295710618897277805036626826362583320611549481630174681533108980792,
  22580133595283297562068257634813911897947927244338323345180470899266752284475038166161527597914482932147578255857416255287724393911058328117065005147355885304747313541771958130001687624393563992102023464083286545445033469612955784606183713058709113346718313889299610128426773916994899922915356265121699076409565547057055118623694491359745878706576407563371,
  19796539166400262265124907601630657549037500227084673481988264516703266414957489794574462929863601993527015794116346413683813345092423863641545598339881520886969393,
  87895861516552597602368052006361268505422027227719171686429124462769878711639418355365110021317832480477413263526836865846223062980131387211762185364856181296657045426707806289611411483692044034232013775195189498090797760225981088261109213705811276037191339887444040393664002791145878319830511041491504220,
  917675612596064372953244671040339221271134996432295280968054407432276571073064362104633524808284622138440655988914845766792359480141096643769594583640776159658115406815394350146408526014430430944310863013215408739954152537248127962471916854428209202252,
  565374454518928921132474766492651628608036579327139254562013020920143202045026304963747134469943606520368165550477297632132817576170870263635086532771659605818056151061861786564962890129526016061325995582584589938158653653296741354566,
  7662252648215369357548587967515927349193983128640622784229736355158536389418383203537906003999057905271870020784544270333919072886678275983578059893665972004605422618416654354508182536949957419913528500058358565952,
  335534464662905109865626627300089823646223016496320828226085878261846506226752657662299156479908710296801153076778997580375415171656045350644196124481572363900123352114,
  18862506628006708986552967445571890992790234263095644046768871623367075964371110610992852992673836239865214453393883261935163348291532451646149214123488302,
  72723232192783273943294569732920330,
  1903487628500958082452431047689,
  1551280973516518745052310536
]
def atlas22Chunk_18 : List Nat := [
  1361760997386413157547817706150022355966348867038413405727327985176141002420710163648760460340921137176640750601123568014824805429905763462958464661667020933710334361913358845308701834250489590964300118444882545027020375698490864938156280875530147504616798033212763532623819568004572077915489801417236413886807436197323912003586527178760818506388715640680843677335390580976245421148724080437270269215471490655518548594581320043316560935519814368518477590778558232804005680868391325734102400853495536687173106524180634216311888304092246947264078355871520178782200906718862997233857408079752925538913150088417648419497448924804473622481043046491108056074356911451396780488839653584709941307437875460260935564290111136842781433074071881106144856656076163686477950973355290788534593509979672021953152980742683258659789874025877325050,
  284006845977101834922801224007475387253027895390931331016353261351197281904753817566244650242511715891346836492542416571889070054214445761295383588129815979064043411036098068907440467673371828327380567481149566577421673152953107981192682966748820610069240729881647016555262800980,
  106831501773100389744306361739819756247818964334795025738894260692341464294859829707764749554461043230261854027971212560386203711150192306321568964418734547384678379716023611201181457784421341000767065368352253205605449254954834302352117789769,
  6926546560225272995004579506439719877938460896922236504557217502219979055439844167343583248952284001178687940269948953701904282041874154693338213009769922639588363207359391640015735060827768469938321568926093497607958107344940375944608096414715803556216522457684039119945266293138265417639810642801010426469080065346035381107878904377418852037057471277678817865207051261292272044093301539268768935444075679902107257877631,
  303317470559938097099659344845733951834671463198606397987206391893320151756384743268668816915646090315960062477647901822869666625182714749288218219658331347455852178800692252263335736506227541036115256951706773278521578378079413749530747779123325699288575975569739791938343504819419953758722390664443760765434196410115400086763101961716032468568878220771246184258757049900145,
  164276392823497321478890604849442025477689731594446779447406430578714269414533736221795597715512320455590315465698734368828982755335458827787258370768186600285828080941754473270457889061168962698097744010343332125032673993713238230416131202750276790685860513704572364595274904523102126759552432115457632979292422401993634622594166043025698521383498124012651,
  6485569850136248287172268793511927387470825030474563685443961597318251116146940347130177500277824802842923472874471701842129982273479283165206373360651054903145817760804956768031922833281683200275487453320542832735792967693361897437313128865292520302835665054955109492649290613036861717573115118450505297680355993296023757922,
  87895861905033008992479462074683994732540812942845976126553410802019918167387353271671744523336805125440061139988604755135513307279060853221326041026423808665127764402145416595790688253622582932132419289652973611512924400708066513238882827166846970702211675648637667974880007922404284301323087904776391772,
  4584574025401099577969002125920886456836263539572207029705472863990077995480940970798574871753335832235549625470858693776906378364141477529041389631206559600440498547378661838734642596376543568044013390651891317138230861954662730363155697765435645776972,
  559137036981662988461691938045574525282781371741914963772239805583048401668211555198301524644945041772623454037665926083844672418113175270765397477738469605802465008663598715746495855228636850281252400332204983821533412609444351757382,
  168550390389696202382521399354553311875814876902837945004863113567643871785566911092259381160439765602834555666420376647565301099870800080136342666847501355421203330153666887957960252838723169357125301395093720128,
  40543312212787737116927919342455863299139131424973987379886540450119918795788234184986760740425255476475089620040057600147696351144732172633849140633671681116825717810,
  419556661793815688694116974225010088753248759187559127423220305060659828572249041847015279339674515313426663482204383326431746032827079126548038715851822,
  14279767408557146523297560261704714,
  1903489290773960052567529509897,
  1601619433290756
]
def atlas22Chunk_19 : List Nat := [
  806356146957873482606872214439288354105707707511063626467059465775328590135482868983628258391107229969049960416463460155574562651906649812535920906058269982003602560573394741722634168632109010836447610935069682863919863101727633971954629398674603708081281350000240295516254770209742422265651489042094176849002529402607354740580599541491905967607071795993564012172945860107357879188805626938582696017018937701500,
  40275858124866091737228630621867133270417807177819885200823240076080988453781137638275915952608937195884450802143051705422940308954058341808931355225457423144890684179374209075295282623458246733711677513494392123228595631567030434865185242049941978774889032506326510516967641476675874392996208045291074625376167015889138064245300562229722791949158161477437338659420592589251130024435552144394744484278708483349829071246145036519630785536397346316196043755662305540112881230494493364743213709680415204023739676599984890135750014263597257654327667799145581736,
  58307658710442778827001655383829532315692746259349916263686493384773653238947197175611318788990964195699165562950812254190614060835293237159278808070857181575418473056459582850476735630171252193777863669265968593030574963944439573253060141265322356804598787938171396202216590042119888148561906242636137859663160114995449799958178671896172038404365726598626616696542717968279378513986220158567157638311678889488437281798123420463971957906940810078206422598731838567020366398071420136578195,
  14185567418038452528222552873947755103776887247111160631397396585675478108210868416985315873922626163502226969616565757162532953696432990260421254323857850722544841432136971258454985421139375907818631005212776470756130572399820533169245918423464896116424844402744318896254740181543347961334664235221748128606726767592933603337914115610395304093707837196210848580462494285333776877989852103517756778626017895717656957129067648,
  39234184000135984852531498640392158963429529327385828149842737740481421591228391592526588575163023389992256029564393673011861086447257269706573959237232573428976316779782201512245635786002065429591356540702417725707561269727156543138142698773116353257305975431292349887697493626293998273350317876910841282938514816289511516223096941723957013192009627026402842102220404009524337,
  3799505274338857000325985608621759563198753729954054355921669089348476200498580731066232692377488308468513165924101835795428636645907019636686329915263634034222644444564000531509,
  570003797968179558913919790744933061934387919491925644351718260319271253834295726446514527147016490161113118570018692710995779934841028270542048670419657388770898684534532180110619135582299064892066269144379054419888804976288619620098167464732010786404242075112271918467345417635886569170312134868713680378562451362524114855492227184987238,
  138675218375170773313063615543125243400457071298242177819501790267233569183301711963442800643193304592812880584579189417005706356703430961941943862191991404221270675304492141019939555232779060189926995702992361953420593910557427757190767924704866920756239047797996767771716691,
  5686053052470262568351591314764404351675873353128812041984964871493342649698133274720792804679652889912234637261690404374268726166568,
  1201816275384189234815242342929967170192854169310023878530115711013411712943167507498889677299833068153883747595635940632721361893425681526667680906538759904310161358653811301019312215601099938752953869174113262941715735549761365896382002200501322,
  1175889927145013548467617262006084886422123055276426362566564839532252809478318498496694961445854872532160132036557819240648691624971715314591715080713407025129177899868407481699417845619910905066318576701,
  265925627076341349938834817559817668001465175296671668580588263419387144923575072064960306802948895150796922589219117338392863671302800127524901063590665668752085113808233434464986167,
  13870456487341008847821592319763763735144141833554696375305725029369966279510252208172989803848265566255889639924842234787263878183,
  643425799944858758736475211398937773308561654582848834856450635205125114902,
  8466098480018372857859079
]
def atlas22Chunk_20 : List Nat := [
  7106300210480025260541627238990843779769304282051554706287847073555457812661022231609452256752645842815342413082345622662813614308522420180420703266319750025476515731008821747202516953223738730069401856550214256607375833491503086559129649292789963283293190815506329826282534825497830942290101201611966448908827490410086862162472736742639410441314045514618307381571132331256346528067151204475773005766593658,
  284006845977101834922801224007475387253027895390931331016353261351178191568073454724297037155359528062411038660883189745529030197822660582239350192132893883726728494442794426410914097804800367069867160306478265679530266901320129330600118601237388945766517548961221798667418104916,
  218790915631309598196339428843150860795533238957660212713255445897950127909661209759482283059854424846242373030423686116018411864026011148986129653402397968919902855433121239089173743547616052693625164970848731713283514542446704617686942827627594,
  14185567355341359093767925761242387940423531305997626898088128017054874924069985907361144715892325216799132858613246598684422376389926690005624153327706031568697722020472210815278149270266453344685899825148776381168875687633965579243859042845067421751812269816342453953838800943016672426176471137825428147030603333553636402252800478452864053861132034360371859240984823652026863371380884308058784063437366997959844964480322688,
  2605477232720753869654941194548812595117101884094947283151081703019108848153889115389453860317126199133251487128477146726725506274560911446590703267465702893550746207842279246848306867310076837146965575189669720714636110450837156313408459666698488671219427768799358053063400879599042201658164081270602396555166404894669706175162937107196822116404265207913264612705767844591901318581364,
  2533714831569862819504307515182130305278979562087421811003977210517923469522013352808145243614754394271055388568310559953437183403167508377271390423111080702554502832591049567285,
  55710620804517615075081821572510210230227827320052908777702092602323619695533212642773999636736576884456008282053198145378822457691306498656169477349523788153823469603666479906781933705880979402031673604940116143134858009739547811571532197175729928348190394946884476038055711161186224638901824743804333164486626431639113447453271839845,
  6543310188669412893396664445562523646339009781387019250490797182195148036377303756335473113937828315477699098008069871826178509878179571524953159579323663998092298829335200313095066726357189791043599537169980824204521583478675601197236795499716335989570899747625451588630022033357409366,
  298236727538481026902048169540441271049065994183830545384038765824267036119585138109286492087697442688839333177018065270461843317619752,
  12436823660170239133795258555143393591377220657642940220282768319066715580736007475373769101270472072038749582397957533634912552692361884819598457947033813899130645772553054386603625936632219284936247558552986328042710894407420236870,
  164529750421243089828373655936882003240210992091085530021517166052337277731905400647703248619139403389015518635538996772365556906135843020528452087066986847228896068154336281289412712128634684935201648982654015,
  265925627076341349938834817559817668001465175296671668580588263419387144923575072064960306802948895150796922589219117338392863671302800127513799691750933731631211064891170225725510711,
  126214037669576131205906461819533190260928852229603227352036637007066345211151529605591617571752021181520541090396664657993991922727,
  14153758069057072689377353226412905709206304225099734718227941233245817878,
  11641004549926148481653767
]
def atlas22Chunk_21 : List Nat := [
  45836040212513664903717211384405820473700015754222000991095425534656930616136086711300564410925473451302989384229446168067998010650777008125710432640191242058085808854081889292196715850429257604699137740173550972936019610513519294952097277398172747557582701460901278978568300897776590673747582709076163627150695717658105156363210333249883025448030850051853712555677544906668670500269238418491554936,
  284006845977101834922785270534214173663778061291915931201802011470001493678365994784923344346036010615691724572691419787904637026102900147506224676180004843804752997215151007031347160083810841371493089162540355200686984468498830204133696885477689017896457684849141560315528369236,
  100254912176003793472964912856585249238875882589637917333437760425073152760112154895779921861968281310624060685965068142593256823765045649632519049476897359263706540754250335242634002770094277727483230087519212745365999269510426933344203303203287222146869820600353786573336424372473603649560909153004447912345607429365087577641014196348392446404796149659064931119463325403350748806170253212164102413962630863496900174334796692278621867684725945300628981331129795973079655796685006141737100906597526,
  29052041943739103424039687842178142842916798293804524260010355598431267032147560150465860595413560595279775542636187072841251420118246681733508901469725415811898535351489260540060551633168800673019323761366984221712595346639329974303946878248117689884140263350274409968838679139553973664252185884064095437454872432999931857257363271015275230595053638959393477523580487301894128108723974198384996166968751767410357852145504777345,
  2284283742922356386639702598253530776949688336012200803510765569467013745074068708103822770208437400575453433574534254718099946547295889391145658893519450894593349867896471731315677042376182842,
  265925627076341349938849755359526115580192806200613361260710001162604166319834616512970855716666835427220612016335857882874545937787728546087823213720630260020651606365161916627045431,
  1759748192566148962891728203689592504422793507202186334653654062114498091619140285148615734527465316107067657357468434878477250534473407703276735867716752297008,
  658409904327105690209704895049059143826487779408304209314756454329135166655448151413891342806279864213164931113310592211518587129267333564074747590084007936060298994818988166832393786283728040955620260134955887782140363856768826195729632312008734489468328523583260737767426705266178427022007933518029892700,
  4584574025401099577969002125920886456836263539572128647572502346535561670989354433168453322138075820704177976224798440062176564450682301045633772107021149381741345083785353469936932818473458362657091147066129369096203225657483440183588063490112250448972,
  561113584871918645057696275403110605548807003690368728021139378787081363563906779086517515023542140718077357781029307542812084775215494236964414275369822044578474588261107474309163763791659347316788284717461801784937799157216435269,
  7662252648215369357548587967515927349193983128640622784229736355158536389418383203537906003999057905271870020784544270333919072886678275983578059893665972004605422618416654354508182536949957419913528500058337578048,
  1460726766191012260090669617449933150263649921767020401477575045354610295239860300290925535586014542421695983571890132639471146054956916081340422853421395262212011724592983172610329655,
  2710164369517281583843775149167552135273052820350499850532308445360512878759376084925012484990304862185881607509810751574383654,
  47476444248018603402684713271751990050670340878263086481952323029773354125920834042350614350876
]
def atlas22Chunk_22 : List Nat := [
  91632960953261957610551094265848141603126433319556671746464836164074304468305858637012442741384771336486027452114078417064225715114793933201329808149657285665485873986703815230210801708863253937533177526201516524931830222294245166502422344707069664589281946688024784716483305870122310954826901868908122696236259898531317586044716861463293458458238051473671787340863756472652821903430414812357594232,
  284006845977101834922792778051042981963303410250602491446569796382053232277405883416109618794685935271914536949122321871211408262315937019843318036003078054708886304654540661656917851165908978991678143766091877774242244786027096625851988146757572934376974564707704151497706067028,
  48952593835939352281719531322465958694433771968592962008922568085623686974485140092948976670105189038083396213524243297907810788097145781925210494956924053378100943422861394247948087947925070948630963388442881815263859705323171502888605190720705916255068650888001225174198052506057525299843746899079141326676540306345526250543869059828855885086510206308364449306217069274969949945458415525971481939976855058562890791427008884912755705562517318167750740987169941187788379559488589235166538677397,
  3883277823626921276590810316625488170204608493872820253532277470026139004389756259085854127533489389777023479525278694928404957109146008217296971050775284407065887474758425002876592626716880794106307658544382172496811074,
  1241858191710075172053944637997329137646012456977526049454776493734233120565269527379909157841005149171058848378670874993324160586651234520320917889920784244375754623530239542231679309400724301383006294379481470746424215406527028225404900016467055717956346719011578414225337143939486765100660166108173880586440249131766696101718844363791830086543140262914348337519490385556393074,
  70591465357101422572096944236224722229942963270227881865445425033535298303901102655586212635125243752930664884447108839603264601433884143768364283487135562644187581219507038707406772392423861287223770416318229644577418557903170793279053175953235880085083054677956949817926517136006329777948568902566857528199896994289674779186858946174906457667735546882907663529070,
  1759748184788448318352594266236196242878564458378020063376632229105092441083002930576636116675999775634104671507474787215539217880199980235933971204509165372464,
  42917901131129198048030140889864145925516816360548919602476207500294972963087531555442549843771306664343123110711804760516003111659017745385215144053917152360748494094111230367410381388218325599874031185246353305746049082393505686742804359106321007689107219922566779934406872010686139093212038093884507,
  1355660689466062204444707184942329542680950203189248095166500785556117089039211611170251697110426436965290852566059699551622182,
  9946172588657209873254573693465294312213115334581341321550498729075420694200763593846851211264450890099448569774997104662617414849939065874157865013270764114202789723651340619814052442212851191293268717366141252695083284676006976972608230549115978,
  4380375955011070156729210158026516205993879284462487112362886181400908963861114862597708642804323358,
  1460726766191012260090669617449933150263649921767020401477575045354610295239860300290925535586014542421695983571890132639471146054956916081351524225261127199332885774413142669791130679,
  2710164369517281583843775149167552135273052822040138094421046346056775911777522691077204284914397880690795637426370734043700262,
  47476444248018603402684713271751990050670340878263086481952323029773354125920834042350635338780
]
def atlas22Chunk_23 : List Nat := [
  33773085155315917092863812546578411078132277864886227410964173408117154466552083272160495942976173448751090790143386189822832129865824740761412015323624168939373305402618271144613919338450409743396489521439420012258158928415197198117202657046211049424851948419731930657707038929018357263616555071152909971761742051483523874884169121352998942844765432699990353475578247038498137255488274837358733259918222941293728773806738180771391853514068817049081601506644069509304368009540640083015815460365923115977625891143577371992832942448738992112534115534452409211040236154500539973162724658078517804729650561750833898668158355637935373592474884322987296897897713710933751492187583901135252286993977642764896247948306689048813198515048134600722486714554539959671487558839542105581461297307397364401391,
  11349748944373042042102060191861987041462035861943014663724723002332568204658386233883884798143748573755002265176026489323981028218000718433960164814484998752842230375481705090940392285993815675748682697115089835134138758924882317020248995860636558948001387460869185747257286200404,
  100254912176003793472954643456896539945332816749237603874171593533026390859293614344381420648545797105048296350586916097519672646847156304656442655353063958590967512442950405859864116692905599210377528765056974496157303175013785333927814476268893798526932330648697958770112563881303841447054798155718239915189724985003827271871128948683897400977608208057840045322200687845426875257572518650073540403510007517365801681424690271614217736139771494882953332336015324829418736799092970436178228761595030,
  121853095732792696447851279753961441494343366204099492625653085323603141861832037793297289750952173057842732071355186653282946884679263002499848534061092895537219127138414215840502458709085064383082864937073305815094975191752926650750523343251355244974136698086975783118571058948509203036976561977521801154602920430315576939900754524820569535047772855440972535957135044487997064960170869753968653096903374796438600578249289391664407683,
  2605477232720753869655104770103708905264630482841257760516207766770731468447250205662110365656812607618375036251747029596271441647572819617401541810007775655927974618009014719240939951455858917649308673434212298009226676087098916508907003627213410105560872680651803125954788439833990239115383530753789642979595680498021782262677514015227074823403402746528209728972110397470303301143668,
  63401610154233300671296929007764491033537527812870044033267534034589434799808938671487518644507745864562719995211160130556937666581306613320027003584173069439823996899023164469,
  306017873737738439429299798478147711081316622629218175811872524649991970707960667286987383878459113156624889421086115141908994929332645216660732718054122598269887474554024119985776961439756837583858661551080536713599300710137125841044082192899261850966336074586686885264595921171855207921466704380435110007321716198636149790997474020453,
  1191211050109142134623977951342736645454678977588928157140718763770530857023719805016863377938077424698735204708691050508045607250083857442593025876086532362838945561120544389268477269543798067106337176555265288344349191531997905377347327990286467589614111494140729975308799996902509654,
  16143920105213387326034124842581319510560627477991743685752781266749126670081836870720885980348326083486958497580686213872161011288839545959014973229410312428997910212116550042497112673746847343438419346890490903574533000690597195968000960734427096557705687910583376,
  6072667802817499577048486157204791875926393070219310327129259851279212773289769221670384721040780726074823153871953936408109477252722914916583447606221662340781283498218724466851830229436701147466262062760307410618280538992432197,
  168550390389696202382525854862968960686917649728822872125257799853105798781050772968142561252630274874787130736938968020355791699072539997340624938948836168952333021911586888672417628397682111121984935071818155072,
  509942874271745116180969901465654960440994774865447228721003324789909223494969869061004315,
  529380043053687398456339779224771617461736099873682373757163992416393407301572643484776978087422312213376152765933016667690070348911825961,
  191819190591323956277259747823638789995513714747378704,
  1910611529520567615876036054025
]
def atlas22Chunk_24 : List Nat := [
  1249543163462375393457978284910102177877543148530480604917757212290938385349402768191903773705535046668594616844617021885796730827000278663011484308495098873690141112948327642466466267513457683813788503843362357488116997138863612153478218694479161442506574538072414898335199763164719307827186608270816899648710683791254421845601843280145301694267569102283038660666144487323285700820512645817960358763985886896884457131388445519813031401361258707916991010648600566134153832867847007600372518502648084661845902586780080237798030258270733095750518525808783177168942105967882998778084774254976552696089446343475214602961215653756499836455658179720388711844025149415479858492158013241282537242119904717211489633754448026382947888012161041347103584788131496263402166335782293851139495817017036014,
  43195134377414815523483278344601571339723671956077332213141592550189205611206392566608222153977436233507756208587924299571534069773610783621360212758129204803317218941939130957350068723678860860175459619101132188916043121132340181084655196244003320618934023991496262441659530120544843608947802766776649445910442283165146242068467863037841594218259315688797447129208320992653643633811035017803534754486629160468808610592777316273778091249794707889302492556327194727818926975098460743040236038754552303390048091755719149157566139806735615211310086833160045575074049692843,
  218790915631309598196332922314989997060905895946374302611896901169098645003493944949569074263723610943190641717595070970517660529210749701186641227369621256259028152744783216378747730023346188594658506589339431432203311788565497170508975509099594,
  59498581900777683812427382692363985104659846779345455421867657571678789568744191355254644776946835154579244223423040600164797866187580437775958573308046437673971226480017799979158940410371803509113224115533725985936371287113229727291625576842328982670165693853825013585114602562894778277321168578388504565808332197596814116105211294986687807272957573917670283688795799008919607617784784925237026671725482561572739391349308920958082,
  2284283742922356386639702598253530776949688336012200803510765569467013745074068708103822770208437400575453433574534254718099946547295889391145658893519450894593349867896471731315677042397170746,
  70591465357101422572096944236224722229942963270227881865445425033535298303901102655586212635125243752930664884447108839603264601433884143768364283487135562644187581219507038707406772392423861287223770416318229644577418557903170793279053175953235880085083054677956949817926517136006329777948568902566857528199896994289674779186858946174906457667735553691083679472750,
  61793910955994903779678847263952760287951953751095619035572690530552334400652417958200322490521621431402981333604193495436397819744741371312383762088894527168298914429020174415106597865386287027198159337015104231065640601734352858954414978244859883273377726746300078718072512834286803399802210816933329688746111776328800,
  1607964243454613457954847996020323370451247259937882453179231921937636304875196602205068528383608028456604775415897273883503426358613976466381799702094296297805942542868987812654711378317616603436316305825694562004539810606637228489897963081079385846669177721109595856341106193688142695504247699297782875,
  917675612596064372953247703302259594425483533277950601520289205317482370352316646947893984460734987863405164415374765122431991654831964724781303642977858407266417192494130764613836721956304708879925785525958477095496826437029443433751238481375957879884,
  1201816275384189234831541209042263770762647085381586926534621610817531892506169990102667024957171447815779002614944104125424234504782978832749873199147988609730013259303935891101233013538448428223540523970003707726825597484137120633709049097124938,
  24061360484626035683960811659958660592940691836222731496936606780083151280732714254358665787470793758,
  2801111024411632176949737088284299312268930002607257512507099516233796170066659601214186523,
  3374518872857229612690645525386527333367427034668057347611351340052,
  70710118507832347645511460139842050669013494782719538375043004320291228694,
  221595318534302407686
]
def atlas22Chunk_25 : List Nat := [
  1373884610701394193005203024135797315225561057975804798644775654018155340409591678488081441580690268221017337019728620227208548171150306661774653271555349210935857237812951240003223070118798476936098376299006614250483617454588152726103389289200902238536767062757085781693306114262112515679304179921420998575505398515611536906973161279994261184319742915891630463974668240848329709832740489964666428716784596944358692420399239593373198844218236506586507465469713284484890540767224159026475340318638433507371335344783632967631531721374496008957152217867653836251297692644703551385274271089858775590843954907579695289725828817008427147754240871381059329800708161662710908761348825010736137712395518425704275002225555872904627780145862301360393576138837508684108351917208086871760609047522315502,
  284006845977101834922785270534214173663778061291915931808345669044763558202562475876780832982124331828709907686915169036946450819432961107151441518689482894372755040908086068409335736059571174589074994571061662382500918662629743876330672064880735542270496974001134720042500361300,
  6874120144768230124169758005125840749868490315093918596382173966324527156216308367386302349620131608303098975852248616140075418592816491765297637003866477123832319922463424693727187403219697394349164229421333728355319038659174122843158964071970814196812,
  168550390389696202382530867309936563197479759488082738149447441744425952357764434864335021297328321640661800519892502016567052850448941740550842983643954700829095274703318419893387804715595674650135477827118584896,
  5336017372612103925053478251942762447858700834170806403610263144844579068901634860665347357475092312098162335980749618982377998851095128843757581753687031833542903136231078899617150054204502248920202402914602754431182965231662466377793940955583800894375760161540838214622264627450849984420005295016425234073408183452321808673397820408792542281879782377559848824546723467079334476586857589,
  35310800950967019551860676737555388488602703233362578597214111861928783573155263140997639020763563858137808390188188726287957381362274515653657618558036705597408244301096374363180006065443138976321111856920721271197140389836922439127971206831092931246700222516167406743432054151828658596005846750909119495257394377698425827536837879847898007709343917607827921701998,
  1546280348333417960923172111650820725999697684419327122844270895165387121543222334301098450871651360408204015287986263033626321077565806130508133265296065809650183265706318951779784599559070171852628582952809659478289580794246696176101635140936418953193700259744221854413564631696152618611234266602484740724611235925088,
  1586408503758837049940202691661715293385649099877851905171021027296252152960681936536236823022738714565889486296536299752334509266131307009258565166691667819065371221347927778854399859325142349806687113282591101322787053405353979848879282589428533031679210188572065905549790794394333695952151345095502939,
  61627948080847699469279451623380075401035878804040505210059268961175653400388529499849556903728570310372355177225767005309635622,
  8743528541298184675880298603094837095941539434591982524284021226492413685952270521009919977498293870806789745859859174798612043024646796972549041270373665453078496873031023303064828525700465208717256789280099792154545575841352792175018026593176650,
  52628228159263619595080635480266160897359045443800685105119534457385218776869930472392345245893552420059664628597384316931907672240891366604523580567766096176841771726920518529902410127291489298943036,
  129846498169762812861785897262332117918171148157397189338214920428943852442514616875705572203401609151848970074414432856848064224130372782459342679295467202190399115444163751134262,
  3374518872857229612690846232093392654832077267008083329146119441428,
  14153758069057072689377353226412905709206304225099734718227941233266805782,
  221811632131255919622
]
def atlas22Chunk_26 : List Nat := [
  3127748157012901215034194250867819437050815816641899040364563966665942116994797593170364972609562174696060095043909306108556519012720918280604167545944962403060579052031311283265433772838355966395351115432637628496091728858736192989673798105049507420423198540551008878169926496678941376643078275758176689163901499134274194409758958331009273473520877768012785861939390999958682789144678663753687844718315268638647300102143684711762528529654501168436079602541584050317189637571030320909537944405116563079343506169269886104806260448683981516990433147464004957922908069101497178894695585841905420884388954940531782870580686053412139153451422034122968249992908097550579794056596736866590311272370967684216419321193601372731554671288410056026530999619050553063432628275260226946237915466988,
  1191211050109142134623977951342736645454678977588928157140718763770530857035971077436848576089923519138419437225518847767522673700242873110871692980062253588129802780056829541352064768137275474158134948283713464747885815902133629770363973891562850684979756607627117742541948550103006294,
  218790915631309598196339428843150860795533238957660212713255445897921097898125815987001431602248602522191856787165627052094972682508644191817396170549364720315080019394435720657736613688605671294745709117705722703056922123546807267670383157840970,
  706951579737635106079759747861003008764829312834867861828177451301800777945203410063115944468254627409790522789958088402521973941024263007797310238548525056184902679189669182575290133331387407720403850849607084889293890,
  1272205685662300408246625508465151273626279385334798583400747576043638721055598023249052132901361944745260534186186696390043842652680052640201019951583109710946709544843779572384238451698149848908410834250406722131959517232229510029103396028392409633679985065205991368496241213845268289296609940423381805327562552729460757769289073673905244655695553934457166877296181509879871087731,
  2116090965638838258610547951188550384184267134529206081525807610325873208831644238957295552654341050193222437073493375201023551689694101006085157682609022609125747140487668642113477843490351118889140854841807780106861926700879484210330283645298559772221855318429101980262566290026697990068747192393715864193570938587718970354897100634117401373980103049507753781384302,
  1759748192566148962891728203689592504422793507163876908809761659953680843786540951818757882184093870211123462197889563653750545172363214073913824400826458885168,
  235747594619689102277371772475451471114033417023023593656935510727172465045225449561470249082449596396775308993428542455345330356945334854797727615205954241696986798166417307690629166511749052693897630098419028884139670389926814155327523200058427626235024974433851113040993325508441659861666478488194139,
  1355660695457784832363916885301243737826543234290849095962244428196030860858540855692993052596363299099294669069419242802301990,
  8743528541298184675880298603094837095941539434591982524284021226492413685952270521009919977498293870806789745859859174798612043024646796972549041270373665453078496873031023303064828525700465208812616847264867838836310461673929850032380474829048906,
  9580980482420041234329013658886790761652233825878449469884925895486299980157646422966557340975799775830643352728215569450668544019770279327401560535403323699287270429573732508241812300153194069120060,
  129846497595869799774821259211772941858774511228956105686884833785434052881518909674362502152743985500360636332432880687851364578768045876825696834280307652449074715409321885174838,
  3374518887771862194389665901242584304430995000371121866720470389780,
  70710118507832347645511460139842050669013494782719538375043004320312216598,
  222100020923019140102
]
def atlas22Chunk_27 : List Nat := [
  10667480639328942355996823667763748858487982456520743638563998528299190158525698193932469322041698188577549002612251604099784246077154988097181754204171859387481337644474559373945323949314567020341425380460163173839895779068377470423283794045805659213718253500762486913763371513937868987539189619583557673757460422177253941312050081494182052376940619604856682398922713062801959680327029877,
  1191211055374033459589275596650594283495060309163575012554738081760531562033807883292496165833948813150893186360288400762126655816357655723855639981239948720394480587930630716595827618431047884276099170792825133883182020171574486853285269617065795897030071395951186343888252671210050646,
  917675616651989115631350175078591513537905622376548597903326570591212359258744272886361426805443913909611027498457774424204720715154459569416453108120571513943973571899705256882379563135043341308107055930841891140030136578606971889021984625370687624268,
  14185567355341359093768207000199706610609419615997178877903508774357666110099875684060543000812002134373597644209132390061306070967633721002941388632868592777040970860383829990991322637251100283370203756155800221293326227139267943345473438890007881193181437635511885564816121181426683826086764976226369024971348735614767689198834646226932075969834128244348456000018286750488717289357656321808372316272931023726452374337770624,
  5336017372612103925053636937449432498973330454228213172300651848159734890742139664303128829761074517326085953750056797223902931452542938318474379828432013821614711651984686218450505427663980676195712246944520386909990684070866029694038401383044493724804702590839601357990272962276285384849035897225549998512984227864266746832808793735820707656293828861370181142225639260288370359210804341,
  3039423318396615759458054720335310367060816920444119726070028240460880150395113233921190050265035345211461674807781762332436520823464722843172509764914646663980415566723310772805484134750808723284065592662164346947170503156520003914298262899235323620194183750891131476981846723865218128754647879365785568575661774725808967052014842839013040335203523596073269697645,
  1759748184788448318352594266236196242878564458378020063376632229105092441083002930576635595371635557923849827164425691813643089056102239858857098126893391041584,
  419556661793815688694129451238643398087087803362827435180618482243326409543870883417450500163157104168616179179644910603316521390059536804128601183095854,
  1355660689466062204444707184942329542680950203189248095166500785556117089039211611170251697110426436965298087583010510644186150,
  4002554421308996751447174205160512115855737091932721108774551428799352719541103968620329690610220149816478628484056942180209203061791994631163460789560463255388212699211516278628698509941870432218157594020109788478922213453240395168127157724233,
  19621847941271984295746562903056710912376376608734686966069697485611155449354098708862072951872564360667339752814449658763542920088741424205820620675332695490983127295287623097184299014901783892021611581,
  648694235736829719577635601837180385790162345619091824657255658385200137627200270650201834153394167966658843214159104847062679893016576561714627784534387395289803292120001900921910,
  5686053077601368753523306038915664773626988082501751085399486483571785255203235606968362745024196568460722330070663952893043969905704,
  118178655157576956906796759442805770,
  1550071309466694867602119688
]
def atlas22Chunk_28 : List Nat := [
  177791898580204657209503366793104500916957466452112103090971911948710278295197758391757643756225330360852018148074722950500274635755938463751372611679071406061926782742336358936963379894584475459586833234916277234338606880256531496210857204974303580253444951071685913926212748303836484447121976913773362932937601450150520714132594453702112870901196275099936534726304614648522760327562006281919357474994016492851602612412516732079127935415641625720359093210253379897789593414603651489150371839975294940094361892092132783860195358379666733174742347564971900095016255419778792452209230632956760112906056816323664296655145182805929340388410605745462479647547588799393304466230598624955564360950798953333105618358733638452817401795486829829290880795104358863846885759622581480,
  1191211050109142134624044865059450046656923913749764845407214549498292093606736763443937333836871804250659323721571152702777504401231651379077285973606503653292682932194669946173542551616458792749170677291685084426394312027245923505082505369841710974528509203382935718571088873324041302,
  917675616651989115631350175078591513537905622396526243359467414910762148703480904085754658987590085267626220134532017722157285024028136276428164699653557720326068634336297745529636501523743869955766787574114088929135699224126852953862957661531045839948,
  62143137522460700916602629971702138115215904604544044274264682044529773040195965168007760469492557708757471686440801207565722934352267571002195530888827758772867481985190311051829166483599043569662109923844031545304173634,
  6988212867503535085434695370367631994093829797821134084621937166641337188793701017083098214267464872505513041747642452816775654141936831091277837718282156329754743332420336857779753764443600144406662523657074820478333001777791003220016176420317072093390124172461261907059576907763786564449483003909137287344176527361135962339268358510779435243305769236416335864751973885417132387443,
  637315044606514158064063160887891539196412144296923565134028491276285172607191617128747659611549653048782091069363721928593554715030403342679701547536180000883775502109452584852335138792047491094292318030147849241224769051098068714890736147901455456043552613838182666635804988551994134221020265394293443016264626575389410616014163973443907285711413897772276360301,
  1759748184788448318352495416169692018027506078509591127951063595252765691332191419028493102924168986858238134906968127585157099143795067314117470087216040512560,
  419556661793815688694141928252266941756859888643746391147764260555535899461042950258388517071525776370608977200428000856689549583091175658245923302036526,
  1355660689466062204444787815753079498213737810404017458435288637040651178005231479588386001025004121281852621409311176374881318,
  19369475580333830673198318525157531878596042549291497120644315618047787599110041406896447938312366336752464663327700683812,
  200761141918062679027587759762666615148734320023220009494910925441244661926184885786402925962375677625492271082276310171207757171099860260828099863215849674398361550939263961835074956710718680620212334838846,
  129846497595869799774821259211772941858774511228956105686884833785434052881518909674362502152743985500360636332432880687851364578768045876825696834280307652449074715409321906162742,
  28406694886074386120338621070876188257225176703405706294882836938949615322585042036156699067527307948430128177038633389998394606375976,
  14279767408557146523913596094856202,
  1548710677263354159054220296
]
def atlas22Chunk_29 : List Nat := [
  2605477232720753869655018677706426976493506266684964064262823359167939145302858863064577420215423097234621550367228938664488007074555294455701395795356678516465790297392142738137810395278411371590325263813637353815862639481992733729122656240404575046890311935930652083213056277436730740309247315858150423325940149705525757310737167447107241548488699578505115920960074665613951330421876,
  1191211050109142134624044865059450046656923913749764845407214549498315284118273316789352061481128728711422393021579187776001360994023500660346538460493702096412314504396961191912026100914531153080204077573439451480867171632653230992997971351967618587247538591591681375280914942224501846,
  917675612596064372953299251754543028038148246293070060824058169751409813622349338997957673196081503160033721132924454352646340137967812999523905523174105061445111944717182354545787275491388555765516913341934241851973136858837158571402643566172592688204,
  46611060749565504683382531339576684866783458089360367888505971424784956973209373418525453904019156148687462010871605967189785821157679121715341171928156997374652843337468101145149732425784202851477727082283338955826943042,
  8355030211473777196003735435549696170937459111019117887584801384539438935915720558047775434142222464262535515325853450399939208219953011966463005797946493362404944408555683702231494616966201,
  813535049965551016553618871882515027431518514386975914777947725569985014013212758242513310893842120713730463961563358644113835662363193823406221079440107141825689856477586652359430883597070368054167195649011388942405232435300830195194130812342869128728067056795263419283970364807614423852586537123324499389177249670160929944746703667424089082595613897819241594849259140208,
  1546280348333417960923172111650820725999697684419327121850262151133936540804523025474991003100020863310049579802644434032800055420218900145513818986830887217260960551259317610126470026799888703551242165351703587724975637981104968849271539209909181904020436193842866907577486938375387970823595657634913480372058593641568,
  24960795211003853151678084978787624214131736977242517866442040514912644737814222408657021027590493320661868050941781379394117869464698673954354037452533584079769850394388356978300968186444378884342285346219017161651054415960306076517444603069406899743375837132893064166266324968572566923906136,
  21142575507765750168266877327035722570916090072388332165095299312171130246051952161908376886104927890779461787588059920710667373067139445520615279440503126860482052733289176775643525599944903812954137747915737974556399209737247086797239369520358623859387141198,
  19369475580333830673198318525157531878596042549291497120644315618047787599110041406896447938312366336752464663327721671716,
  40185544583725023837690554241179808371562094131440539506887464477055389705385530325298236364209409732370655512218438631330131616669305856654277044800570941299698271367085016477209515765841828992014364988478,
  5902784726663352775574131993807530272452343110754985826527938728845590809869365714203312721823400937147058739458302370510564194260841343900867707562458252445780619443923809509514294,
  2776393104297543336681301776814289385745774535069199492681462279252557216834284318612462868770451225298003236906674681802396126247,
  509942876525580668441160832446751694497921756953809714032393589146224168449793064899970075
]
def atlas22Chunk_30 : List Nat := [
  2605477232720753869655018677706426976493506266684964064262823359167939145302858863064577420215423097234621550367228938664488007074555294455701395795356678516465790297392142738137810395278411371590325263813637353815862639481992733729122656240404575046890311936604598633697663678156755635713342805964530096949675025945425077076674888081978380608992002929193076187305440581540278423260276,
  1191211050109142134624044865059450046656923913749764845407214549498292093606736763443937333836871804250659323721571152702777504401231651379077285973606503653292682932194669946173542551616458792749170677291700868674982906499821933877651195886375678377962024534072299492554316197553769558,
  917675612596064372953299251754543028038148246293070060824058169751409813622349338997957673196081503160033721132924454352646340137967812999544413437605122496225211447223236497550889947726121006027243261197523463575482227674905276574459770234826739700812,
  3883277823626921276719980091418210919296589254979060219689739981472978009444910690808715193338867658516692910026155497809529156932936204334278989243749577063806114983365077749819674578142178226615314774814056778962195522,
  621194179706753222860046923957632414342736245388390977619582051688569458318390084982986535600495284030226788690528771625568253273686514400584080236082271254052559629218286164210751054361685606181400232345714513309762696545218405240102558804617491574877370633267227321700087425622747501215710745322118565578934349620191366768818226984133361670915116265858361926302758660623848562,
  739907232385774821812317309346145966375722205813395379280373236207476106505604377252180680780071760605873329937019532727235402229713569302133706815800008012939592910083150071678382432745012826808704049557625464529770986678067905314154419049583848085308969438338141643232134065205483750185063493715295631743142248680135896320730294494157705548003434168842510481145525701744,
  1546280348333417960923264079972284105495749436709527001654361867020372198926585529150000423980359031330031651673980445213903677568194057229831335397153122491779991692087588630782033409180528363106056564745057502077318247270048284090332568356178164608011117033365056536834362655891034152663129417534208023813543707020384,
  4996301272316975291821674597358769027020630868985770965387561828678112425900907267300770274286323285241730309606530400561808317907954957738744385637508489121772088263160391903516009342114189992387304026701614921629722078770075680203839258269768054930309008018662309634106499027939768847959128,
  3849010509625904555649034558795810038977441759754854990756139515713892865654893202089993065117006738361140071116696920338663806429418673941377512766653828027552768128859268466495266737033466088593567700894265207794650530200299277459827402883846743249467364430,
  52163819225146674679834160503006591763180695879665938805390465251860085251810042276923353737216472601596999789727235856982587827976201693033032951047303051760820839427507791679927293826349615860986537645842039631023880892010426649087595592,
  80336792197872602455260574187945026277459936012463896147631002052701117774616728060761024146868280738105566083229721694546009841707636705762655652641624207390491542896132556144389810038710811554170047319102,
  248995544078000545010253196488764069561498935826472120913834943872042446409602579846170,
  100030103599587446461312549882313334388913603288653253835812737526610010167461404556346711896668288872403783117499051707293377615309912600658054188,
  91427485574853547664401191869511920936045089806,
  1905347411752253908318569892873,
  25935576067
]
def atlas22Chunk_31 : List Nat := [
  621194179706753222860120811668391397569017770493893554934842028673707378416105600109222441651052157083303429390077571992751086532667155647472755497837440788468196016268884555721947158182037607323810486931414388458941909958476436987290904086903260755912016913159703993935868256059042804973320557878533145239691276553117989892329546901932823531048115319916246225781449315173010546,
  4996301272316975291822169873698311568493322599136293690150861613819679419193664742864650869357388188702389303085879597178827373058366400632238687007965062842232762959455954292323134229840410281248021532457127466378302602888520783019158506787562518889123676068160221746859783118014665656915032,
  917675612596064372953299251754543028038148246293070060824058169751555813292003650739035577767079653550293773232530886093685609508064371408687504476801243179759576142930478468214374399934366149408201775499044790400589047346597294023006045386549990806604,
  37080013638925281492233352425877730863924519355670428262334315815949825879245747099742447667391064574509884759912109128852446690060247126586450183366196269669439316056571175931042376885677299762635856177951043568499971138,
  621194182452295121214172611555249645325331731120507120801146277386779854952597057865850977249585080743899484640054651626364198611705086636153446650485371020369155894040714043296751942472241681487429031933994906702712999304470284105923516321440457715651439433356347170771320473161840348929997892466706901826379432759258189058899757437854334045668430683599343329233076808811809906,
  5474494547667518994892251897783760966487384560585039251324756453527732233435206099946649238936291647449331547546821706424294729554884364004996798299416964961130133757132155728806888820686929838257673516407032309071597596119238316038432919937203540429015648056180623178549705536928938404126232951243461765564192334445900089481050081045492670330059184140583871961586217276528,
  49780310745796947841169299006414090284886006861901795042791179967718515374960470532537095516421115968447078882266479325442836435547966834173794597815425964106902491154572232531114249643504050812896984545741926965826992144657881140290489601668710136665684485609868385871782121986379603071493186530869772814105768057951,
  1607964243454613457954847996020323370451247259937882453179231921937636304875196602205068528383608028456604775415897273883503426358613976466381799702094296297805942542868987812654711378317616603436316305825694562004539810606637228489897963081079385846669177721120697228180838130809016745327487684886107227,
  1355660689466062204444707184942329542680950203189248095166500785556117089039211611170251697110426436965298087583010510665174054,
  4819928992732421858590875071914738535005764425331769994063824857096541207596131244338578963114604328923944415335224010227808047966260118200477267257017847973608804924297044221798037117186891708596622069234870077591084545548921903159726574664,
  200761141918062679027587759762666615148734320023220009494910925441244661926184885786402925962375677625492271082276310171207757171099859739523735645505594830055312455537367833010977216333641807542596560507966,
  30957817458121728843408033433349065948448280721981039804009285687863261546424482025317883445293281128489985432152067932578835598111944287960056805004210405604923739308518452,
  4547339944141028940608582214490344845541259405087149495259894109958135300883764583976551700669446324946176805700208444157470263435284925437442001964,
  13757806173244547943103495,
  1903489292103062990323659590665
]
def atlas22Chunk_32 : List Nat := [
  621194182452295121214172611555249645325331731120507120801146277405556400207606975058902024106338286281592530589711255317259423728467949158686411247770506059739978216374667697821559235892986955260557219320127835138144792647479385038363866527579671948562391471944982778950695155705447511399303455510878394147559161553919812804668237085155696461705593003019305634551750346422637682,
  12167436739143187418605598823175126373235039966889238853217765229861619499474497533253502500531339535913883008039145841277089339449112305306223564247075111714451874426645230189625438520331334955865977572759787482355956275146591320635101550088420185464513033231877207582353213504955718572473332566220186151992378852579479654907686015563153739069490301328711428200290634835430170567429893785313941794771775392175510287114849484463149900491931893650962800792072716180973639757311923374946392345917282912831155823742657203863464158178855438177757052240018804018241600689355444785892527,
  5040782811109006444311456825812598295776314861854821428456239465179356153221595584071938901805216388373083634666616237000060179959868517897543312646569879302621500269156431853998838998719390100021426635989284560189556933214070497003049506519120853058636,
  62143137522460700916602629971702138115215904604544044274264682044529773040195965168007760469492557708757471686440801207565722934352267571002195530888827758772867481985190311051829166483599043569662109923844031545283185730,
  2284283742922356386639702598253530776949688336012200803510765569467377168343997292775189511012178420143191406891414549204017286015472047157655678483476071404070817265262405465042721883241337914,
  129846497595869799774813537565761122090160216835849774967498572682769001379493525091941768546433671579370434232755159320883869163332811100465935876189947165017655073855998632397878,
  6485569878801043193423220924661316522605964315338109642455868068613989943052898119140133380070932984431317056111681688786515047560547834607599829655579100160318180816730013122068792939300318872373660237706607380527536180556495566444392684028045894605198947460149227061777567073395585259678110186994292817507742895829086637154,
  41894127598175780114365319650120939939628225803654744117243805274287205565567085346579059886832188980597871310847916944490319298128760184480734889874215683300215067391151286575453260001892444827467405959294400967618425786359782644903462603041546556163320571254951678409026197694194107603954241113178,
  10323523197151245198013460930397251628663949340167598886531847059796780648948488702715131840629553227960539582618349994679471593625687879127098082707495212690816464951802092247266314860840050437143079782998957988269035676629619294258500848348309378349356109,
  260602861624255386798779575538042448490401940237700673020837761213788212187463441909959264634911496172864509928266413459686421693767087406224202851028631070270378873385998871856654420428635917280812201918138202747504742334555777641507832904,
  220738787881312036718317759865661227520619678850571387270868077870294042876998140097257373299547950187548371575054129842864272371396832014923710610250350421449660698582453196186931478873805136258020512107582,
  170050976587344456940479239809740003710589330889618871168092170447723053119546183787054346964713536173483011262940589705916283828503271527030720968560790114593050003442240564,
  100030103599587446461312549882313334388913603288653253835812737526610010167461404556346711896668288872403783117499051707293377615309912600679042092,
  858954526773504422715169022948920975696071693,
  1907820418638456913414577982473,
  16792578
]
def atlas22Chunk_33 : List Nat := [
  37226665954426347799207501213673997228931739568253224865782388598118552922417112581031499936795200729129717137752358891360475464634374979851290416078065254648707789291356382450328025737673377985273314595156163252540749252066617586158456642006880167434625342869899915673094388566821760344941371322461510011403323779857958268753246414612603889003424658623356461917865529525793901682,
  787266310985832480959648233906674380498480697160739555396410844884601387619940571651522116458520554321032184903220227610144917528381505115860466347604139990523163526177952134981061392109056837948135213317680998170359203826751605066956252712886014597833951155385994965547678272427866290416927305577209328664852980014727205222734410830603305397806157625882082842520125535983621763602298119989620878471550054088634618127514742995613420228023481430341948855904617122545546711286321168955749866971772770581037429672655789970779461347901814528820811041532544356976488055967136920695510191,
  917675612596064372953299251754543028038148246293070060824058169751409813622349338997957673196081503160033721132924454352646340137967812999523905523174105061445111944717182354545787275491388555765516913341934241851973136858837158571402643566172571700300,
  249555140060759442325213439158950092698154488323357331427765969879129285904733081439184597721730325697897841906319219200587798451010285226181308507198277328397951184570902770367179365649111562796852551794773755206847246610106050006988864775371402272632989572585510795527087852475160786514584072789373685477055772567505268603419687633364203984261322212022145050033203081054155424898766214864397155284364765786709158230419791624172526898308,
  97616941111579889168754952966302181935109528526509722994236042135381624614198730479311038458085917214487178399472681168438688876255260207096164591053495197275654505887829600342643799763991405758942178210074527806724723872775186291284375128547737860128345331764198259979632169127182303115523396255952996306107169112428836231915741470289354668333469991463560059444890462208802490438126708,
  129846497595869799774825120660459787654277602306569550890320634109363313243804502935729462585676390073218320139615488714909135625139922130971255378462047580871440433075081590082614,
  35625169255973123876574949340002221270850700764382027469265514251964321988330073086241041954498179964749176884156187255635642566062171069953060930761088288461995107051118979230799735601807491617702531506325648229075163101274912798955828870215123158348990941607487919201532949401901600741603895099409294385535048080578647690338,
  20956006411684178734389647986757704979052360337695138622816050276514637325431693722890191245951883723043347717999225040895132471418424364156033375802949371812129482816163268001164044739341620781970593617437583453930555949781411451743543408750802228178249761976015371353251249063397548985517141415002,
  1355660689466062204444747500347720297728564503182764155116932274144046559754068753322956155756378260363002139851246716967867430,
  218790916598317412288510840812467110878142293572344385140476078715544921672909208728583113561228784553869676933385160301592339148409034311109373766479407590020334081557009684721655813690446136864156883157486083155988841766313625047821842297807946,
  19621847941271984295748572825511046572571740372831206850244311188191238642613279527021605371944068750002710705824098527818511252389040483563579925091218329343199348991706064401984681247532835633897043005,
  1391807329421959587446578640589662442349025067692604998088998003260760517151840783789896398182844509141233630807733109336594270233620429477979959196352127682957742560732271668,
  4547339944141028940608582214490344845541259405087149495259894109958135300883764583976551700669446324946176805700208444157470263435284925437462989868,
  122662268028479229729286246801222484434793485,
  1907824649878825564616672695305,
  88034009721860
]
def atlas22Chunk_34 : List Nat := [
  148104233671844773974443039475456031169273175389944530267190637089562080927143006365633489110476109785047746845362447282995017231556799857197154311630653842100916431743042049985734122338020897032771608024739840732410111460724658398318914829877817221944197455320545563166390442042727120933382669195511581291317956318664601286716115497431297619328174509687533983833809489008,
  4996301272316975291821889217228645682977141854417151739077471389329404078213522953369856423599563398390419158575020679741426982800330625923499913544203751862148249596534050982868549353319985993858974170583848799859904767391587573023672389581444518573223709419338881542993070165718602648390744,
  861183138118576977876616665802501827239444102525043961708924477948260611351981519409947668458572872902516266015526329825940408556884898628866568166424419278908218878312185802899044568441118436486552304543070297131218497720709726703679349258113504108669185041050469182885233707130645385349868162387781758140994319814696727895826972328785865819309271068345186527308515986600973393378498037867174513647405906685516838267301224093743137424636161837873056018599629148728793094321203004574657867407213484970130585,
  706951576613064340437774658789084863002828990657181789410146546930150654213399633343966723124910049303932276860022362522212976824568096291324653135911054529769981134697041221840728294275812633798088757520394764513446978,
  25697377030890439254618730739828940980074023723975648117140329402317680260762617189947337162295578845182225512923011094300428478938108434348007497811611251565835921733029706827087207695271005334587,
  129846498169762812861785897462617908170828479755917975446734026122935612061236471359518255835094800948680294756006094206138874685960346539862186731831548141470676066931113384236086,
  427609613275830520868879883263587624014353445119799596144966077037202718538256796460037058299713848096607143412133526119674246416311458784138205955677455120296832094739634039181686009316859114169829527281957984748494881710709001212405681557990354126965610702297934664367225326337965905267048772073826737343068322586910231891042,
  100030103157476350949786191997795967224294832385083054557344269090087873208860639479251312354131849943967394863908447490028427903739598882285292588,
  31233431614099450687931518941571634920018154561628716858893799924856750947213324306145011381037405000223570164754221327362451763645480,
  77060388404451157637403558009985748290248624345222623340592462988713088725836282811298247487184474773987210038306,
  706951579737635106079759746770442950311394780642870460472766660782149256459422532061078474644130059305938762666200845771562708140217279455260930996538639286128201680214484078281329490299814197534950693327630494261578818,
  36873998154580347066805393401249397292937842766966467877542613220781810830175763146588151269857536577754354381713613411821360586027503571573604306460687480495336852530,
  19072926117070500701267214213890487351717582469991659094494359479872770533958866869621699616409089195782717669009118325816489184827904710624137034953051182,
  72723232192788441807277545953954826,
  1905344538559886152864779734025,
  222424456095389045766
]
def atlas22Chunk_35 : List Nat := [
  26108447502426519687901095415237168361071928632701856037958499797151808426645145635816618214577845879934596195313619511046119073865607948042260132653098111306382772087131851300088081056403161152113150876805706893430589501586236371963406051883651716713420688758984041100146416929371709149815059699743604476762465248009337856623948546568328284079334151823411840189551876265072,
  184682256514071143458155297169195871495833748471673101323077109094738512411792988020022961197274121754557067330057767656670709753657144844678529208373705369777205775183151450340449793651367345569502459056977078006927279453416585438987156677691793655007985675308395398961122938710536539549025368,
  917675612596064372953190099169974255368224935340233475761311851176468967615334858851579484331436286915483495774494029130783448843418953127015928656476049090046862115817328388987818855687461438857535539764078323059486366146066266620842675002848464342092,
  706951576613064340437837723155170163684981445928200687846456898810115162775206793111751260357352552457910413473071500043491158487440014981427337507028284091771445806669321036079840711978336661641660296160164528844198978,
  1056028871061026142885706211968039359027898074098402042669766141719545027700690060054983131409377450664468396654634864983244934145209843308611008512197989740748897347380830511674520084415163375091126489238384237466749200007212613279849487266280198570831020739763076358012362649087747384892125647391413080721250241777366749196696267186032237169936724989564582596651829053210613924355244785674530840001907834,
  30957817458121728843409772422109511166367773688469706249971641362952822162392869323823838085372052281467122301811215344489293816922010086528623311594438108081654807490876468,
  2532588923740829441599809176302587613241412516382660980314243165235378050480537051984532280374235025195786446637234575997189967430642616513825899221186527249640480911126278654258968588914902931240038819608694994858304601282752750743682384312474869288400591843886752892730864331012977507475822143637977722922407004444827211625870944005221,
  1191211055374033459589275596650480396074005905355780832045153560422438560071268564367597552658326016464595837516641960936457630094841092705068939077565067908486947795993257175139320947243143461418703990343769447855472252357481802694033954139466387753360540596501153863786459254600240214,
  88678389022523916982289717727659856066788797180441232753000595968601858586638831533573915319664430330363500571718606553260208994366663012708974585225990145167241753012640404932767935459493615429040062681398602723386919761162892747541723427288458006462648628438651984,
  77060388404451157637408395227785458455431463527649131953716665413448374496391615240307630648489334597285560077346,
  1413299794556562588957710210233728888255344486341854009162484808994780064440405503095325340664321794441546436352237068939919246937360775013119116702911306140220513677811722817448568619278297033855909923091540794591431746,
  7380918883072968859652627160263143387580221761367844136308245838249853669472942358367065356265186534639749617449661202322353156319190498689406207538783706178469760050,
  1125302967830081244308357816887196790537066644347654221612817584632979189077046640669034601614942319332222489744262725326291138926287533953029999387693,
  858954526773504422727711628327422753366889485,
  1910605783726849019033101011977,
  88111352708100
]
def atlas22Chunk_36 : List Nat := [
  10952723683028099595305164206320320741422268085309748355763286993821035309495728696088978583699287427280764921991659027606412893282899362731611873002245189504979478767636017338862877849621727580330458068360409581633247734010308467039465742976481771324157512553483701299051457335986176582208916937319554724901076904349781270287478335163881642739787361877494231750774744412643195166191410000143498649457930930801106115106385589156627540590338374328771361438615778039347455419489754428660534788325052052162314381114255605682863896174105167620746787269471764401722960949749792818794808880688797589866270574201695323290327421356758714026063959506055514753392440480829317169410202070626368436372759978816489947994667304293259257410083890164542737632,
  4996301294399530035689136992133833905165968732728121628463374478288300378601364287003156401758180270735401666921544959268399811764326883055680082420189214591622279651557720338959322876748187042794050755599731604135292488541951530014504032402966180679896292900448383146987951781597461065239640,
  917675616651989115631350175078591513537905622396526243359467414857733331500654876952586172445391617515039643260665150509924782266099844859920676784575573494165576753154387089622785318847177171174265652448418518847183489181956998496580425595787535209548,
  706951579737635106079759747860949979947626486807734693341635252834048191368329543195903711965496699118374015302043010418295813449143081097141403387365848489486121178054543487005208181121345237865946568317541341378663490,
  9580980440074211081907881317419960110559962780819067837449899787200782228800184804272231188824036057560600164445584260122642625283846289779440645349616219515113765398122573933067278297878875932199996,
  63401610154233300671303423417479184221800879856691036377775576636201548456889910562992666932856507406835397237870106353840907764006641467299855909774986207769885294488579523637,
  55710620804517615075081821572510210230227827320052908777702092602323619695533212642773999636736576884456008282053198145378822457691306498656169477349523788153823469603666479906781933705880979402031673604940116143134858009739547811571532197175729928348190394946884476038055711161186224638901835845176172896423747305688034576923058441317,
  581646020561104557921921891783302199475948763054000918608347061058968214827867611053205141994200933522170250533628708508024191259885862923936806118631470989715868553784300122290746896975302068820572552767030177027710905560727359961146469227272806865170552242940998362558257288840277,
  88678389022523916983382631965266595907819980321659128302927687137988805508508209634410130767638725584246652341981278142097506343068249149115385528620000660615861560668198143507637707973430533451946099135406148280769454235973156755426975201465945916388442416749743184,
  2371352336086561649621623442999194696477202256818137483966469461697440312910262011014664461914170000576841490215062404790548661911473051518001047375981989895869960730316926132252070421100821898503687848005302626135492739698070574613468828744,
  19621848027996244447905820003667269445567609528293792914279104581280852901251046443317292906696727435670685076520769312234430203842801073350822777817606497445378911445436635969118619256066202855463828541,
  2284283742922356386639574283531086815578557215964223828406754663655401839619134707839695410513583642064011541716279502292767829336064040521888158987515050756320349391229592078489771959467922490,
  14693247814380579069944385185317740573190251857694614137527141371633199184568544105346270088543186567435104061197101214756,
  2547600506905578988012300748666315540790887190589417800446549542353405733545177655578375195
]
def atlas22Chunk_37 : List Nat := [
  35310800950967019551859626644958503525083822104917652670667319546141679370354947548903154315851406463882893146673205986487407556772352767186727494788708958169622433538551087194200326704039327800186923381795051473119510083802320135534910891184768808028834987130433283169809775547261050191256831025998615635663860332879720001479035564284297571338108653208520171195502,
  20956006411684178734388401785540664237713175372783449830871298067705193859495626572338524037998423742727947922616308710449209845865606200341912642249932333357420378599691093719466099298820603452274114376358890555399956823230771359253150263982709834105902407016402961524504756262328024572450605894746,
  34381680679964693116071707765558387936424307727650365188951114047526584952795403345920252523817387653643992222443917248131522931177239368190909293042681055793004138654010694806563767654488528734892743207380833415692896984219197444928209146256176925660236,
  706951576613064340437816699428787705493119839141112391887575558886664770262248118763691481543622999780517017656367700352689208230968332795142143763048295277024237912072681126602496862785267703079538174495359257848843330,
  9580980440074211081908166242042680135393632652313890055510097658756018365025461118908586793337717634602191216670392580431287831157386437271673460086910811898200177495909086725760423450766547681025084,
  4012660233291934592449305468802817940169402576784016324918719933153584992391023584763514272431464391555133766158127675658037367238300938866380208963115340034402582956517280689888978735804349826550138142028926588669572683892463987449392173854973627844917874351606141648171985544650302118608838606096859253295855125673465112139800734563261042789448285290,
  55710621050746328412872272316806468681794122857840424193620412957197222810221425521643354769584635309255202269871870573721173249793058458628942760386356262499557134130574490463779753142896594089782897530422800872651538017494443283240634982645942827418164951781668295018885685003224746746309241052084099910575683015879836790241681988709,
  26149750241313602362626201870751107870680727760267823180589186287137949623221177825943939532042846739074682361079992409972317403756500132741122369604048559638107078046927006367526034254466695202911879006548539365916919114811076858817201028965992421449871586130240894474617635455573077,
  31233431614099450687931518941571634920018154561628716858893799924856750947213324306145011381037405000223570164754221327362451742657576,
  286535328718230541904340078602376883211766978593250972398429300979979489447157380605379825820248472169823408750282312423091944338031525333583324718272206451828482928110107396007397319692886988960558488190642240812151228549434658112032425032,
  892003607961275772837524764183434581988721984513176463571113575617612384890483599568007747176924942209370203873205961465593319489466757046009653701175233815401492479538621189364719034283184146032846591037,
  2284283742922356386639574283531086815578557215964223828406754663655401839619134707839695410513583642064011541716279502292767829336064040521888158987515050756320349391229601233121749220588522554,
  323214695326343108283198697807735767077259522635414230889482805929592224829713673916119858394294665045010318129885105188,
  122662268028479229734577954314322301012972557
]
def atlas22Chunk_38 : List Nat := [
  193961870662105325764414020559690879321739449438702203270129422663431872985266253449110989039731342022502788165168068301336844283379038507842575949528936528076498007208556437617766648230024454428343104245943801078998917303836022600954668636358122335486405989541956169714118516605705077056431579853429886953581984109655702536603627703387093240087004049342541787565166,
  25527857976174282964491254008960139970587087541885077602359958951057745348952931982035290660336882355993079786593950952158521878797102177146989533769404219430843354346221262658553343344826499806798062399495602796911587289694215136968648506105176343756723683683063089650826137962056577999535348918015898955133403162679040641196067928109559321963620888479623598072211233588496936509109317541079130469180873280171746072640803672067705806438562572363794482164229072266940427730215988548700637570045124304892332459484407249940194907712954229760549736894908940034935101032868124269354390152369,
  189454811900580521345517703987309798631170862564486439598496404221009727542431439642426430425581461461679189848908203771497195135143311276907057501751703239219394591760680135647075078948510240643538227699025926157547951583820190726098205841098638871342036658229818260070317394484871088578650360040609009831880333905330836044515361863696939621751835160343572104519956635514185548490500475552775654050859592878156014054595331155229294881659755990526635788486605076696786805571973978029036967752471526963997355317449883,
  706951576613064340437774658789084863002828990641791570895572923265991873776025345553650191254810028010528438293514258305405562227096338899924950640813650645240986495680941986653596762202391097192734666146454617311939650,
  9580980482420041234329013673665824756926681380265264803745267212757693683483111330270866691013712873441055868158998912597327928744011097080110118454240452957494233372828761133699185692991418125155388,
  4012660233291934592449305468802100655614120460691975325089946884252387888545415361775545942691099187515126653175450162383684695276352349655125130332368989516724723016851060385578500061289972233276854574247829529570696016837130244711629080912052800249965893289409223371550868209337141492598398630235812778632570869690372994465303317325773027392513641578,
  294963227534883518179914391970044270306706843209385617054530560332108692908893962484801332887117098349967900264113042498174726893562766301593672300585438579152629574706,
  4996301272316975291822186382902409558032270991435429085950587337044076177576014378514260665086361727020513285091504835917939080074135705489929832208764904114457609066336063555303878946639320653397766485272524987531119191197145511846438167049158656051680092812079238559211230205218241276963928,
  19229097173035933564273697492758477749454167509081866233521783655325040096757692637584345778894503494488894736310927784084349606267685168077236604992246934960291721713102996068598885307805023163773691160566950985563754730680746416750152795014668936140738810958,
  286535328718230541903985522464367567721787762759703508327094100155196055269752467214626125605419233110140559968578760236070973283100115786257706492902221258778044152252852556376169818220495189187052143003999490905655094829816529429398049864,
  19621847941271984295747405774257298544493373122862300952531294148373868291448674990360087384521002602162137123106557019935606641214201236159580604504735832500877246511362829240732855726816129097380361277,
  2284283742922356386639574283531086815578557215964223828406754663655401839619134707839695410513583642064011541716279502292767829336064040521792798929530282709638584513161819837320012285159148602,
  323214695326343108283231805620804751830615733429123792236375410809035838660708583588824591674071730176902498681394056228,
  5526985536331613944224630630546248290998656945094128804503199791639058824621325630489,
  88180114148356
]
def atlas22Chunk_39 : List Nat := [
  8418751026876689834570414175006817816313265788080308848447949769941094919578606485372593700819509413862518524688141769173367633410330407736326473353726232029986653534564258198071570829947191608342363312245195260354372435565956833874440453031091931418431268469728566177017788373197798549058640558851964740063881310353160179810274850110630458211835366464441452,
  20956006411684178734388401785540664237713175372783449830871298067705193859495626572338524037998423742727946787018627972954355107761467350694754361099130073160823632961958728613092544101161399520674119907627828329831313658288498483703305961919679488348337404065396856103584023678916486820764695137370,
  189454811900580521345517703987309798631170862564486439598496404221009727542431439642426430425581461461679189848908203771497195135143311276907057501751703239219394591760680135647075078948510240643538227699025926157547951583820190726098205841098638871342036658229818260070317394484871088578650360040609009831880333905330836044515361863696939621751835160343572104519956635514185548490500475552775654050859592878156014054595331155229294881659755990526635788486605076696786805560872606189305030631597477143590252491691163,
  1021741657002800336552122579005031060966500001210777622730792616507938035221778217644975007801050848983703924003382759188098306443604011392476037784353317052920787022034009345183156512824472178719938340659018177105591927789158759072633883615492626642322342312303328807207651188334442838547865999863662769885116253620089523171783078323699247233732998008264905429746825710579397283582262923693466389396049048448504956924967178450857274316330117,
  9580980440074211081908451166665177151883185586489317878968418071079297926693901221076148466796423996320268290690287609384490726714601153117857298275063990222975953457000360362822652109228250778045500,
  2007186657637760599749187034370221225772873486962101896508295012613463160517389064383996247779945873109917227628978569978844134200599681752578914140510232967119138361423773094252505153448652127430125601178045711988879573167812432277934072742580937225475805945475490557345012934524800750683527806052922788136519617479693247995254572919339509332708428906,
  7380918883072968859652627171648369416097689538376221340764563308320448037700694288025694512944688325739947943248921316442053779114340682821663027619449996051379915826,
  227130430054660194986442705357304378491112675445529364736065869367215214753816006154533401033458916965314956819965730026624706580413075038265883139055301257975419805239056426642508874621925150256301291959237946026294300952028597495867094022058533078290613511175790555402901141469190525229730904,
  1879399654596739835808300976941981295887453886446513198985809142090045692175840594656868602655400298941759217714505062190834550569863005769324369406026125935488137208404549169644842934066761208632776903325050475946531275136609229874591818388804989364943949,
  218790915631309598196326415786824040715965031724388160713151228241349814139101037176955249243897792022684659671868181420670944358286706532689616747255723731247322674753949560129351121905309171651979257866045871762260841186254420238700217848826954,
  8757013372252714941228313446027404268778544236587533907779014048971859255773298272801430336184523806,
  12547547378364472292448944003376587595537260383164622311421949794367535881760208930716528921826433309363177780591642769183261462083358746516842544054496556762461634836816141308081780320584619066,
  157819675452315970841411871945291005852742842769861232392315378593760203680006269503557548209636187984170240077794339,
  5736675377995022698294114672001174520303872523591658326709288045663549432114165783699711677468
]
def atlas22Chunk_40 : List Nat := [
  1518994039399483582709347573474973727594943104241031892958505623301085527755428293097160330298084111891406732608643581449965011573415567968235513034885164418511379983425754373637762437089567532675866333910783567026205550541414537852310874388253393945202625028870808112351892164029692919473841887020345543823794742779689719694211933170279086426876575430050738246958623046229363533741485204496817044366101513475345850478571366423184777712656986022018141030197797044986786662570382799040743745384893555937206131537767946979684193477080398106791737728074806699054406508769635559108424179396606450188999735351748613750486886865427910391591380701247211214700748943561969520028533848299798090417581805864143166870958370007,
  20956006411684178734388401785540664237713175372327241056370085194886996006398819526038272991214468964364135823183676010514866834861908589581633988497359784962315246199796148118987873555547917278713555786972435341777522061674100444031470763426229535700471937043919775088470647303947125628113185147994,
  230661896947052567403119735037043015708877111399873706576071065148786684218818304200168919676928575290850100699500708192447470763982253138093684546968489970262218534419169506239109698932656665701050403003425013522018149864562587179307370284182998449395280663630,
  706951576613064340437816699428787705493119839141112391887575558886664770262248118763691481543622999780513244730974243181952632978705842367565063530458786769993208293299451208507158352858076635991486920246224316488748098,
  192250286807506914760320714578458870436121870877996355644955507701709959980007800667343007917684589714080998424399524677815719365745168685632052581436993802166380858611550006970715640537440138508624093111571844070605494020989048011060494793039023340977974015864131249341455961300408015435569186862892629552987332637198679393105165280944072029113383668784762561678484164251992716406109609075056390879317114,
  30957817458121728843408851781001040376252556397097003672199379943117090122617181545559335574831101004485987019621076114478240250810854917761309159513134275807703048608812084,
  792849215230854324124784517124244084864329777727095581563682417720604051807070358454183207807824728074407519553038633576230757429866925491123962868705777460757037513712691,
  23849035062188232171487352857881600229851522308521588862945706100363610871405440480453398458053804874964964844456231438964988594236130753578,
  31233431614099450687931518941571634920018154561628716858893799924856750947213324306145011381037405000223570164743294654276145898345512,
  218790915631309598196327138734402559858675845450866365795204449967737763012007867562268730273421999898768702606050609069260718672714553313509851633871555574217639951114515903672745223965214379023701049859354263295406495605378859412524882991254602,
  4380375935650770181689784126375749596043838348942674551493723324649238172408793647155425316014394398,
  2284283742922356386639574283531086815578557215964223828406754663655401839619134707839695410513583642064011541716279502292767829336064040521888158987515050756320349391229601233121749220609510458,
  423291930127300747472724824928205098561047287873166453882552464560921060536018227286618180103801890281672815957026,
  187243490457300065621767339862044907532628917365775
]
def atlas22Chunk_41 : List Nat := [
  2007186648766436266661209324693033040892022546865840278693856553915090679898928951368205417369457526671215484274566688904781496183174318578058770260627718849353820535969868148740056763092480977253101774050170212838121306849812836766448895031109605573193922804809879235850101059399340164230109464466449310128581625747307051811131108009341663141274061930,
  115111130185395069469954251988385673268375114465432536741781754107501921824191648429252636299984762489172639409606904530877763947774146080851968207465972987366462454311749064148467335584000885481562084054149719370096917131960707495989591372095441667643271016563683022357594140008389796721342917119066,
  1410496407887602605561466516374869557858872186131384020309237876266497535877842111223371145346545006453520939577870678565711459540577807642877713648632142598757112077557453846230340086238234649392665424584950329105401924084449699729446027373566548829523088818103607620076590814613964057851602050751427030078161447785132144316405635180141137542173760383437257313805420541372901576862976653233783924536251811089199846967152683672896633709387463652389501215320229572819141681865014094944174601994893827941481687692589366484405406,
  16287647708749690417788856533682494939613875587821411746011455088318828942974077291104670485163935217664206900774310881043020038320618089180342377068168680757642997359384600113931398050297962046587913836927309720980427051633732,
  2284283742922356386639702598253530776949688336012200803510765569467058215538381600903691376831419605794703941578742710524132544087452032895250755867505569781223025901984716090996848204022400058,
  813535049965551016273976664126097503199688885171631730249795642506114792527828978828445919379538769800340599740640814492257320136241474036061539269267562407681478084419140382050899055300948903483049190568075700230961633746718813841472198524849388852480635678061213547236861867214417754917340500815295764805159720096724932237106787018771671222308531468745432777807168519280,
  13812307677549893724475086375116854054865199487685632255794104662242745761962509536082181629692888449408309731217407179650404260228382793623246946340235090614420799552154761335949120620386493624851159504465784840589085380171081633800382435620502717182418777686850406127509098691388993886195803474332072220899169374,
  419556661793815688694129451238643398087087803362827435180618482243326409543870883417450500163176625524719167394683556110658410621552931809037975826877486,
  1355660689466062204444787815753079498213737810404017458435288637040651178005231479588386001025004121281852621409311176395869222,
  25470614856028649746012689520933670075140547906559445046953767100506207689072591855301899980276100340146182532406898846462246072279138785401547414629687989508654302306700213827350074647146879189179658175684263902048212614172885687870535,
  82299995671216760072829172464658333290865712431446822429530984434409089204988770233741840848220026301499623030409528907504771310924974006626738959697969947430982625140998418228909773488893528619528870756449343,
  170050976587344456940268820320481102711480334606838924982302711037291481071135529816491242449965158293686805243125433642355625756894810600363594040421434584927382619866768436,
  362486662478765257904617264314239603976583408293967237549481315921083413,
  118178655157584487251867103727193098,
  1551280973516518745022929928
]
def atlas22Chunk_42 : List Nat := [
  2007186648766436266661209324693033040892022546865840278693856336425465052022613437481092791804906395548351448876087828607945059319055915647523277970589615402424353393288986762524946624582715219286622151559814226023268386128669026739009583661963048461961696687375622658591383239745152383294803615821453453015940069288052389903869031371467362511397850218,
  20956006411684178734390894389932323004977816950847753169774519470290336666641664805656176599949170709427186263490317137965797632459306886610862374514539288236166684112792932951726066148472668496038225424711509408520174027937705990122263801654432217040306722569771400539442152945141735518157821447258,
  1627404442365649885187256909629008768282448841805159898222042853805666271785226971172838905527783477523592955289671833009368620122341644414927624003230056249489128681062784482642062524280939102970173363386235367805558791208598243826148575543589653325056798154260397358051271739304904184442444840386081858301736984617911801743062958748367930661421484483317116625462215057743238149685043418343237912346903744199109186300406611651999441795737684357303973056906284276960542076336517561610704583061978777135655260952390786514685086,
  188434268195217365709418583979268089364140312768530243112879805711714613015387665298635109343064634067642373714429210741559549376176868180734347265967304798596918766794898701353507566413796602261387017595304840955729420383473598947779301933422198831686305107742948610876329117990570201906678411710346006012159206142053487627886902615926669948621169040367715923933501180426519249562102727299709098287437113519987397161372826432586674125599789607312519,
  573188416246473853507048581679151756601948015904993549677469425435952974080157344607036251852523686155055018262158116240593816477852217842520155484019999654474265745294127233800250745259654745893648637401794001771619287959438031997002195371141309944791237895566345043592180062130550590892428567776227776299618105873303941184654913701432074195970702564867348880645568092330088888737252885138550,
  8418750989667658699002176915397287255545573736409581344286756407294673769558655631280697421038486114474032675426770683881618390775400793937472360685634646600301938501617400663716176870313724277536410172358116696405771680814718873084699145589067615029450120444978113615455613173110686310731213434961236441850751308658791766477289154936739268839571478120762476,
  6485569850136248287171883050413189372044607429362363977479792100234883485813444484288849580385296137927154101493489740829506953312002599691697849181962802618981754561348528810489031463455406361317201087162705114476092543930384923690213407584151148984010134406688439763248200609241604041850184174390251861950167366587467697250,
  100030103157476350949795115289364671251079512444216593547014761998476783953843485464989922270132977666045385794940557571322505846772361522594206764,
  42593059350931637170318727550170447479363775078733644013080515351749993949429850323934410672283508707264221127681841183882924794072104,
  3464495309932787772652289324059016180064500544605059559374799348436666296400367016699560674057595111540344691381282,
  32137816931420327428695302756560274054211082518983133386542080013449731384584214593118482222567586797772356651927512234377256850724786955601051910815060985808189949766413048990740956399473513484291799479324642735911289922,
  40543312212787737116927919342455863299139131424973987379886540450119918795788234184986760740425255476475089620040057600147696351144732172633849140633671681116846705714,
  28295436271074434796177863286325121814220684962996684339717994468826160150,
  958300801286241329923345850972028799285551267271674896,
  1913707740177089256625035824137
]
def atlas22Chunk_43 : List Nat := [
  353835443779432186793775148728782120982745769485379537342818016240010055526522131860394735152953693784245019174155518684121375068028541612808186300671036199664279768094805857726079893153022127608310616652267559774589084921930917063064205332104503598552451440004065106271515451821640381677384474240916963733693325743755439547051987910055341339815925783658,
  1099154495539030482417307327252865262048626045413548808643072289387107293827139673700894051368771923383387947434227066823946369526479598569907655822150258660333069489782848943203044739761978490968520483043949276385063229826572812686582136660788524942015617962346705071866638608422778737820780938402906,
  998883055664828543818580950075403175278649006442944263779315235787389700814134294399029548862787110812034488064973702078577073160256895667697314095786935114805055416791906972888427633178151596878761348723393863262924235147614186806823102491263181585501230551827597242681801646729122352656676051906478481493890921162528862470956707582279786478567148679235571082853032750022859394475974828860489620995397082115596357067621905196986560073278493806900985678071000881028615567063959875396531773956496745475917301231665841798301,
  2965169838699881875970760629491974860581204470849734790277763046817508556329085143076769502540175580236191977489762490479183091294116682535895709349183320912374551492987513971536953941692176356807640559004144891054145122026564,
  10928163579109588838509198472060862862950040900782617785174842842326424903624443126210497462059416248134268675481688901320685968196416491297877089211409892371648897600289533350698039834184439236498769682533267599312535263724519982096666066955921321611688288095724175977563305287013130996135175363878228852353728930131058096546455667612094222066501333759098069750992070522991138451043391657078,
  129846497595869799774828982109143611123141018652643242803081055255177815585856746344224096495119555601246672272497213291453786535609067978959710053594942330421714353439796442977334,
  6485569850136248287172075921962633859308164117897621423186115721583340093341387219246892614883092042489961279686225205582168901429311182473352874777487272347946846518250138907907964517755261727206199610504869742104098131756535108931742325498343472789881383381003516970131763269519830803344749406521876011215060807551469931618,
  549464339760781857572440340276951537033322509498439172740825298922876424021099309811746091097550831022651501735744858131122232222456931606931180588,
  16143920105213387326034124842581319510560627477991743685752781266749126670081836870720885980348326083486958497580686213872161011288839545959014973229410312428997910212116550042497112673746847343438419346890490903479172942705829149286236082658177683688123482572344400,
  423291930127300747472201047449637946831494232148442644174577926945406425958240592934408131853195889356550749557794,
  31783260793739770432562860267215371850555889735796595446813614988914673726197381438299858282615846392935933069888160735208923166403177178310977380859780487628680987692382139683119622214151346911686128179251541941405373506,
  162027698175744105531668597900967863661822055896348901801858796186368041340243162562825763386539708490161415050706489632895555134820246769964950428173478232467147825,
  838755246517515356968049569963718972950327113666174262737547572792474501760917638290329670056467754434392405994085170542917196760250409971413319031987246,
  22330692805271124965192255077841550809740301,
  1910611526124492188521664107529,
  985583579169796
]
def atlas22Chunk_44 : List Nat := [
  479626089912541576784321847981649863560222631414889809477862186737346931198596748079488975635069916368661154330250454389349685655842035417718113769088228281483485046231082560588519164046293055244467245342286406773830740000136217024990093193142374336064812466462785152446133529584516068144019939905127025034851959997306114030218522697257437216473402986624698714323557650456366923734685722416283082590010727347439174729933958960073470111154946922115529405858241632062565570251009250428532724077991405934518878023550129974686720418555927313918419912867771568755873927705920948256166617403309142236529459078219639349488820998935360604571289412175984537566475523229058311600165837249295287875188821202,
  20956006504305126426811090042653493017915318924140338864855463269848670794991060175354070202846028986892404778106369716897533432024991374979370656749858077053873927335827990575320370957449667396889198474245152721405398136749037621960679093366002834714365766645354045399112831238166916793066110211162,
  8580340113217972266296216275404930743672706339470677805765912597962735148407862737991735773006609264696032258926328747055071502877405467702488095336889395404323436861177779372060310682725691300648911339511655985682710878569633329521879789714462981277274425975711126375156226814121051750886004718009447057088005460368751529937681617795453824094617817034572744161474164071530248703361349895349999737445330868440625690284349086628539426532540988801556545194958666300010181401392404810168678001936036097099001528781170620246680947133600,
  2143662330219322515419986918086356693748241305027923130146668591382568662552321123181447083606075447971825335434061156234217192590996107826427051159933169012330278957115712967202891943071239023484545285443128772615458162137095155542911037734918531755118775418164402069314899331034680365820416781381939807075637848312981380988869884718452602573701275503924146264646919175930323822061960408420841407325889393681264782178266879981894765289931841567879,
  573188416246473853507048581679151756601948015904993549677469425435952974080157344607036251852523686155055018262158116240593816477852217842520155484019999654474266395904499403650345726592369762505519900117518906129730220831871863690208073187142110713536857713497551234091143594831647182187294539717329632782665278359799135133858756684287519220105198346500098638436308693635670234177786420923510,
  6810522900151568824512266648191560626427489984593649471764233050880410535752913782263427983853958119959346702113562937268877252221174917232892317606019312080410799046481885003779126,
  12965604491178114803564804815996572778088117688228187110596378331386570599338316001526715137936369854611986603142093089809759128853464056544127706872299022906520246819445421501266908992237962811452421268835514293006826504583300082844525523272404469742344978950813140039394502214886319504742463248475476116615152766335610901602,
  100030103599587446461312549882318357443166488298124786113406983858086071742466683241855891872513675633134663165114272517121455412564769332910904364,
  16143920176565969981376968246095501229723239882706827307148438995316843701987781177098866272992521830735083244845046359764138957962136450696336690823971203786049127818653042134685820215448523698897935082801718475838558936430891906653232151930112553676508885665469520,
  77060388404451157637410432263761793918124823402579531552699630321822767700752285189325550577514253823781671799842,
  3883277823626921276519025929852126822379559418635704933646072170333583102935332606102149602213844112793018078987272661315417186061702781476008432228958298204977064061383195189643182361565636645385221742442827986240752706,
  162027698175744105531668597900967863661822055896348901801858796186368041340243162562825763386539708490161415050706489632906656506659978707085824477992968814190048305,
  838755246517515356968049569963718972950327113666174262737547572792474501760917638290329670056068177680276193211938882215839869855587947315051954389916718,
  858954526773504422727718124969820429718916109,
  1913700633825062469720348822537,
  25797090307
]
def atlas22Chunk_45 : List Nat := [
  17929400440814698520885871429527428672198048093394632797050343967465582467551550368551207924773079082656267842518367669657063880920756117448774419264871274907779218729858393425590966466710521532715525403050273542086964747843615023135197032893729622277902692138475454615912232275613094436845027121570432679919670459881699284347496829075024523562088,
  87895861516552597602370665903270702109070477548208534510997946112304367409797243746406605986779630658097288795326031199336623172459462443761871342830818789141933710992532088147061184593215374187281494095920955560474861942273166682893261296637704542239819896647162195877552467626264785733860852368148532316,
  3849010492614123183735298654951480625937183285561841321831539303720148263732006623795498312787414403579193046977881894177268615078619079881154634378555790133040476806159948246527604980856721240975215472818524922190604497451594074662578512932526875249566121038,
  77233574972671280218675894745149215416620853892098535087696166489321153188987984100193325782199655849546824294326958142214905893946822805773923797841043921224546784924499270679371213064514573056510094790558476923169298870180586714534818317865793986452427085712046012384343073081138972704829737693248035951093486220524234939196468672421686393734245731305643903504244240217348681759364831988397299101476840551168006888341690088939848971164419691462992171174260116620,
  621194179706753222860120811668391397569017770493893554934842028673719471832120847240638858884681612161472391155600088534559426279803981713025841293262890305570253817028297041612378772172453926242299850060516372030170346314638506003367422712279536847572473336134993366526692392471401916145747869800518858705320276055751349388691387820794214689371829060424377937661167214859914354,
  72316520347580456042210665958513435624658336221926560967094501093230148757821978912763164714523778781466231583105410511437736717029938208058690802806859173063451170109712640011261540019471888225793355384436013646210816958295007469524562208945809030855595289745250875890102748813969306199083555233725213760663787375175318376707307507842105660747251131155572125881580655,
  81103286706703289360964714085974894581535982913370705603342711365485944282285926813702073781284895920350998269321798772848413251203276317704041672027100234769474735260407106057726611952756851850215767055592040735653104141814714313172440775358818683650650358787255134375546175262606010961450686522595213205487675827555424,
  100030103157476350949786191997793138028546716224221966263287126888229505205449218238884923424919792433068155311647612004752553335863549042930748460,
  16143920105213387326033004615456714122766459362566417127921124089236249197710131090190899303717368004433882290386096023147894686391713448470695802554669502661199605210410662562937255808020614892718430205307491850530103464040118251859967306886526614637720316799880272,
  77060388404451157637410432263761793918124823402579531552699630321822767700752285189325550577514253823781692787746,
  706951579737635106079759747860902514596272580841609488595909685528944190441146816402358964299883825554401433343874680288999203488763621736223862222063685923613819184249631190161795437739131049293833053653520881706617922,
  3603964282446742155985898703789786552930521668926291964698055922477354519797552015800532119952413037111637418700930608749744083174340094543456143315053837315882033,
  838755246517515356968049569963718972950327113143256554233121289050036624575714828347962609698137693903947463533217316762093452285378882022309831645338670,
  111560896188747292608412198137029632842814477,
  1903489292103062990323638602761,
  25822272515
]
def atlas22Chunk_46 : List Nat := [
  478550588790520731606729095334221646694978820203822323004955957395207341138973297652297390168703593854395514821151076834498530899512429404844086440186162355702321574271310327845931834490119114330760942731191507743065492386942527720938122761888162945622842036295470556428389203085131870292027753759626630207462595672561698541421304303586327417960,
  87895861516552597602365728542441770855458439906404187345871272960604104629486225003376651224493225281471507222478678597421955469943253966449034884353041884481436071175926928285651346164356776005953691311426191717552205124103840794609455272454278864493406821543072135196654623006120557218290434142850012252,
  3849010492614123183735400400777177693977505559442459031522937540061702616582597666677120062997195566234218677545104551234662766406423407088709668776502991105493239635942923983204703150945546853652921671534366246227149596285313317543580221771314685535008068686,
  77233574972671280218683805999549466885067899025542264469393147341464857846233299122151218735236174336780219677790751954691535279102643580170810482095991557357987851844937351929470181536616162719902964769061680261784341075359176007280357629749446065714374440420549716393382985927087532879644751836439720294486017131850977985479027405950319884818350669370635666036088330420028706963988534152821590676877564729273560263673167604169944494365747970613518619575756258444,
  57398248083833536501154867628237672684987783702939271618294624232754344642105668289283223895726460578074775799323680529130921056761026489385567115050548470875355361327857001514701282039019271984751673084466625362394578122671315748303649576646828404463507491193011321317922672071924505364585797540595665054503146877133347028187686216343590807443226359042445404307583188360136494194,
  6682035522981725691486483862185579804352925124454692892997365471994777284807719789594787160834118325504797487440947504845787894069336644535135374759620576034690644746629637842381056635526389813138133972471885541732723140468741272145841454231043858973252062126180543717686397963194701048148073901026005048130539580845896507169549145775799500691148727089451323764815832175,
  1546280348333417960923212986460360016657868413423924785419968538661799453101488880931590226860783587095728225633198071857015824658706470125520914739963358008372031812250647284485808495938537222483329135778962812049085774994443536146661371260712860454432490120942624306523655329350127230238760139792079581867999890508896,
  187191674887972587947133928074073438818013209376703302047591647358801717040501139383421806663229133521277082084666154566628791666428322958105918916651780751744045706334173191880657265232598479305896477986324411118931580638354321533103702017231772868739112480674020157682341305866024543685778520,
  16143920105213387326033644745541776392624670140325006991249100393145496402271564028897291137502360051483935547019984081294170491646960167617578971839482632388440066037066219439735648892273881965143096653471929325427245258787850299471198207788651607308151204586982480,
  3464495309932787772652289324059016180064500544605059559374799348436666296400367016699560674067118930723804438072354,
  706951579737635106079759747860902514596272580841609488595909685523287771470702289696718338106725655099702654614484516843983345900549210029484536444069315480236469983905397362305444879020832453005344428775390234225431618,
  3603964298375473076002259355597238052964258141413955420179618961111330034466765839132484156121005979041243274374896099644993301557656821138632926440412155515071537,
  19072926117070500701267214213890487351717620779417928711262964897001481651432830705761987017743142646019303778586780865103330171891996366564737238412823598,
  858954526773504422727718124969820429739904013,
  1913707736264252705666733462537,
  25855845379
]
def atlas22Chunk_47 : List Nat := [
  478550590905609273850723990051825804890298702411770953647535807660925683519015140053264808045506672258825787387644644832777505804098434602569287923310845463880728750750345962505626369295877465005588985976774085865823019860359290818423093329916050599495142439356516082921283662288624859596213949361537116120552445995421140939072783589209540660328,
  41349752908322364954398935994239742328039849144643003158466552134692294415851744613961287721235110349330396281299771218113733026716239368609992053917325679059586056479604981451769681356649609955021786199482290782350360397890086054724098761570650443938039734056564118366833083105934112315263338057610910493399878966275578660173231650452296355834311344881027075097412145923446559654980454650174254408458784242722105384489635416691805743627317527719057210049721158430008124039374004858152995899667925220979049454194981354160657440498443952348808879205550535340017832769793986778668724101479537215156921568438,
  16143920105213387326034604939620486860180102177703891528401144418650311324499303539657785495920934164174938251579300031403547892239569322817060142479629416297270590349275759650163611971932826035431526417472683730866142832504434180530135727540969710540097793432769616,
  38690378490766499010332822149467296465813585917598785046237839435442001889930594699311226249341332434386179983907172941741884247110762611714243309050542166770085557047388048867950532252836508432296180097501141881240160549758773104404864480512057406437926335522652274597932409198274547203023562976859527916851124269697926209997104520646389755967835507094677290331250216301268677677121173708788936332934657522118114536802909469639928014424768515206,
  71769163030743674036853251179044521673825625086328689115890652746504820503894119218180130190386094593528237592726094705512994039385665122105310517392077145898820624286889448192008943202139274758589500,
  74193236023014662561945519513437936454593686421509315857434236825942664012218780947004870932031149632388503648033798896776693257855996878663974528612589929355747939798684393154961888072086438896867017963685543420867152634437436786816773953370453726505342942410868437336269415513611647093321693292154632859894147442582694547877880244676609076531748371562,
  1793524711401269057002426369891998625753898712279755925309215796781447511175884634419519273774722991926991728042085297137854170440920817234259771171683200737340509227685133936129372418273911552382633433074273214418578377292161598977492373845782164992261496810970024452438732738305525967764804034797368622319103168165588975585749666916,
  224624644170020060454855739415140054520683845975659257523482514229018318144460961874059201239051141630132012084853261281518655028931591235085558823566826065683150991115342091295416147103020395635413208606069892826363489302381688654324575323332972292622094731658063676740539692773072127481875544,
  1879399654596739835808300976941981295887453886446513198985809142090045692175840594656868602655400298941759217714505062190834550569863005769324369406026125935488137208404549169644842934066761208632776903325050475957632646976341166995465867306854005036608589,
  8743528541298184675880298603094837095941539434591982524284021226492413685952270521009919977498293870806789745859859174798612043024646796972549041270373665453078496873031023303064828525700465208717256789280099792154545575841352792175018026572188746,
  8757013372252714941228313446027404268778544243196421178947603294291904565046569391132062623211723806,
  2284283742922356386639574283531086815578557215964223828406754663655401839619134707839695410513583642064011541716279502292767829336064040521792798929530282709638584513161819837320012285180136506,
  77060388745041156674001108695512258790692804851203916082439338274171929641992575716197857216112231967633851993122,
  8757013372252714940991026429416546348503970792901701856017181903766788340434223760166189683892558878
]
def atlas22Chunk_48 : List Nat := [
  478550590905609273850723990051844581435553712328964004694392560866463376564964796656955703270623435121348320352241929967816876626420768556223812730604266209154501878937732095434061801089220474106521426326980225080055930812397879454031272704598594206657611744919560254413604842017419521219966518290147009864777448322673540398380410417601841222760,
  20956006411684178734390271188345257879596239859514038964850679930786346966401261439138460364577570435212384927016748715320845989743936927273610081056485582377141467744927388044346888142307718754400404486669997771465319790537718904869013350097810411672817264747377404282165683622897571423477225753690,
  266523271958604562827971540606613616732287031089571696054656948898244727208602451721749988850930993149263637814864968306075011788751169180304030634190070818058673849609419414332576717788707845923302221962318734592976154186414177501764085567518454799160685344236597082005996901168639386482659234318593878775448898484443274803741440966176812648674044039279226329110444002415633506070305787217352376956456872698907572295922452639820836774317772242925481222714462947408672203960993953193750439785170668038457143090107007433100797725271201,
  8776694003575753651818319752419569252630599319040285990111365895301907854153358526389390291327644590137650694270411591264896012724876442558197840094448387165566165801457877802279457365964621903038881408305432176296866759203844072257744724530337925802061190175443750176309906799736602963602342575154195512758705052618548022525270327961653781021997323183396711261700712174898290662959932805991548051969940784289978401418967578002331598232259626463661192,
  10928163579109588838509234581829746008401612644842384207839408738185576016096646831062898465876498103616484701974541187555152011033559821772812288844961087695388832734158321480618390749506990595077473450178574638249473877509010793970820090767004792484883867065245599911338312249148720166685753183293115396307589463787330241519232637436342988754728830682891835577776628719326700147732144721014,
  8418750989667658699001425911775600760983106549643914030567658187577653900444296893953968606188457632504956012078824228181322915886892848104655502011044080089781399030397537639428839580450542043145773846159360806530107720137832262131789216633635368704102506496462036707891541201030848837971281083523025941225654764101917365700850773141305172325058503840185452,
  6485569850136248287171883050413189372044607429362363977479792100234883485813444484288849580385296137927154101493489740829506953312002599691697849181962802618982165912728689124195702643417301659260794091049351005518237983813729697750486120420234484064782012938116655522663400797733789356912716969457565697759740298764562205794,
  4996301272316975291822021290861429662608203854444989911282224638649546376800837859902014819282906159213157874826609782057010171352371436899569053901788135141644827781898352633558961902219768147505833649229449085810048054367473069211821503655434939310012453816209835938425239242792694495245400,
  16143920105213387326034658283735949899014294434208446257708578835272624681974136434090066819664598060128174364232596509121088593369536496939175171344527936994882630159630370805163300053897561477997187860342842602301753988297364994902218965270056606625440032035441744,
  118496907995806317511469003886170917754025588898482881009975787853179231837005338799275605238615594164277517052908782554794108927507476603908988564911587452591373437229679259274906602638207661008521875133191157676065602899878980,
  3531827359111962288544294952757484887305552200878194284107578995520471828510885685256584431563214282208576471855695789619698155828618218896066132899481926452448125150977931234308473404577654283802954795381094270107651138,
  59365163821697365047984976722324319425502510945242678530734560791191173904469016,
  4292698362211271546176331280876113718019081601752721224625433471610513781922359422658442582307512972258645475701022932266941855378897503936610974532126239791,
  72723232183111867386377536352029706,
  72723232192788441807277545974942730,
  222784902455411997702
]
def atlas22Chunk_49 : List Nat := [
  478550588790520731606786016356077291129826297937525136379803643515486960401313251165056118317798955771456252644247259533219791973549010150491726199730101217012667055679861541687508633025882023655794498427783148655364984623760970261582784135032792592606833991058730692157330753520164348229261705402412538409542525611303461519068002036467057560680,
  20956006411684178734388401785541256945731721493266501055041796163030334108151936548928433626474021057370681134922905998462319946383331230838255351739065412534442277337806921074960046104773375236398252433883972013701487686846520637774753650996456062254627974365223416430252282936734941270540797611098,
  16143920105213387326034604939620486860180102177703891528401144418647742871148321610479393247925968287428057032798595482760236572453535271868820839596959954341784888531432481513645806726383436499523860018538174088966612109417966091819586967746003673318019828577094736,
  37711706529624648544277706825436089972487717119634867103677393601543685771556320849047884778886696195937805838046729763392510108905476868216234982570348749361600176366315865856047453770344555651904600105924068670601575784677373865794273166899262191895026651865783937105697266029979601510335304630898625141209815829281731713284797557825751989796353122902245642740233955145847654359751742472322508456878497902872481234152483104491622943292614144358087879742592139,
  2605477244236391236089089041336629808386620181165667498804731035716525311021175891796308757902828100516383014873506183562516235655486575039619150310714002715354301909798311383580468876482324425411609354893932360672472044042704487737477537920624500843113197749812508089929786079155539485244401854421435073345023330011726075498453013469371385791458670047654766107281294495200002940341364,
  129846498169762812861785897462617908170828479753091238762024918992569417192130479870951512879147771277972835230065781394509698374899642331762709378642362711244181207901983981196342,
  6485569850136248287171904480585483974343435996550721424485041941549674568842574143841856664266429907064794192764550760241509403649245813755929193031740737578906515883989160889423893739286880388859789219103311764809216218286700495264375013994278921296760129431985873335678762089790361307771810017651722479514822626545758272610,
  549464339760781857572440340276955925991040600449397842894474445103080925003277411145715968584958915898526560812525344102654797501962078200126245932,
  16143920105213387326034124842581319510560627477991743685752781266749126670081836870720885980348326083486958497580686213872161011288839545959014973229410312428997910212116550042497112673746847343438419346890490903574533000690597195968000960734427096557705687931571280,
  3464495309932787772652289324059016180064500544605059559374799348436666296400367016699560674067118930723804459060258,
  3531827359111962288544294952757484887305552200878133900708781850877690695392462799548305696707472139472428571237631723369355072627463899153471891289484022742208542342925371852223726529796949505598223218107317714501504066,
  59365163821697365047990272454799681695124102438515923305503424609173676956341272,
  838755246517515356968049569963718972950327113143256554233121289050036624575714828347962609698537270658063676315363605089170779190041344678671196287409198,
  191819190591323956277259747823638789995513714768366608,
  1548709569701577233472166920
]
def atlas22Chunk_50 : List Nat := [
  114095351407652075673764177548323064052739399975612302494815625886706736758863425584889081242719017079208213333149995429765880100101999151892117098476985509555210031519997536903477837489190334125231730357095910496702874004871177403004087691836549670956872751850557465566091153453701718101332540013741870519839359313172797068333472366464102,
  67864686688757225421899031700516126724922092947683285397515133083062225773090088319988826010755830080730559045562651626332948132853141654833281420285598108797064488792305893482839201801510872104328569090928270339962492722066978347690322433438932050724193429575999795801291838301636433381274154161021270206326029792866931540594255167606450325417309601451572454829793621340897044554364633068465478249154423344761358371053792692047718346832883257784289508650338947774938193900527654866816701499537657244443035924812698349175885459625915146390413229488265395316681040838781430329678328619369029217761821764937033215729570155708,
  3849010492614123183735514864831086840672517342020008928394590477621017186915474321956489860517017433030142076682709570589121955026038949935241131459000915706407389273934209734623687911307432633078703357165755506221555034646166375848282108974113499822019316814,
  33357102507519365979165933000981865707531982621200181845546946281560638930788675121758275772377128810604156709120195457477401994729257407311976245264293810603050280886621094876831936897416269065777622568270028369417108027905616965,
  2284283742922356386639574283531086815578557215964223834747832052918834180041294893058958391719614458522076849256008516523941261835186886154161736039155432646414871496724239328892055220299762746,
  72316520347580456042206364779234911563862761132019523422178572223553052439932932197487452853342862554452096759187849500987887267150226875533022023168285283522268651651347372784722897005126348205997660897948579278693511550567910076876049162463560058913560498520643328996963100353705408639577985033642444611597550421613842073464448400446271415233176881870228664020505711,
  81103286706703289360964714085974894581535982913370705603342711365485944282285926813702073781284895920350998269321798772848413251203276317704041672027100234769474735260407106057726611952756851850215767055592040735653104141814714313172440775358818683650650358787255134375546175262606010961450686522595213205487675848543328,
  4996301294399530035689136992133496527174787264857372966970315759028929490524300611459491892931909127099806975530980488724134680750074213488215341727566838232047089031517820680436976532815951055181834105241663819163115850871275805504155171225359208642928777629244425508331723040317685949795416,
  88678389022523916982289717727659856066788797180441232753000595968601858586638831533573915319664430330363500571718606553260208994366663012708974585225990145167241753012640404932767935459493615429040062681398602723291559703178124700859958541447595057045907429692279888,
  2965169838699881875970760629491974860581204470914286044455778377629067993030652496484104512394391842087303243060150866936786723644057153823506623478282649763899981837233663332438340096913237920312833381981205498119794357963844,
  15519170309443247281524834114851255786404243035056931370514460443805993030369815155419852677058339679876054948229056090740171364758691534084822998796189838067435466689297125493574390853420238864605500944355235000523841,
  1391807329421959587446578640589662442349025067692604998088998003260760517151840783789896398182844509141233630807733109336498910175635661431298194310532572046028570188958403636,
  23849035167595731368377816612248127954516060396623633835933343669694705141344063600012344238766855487636103513232615924904995393005217123370,
  118178655157584487251867103748181002,
  1550071309466694867631500296
]
def atlas22Chunk_51 : List Nat := [
  114095351407652075673760784516142561853384153343057852074083072292412162644078360586578282834981349396205250128782657688022502972542991579704221840481502080234600790407526199318598665975637583023107191774818028834359392753701865895404088855474657283528587078947991357843926076383784230934298053269482004076100989092285229531908821876198502,
  10787607681855018380892468723533105308049870272083024449495744539788464833113455988146649126334303717644358593179224661310966870698346221535800802340032922568262741293548558281450177134301697195790107432781269041303638080320746387529985297849247006710074690546307159037926491764186055187263145006068783234178141,
  16143920105213387326032684707045980766031366638209845286081838052029068296375271452786649673667009828092132243285954743999152496594396555081461440298785347551410551963921403965636309774617263506460299831040783415181205492635473711518008754266393312200599847596723280,
  1021741657002800336552122579005031060966500001847777281667963356629701779940323732605831498667556395537412107720786192368820311120347637049644002701906532417699481104670311068450037549012878665588665917551311684806932085101008889295363883083958402951487944248998974237627106113328668633895267566567542440346291411274409389882962024766213002267991812338982325892627787796652211186354972050291433470785843765396855119780982795404541725087009925,
  192250286807506914760313091581241467893970983112739772640695863451779899925336984152715230970010923871444059171972607714524220039594285059743813263110980492834726678167461599516483754425962388330244504175704759652104135127108233012706488345794677028956446536308155455903417298830174130329540799517974207512979494672286603522182681913571372026562510693986928476430479347730392008756888037209836614245682298,
  30957817458121728843408851781001040376252556397097003672199379943117090122617181545559335574831101004485987019621076114478240250810854917761309159513134275807703048629799988,
  4559585842875338897975129449897713925723689343107080647260654653849361856291881218200423501061067112371813932639140042569452858515640059849573461369326060629465160482566737921173803431557398733658094182301925780606808394786527868263769963083125978366205746837457132082610471862592892371800261853111480850530702160572219607692411457933151334,
  284006845977101834922784332094603966087445765552060972394030056972208740833042545110564308494595176627979794201897786931609213358356711464096732482864201356641024849051516707012881613480571895492726134234818853281822984463078843722450170736536356634440892722172293351564208456788,
  16143920105213387326033698089657614995290831603365173294830264390862504254340136945572179473752018817008771466696857910413421937220191063524134101671440525769582364745569327658242228671030963030900351400815713998002602541802266897899432414956999088503455075520220240,
  218790916598317412288510841149948004135586171721583901252619603833841644725347030759478337876554133706183383233455116865389411957310564184755893618398559528653210646666876971372373273951793453375579020128019835683677989495286886210362469282483274,
  4380375935650770181690232820911445061612200474240182419848541694828565534540309645450224738903264286,
  12547547378364472292448944003376587595537260383164622311421949794367535881760208930716528921826433309363177780591642769183261462083358746516747183996511788715779869950990843274879377171881659450,
  423291930127300747472724824928205098561047287873166453882552369200863075767971545521732365988329851669936575876130,
  8757013372252714940991026429416546348503970798361217471536354505318073379344762990782767629282057246
]
def atlas22Chunk_52 : List Nat := [
  3173899222802157354175292183073298483514440046691281536955426148816104876008089622332402739689644162454437218664462645562890839749495844845149964106886624354418089987168671451305225973765163050464254465551129331535613766565031079853566727803727574734055824290129681370648109649142876136892175084846933592634695050562416474407976721680969515604942869015166809543614188428544163431774000561677239267734691841337676184600021137397211648776842804473965016729633693967599676952813278358877003274076234951267927486350502336161348347042077647577325434289150438692588642738908364441108370996867709252081681461782008263802000828694378362626043693194509751621287695674583541251081419,
  368661963542322626334013693480751918938882740262361249133616729370615480328691566406301802787642418641264809643557310996705495101280080414494840019907033757996590438824850751190747520995596642039543408675435146640172075322170630576831044360557972125221363820195670818061650560070949448206247846094932363207248990,
  16143920105213387326032684707045980766031366638209845286081838052029068297510869133524144528405113966941779401567105546259349093340034287446567813853983006755342151958390135027861878417782205779335849675342846445526963057638424717623429674998976723738351533507480656,
  706951576613064340437774658789104858027641960737727662331540297823440837237660796857290144839538121760267013651121388057018234905965342472882509240035729832804585682992051630988118741866945445844977926836054187336272962,
  7202858919774762442017702688373278067694772290754402516495114384856407159310741862540261734227660216822732154805391614855764932651484766197568282477976438437050528653428974940260057160409457299366500852851084694825965433313502949085209241190913886227566049599317297612160143978543720322032519043719970913203178276871565059665464177036624596634086425711402160738570085665144050921649589893046310418608295034,
  30957817458121728843408851781001040376252556397097003672199400451031521140051961645061841627520654218964176217847460294263692781230704563938635582444037595194483121468757044,
  626724605414888323911049821831849266895500566043455527447220342181104298797839800560414977095817638052332124407275539738652985397995701240650649406317341033729569274661171265540866458973020385221945374622016619600746922446377611580021317016950541016189308224827231677368914837001702388505280696015278418427397606921658234280556932280355942,
  284006845977101834922784332094603966087445765552060972394030056972208740833042545110564308494595176627979794201897786931609213358356711464096732482864201356641024849051516707012881613480571895492726134234818331977458766752823999379401075334640227810343152345095420273948434125908,
  16143920105213387326034124842581319510560627477991743685752781266749126670081836870720885980348326083486958497580686213872161011288839545959014973229410312428997910212116550042497112673746847343438419346890490903574533000690597195968000960734412404405584348573619280,
  1093047624922060865871668368797513588961304519241565033092772707945172602063317910269957028445481487061415512553298660824631838234291818056576944848273391900090425536608218812282165482400675920308878683950829314561939694045575925320940787934028874,
  4380375935650770181689972288710661044628492591507957295541082376559852371439300816244831296071666718,
  2284283753018389042455914892884919780152680729994552994429295089036949198968464127477282656306478935989748800140252104505153042989219360885415704891974269002193396965111381013107863885539605562,
  384982503857683978849046688701756141411748102571228000912069717290200694857243356359264802495525290953870504283170,
  4380375955011070156729210151269868378602314172166946608752485499966186730753292824662375257966924830
]
def atlas22Chunk_53 : List Nat := [
  756716542912043894332716985481571789625749599144764312971931969837213725091955571730484837448858406790913406530740386165356616814709681849996348561759581951059010309553528333728065777136858038584953835916081326134745156931877458827260360691268983823411881061960668448052213431645982314726535419213227410787438020961552720681423997543985533252920621987507042641196383195767952453294228772344890222872588745052796674478016079366570769381768045316165496000919550528973888753484313413626338821535619640559863000656125943329312776340396458971831814211086685618406922641263165299088562137030763325816320242455891970816960385475311889622679230639792319838641209627164886217,
  368661963542322626333991766524217687904445451146271280899835268713857381760428537152257604784504106770571834566405872982293028919965169925708643044246210163122822133784750171252020194991683335429990001312187355389368427706602492206682839426498601874274991465068764515215487736522335797651558844582659517607038046,
  16143920105213387326034124842581319510560627477991743685752791961241157536436260129737955845906283603804868258725973889339667000343487218234914496147941545242192949633744034444147201234092012565997194994771366792869462761916322577187951849634830822596194296729177168,
  8776694003575753651818319752419569252630599313568500584714761000119727171344067103500675594485716541636086381082796688166251477216530594610192005494915594502827763076434603074640064705261025192128004632533980316276106537152060907137811637420022140715825499442919631317783101869743937403888985200009544110858695972912652221230085022812989537217403388883061813050590883973500945088754113965873563342662463709396496660173245514639655872704676084368542856,
  60028291446828128692101598287993019711615151783144144853268138701852480363680232361217754908544603191812052310446851207828156824758130102771418052736748321691999157529882638281976601570884405139800406302491878561042381079870018156717008381876905705827938432990042449433324387035123739420118657972729456437939919021041051619708534326471296046132916559288736731647457863906255963506874406407286,
  46244113603140193406488635363099953232285083618497504164564597052714500659786191544271564579837859681838629086634976208775073315092264765571293466303769010595090140166019186046694677661049393472022407774294494208667133276927097168474074068676296015975675788822018752480707017640582402114130882780209267708169222675653009443257533919615979565659244470242118764,
  6485569850136248287172075921962633859308164117897621423186120017929867199275547263743865993360348024176389895261901208256488049495976828662575456361812462790659388241941783854224159167568694362591100267675572432868246132589367199893755963564985170284924020226220932477016453468628608040405086066624003007603823278150763154530,
  299416260725466298356147418866876766753434010228746688084148900859906140356865744349319755810820523557312894202243188127326080935584790608133842824690543720452327627710957790235696084758972329918569493383618894801367840022245040827863804014447494637086342240388775429836952961111430059739165784,
  80652679189253308292367426488666853896021048441987630450176437492095372235666761964720111207980676123461768600901318545381104021097083174046989928663828907848138101855943907536724658132865062040673789404773811884701511388825030937160556312272658181432334692047148112,
  2965169838699881875970760624918255948262884374029514143842767096385211754964781763913909690513773284267136176005876214001892237971178373206609959151383523093186721607860127212200973463642067153189688763651865810163880108774468,
  2585756607055596702009762356157121601403726239231179407149668299877013267640068458687202572304744960899342191512740057787512665672859776820942146448730910996114581799541226524006558600141083732835864761548530989249601,
  30957817458121728843407931139891849007314327056515526845851473403638697926256540897444321429186326141357034028660711538691044571206589144891384372696861274699458708234064948,
  119146313987441342002080759712060279376629790042205792718295662005425289310238656261629550236139511106783934341724826592741703747905538493482,
  1647714300669854587104329050799471525150153812149043045731720211,
  1548710677263354159024839688
]
def atlas22Chunk_54 : List Nat := [
  27202451564705866735876560104214156105885429488809342084481560379071898139963207055451671831779921367115648139738049395888697470931629838259842038773287209879686494905283483681997380331896883691142648643391503379887647144703935060720151958717183514814536178820632757410642766954621433652840020026757498086402719961021303442013949028,
  368661963542322626334002730002489093937365630489331432681076235630035774723517245798001273078644828339478653331595055266556061877120216263906089024582280366573820314424542883570501367811386330532056487659607249128930647646728781305673022872346119623370789143671569233824623280512170109657603316465450568806042718,
  16143920176565969981376968270998503380087619167017867754313289859384661882824127869569110370152260772852680762142259658735880519625003642692195530124130754117186554120100131919665630420775433439679293537718820698769555377768342351379411821361497085146708212149539920,
  8991171486288225303716083101082856876333266805965947028093222378045067444606172510794491018874969975114968081758111460883825909832616279497752159193780937932339736730914284496055890652229966799115569862616157445303031427251464518224446232425642360100152194777199875960044743330746397173917817593974923980117090503962206198942147001398980122203612727235988126135389662944009790934574637277994907093930333086480560112625324745736126218783568491898052476041,
  60028291446828128712661165118903173823192528274064125902164233309782890775155047118347688289269524448479976188015214039898549029417251263269828607699234245473312028627238806658934891178436300513454985727231925345959022638466244435906000340632456349183169682180200367435422948684884543574869451491795169609434785762133856279313290512742801971038754148365108791323401360482143606512409873765494,
  6810522900151568824512266648191560626427489984593649471764233050880410535752913782263427983853958119959346702113562937268877252221174917232892317606019312080410799046481885024767030,
  3166782153386839983970834371831995794663488784411408049533184373690642363553152263079955686885385193077243759074410845785196342095363697034743440860303131304493637324802385032305669123283403361662152471204172722060323799882325998155311418572179982949143914212639328121531867683848566258490355148828469600861377846984881249,
  27662405315576547163255792344575458066443605535879712952868509602777986555462976923223920818300040908976364416141986714172501718765700914836999741613542446,
  5040782811109006444404635201707753589506636462923502694077779275289049423264953568059930305914731751741251874931394817286758685842656242875594868745235464554927962001247237873223134717646264257791711608719838274480443752179718917593134680082849353174092,
  25470614856028649746012773683108687384365574159993134182319563111259807251860372205528981317000230762498535053577577819728841850617266413000162182593666433149208309025796584746887118551555832268635398924741226166417647107199167298679879,
  8971009916212777332101300389478191956659409147987553332082418529528981039853799760961619971496315419679,
  11411949681022558651624635772501881953572496969583004164183015526388029365445832140673195521937205985990342082671424516991821502378769805915894416657835486629726703054669833032054413637554539578,
  423291930127300747472724824928205098561047287873166453882552369200863075767971545521732365988329851669936596864034,
  21883721720864967826915215522476281729026828916813736833196368960903288999590832564972280524321084446
]
def atlas22Chunk_55 : List Nat := [
  149422789911005097366908145152792892514325763995293785546932701638130329141390195928443204799645383576355037465099411914494099556444253445097497653092942966703666941498765261975327009598905065755255265581696119384194965717798030352809317841602988665230234409068142181157011780887195470618225487944907820371238426056212000122708448356,
  368661963542322626333992984688477689266132756333190709624927658374075561191599107154152999854051590862797012398607134251027462192312879575962114148815050845703837016304306691203150238820401039802951616028038661778438896319773357897864998988488831488350226552296475774523904264007440937619208983040243770205408350,
  16143920105213387326034124842581319510560627477991743685752791961241157536436260129737955845906283603804868258725973889339667000343487218234914496147941545242192949633744034469366965159463676278706754360152553837172435850230494182676705187235290068198205249594330192,
  8991171486288225303716083101082856876333266805965947028093222378044811742893361176117058921796975050601211473945380506956976741773296602341594066100394869343188019355678825550061414695915151466790603732855391580229624519106933589775809999191243460042503097627139423298902736042681335744796134981870262913225732715757584474333411538671685320075360400637389376793778887199997103130775369587732783938091311884432441174036173698723811633443462530880826190985,
  29310689183021547216912854671651966968484253812784680166214402017560666885769117093672452998979779756715567421301583247362196332218111446361271064886536985077641183340743962437303984146680638434845365556829497329664438543595194888644544844234157738738646402794477228100865929937357281445115213579417938747901644012085407351102138603682273919081388513854492465607839996218853533042877750389,
  72316520347580456042202064296886373118350310878408022413447272461905313925630190058493350585980257488580745259594262068342446963499127235331581932967793109600031705249367068080551812234530878041568239259733179736621991794698220356379467854813846244346044332867863974731891349146928114492412510481909681761047610736008659793159252380036441803783541110560577322493658223,
  1546280348333417960923105690018284093330333432930356472849030780644879428030519230746583342898461888448351871241653262092972126481352040557735234265501224219808198116796766668862699856449484537194488731369492809287543145984165106833402977393403864111148286346952748432820283500154237241972505754996626634882395039337568,
  227130430054660194986442705357304378491112675445529364736065869367215214753816006154533401033458916965314956819965730026624706579992720558351880059310239112964936203418322282833703489151729340818373313118012307182490922177848071559153023208981586735059416812371128511308384445465377171144969304,
  733898001023619104365890060142766298514429140120800777926992884075679125838203568945274301950213524904023303269951827669680145656233507877287179287969702800108510154310472294034588297458791660097015272102663950539104786243140074677582306244098913562111733313493292112,
  14813557619632739874690490497530529892765226818352213798609555011227497072210521873214433107643315916724561130210211614963902138752429187106936980713705372680546021184797483355233914464378178225598123163617878659471985531180100,
  18372628308403767976142916822024970996745727347426725597157536376472586264264262437737719776401091006225440,
  11411949681022558651624635772501881902291096985555220489404022310304903475769070136010862823646849664129465342713647627257754073551198517788830619446365399308563050286942471462733813155281140794,
  423291930127300747472724824928205098561047287873166453882552464560921060536018227286618180118863085406061772934178,
  4380375955011070156729210151269868378602314172166946608752485499966186730753312463425953739399236638
]
def atlas22Chunk_56 : List Nat := [
  27202451564705866735878177765880241835924185119507249602161773577496122711179965121730023347280298208725564358457660140834024410975105710123025870165090980390736868869974165260649822701204161205106770924147744604016794224963442296264000718359562781723233654007581745632289853436987694129535754378401643325750105310192645582757057636,
  368661963542322626333992984688477689266132756333190709624927658374075561191599107154152999854051590862797012398607134251027462192312879575962114148815050845703837016304306691203150238821074986353436223428758686673842991809879737571488733864728730808116164272931346913584407567358128897885554348956170097298246750,
  16143920105213387326034604939620486860180102177703891528401144418647742871148321610479400215626301437116834621676326374538593347541312098942404127850676068255214783193196150811793150340302064698181988250335125023248695273028580247022301674152555785367386586668579920,
  2965169825594482215355706131447652283167184116318022620668583911757428111957895127768742539570693713903722243101519744346016302078178433352168903522387430205616204653144416581609260678528887866600223410440385524450346259188804,
  45836040212513664903714636643506831002022917522712991481942840821246667582215857346576462498918537893672093140318067827974984365934510081975135423992490474241137195214814616315198360269197597980526025780780560982526085190731180800380273173477435146436595927877767478742497549756731436145173967988146865444805918948292726623135254092378711997639816081909565993490095093280543983385035057322338028664,
  132338765364371975436994047477083996185711030391049511930731308209779474885773419283536263846380299244784250507418067136756197684453569933548369939200772079335453187607339607245090239766243967215570616729314631158528188918865426213306285097320024118440234908472429890021967563655023756657879115756249304002299540082193256154332731131310615528261342483562,
  27202451564705866735879795689702251088978431308619584364112349903479103545385862655273595816603891009258815094089395626230235460476830383979750508491024107198387980300222346753105504719798419155830810129575007159968776919330077620975237742925760084384821485481431008250784970247857718993410315391286979298859582564597913512893746276,
  4996301272316975291822021290861429662608203854444989911282227948434517583771106407957922216457850054239168756767346443771556497664512982465326000770167876299675358804205859899503371106575641190946227569172102290746149876154524028308010847177565118071115595593144317712900542228078366518414424,
  10323523197151245198013460930397251628663949340167598886531847059796780648948488702715131840629553227960539582618349994679471593625687879127098082707495212690816464951802092247266314860840050437143079782998957988257934304789887357137626798526336794840859725,
  9946172588657209873254573693465294312213115334581341321550498729075420694200763593846851211264450890099448569774997104662617414849939065874157865013270764114202789723651340620335356806430561446137611766461543148823907382416384053845685846323446858,
  4380375955011070156729210158026516205993879284557847169566801334163690381560087449896858534216225822,
  12547547378364472292464470221242506086163057196391229539976167651605898349561761964218866670959870790281734104022045567576563696257597669194125938512379240477959985607535782785767347046987093050,
  423291930127300747472724824928205098561047287873166453882552464560921060536018227286618180118863085406061793922082,
  21883721720864967826915215522476281729026828916813736833196368960903288999590856338438146627077147678
]
def atlas22Chunk_57 : List Nat := [
  203767995707145171597124874439137757426473985952783686342815599195821139395374508228658277102212189469373433031673548906808851780931095899485495154131919950182417904184773836793114361144998438135673421174916211358273812965529254925857169798590674008906502160829601720748500534241245515857878466944399118110919253027288789723413220452,
  13627145283480996400972578632596478160708815999414423054881657198331452600671436982562169347587205286827148361587727131026259233900485848093002213197651003597162829363577853695099135483016974045928626147306751972643985467896401549508759081947075489400635879446054032006985952723131046703650569375436408300920394846,
  130138316386037384193345048797716802101774213701337765183185256682345962792927154211075968600844522054091605167961441629050384480463677800024537407050440455826859348576482168169240847288125992588727291792025476343394412395475166241531158319116401689240403411925007857373800577424199547120751322649859657666102602875322797919189684323432195124818028675944086172952931093228385186276209693409116054706761119459609485693434326996579756753264253869846369443071459674845667366955971587069693830721918262251517531290752586496479716183200,
  2965169825594482215355872693480214670408961051128877310337058090037905663662316227629077424034516142499813663112906774188165629245478091722309193068416858990029538182154434133896466146541086056375365480840290356024761965892676,
  631697666581659311271303897957004551622337284877292455183549378931969758068501168538477258092896193481699524119196735604444759237451001672449505719584989218272136586886741812026939213054672694851818556,
  11025455857071922638285550449217272459309448981653041754444834731606781341808720098430112635007151624994881857310372552951480983578432858736117102214137420724502268320897929271307641099264741427293766592732080068629803356286267520592752058920547782445232376399059614616276282399434283520884262119062707649176803011983064207098048043146433186963244997738,
  149422789911005097367093307546861789837828271737814161441089085126401538342302643392354497960936456129875049747205095077075260926073933493721642679420839912233911674641349348992584979787481973396105250719065638963117499074957063220754417753877668751828777072259622680655655693480920546376606755287581449040316034654789864897864815716,
  13400699266394957608317922193305354841873684905342646440589749568026537047060141441760039938184054242146627598551033568742100399221525180262765532318232051950433748244446230020855541108215943742808141951540687576109764818937142771153962306565191716270945873538116937552151994466854115486807,
  88678389022523916983492361775120627089860091531585613489028050436052532665923068865264531242277187509235293775807269262425064645174138148850979616351824695154636709449839262946336713128694328821711376524208324308133332088450405619385597832740734258559066402919236688,
  133308657880225894084380135070222503014273970542410603468952132602464771668484581756186848794207236818253530672285538053357288890148534141292768139556565447814342344042057094443419733717122911335977596995405700267288325900995652,
  168550391134651924629154145207627044668665870161839654493250571185530074003719923919649781571030447452863072459143923321614580821398888270150961930836988319050019941972460879855243471298960381750237916469426916416,
  12547547378364472292448944003376587595537260383164622311421949794367535881760208930716528921826433309363177780591642769183261462083358746516747183996511788715779869950990843274879377171902647354,
  37627142775610916815139201680167551044986993381219710094095534403993774302037627659286355878493593196036564001,
  49277666272514121079901795011037622876587240941958321943244939809765559128482307484575124223289295526943
]
def atlas22Chunk_58 : List Nat := [
  203767995707145171597124874439137757426473985952783686342815599195821139395374508228658277102212189469373433031673548906808851780931095899485495154131919950182417904184773836793114361144998438135673421174916211358273812965529254925857169798590674008906502160829601720748500534241245515857878466944399118110919253027288789723434208356,
  2025056418004460503897879379575285145543023983284087844561012026804539675641487528492544717239522074331062543785397018322016250675561433655353164193909891676059067227541442989643686906234703152771221422371110640144430073539093803641977085332060140843003792494947495877818170979432097305811416977239223282271190110,
  16143920105213387326034604939620486860180102177703891528401144418648643489554335740164711407036769276825001903841630430876686032148062567339872166403433635021260612259315613980015365344936733854923288638194301729724180722867879810666324895403944389717776507341093968,
  16287647708749690417788856533682494939613875587821411746011455088318828942974077291104670485163935217664206900768612826341336628228479067097660747636203060566957917269955308868015019796558619837257435603985846103743541526137924,
  502527891788936562179323136850764585464874773430453450128394744647795958569793174670784414312199407639314548632720595510505849228848897000080934399556684752372906933671971155196935998296914855496668220,
  4012660233291934592449305468802817940169402576784016324918719933153584992391023584763514272431464391555133766158127675658037367238300938866380208963115340034402582956517280689888978735804350063276873577241400391865162748022600538679933549779852667664002172821342641236130199960891638948976851111254125612357407344644599466481048901582971825468389461098,
  27202451684934730670347789175231386020717853399395795795006643824048593615384293479806513576504433988764061124513505411971315201700286222646513658215975409765573886812456978703878388514352774423995409322235737844608866905390364763629721792083465596094710094978458246902860582761354776826548661501767459025873523860857263005798239332,
  97493601067785477589722807236541439377310480105248837992692245683354624309394407453335784538917923262248757290673906909752383329441532488356726487289965953452116333020783447223811381507508234371185464998380768780006315485416794525364686435511693500884276202486104440669263645221457535081559,
  39381191010377591939632532465169362253916527559564272680750213619187193474446661115585991800771814513409066699658846945986865886966235336833937238180344078094832310409702702732947696342602574850492386873347761694094236122237072679555553920149417255603917258761295,
  1017880689038218077723902953217601996839691353332249275907410917162477700732679865440577265980920506502360774420651045488032051714212493618548503293466482480647798729249162518310457063571138448165410290155571395549288202990003953708221511,
  403320336473731763271182929638193009894399501453742799276346264923534623393831660121162500473102430198815,
  12547547378364472292448944003376587595537260383164622311421949794367535881760208930716528921826433309363177780591642769183261462083358746516842544054496556762461634836816162718670066366208281658,
  37627142775610916815143055936880962903450212142095411223868770851874239586841848631019772923792680978880089121,
  49277666272514121079901795011037622876587240941958321943244950911137398860419428358624943080225852947487
]
def atlas22Chunk_59 : List Nat := [
  6485569850136248287171497369817477580280568801103447358756927428654575755199005057513190615295703469653691985199050313737195333240669143380186705886207554010027659557512481781030894244500464124023510663840225248526724573365825374619534286891548007328090012458679462299145063607611395751801596683007241920554053358861729596514,
  92664844391291353118824048920555105742796396711278423614705252979124054432536782653250443299185613660427476633202677173934558391577715405562870678442003347987977602782199587213556948490465578506426840608244137707552797521595653849502858147246670064091326699227419243277130211558384902177092727094342291034615655543360608,
  16143920105213387326033004615456714122766459362566417127921124089236249197710131090190899303717368004089157011701845465408399543208677592468890336670130907154086223923733744698558636480792193280767370274053909115562545205576453237420380987295143016708477091340880976,
  21932903495615818203501331265547878566505546805415858716342704976732082013678668549774984232176837609454415031175137609688880017005015509004245678424717205625108781914893163913838157600088552638759799520989464212903460984709860065954092404078059723060820906399407957119265720484246596385921696658784913297078724696762210890372302945731496567105684936894230012638383086262153137185336237008771844969475571064710603843132729748541284427173226177760332936,
  71769163030743674036853251179044521673825625086328689115890652746504820503894119218180130190386094593528237592726094705512994039385665122105310517392077145898820624286889448192008943202139274779577404,
  4012660233291934592449305468802100655614120460691975325089946884252387888545415361775545942691099187515126653175450162383684695276352349655125130332368989516724723016851060385578500061289972233276854574247829529570696016837130244711629080912052800249965893289409223371550868209337141492598398630235812778632570869690372994465303317325773027392534629482,
  27202451564705866735878267650537617775524570974076677073603309355609566242794684101812474774359344024921494541889126311884003857763646313619748838049802302590157915198279273475154195206265724453231774611388358522641603526056263561704172966689578222830328190839965377325950012794430903045525520839490889888426902453246137963561094244,
  1191211050109142134623977951342736645454678977588928157140718763770530857023719805016863377938077424698735204708691050508045607250083857442593025876086532362838945561120539615299917197081364064513960936013844117242539399684481587378577427613756808877305466951468124154537624110983285846,
  42593059350931637170318727550170447479363775078733644013080515351749993949429850323934410672283508707264221127681841183882924773084200,
  25470614968603175632715090311824810241300865509731683560253540500281570098054016795879967729159879231148327611556173868639093353099953870377025289740245734417486312643959765715102347772544419087420569282027407978158210112630259968615495,
  220738787881312036718317759865661227520619678850571387270868077870294042876998140097257373291693819930915052318894742161798699163455200156677648746308012517671652409939374586236352725457264385499853448285246,
  6126732118342027486660591731810262531200312711740923708435093804423839177106266197794157225393405233051123170717314853907086382648080047988859422105337271487438326204069950446707942770711609,
  323214695326343108283231805620804751830615733429123792236375410809035838660708583588824591674071730176902498681373068324,
  47476444248018603402684713271751990050670245518205101713905641264887543775937586334023242746908
]
def atlas22Chunk_60 : List Nat := [
  6485569878801043193423220924662056335123719023310637216914431518526306418061789398748471576216436161093115372059030875994448619520469786854987073636214754502329316702079085766289312611062466029800292238668305420011051690126837241317584588019374816034883573154089617059515990763399088488334680313187031900114891548497971137634,
  1546280348333417960923258970621091696613031633013382836686125182466089991604552351744217276639419747076731556147211003742725844925279446402871921242313321256814979429076760017517514110008950305003662889560966556760620172563753540370643008924375770226928510601253111885410289012077554864816189259388491275865939997887584,
  16143920105213387326034658283735949899014294434208446257708578835272624681974136434090066819664598059774446864488757075025754784754617265127971258784793416506105725271121242128281392411134316061727218088057296166123687670867695764931125285272937308925199826781473872,
  2965169825594482215355784513580622838224572418582435857837145237014096703520923341848173954731316240246792864718678630380663864752311940654958632472372239873185173128455027597347353614846934323680303474818202254050253101866052,
  45836040212513664903715848286282826354900050623623065562906935661873755753352099771778961015594567509201299768659733429796458512531818249482847855150864147004643199260217774946187524184224330594866940801516880868267925397553029496112856698589079026874682342585164717484634647448072004918868586936962913238354363241101300409031573418113427968505902661698274142813724865401046098409348788756880034936,
  91246132265934790734670582376272135811617982946539546071997480242294309171972237855117125295325801960550729775110448840789141535472488490033106871576657808529890490119660317838273477355392229942901043362720166734060959292925777065429063973270854334855712380735768281227789273217831315334372698754551213701691549591341882246158126538624539535136912313450,
  72960346636232957701473403440620476901157111030243996267766269313099256875646516455810263978259934548092094081724606763615593484271398994638679250696259143182265126580437784402659655742693092128759154818884727438530802192739354912422158179108055462957834300337527919696899118487462737708282852521020052030809992554526393573807203,
  4996301272316975291822384493351468131268136551777174054753616919731967220378387317782328401688258462260782633972123702497361710076117635902095035700429728354404815541476772126975117051844807410611000812259257834758217650251737106011087831994014193512063606691382069649554531900644505140857944,
  43299994639904256338741904609962156610289214526130431870279104540179730904846236149053992189127119500531257715131857201795687245919019753659878413121041676366853261444964144641955320642938332721316392601674547584903781177768977903333127285537125725118813338149967,
  139909828475698506789055430890804476426654181035011478675338916091404323862183821882141662893271109917060820297157418704844336302336456018010085098400802901500382945765463309120269920147538837807872048458962421700567092965324715711212615,
  40185544761336308629311119305523502038761010944817284125336224223141769951975137022434323321484160902965570736921331471639169516992374687632868600659638258205026217022165637859890996105632204611970641642558,
  46952666769937118896188089814758045819401682989409053613937723557876262743239251445182890220572,
  1355660689466062204444707184942329542680950203189248095166500785556117088943851553185483650428661558900238693661190067310300198,
  5526985536331613944224630630546248290998668046465968536440320665688877241443939744793,
  25893614595
]
def atlas22Chunk_61 : List Nat := [
  23721716798276776866652638935383613853072047460915484272737009357174525432681491159444939939097057733379005574583256257093610682167473237435973150903815397781135736054830932616385906136710946231111118241087092477627309617298801304523037955932164798596233846716303578665072626229520597944254808470653267357372591857249940577,
  10010786302588794685485863438263151679641015527616735159729855719729639527051599477508409319284966395855965210537061173153613334434086932993032569614296884922482908751656093620375966490393791080705991305971509492726872193957003894841990427203813663611206326199268842197259083447494532324313042787678537664886915329260209486200206418882911270565708055172972016975204513617459426588813545340515497975562122382489340846184918353802708210231308633579413441763537558861153885142259182624554051903579378533357690740876887529746591855380581900979407623171170320212059088680524733411497999147722698740534407459270363161216312796848206607692670017998018,
  16143920105213387326034124842581319510560627477991743685752781266749126670081836870720885980348326083486958497580686213872161017629916935222447313651571383274659992867048602726088164995722287441052137895983572001232225887242516747630984901013855193731904851075402832,
  16287647708749690418089942074263551534241870224284745480671445521640514930667972236508834310530213590820552205010780806025430869928816507440698514108259728135273780769027498747890342970264965988611499339979223490149556189942852,
  122937940883104007589294149678680172521608353135269768007586569306047787291621266654290583549883119400861145704762753381598431433808631501566018211738523926845368242192272717511003056678773713501221056551859374498587701908583198612697202668093815056484218613620447989935966603759536578955930268410137245294651516852686076974562604958463646022544618814203763492027859234768709370076751298439718007,
  8418751026876689834570414175007243805917495115946580861071441731364470426756569339494203041232703768286423373152972845207357013657421074828243707811632538568375585318360555092563977997518448700848794646352524682591558638217189202453314201600484496785823165348720816594899869701448282349065106006928331870905527472437058055912103795106061665512910441590819948,
  17395102175768126892751700657753016547978421642656224016226954423636377130437484405976079632637144081512821110338565786028660475983509502108400068178405043696275874348514404729076775231803997116641287077109520202865532957361669188918827305766482459361289752677504750976298900027855437518868361045711171365628349836806022241,
  3512577163519091742482421936071702946716865980709804889305171998930310019241711527126899596312433768128072491299701226548472608314156182775172042175250597163557069645152078829545791783481620713466333307406162023783190177945327487085462270315145194778374779199886425411462154872376224010122919340124449803356,
  61627948080851626402738012748860243878063757423507326021460349720017217018454310035514117095236465709915044807917133979822591014,
  1017880689038218077723902953217601996839691353332249275907410917162477700732679865440577265980920506502360774420651045488032051714212493618548503293466482480647798729249162518310457063571138448176511661995303332670162252811008348366289991,
  80336792197872602455260574187945026277459936012463896147631002052701117774616728060761024146868280738105566083229721694546009841707636705762655652641624207390491542896132556144389810038710811554170026331198,
  24758073590183007200001684118154899451868002247290498072836463563010481650320272706560378763444663021133216706357419784555084221496439581089018875516500169007977265052825465344289849478200,
  1355660689466062204444707184942329542680950203189248095166500785556117088943851553185483650428661558900238693661190067331288102,
  118679661533512586160132157956885402042847401891831666967147602194991893530549272,
  180293651910423557
]
def atlas22Chunk_62 : List Nat := [
  5007530027959951367587010350243723600247224117305569894695274142312367068484596312838359002513654099266613282585149525843341551789883438448563127391638263268232092861144465243034952441950053194639982920008140400548986693979958681760625026569014476987471028327021501287135050680359417163809775977953375492761736775353765775068708341042717723876189202257538837219167890367071203489743768366658731494897610294752062895485638446756207097546560553462009989016187038797572748662307670404825904074636354769813224930518264591495004722159768865394954533484652580577501016686349184563240949129529786752061607925801256311827528757003545340437978704514242,
  1546280355167637632709317427792863016749850348314788256277052895725796322238349999675234407206680769122960858201011374206531436771182988464791305497574878204199651160723636301181928783590222596060160770364381208884912187620954032700894722301023508567473969274562764157368690714089296569027108661724234218357507651294304,
  1464009623453762395398575270496992841718687700423115535079984584537615856174666449347864061151835508078852071589303174360408585526376540588033038050376638074529821847501676236108336303697814975817150530051013612361724111689865511518395087314606457825607485051716642747826537869720395605962017123912397648015047743525859025718553788026302788060901078498318206164807496630694529311402072563972648271242595640006014914355734020381748839383070974515393243291813467380625482821198747515472802344362573859075538860714300113058154271917282465,
  12436823660170239133795998261754838312954986972594054618255964095280326541209274737382331924200936148636308971637729529220240579579214067248943296909255624187656278882293322806057433992597888766393863324369122415690925319972806872134,
  2605477232720753869654837883559180607069185825119241884501362693357037080429561465311885457819392476901905192320172211221635795018754150505414519333552889586910747257547330448180666025171911937872880365730991540517990503791941219693751820888018296812461611198454830874640141871744448077352171519104654282288197013426348428624832837302476048067890798920709213935926611833427983796800628,
  63063140152701623234038778298860761625542554675543585292511282346377374048238861288468231491539263122565691397601762458963591286407004495787468811954129164620004463666136219260622321970797709369905212203255550697489522212753447803052996569201640003529459581207868378868009377709611430064412614314111915075071055096999439863264636573604606396718872436158080108,
  17395102175768126892730144918057240139963776338297615939161356263576346582429273511334695480722629415843989404977696472137945186864148527977231151085922374239152639813111776250336203910282937082840975558117045949235903764818565728237074548565199210451710318339539480064647712382394293162299493321323280731593079074833269857,
  27662405315576547163255792344575458066443605535879712952868509602777986555462976923223920818300040908976364416141986714172501718765700914836999741634530350,
  917675612596064372953247703302259594425483533277950601520289205317482370352316646947893984460734987863405164415374765122431991654831964724742994216708241638661000066893468991694719494725451407864399136665346726882940888578284313574843114993183680023628,
  157819675452315970841411871945291005852742842769861232392315378593760203691107641343289485330510236900916566092405795,
  168550391134651924629154144947634443386467552092504132443890783798621180968962578181170638148227089184157119152190175592319141604473314681160833017807509424890392469867318351398065997832443480996762886983787762752,
  1407333547273481553929837225391275947678647782982584435111984903537175848452893665839031392064198711748491332450328387866512711130844228665022969798309434749032722729042727988,
  23849035167595731368377816612248127954516060396623633835933343669694705141344063600012344238766855487636103513232615924904995393005238111274,
  8231741202510002493568633233644306970412551283687299393937341459,
  1551280973515656727889998856
]
def atlas22Chunk_63 : List Nat := [
  10010786302588794685485863438263151679641015533857909155853305690816769815932901873934546015705449831760108625149743056484329421484418403460727017156909231495163509609557792654774779670328536271105193015319608990268024206860523365443734510970740467135872328115856917383401093131528280612616026716736689546358594690787978847209929385508871927205237974245743754313611374271971020815866851702690311492555961833343456229619664102027953080959859874350364407444958002174026147635591029158961662171381670727771962522637739484501332929298968996805672181513192150971643095503929211972774682633194037955330075273167602378296942223197159826816581224107202,
  92664844391291353118824048920555105742796396711278423614705252979124054432536782653250443299185613660427476633202677173934558391577715405562870678442003347987977602782199587213556948490465578506426840608244137707552797521595653849502858147246670064091326699227419243277130211558384902177092727094342291034615655522372704,
  266523271958604562827944239859481342145857076703916387289064054664868396218001001519161639712559282880400848981538240401078148589059923103076482295626424917880495908063529833015411269242097724139619350797701902803759727504269152401992405699059092078819639990664090960695657215409055475059867087296231829304243929586826639735625466525357311414566023696079942235311482140328373178143902343861192501170071491571397111055764111582154930306441464601877549861667444999939724924220804380779646531980785558639030865587789258519199407158983841,
  12436823715138269351911665191320708125635188236902926029326200035218648304605810751420514035828883759742516803968604903971971140230768648891906280350121803632953673054018966912788130205480272824316569219162836245862105199258391182406,
  2605477232720753869655018677706426976493506266684964064262823359167939145302858863064577420215423097234621550367228938664488006051164899745379473063087754862508995823518635451263217936324641178169225966988434485225873756728303610690174594115518630858401528562966654747210059603226854174167089885293443325037575601642972493917206170850167606982754959763238340517112303061860159338843252,
  8418750989667658699002176915397287255545573736409581344286756407294673769558655631280697421038486114474032675426770683881618390775400793937472360685634646600301938501617400663716176870313724277536410172358116696405771680814718873084699145589075276710715002956316326255445768873722839974132299233548347292513257370895985470604240665874872019678847390812474476,
  1759748184788448318352489601459856715298106283635152332631819006769468314675790441127112714977107748306971734955748014972627907166544198768054752486812083555376,
  988797079103740480426203133812518877045225095378578535600542061322468844984103583279939685260434000378648080724524806351828436658595618823171550536596194027116754816961712838152546589715081727956700724012352275564287958864386710104594692199107377087270440042726532476709599252226547860708536621820470283910237,
  34381680679964693116071707765558387936424307727650365188951114047526584952795403345920252523817387653643992222443917248131522931177239368190909293042681055793004138654010694806563767654488528734892743207380833415692896984219197444946445127989406298278988,
  157819675452315970841421258607073628601354757603725588232661671591998447897521718357268953815219472311652803491953699,
  168550390389696202382520842415997434972076377663877580615896119805971329262857351385519693975348984078121169897519846025140459324346201746338257386316486620218415715986277100469048532329385837256274158996163802176,
  170050976587344456940479239809740003710589330889618871168092132138296783502777578369925634329529862390696731146974963669128544161237573726119640280370006624594794698080701492,
  1084170328173883075423146591099935412314470253817925089066100069878346547168284068312783552404827728793060007070955708716708217175266880934954,
  1608409335805983732564706519052184780400440804311744424997906,
  1548710677262826393426752520
]

def atlas22Chunk : Fin 64 → List Nat
  | ⟨0, _⟩ => atlas22Chunk_0
  | ⟨1, _⟩ => atlas22Chunk_1
  | ⟨2, _⟩ => atlas22Chunk_2
  | ⟨3, _⟩ => atlas22Chunk_3
  | ⟨4, _⟩ => atlas22Chunk_4
  | ⟨5, _⟩ => atlas22Chunk_5
  | ⟨6, _⟩ => atlas22Chunk_6
  | ⟨7, _⟩ => atlas22Chunk_7
  | ⟨8, _⟩ => atlas22Chunk_8
  | ⟨9, _⟩ => atlas22Chunk_9
  | ⟨10, _⟩ => atlas22Chunk_10
  | ⟨11, _⟩ => atlas22Chunk_11
  | ⟨12, _⟩ => atlas22Chunk_12
  | ⟨13, _⟩ => atlas22Chunk_13
  | ⟨14, _⟩ => atlas22Chunk_14
  | ⟨15, _⟩ => atlas22Chunk_15
  | ⟨16, _⟩ => atlas22Chunk_16
  | ⟨17, _⟩ => atlas22Chunk_17
  | ⟨18, _⟩ => atlas22Chunk_18
  | ⟨19, _⟩ => atlas22Chunk_19
  | ⟨20, _⟩ => atlas22Chunk_20
  | ⟨21, _⟩ => atlas22Chunk_21
  | ⟨22, _⟩ => atlas22Chunk_22
  | ⟨23, _⟩ => atlas22Chunk_23
  | ⟨24, _⟩ => atlas22Chunk_24
  | ⟨25, _⟩ => atlas22Chunk_25
  | ⟨26, _⟩ => atlas22Chunk_26
  | ⟨27, _⟩ => atlas22Chunk_27
  | ⟨28, _⟩ => atlas22Chunk_28
  | ⟨29, _⟩ => atlas22Chunk_29
  | ⟨30, _⟩ => atlas22Chunk_30
  | ⟨31, _⟩ => atlas22Chunk_31
  | ⟨32, _⟩ => atlas22Chunk_32
  | ⟨33, _⟩ => atlas22Chunk_33
  | ⟨34, _⟩ => atlas22Chunk_34
  | ⟨35, _⟩ => atlas22Chunk_35
  | ⟨36, _⟩ => atlas22Chunk_36
  | ⟨37, _⟩ => atlas22Chunk_37
  | ⟨38, _⟩ => atlas22Chunk_38
  | ⟨39, _⟩ => atlas22Chunk_39
  | ⟨40, _⟩ => atlas22Chunk_40
  | ⟨41, _⟩ => atlas22Chunk_41
  | ⟨42, _⟩ => atlas22Chunk_42
  | ⟨43, _⟩ => atlas22Chunk_43
  | ⟨44, _⟩ => atlas22Chunk_44
  | ⟨45, _⟩ => atlas22Chunk_45
  | ⟨46, _⟩ => atlas22Chunk_46
  | ⟨47, _⟩ => atlas22Chunk_47
  | ⟨48, _⟩ => atlas22Chunk_48
  | ⟨49, _⟩ => atlas22Chunk_49
  | ⟨50, _⟩ => atlas22Chunk_50
  | ⟨51, _⟩ => atlas22Chunk_51
  | ⟨52, _⟩ => atlas22Chunk_52
  | ⟨53, _⟩ => atlas22Chunk_53
  | ⟨54, _⟩ => atlas22Chunk_54
  | ⟨55, _⟩ => atlas22Chunk_55
  | ⟨56, _⟩ => atlas22Chunk_56
  | ⟨57, _⟩ => atlas22Chunk_57
  | ⟨58, _⟩ => atlas22Chunk_58
  | ⟨59, _⟩ => atlas22Chunk_59
  | ⟨60, _⟩ => atlas22Chunk_60
  | ⟨61, _⟩ => atlas22Chunk_61
  | ⟨62, _⟩ => atlas22Chunk_62
  | ⟨63, _⟩ => atlas22Chunk_63
  | ⟨_ + 64, h⟩ => absurd h (by omega)

def W_Atlas22 (w : Word) : Prop :=
  ∃ c : Fin 64, ∃ v ∈ atlas22Chunk c, decWord (unpack64Word v) = w

def B_Atlas22 (w : Word) : Prop :=
  ∃ c : Fin 64, ∃ v ∈ atlas22Chunk c, invWord (decWord (unpack64Word v)) = w

theorem Atlas22_inv_iff (w : Word) : B_Atlas22 w ↔ W_Atlas22 (invWord w) := by
  constructor
  · rintro ⟨c, v, hmem, rfl⟩; exact ⟨c, v, hmem, (invWord_invWord _).symm⟩
  · rintro ⟨c, v, hmem, heq⟩; exact ⟨c, v, hmem, by rw [← invWord_invWord w, heq]⟩

def atlas22ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 67, .neg 49, .neg 56, .pos 1, .pos 49, .neg 55, .neg 74, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .neg 49, .neg 56, .neg 62, .neg 69, .pos 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 80, .pos 1, .pos 68, .neg 49, .neg 56, .neg 62, .pos 1, .pos 56, .pos 49, .neg 67, .neg 75, .neg 94, .neg 101, .neg 112, .neg 1, .pos 11, .neg 10, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 67, .neg 49, .neg 56, .pos 1, .pos 49, .neg 55, .neg 74, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def atlas22ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 77, .pos 69, .pos 62, .pos 56, .pos 49, .neg 85, .neg 91, .neg 97, .neg 106, .neg 119]
  | ⟨1, _⟩ => [.pos 425, .pos 354, .pos 298, .pos 74, .pos 55, .neg 49, .neg 1, .pos 56, .pos 49, .neg 67, .neg 1, .pos 75, .pos 67, .neg 49, .neg 56, .neg 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 68, .neg 49, .neg 56, .neg 62, .neg 1, .pos 69, .pos 62, .pos 56, .pos 49, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 90, .pos 76, .neg 49, .neg 56, .neg 62, .neg 69, .neg 1, .pos 77, .pos 69, .pos 62, .pos 56, .pos 49, .neg 85, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 91, .pos 85, .neg 86, .neg 250]
  | ⟨2, _⟩ => [.pos 100, .pos 93, .pos 88, .pos 74, .pos 55, .neg 49, .neg 1, .pos 56, .pos 49, .neg 67, .neg 1, .pos 75, .pos 67, .neg 49, .neg 56, .neg 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def atlas22ObsM1 : Word := [.pos 1]
def atlas22ObsM2 : Word := [.pos 55]
def atlas22ObsM3 : Word := [.neg 49]
def atlas22ObsPre : Word := [.pos 3, .neg 7]
def atlas22ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def atlas22ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 11, .neg 2, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .pos 49, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .neg 49, .neg 56, .neg 62, .pos 1, .pos 56, .pos 49, .neg 67, .neg 75, .pos 1, .pos 67, .neg 49, .neg 56, .pos 1, .pos 49, .neg 55, .neg 74, .neg 88, .neg 93, .neg 100, .neg 1, .pos 11, .neg 10, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .pos 49, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def atlas22ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 91, .pos 85, .neg 86, .neg 104]
  | ⟨1, _⟩ => [.pos 1, .pos 1, .pos 516, .pos 73, .neg 49, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 55, .neg 1, .pos 74, .pos 55, .neg 49, .neg 1, .pos 56, .pos 49, .neg 67, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 75, .pos 67, .neg 49, .neg 56, .neg 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 68, .neg 49, .neg 56, .neg 62, .neg 1, .pos 69, .pos 62, .pos 56, .pos 49, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 90, .pos 76, .neg 49, .neg 56, .neg 62, .neg 69, .neg 1, .pos 77, .pos 69, .pos 62, .pos 56, .pos 49, .neg 85, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 91, .pos 85, .neg 86, .neg 353]
  | ⟨2, _⟩ => [.pos 1, .pos 1, .pos 92, .pos 73, .neg 49, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 55, .neg 1, .pos 74, .pos 55, .neg 49, .neg 1, .pos 56, .pos 49, .neg 67, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def atlas22ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 74]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .neg 49, .neg 56, .neg 62, .pos 1, .pos 56, .pos 49, .neg 67, .neg 75, .pos 1, .pos 67, .neg 49, .neg 56, .pos 1, .pos 49, .neg 55, .neg 74, .neg 88, .pos 1, .pos 74]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 55, .neg 1, .pos 74]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def atlas22ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 49, .neg 1, .pos 56, .pos 49, .neg 67, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 75, .pos 67, .neg 49, .neg 56, .neg 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 68, .neg 49, .neg 56, .neg 62, .neg 1, .pos 69, .pos 62, .pos 56, .pos 49, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 90, .pos 76, .neg 49, .neg 56, .neg 62, .neg 69, .neg 1, .pos 77, .pos 69, .pos 62, .pos 56, .pos 49, .neg 85, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 91, .pos 85, .neg 86, .neg 297]
  | ⟨1, _⟩ => [.neg 49, .neg 1, .pos 56, .pos 49, .neg 67, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 49, .neg 1, .pos 56, .pos 49, .neg 67, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11, .pos 1, .pos 112, .pos 101, .pos 94, .pos 75, .pos 67, .neg 49, .neg 56, .neg 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 1, .pos 80, .pos 68, .neg 49, .neg 56, .neg 62, .neg 1, .pos 69, .pos 62, .pos 56, .pos 49, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def atlas22ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 75, .pos 67]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .neg 49, .neg 56, .neg 62, .neg 69, .pos 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 80, .pos 1, .pos 68, .neg 49, .neg 56, .neg 62, .pos 1, .pos 56, .pos 49, .neg 67, .neg 75, .neg 94, .pos 1, .pos 75, .pos 67]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 55, .neg 1, .pos 74, .pos 55, .neg 49, .neg 1, .pos 56, .pos 49, .neg 67, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 75, .pos 67]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def atlas22ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 56, .neg 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 80, .pos 68, .neg 49, .neg 56, .neg 62, .neg 1, .pos 69, .pos 62, .pos 56, .pos 49, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 90, .pos 76, .neg 49, .neg 56, .neg 62, .neg 69, .neg 1, .pos 77, .pos 69, .pos 62, .pos 56, .pos 49, .neg 85, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 91, .pos 85, .neg 86, .neg 211]
  | ⟨1, _⟩ => [.neg 56, .neg 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 56, .neg 1, .pos 62, .pos 56, .pos 49, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11, .pos 1, .pos 144, .pos 127, .pos 113, .pos 80, .pos 68, .neg 49, .neg 56, .neg 62, .neg 1, .pos 69, .pos 62, .pos 56, .pos 49, .neg 76, .neg 1, .pos 90, .pos 76, .neg 49, .neg 56, .neg 62, .neg 69, .neg 1, .pos 77, .pos 69, .pos 62, .pos 56, .pos 49, .neg 85, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private def checkAtlas22Packed (v : Nat) : Bool := checkJointNfa4Killed m4_11 atlas22Nfa4EntryNat v
private theorem atlas22Chunk_0_ok : atlas22Chunk_0.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_1_ok : atlas22Chunk_1.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_2_ok : atlas22Chunk_2.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_3_ok : atlas22Chunk_3.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_4_ok : atlas22Chunk_4.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_5_ok : atlas22Chunk_5.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_6_ok : atlas22Chunk_6.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_7_ok : atlas22Chunk_7.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_8_ok : atlas22Chunk_8.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_9_ok : atlas22Chunk_9.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_10_ok : atlas22Chunk_10.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_11_ok : atlas22Chunk_11.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_12_ok : atlas22Chunk_12.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_13_ok : atlas22Chunk_13.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_14_ok : atlas22Chunk_14.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_15_ok : atlas22Chunk_15.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_16_ok : atlas22Chunk_16.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_17_ok : atlas22Chunk_17.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_18_ok : atlas22Chunk_18.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_19_ok : atlas22Chunk_19.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_20_ok : atlas22Chunk_20.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_21_ok : atlas22Chunk_21.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_22_ok : atlas22Chunk_22.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_23_ok : atlas22Chunk_23.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_24_ok : atlas22Chunk_24.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_25_ok : atlas22Chunk_25.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_26_ok : atlas22Chunk_26.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_27_ok : atlas22Chunk_27.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_28_ok : atlas22Chunk_28.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_29_ok : atlas22Chunk_29.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_30_ok : atlas22Chunk_30.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_31_ok : atlas22Chunk_31.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_32_ok : atlas22Chunk_32.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_33_ok : atlas22Chunk_33.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_34_ok : atlas22Chunk_34.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_35_ok : atlas22Chunk_35.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_36_ok : atlas22Chunk_36.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_37_ok : atlas22Chunk_37.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_38_ok : atlas22Chunk_38.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_39_ok : atlas22Chunk_39.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_40_ok : atlas22Chunk_40.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_41_ok : atlas22Chunk_41.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_42_ok : atlas22Chunk_42.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_43_ok : atlas22Chunk_43.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_44_ok : atlas22Chunk_44.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_45_ok : atlas22Chunk_45.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_46_ok : atlas22Chunk_46.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_47_ok : atlas22Chunk_47.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_48_ok : atlas22Chunk_48.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_49_ok : atlas22Chunk_49.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_50_ok : atlas22Chunk_50.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_51_ok : atlas22Chunk_51.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_52_ok : atlas22Chunk_52.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_53_ok : atlas22Chunk_53.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_54_ok : atlas22Chunk_54.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_55_ok : atlas22Chunk_55.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_56_ok : atlas22Chunk_56.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_57_ok : atlas22Chunk_57.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_58_ok : atlas22Chunk_58.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_59_ok : atlas22Chunk_59.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_60_ok : atlas22Chunk_60.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_61_ok : atlas22Chunk_61.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_62_ok : atlas22Chunk_62.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_63_ok : atlas22Chunk_63.all checkAtlas22Packed = true := Eq.refl true
private theorem atlas22Chunk_all_ok (c : Fin 64) : (atlas22Chunk c).all checkAtlas22Packed = true := by
  rcases c with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact atlas22Chunk_0_ok
  | 1, _ => exact atlas22Chunk_1_ok
  | 2, _ => exact atlas22Chunk_2_ok
  | 3, _ => exact atlas22Chunk_3_ok
  | 4, _ => exact atlas22Chunk_4_ok
  | 5, _ => exact atlas22Chunk_5_ok
  | 6, _ => exact atlas22Chunk_6_ok
  | 7, _ => exact atlas22Chunk_7_ok
  | 8, _ => exact atlas22Chunk_8_ok
  | 9, _ => exact atlas22Chunk_9_ok
  | 10, _ => exact atlas22Chunk_10_ok
  | 11, _ => exact atlas22Chunk_11_ok
  | 12, _ => exact atlas22Chunk_12_ok
  | 13, _ => exact atlas22Chunk_13_ok
  | 14, _ => exact atlas22Chunk_14_ok
  | 15, _ => exact atlas22Chunk_15_ok
  | 16, _ => exact atlas22Chunk_16_ok
  | 17, _ => exact atlas22Chunk_17_ok
  | 18, _ => exact atlas22Chunk_18_ok
  | 19, _ => exact atlas22Chunk_19_ok
  | 20, _ => exact atlas22Chunk_20_ok
  | 21, _ => exact atlas22Chunk_21_ok
  | 22, _ => exact atlas22Chunk_22_ok
  | 23, _ => exact atlas22Chunk_23_ok
  | 24, _ => exact atlas22Chunk_24_ok
  | 25, _ => exact atlas22Chunk_25_ok
  | 26, _ => exact atlas22Chunk_26_ok
  | 27, _ => exact atlas22Chunk_27_ok
  | 28, _ => exact atlas22Chunk_28_ok
  | 29, _ => exact atlas22Chunk_29_ok
  | 30, _ => exact atlas22Chunk_30_ok
  | 31, _ => exact atlas22Chunk_31_ok
  | 32, _ => exact atlas22Chunk_32_ok
  | 33, _ => exact atlas22Chunk_33_ok
  | 34, _ => exact atlas22Chunk_34_ok
  | 35, _ => exact atlas22Chunk_35_ok
  | 36, _ => exact atlas22Chunk_36_ok
  | 37, _ => exact atlas22Chunk_37_ok
  | 38, _ => exact atlas22Chunk_38_ok
  | 39, _ => exact atlas22Chunk_39_ok
  | 40, _ => exact atlas22Chunk_40_ok
  | 41, _ => exact atlas22Chunk_41_ok
  | 42, _ => exact atlas22Chunk_42_ok
  | 43, _ => exact atlas22Chunk_43_ok
  | 44, _ => exact atlas22Chunk_44_ok
  | 45, _ => exact atlas22Chunk_45_ok
  | 46, _ => exact atlas22Chunk_46_ok
  | 47, _ => exact atlas22Chunk_47_ok
  | 48, _ => exact atlas22Chunk_48_ok
  | 49, _ => exact atlas22Chunk_49_ok
  | 50, _ => exact atlas22Chunk_50_ok
  | 51, _ => exact atlas22Chunk_51_ok
  | 52, _ => exact atlas22Chunk_52_ok
  | 53, _ => exact atlas22Chunk_53_ok
  | 54, _ => exact atlas22Chunk_54_ok
  | 55, _ => exact atlas22Chunk_55_ok
  | 56, _ => exact atlas22Chunk_56_ok
  | 57, _ => exact atlas22Chunk_57_ok
  | 58, _ => exact atlas22Chunk_58_ok
  | 59, _ => exact atlas22Chunk_59_ok
  | 60, _ => exact atlas22Chunk_60_ok
  | 61, _ => exact atlas22Chunk_61_ok
  | 62, _ => exact atlas22Chunk_62_ok
  | 63, _ => exact atlas22Chunk_63_ok
  | _ + 64, h => omega

private theorem atlas22_obs_diag : ∀ i : Fin 3, W_Atlas22 (atlas22ObsU i ++ atlas22ObsV i)
  | ⟨0, _⟩ => ⟨⟨43, by decide⟩, atlas22Chunk_43[13]'(by decide), List.getElem_mem (l := atlas22Chunk_43) (n := 13) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨51, by decide⟩, atlas22Chunk_51[0]'(by decide), List.getElem_mem (l := atlas22Chunk_51) (n := 0) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨55, by decide⟩, atlas22Chunk_55[2]'(by decide), List.getElem_mem (l := atlas22Chunk_55) (n := 2) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas22_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas22 (atlas22ObsU i ++ atlas22ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨16, by decide⟩, atlas22Chunk_16[1]'(by decide), List.getElem_mem (l := atlas22Chunk_16) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨52, by decide⟩, atlas22Chunk_52[10]'(by decide), List.getElem_mem (l := atlas22Chunk_52) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨28, by decide⟩, atlas22Chunk_28[6]'(by decide), List.getElem_mem (l := atlas22Chunk_28) (n := 6) (by decide), by rfl⟩
private theorem atlas22_obs_ann : ∀ i : Fin 3, B_Atlas22 (atlas22ObsU i ++ ((List.replicate (3 + 1) atlas22ObsM1 ++ [atlas22ObsM2, atlas22ObsM3]).flatten ++ atlas22ObsTail))
  | ⟨0, _⟩ => ⟨⟨8, by decide⟩, atlas22Chunk_8[12]'(by decide), List.getElem_mem (l := atlas22Chunk_8) (n := 12) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨34, by decide⟩, atlas22Chunk_34[9]'(by decide), List.getElem_mem (l := atlas22Chunk_34) (n := 9) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨34, by decide⟩, atlas22Chunk_34[3]'(by decide), List.getElem_mem (l := atlas22Chunk_34) (n := 3) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas22_obs_pre : W_Atlas22 (atlas22ObsPre ++ atlas22ObsTail) :=
  ⟨⟨17, by decide⟩, atlas22Chunk_17[14]'(by decide), List.getElem_mem (l := atlas22Chunk_17) (n := 14) (by decide), by rfl⟩
private theorem atlas22_obs_p1_diag : ∀ i : Fin 3, W_Atlas22 ((atlas22ObsP1 i ++ atlas22ObsM1) ++ atlas22ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨28, by decide⟩, atlas22Chunk_28[13]'(by decide), List.getElem_mem (l := atlas22Chunk_28) (n := 13) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨10, by decide⟩, atlas22Chunk_10[0]'(by decide), List.getElem_mem (l := atlas22Chunk_10) (n := 0) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨56, by decide⟩, atlas22Chunk_56[1]'(by decide), List.getElem_mem (l := atlas22Chunk_56) (n := 1) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas22_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas22 ((atlas22ObsP1 i ++ atlas22ObsM1) ++ atlas22ObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨35, by decide⟩, atlas22Chunk_35[0]'(by decide), List.getElem_mem (l := atlas22Chunk_35) (n := 0) (by decide), by rfl⟩
  · exact ⟨⟨22, by decide⟩, atlas22Chunk_22[8]'(by decide), List.getElem_mem (l := atlas22Chunk_22) (n := 8) (by decide), by rfl⟩
  · exact ⟨⟨40, by decide⟩, atlas22Chunk_40[3]'(by decide), List.getElem_mem (l := atlas22Chunk_40) (n := 3) (by decide), by rfl⟩
private theorem atlas22_obs_p2_diag : ∀ i : Fin 3, W_Atlas22 ((atlas22ObsP2 i ++ atlas22ObsM2) ++ atlas22ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨35, by decide⟩, atlas22Chunk_35[1]'(by decide), List.getElem_mem (l := atlas22Chunk_35) (n := 1) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨4, by decide⟩, atlas22Chunk_4[7]'(by decide), List.getElem_mem (l := atlas22Chunk_4) (n := 7) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨10, by decide⟩, atlas22Chunk_10[4]'(by decide), List.getElem_mem (l := atlas22Chunk_10) (n := 4) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas22_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas22 ((atlas22ObsP2 i ++ atlas22ObsM2) ++ atlas22ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨10, by decide⟩, atlas22Chunk_10[13]'(by decide), List.getElem_mem (l := atlas22Chunk_10) (n := 13) (by decide), by rfl⟩
  · exact ⟨⟨41, by decide⟩, atlas22Chunk_41[7]'(by decide), List.getElem_mem (l := atlas22Chunk_41) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨15, by decide⟩, atlas22Chunk_15[2]'(by decide), List.getElem_mem (l := atlas22Chunk_15) (n := 2) (by decide), by rfl⟩
private theorem atlas22_obs_p3_diag : ∀ i : Fin 3, W_Atlas22 ((atlas22ObsP3 i ++ atlas22ObsM3) ++ atlas22ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨6, by decide⟩, atlas22Chunk_6[2]'(by decide), List.getElem_mem (l := atlas22Chunk_6) (n := 2) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨27, by decide⟩, atlas22Chunk_27[7]'(by decide), List.getElem_mem (l := atlas22Chunk_27) (n := 7) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨52, by decide⟩, atlas22Chunk_52[2]'(by decide), List.getElem_mem (l := atlas22Chunk_52) (n := 2) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas22_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas22 ((atlas22ObsP3 i ++ atlas22ObsM3) ++ atlas22ObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨2, by decide⟩, atlas22Chunk_2[11]'(by decide), List.getElem_mem (l := atlas22Chunk_2) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨35, by decide⟩, atlas22Chunk_35[5]'(by decide), List.getElem_mem (l := atlas22Chunk_35) (n := 5) (by decide), by rfl⟩
  · exact ⟨⟨11, by decide⟩, atlas22Chunk_11[1]'(by decide), List.getElem_mem (l := atlas22Chunk_11) (n := 1) (by decide), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 3` (`1^4`, active `e3`) instantiation on `Asym_R4L6_zc4e1_zc5e3(4031)`! -/
def atlas22ObsE3Schema : EmThreeFactorObsSchema 3 W_Atlas22 B_Atlas22 where
  u := atlas22ObsU; v := atlas22ObsV; hdiag := atlas22_obs_diag; hupper := atlas22_obs_upper
  m1 := atlas22ObsM1; m2 := atlas22ObsM2; m3 := atlas22ObsM3; pre := atlas22ObsPre; tail := atlas22ObsTail
  hann := atlas22_obs_ann; hpre := atlas22_obs_pre
  p1 := atlas22ObsP1; q1 := atlas22ObsQ1; hdiag1 := atlas22_obs_p1_diag; hupper1 := atlas22_obs_p1_upper
  p2 := atlas22ObsP2; q2 := atlas22ObsQ2; hdiag2 := atlas22_obs_p2_diag; hupper2 := atlas22_obs_p2_upper
  p3 := atlas22ObsP3; q3 := atlas22ObsQ3; hdiag3 := atlas22_obs_p3_diag; hupper3 := atlas22_obs_p3_upper

theorem atlas22NFA4_certifies : NFAPromiseCertifies atlas22NFA4 W_Atlas22 B_Atlas22 := by
  constructor
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_11 atlas22Nfa4EntryNat atlas22Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas22Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_11 atlas22Nfa4OpNat (unpack64Word v) hpd.1).mp hc.2.1
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_11 atlas22Nfa4EntryNat atlas22Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas22Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_11 (fun k => (atlas22Nfa4EntryNat k).nfaOp) (invWordNat (unpack64Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 3` instantiation for `Asym_R4L6_zc4e1_zc5e3(4031)`! -/
def atlas22SideBSchema : ActiveEmSideBSchema 3 W_Atlas22 B_Atlas22 where
  obs := atlas22ObsE3Schema
  A4 := atlas22NFA4
  hA4 := atlas22NFA4_certifies

/-- `[机证]` 22ND ATLAS FAMILY `Asym_R4L6_zc4e1_zc5e3(4031)` (`62`c / `76` AST, `1,888` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 3` (`1^4`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic)! -/
theorem theorem_Atlas22_AsymR4L6Zc4E1Zc5E3_rK_ge_4_every_field (K : Type) [FieldK K] :
    utAsymR4L6Zc4E1Zc5E3.isClosed 0 = true ∧
    utAsymR4L6Zc4E1Zc5E3.astSize = 76 ∧
    (∀ w, B_Atlas22 w ↔ W_Atlas22 (invWord w)) ∧
    (∀ w, W_Atlas22 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas22 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas22 B_Atlas22) := by
  refine ⟨utAsymR4L6Zc4E1Zc5E3_isClosed, utAsymR4L6Zc4E1Zc5E3_astSize, Atlas22_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 3 W_Atlas22 B_Atlas22 atlas22ObsE3Schema⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_11 atlas22Nfa4EntryNat atlas22Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas22Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_11 atlas22Nfa4EntryNat atlas22Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas22Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 22ND ATLAS FAMILY CROWN JEWEL (`Asym_R4L6_zc4e1_zc5e3(4031)`, `62`c / `76` AST, `1,888` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 3` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`! -/
theorem theorem_Atlas22_AsymR4L6Zc4E1Zc5E3_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymR4L6Zc4E1Zc5E3.isClosed 0 = true ∧
    utAsymR4L6Zc4E1Zc5E3.astSize = 76 ∧
    (∀ w, B_Atlas22 w ↔ W_Atlas22 (invWord w)) ∧
    (∀ w, W_Atlas22 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas22 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas22 B_Atlas22) ∧
    SignedPromiseCertifies (nfaToNonNeg K atlas22NFA4).rep W_Atlas22 B_Atlas22 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas22 B_Atlas22) ∧
    NonNegPromiseCertifies (nfaToNonNeg K atlas22NFA4) W_Atlas22 B_Atlas22 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas22 B_Atlas22) ∧
    NFAPromiseCertifies atlas22NFA4 W_Atlas22 B_Atlas22 := by
  have hbase := theorem_Atlas22_AsymR4L6Zc4E1Zc5E3_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 3 W_Atlas22 B_Atlas22 atlas22SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track64EAtlas22SideB
