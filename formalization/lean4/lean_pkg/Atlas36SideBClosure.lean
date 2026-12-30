/-!
# Sprint 71E1 Pillar 2 (36th Atlas Family — SMASHING `60,000` UNFILTERED WORDS (`61,014` TOTAL!) & NEW ALL-TIME RECORD `3,658`w!):
# `Cpl_R4L7_zc6e4(8655)` (`46`c / `54` AST, `3,658` Unfiltered Words, Coupled-Left-Quartic Active-`e4` `1^5` Side B)
# Universal Constructive Arbitrary-`m` `e_m` Dichotomy & Exact Side-B `4 = r_K = r_+ = r_NFA` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **UNIVERSAL ARBITRARY-`m` `e_m` DICHOTOMY**: For EVERY `m : Nat` and EVERY `[FieldK K]`,
  `EmThreeFactorObsSchema m W B` forces `4 <= r_K` and `4 <= r_NFA`; over EVERY `[OrderedFieldK K]`,
  `theorem_universal_dormant_vs_active_em_dichotomy` unifies dormant Side A (`r_K = 3 < 4`) and active-`e_m`
  Side B (`4 = r_K = r_+ = r_NFA`) across ALL `m`.
* **36TH ATLAS FAMILY `Cpl_R4L7_zc6e4(8655)` (`46`c / `54` AST, `3,658` UNFILTERED WORDS — NEW ALL-TIME SINGLE-FAMILY RECORD!)**:
  `utCplR4L7Zc6E4 = (lam x. (R_4 x)(L_7 x)) zc6_e4` (zero Church numerals, coupled-left-quartic active-`e4`!)
  stays `K_4`-free (`omega = 3`) across its `+673w / +2,889st` post-`H_7` lag (`W = 1,156 -> 1,829`),
  triggers `28 / 28` `EmThreeFactorObsSchema 4` (`mid = [1, 1, 1, 1, 1, 72, -64]`), and is certified by a
  contracted `158`-custom 4-state NFA (`init = 1, acc = 3`, `0 / 3,658` errors), pushing the Pure-Kernel
  Global Unfiltered Atlas to **`36 / 36` (`61,014 > 60,000` unfiltered words, `0` exceptions, `e1..e10`)**!
-/

namespace Track71E1Atlas36SideB


-- ============================================================================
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
  | zero => exact False.elim (by omega)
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
          | zero => exact False.elim (by omega)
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
          | zero => exact False.elim (by omega)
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
  | zero => exact False.elim (by omega)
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
          · exact False.elim (by omega)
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
-- SECTION 2: CONSTRUCTIVE ARBITRARY-FIELD LINEAR ALGEBRA, NONNEG REPS & NFAs
--   (100% CONSTRUCTIVE: ZERO choice PRINCIPLES, ZERO noncomputable DEFS!)
-- ============================================================================

theorem fin_forall_dn : ∀ {n : Nat} {P : Fin n → Prop},
    (∀ i : Fin n, ¬¬ P i) → ¬¬ (∀ i : Fin n, P i)
  | 0, _, _ => fun h => h (fun i => False.elim (Nat.not_lt_zero _ i.isLt))
  | n + 1, P, hdn => fun hno =>
      hdn ⟨0, Nat.zero_lt_succ n⟩ fun h0 =>
      fin_forall_dn (P := fun i => P i.succ) (fun i => hdn i.succ) fun hrest =>
      hno fun ⟨v, hv⟩ => match v, hv with
        | 0, _ => h0
        | k + 1, hk => hrest ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem fin3_lt_cases {P : Fin 3 → Fin 3 → Prop}
    (h01 : P ⟨0, by decide⟩ ⟨1, by decide⟩)
    (h02 : P ⟨0, by decide⟩ ⟨2, by decide⟩)
    (h12 : P ⟨1, by decide⟩ ⟨2, by decide⟩) :
    ∀ i j : Fin 3, i.val < j.val → P i j
  | ⟨0, _⟩, ⟨1, _⟩, _ => h01
  | ⟨0, _⟩, ⟨2, _⟩, _ => h02
  | ⟨1, _⟩, ⟨2, _⟩, _ => h12
  | ⟨0, _⟩, ⟨0, _⟩, h => False.elim (Nat.lt_irrefl 0 h)
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_lt_zero 1 h)
  | ⟨1, _⟩, ⟨1, _⟩, h => False.elim (Nat.lt_irrefl 1 h)
  | ⟨2, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_lt_zero 2 h)
  | ⟨2, _⟩, ⟨1, _⟩, h => False.elim (Nat.not_lt_zero 1 (Nat.lt_of_succ_lt_succ h))
  | ⟨2, _⟩, ⟨2, _⟩, h => False.elim (Nat.lt_irrefl 2 h)
  | ⟨_ + 3, hi⟩, _, _ => False.elim (by omega)
  | _, ⟨_ + 3, hj⟩, _ => False.elim (by omega)

theorem fin_exists_choice : ∀ {n : Nat} {α : Type} {P : Fin n → α → Prop},
    (∀ i : Fin n, ∃ a : α, P i a) → ∃ f : Fin n → α, ∀ i : Fin n, P i (f i)
  | 0, _, _, _ =>
      ⟨fun i => False.elim (Nat.not_lt_zero _ i.isLt), fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | n + 1, _, P, h => by
      rcases h ⟨0, Nat.zero_lt_succ n⟩ with ⟨a0, ha0⟩
      rcases fin_exists_choice (P := fun i => P i.succ) (fun i => h i.succ) with ⟨f, hf⟩
      refine ⟨fun ⟨v, hv⟩ => match v, hv with
        | 0, _ => a0
        | k + 1, hk => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩, ?_⟩
      intro ⟨v, hv⟩
      cases v with
      | zero => exact ha0
      | succ k => exact hf ⟨k, Nat.lt_of_succ_lt_succ hv⟩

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
        exact Fin.ext (congrArg (@Fin.val (m + 1)) hEq)
      exact Nat.succ_le_succ (fin_inj_le g hginj)

theorem fin_inj_surj : ∀ {r : Nat} (f : Fin r → Fin r), (∀ i j, f i = f j → i = j) →
    ∀ y : Fin r, ∃ x : Fin r, f x = y
  | 0, _, _, y => False.elim (Nat.not_lt_zero _ y.isLt)
  | r + 1, f, hinj, y => by
      let p : Fin (r + 1) := f ⟨r, Nat.lt_succ_self r⟩
      by_cases hyp : y.val = p.val
      · exact ⟨⟨r, Nat.lt_succ_self r⟩, (Fin.ext hyp).symm⟩
      · let g (i : Fin r) : Fin r :=
          let yi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hy : yi.val < p.val then ⟨yi.val, by omega⟩ else ⟨yi.val - 1, by
            have hne : yi.val ≠ p.val := fun h => by
              have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Fin.ext h)
              have : i.val = r := congrArg Fin.val this; omega
            omega⟩
        have hginj : ∀ i j : Fin r, g i = g j → i = j := by
          intro i j hij
          let yi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          let yj := f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          have hnei : yi.val ≠ p.val := fun h => by
            have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Fin.ext h)
            have : i.val = r := congrArg Fin.val this; omega
          have hnej : yj.val ≠ p.val := fun h => by
            have := hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Fin.ext h)
            have : j.val = r := congrArg Fin.val this; omega
          have hval : (g i).val = (g j).val := congrArg Fin.val hij
          have hy_eq : yi = yj := by
            apply Fin.ext
            dsimp only [g] at hval
            by_cases h1 : yi.val < p.val <;> by_cases h2 : yj.val < p.val <;> simp [yi, yj, h1, h2] at hval <;> omega
          have hEq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hy_eq
          exact Fin.ext (congrArg (@Fin.val (r + 1)) hEq)
        let y' : Fin r := if hy : y.val < p.val then ⟨y.val, by omega⟩ else ⟨y.val - 1, by omega⟩
        rcases fin_inj_surj g hginj y' with ⟨x, hx⟩
        refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
        let yx := f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
        have hnex : yx.val ≠ p.val := fun h => by
          have := hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨r, Nat.lt_succ_self r⟩ (Fin.ext h)
          have : x.val = r := congrArg Fin.val this; omega
        have hval : (g x).val = y'.val := congrArg Fin.val hx
        apply Fin.ext
        change yx.val = y.val
        dsimp only [g, y'] at hval
        by_cases h1 : yx.val < p.val <;> by_cases h2 : y.val < p.val <;> simp [yx, h1, h2] at hval <;> omega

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

theorem mul_ne_zero {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  have h2 := congrArg (mul (inv a)) h
  rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h2
  exact hb h2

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
      have h0 : skipFin ⟨q + 1, hq⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [skipFin]
      have hsucc : ∀ k : Fin r, skipFin ⟨q + 1, hq⟩ k.succ = (skipFin p' k).succ := by
        intro k
        by_cases hk : k.val < q
        · have hk1 : k.val + 1 < q + 1 := by omega
          apply Fin.ext; simp [skipFin, p', Fin.succ, hk, hk1]
        · have hk1 : ¬ (k.val + 1 < q + 1) := by omega
          apply Fin.ext; simp [skipFin, p', Fin.succ, hk, hk1]
      rw [h0, sumFin_ext r _ _ (fun k => congrArg f (hsucc k))]
      have hp_eq : p'.succ = ⟨q + 1, hq⟩ := Fin.ext rfl
      rw [hp_eq, ← add_assoc, add_comm (f ⟨0, _⟩) (f ⟨q + 1, hq⟩), add_assoc]

theorem not_not_exists_nz_of_sumFin_ne_zero : ∀ {r : Nat} (f : Fin r → K),
    sumFin r f ≠ zero → ¬¬ ∃ p : Fin r, f p ≠ zero
  | 0, _, h => False.elim (h rfl)
  | r + 1, f, h => fun hno =>
      have h0_nn : ¬¬ (f ⟨0, Nat.zero_lt_succ r⟩ = zero) :=
        fun hne => hno ⟨⟨0, Nat.zero_lt_succ r⟩, hne⟩
      have hrest_nn : ¬¬ (sumFin r (fun i => f i.succ) = zero) :=
        fun hne => not_not_exists_nz_of_sumFin_ne_zero (fun i => f i.succ) hne
          (fun ⟨p, hp⟩ => hno ⟨p.succ, hp⟩)
      h0_nn fun h0 => hrest_nn fun hrest =>
        h (by change add (f ⟨0, Nat.zero_lt_succ r⟩) (sumFin r (fun i => f i.succ)) = zero
              rw [h0, hrest, zero_add])

theorem triangular_mxm_dim_ge : ∀ (r m : Nat) (x y : Fin m → Fin r → K),
    (∀ i : Fin m, dot (x i) (y i) ≠ zero) →
    (∀ i j : Fin m, i.val < j.val → dot (x i) (y j) = zero) →
    m ≤ r
  | 0, 0, _, _, _, _ => Nat.le_refl 0
  | 0, m + 1, x, y, hdiag, _ => False.elim (hdiag ⟨0, Nat.zero_lt_succ m⟩ rfl)
  | r + 1, 0, _, _, _, _ => Nat.zero_le (r + 1)
  | r + 1, m + 1, x, y, hdiag, hupper => by
      by_cases hle : m + 1 ≤ r + 1
      · exact hle
      · exfalso
        let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have hlast_nz : dot (x last) (y last) ≠ zero := hdiag last
        exact not_not_exists_nz_of_sumFin_ne_zero _ hlast_nz fun ⟨p, hp_prod⟩ => by
          have hyp_nz : y last p ≠ zero := fun hy0 => hp_prod (by rw [hy0, mul_zero])
          let invYp : K := inv (y last p)
          let emb (i : Fin m) : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          let x' (i : Fin m) (k : Fin r) : K := x (emb i) (skipFin p k)
          let y' (j : Fin m) (k : Fin r) : K :=
            add (y (emb j) (skipFin p k))
              (neg (mul (mul (y (emb j) p) invYp) (y last (skipFin p k))))
          have hdot_eq : ∀ i j : Fin m, dot (x' i) (y' j) = dot (x (emb i)) (y (emb j)) := by
            intro i j
            have hzero_last : dot (x (emb i)) (y last) = zero := hupper (emb i) last i.isLt
            unfold dot at hzero_last
            rw [sumFin_split_pivot p] at hzero_last
            let Si : K := sumFin r (fun k => mul (x (emb i) (skipFin p k)) (y last (skipFin p k)))
            have hSi : Si = neg (mul (x (emb i) p) (y last p)) := by
              have h1 : add Si (mul (x (emb i) p) (y last p)) = zero := by rw [add_comm]; exact hzero_last
              exact eq_neg_of_add_eq_zero h1
            let c : K := mul (y (emb j) p) invYp
            have hterm : ∀ k : Fin r,
                mul (x' i k) (y' j k) =
                add (mul (x (emb i) (skipFin p k)) (y (emb j) (skipFin p k)))
                  (mul (neg c) (mul (x (emb i) (skipFin p k)) (y last (skipFin p k)))) := by
              intro k
              dsimp only [x', y', c]
              rw [left_distrib, mul_neg, neg_mul]; congr 1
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
          exact hle (Nat.succ_le_succ hih)

def stdBasis {r : Nat} (p : Fin r) : Fin r → K :=
  fun k => if k.val = p.val then one else zero

theorem skipFin_val_ne {r : Nat} (p : Fin (r + 1)) (k : Fin r) :
    (skipFin p k).val ≠ p.val := by
  unfold skipFin
  by_cases h : k.val < p.val <;> simp [h] <;> omega

theorem dot_stdBasis : ∀ {r : Nat} (p : Fin r) (z : Fin r → K),
    dot (stdBasis p) z = z p
  | 0, p, _ => False.elim (Nat.not_lt_zero _ p.isLt)
  | r + 1, p, z => by
      unfold dot
      rw [sumFin_split_pivot p]
      have hp : mul (stdBasis p p) (z p) = z p := by
        unfold stdBasis; simp only [ite_true, one_mul]
      have hrest : sumFin r (fun k => mul (stdBasis p (skipFin p k)) (z (skipFin p k))) = zero := by
        have hzero : ∀ k : Fin r, mul (stdBasis p (skipFin p k)) (z (skipFin p k)) = zero := by
          intro k
          have hne : (skipFin p k).val ≠ p.val := skipFin_val_ne p k
          unfold stdBasis; rw [if_neg hne, zero_mul]
        rw [sumFin_ext r _ _ hzero, sumFin_zero]
      rw [hp, hrest, add_zero]

theorem dot_eq_zero_of_right_zero {r : Nat} (x z : Fin r → K)
    (hz : ∀ p : Fin r, z p = zero) : dot x z = zero := by
  unfold dot
  rw [sumFin_ext r _ (fun _ => zero) (fun p => by rw [hz p, mul_zero]), sumFin_zero]

theorem triangular_right_annihilator_dn {r : Nat}
    (x y : Fin r → Fin r → K) (z : Fin r → K)
    (hdiag : ∀ i : Fin r, dot (x i) (y i) ≠ zero)
    (hupper : ∀ i j : Fin r, i.val < j.val → dot (x i) (y j) = zero)
    (hann : ∀ i : Fin r, dot (x i) z = zero) :
    ¬¬ (∀ p : Fin r, z p = zero) := by
  apply fin_forall_dn
  intro p hzp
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

theorem intCast_zero : intCast K (Int.ofNat 0) = FieldK.zero := rfl
theorem intCast_one : intCast K (Int.ofNat 1) = FieldK.one := FieldK.zero_add FieldK.one

theorem intCast_add_nat (a : Int) (n : Nat) :
    intCast K (Int.add a (Int.ofNat n)) = FieldK.add (intCast K a) (natCast K n) := by
  induction n with
  | zero =>
    have h0 : Int.add a (Int.ofNat 0) = a := Int.add_zero a
    rw [h0]; exact (FieldK.add_zero _).symm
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
    rw [h0]; exact (FieldK.mul_zero _).symm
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

structure DecidableNFA (r : Nat) where
  initB : Fin r → Bool
  acceptB : Fin r → Bool
  transB : Fin r → SignedLetter → Fin r → Bool

def DecidableNFA.toNFA {r : Nat} (D : DecidableNFA r) : PromiseSafeNFA r where
  init := fun q => D.initB q = true
  accept := fun q => D.acceptB q = true
  trans := fun q1 a q2 => D.transB q1 a q2 = true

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

def decNfaToNonNeg (K : Type) [OrderedFieldK K] {r : Nat} (D : DecidableNFA r) :
    NonNegLinearRep K r where
  rep := {
    alpha := fun q => if D.initB q then FieldK.one else FieldK.zero
    mat := fun a q1 q2 => if D.transB q1 a q2 then FieldK.one else FieldK.zero
    omega := fun q => if D.acceptB q then FieldK.one else FieldK.zero
  }
  alpha_nonneg := fun q => by cases h : D.initB q <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]
  mat_nonneg := fun a q1 q2 => by cases h : D.transB q1 a q2 <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]
  omega_nonneg := fun q => by cases h : D.acceptB q <;> simp [h, OrderedFieldK.zero_le_one, OrderedFieldK.le_refl]

theorem theorem_decNfa_compiles_to_nonneg (K : Type) [OrderedFieldK K] {r : Nat}
    (D : DecidableNFA r) (W_pos B_neg : Word → Prop)
    (hcert : NFAPromiseCertifies D.toNFA W_pos B_neg) :
    NonNegPromiseCertifies (decNfaToNonNeg K D) W_pos B_neg := by
  let nn := decNfaToNonNeg K D
  have hbwd_nz : ∀ (w : Word) (q : Fin r),
      (∃ qf, nfaRun D.toNFA q w qf ∧ D.acceptB qf = true) →
      bwdVec nn.rep w q ≠ FieldK.zero := by
    intro w
    induction w with
    | nil =>
      rintro q ⟨qf, rfl, hacc⟩
      change (if D.acceptB q then (FieldK.one : K) else FieldK.zero) ≠ FieldK.zero
      rw [hacc]; simp only [ite_true]; exact FieldK.zero_ne_one.symm
    | cons a rest ih =>
      rintro q ⟨qf, ⟨q1, ht, hrun⟩, hacc⟩
      change FieldK.sumFin r (fun q' => FieldK.mul (nn.rep.mat a q q') (bwdVec nn.rep rest q')) ≠ FieldK.zero
      have hnn_terms : ∀ q', OrderedFieldK.le FieldK.zero (FieldK.mul (nn.rep.mat a q q') (bwdVec nn.rep rest q')) :=
        fun q' => OrderedFieldK.mul_nonneg (nn.mat_nonneg a q q') (bwdVec_nonneg nn rest q')
      have hb1 : bwdVec nn.rep rest q1 ≠ FieldK.zero := ih q1 ⟨qf, hrun, hacc⟩
      have hterm_nz : FieldK.mul (nn.rep.mat a q q1) (bwdVec nn.rep rest q1) ≠ FieldK.zero := by
        change FieldK.mul (if D.transB q a q1 then FieldK.one else FieldK.zero) (bwdVec nn.rep rest q1) ≠ FieldK.zero
        rw [ht]; simp only [ite_true, FieldK.one_mul]; exact hb1
      exact OrderedFieldK.sumFin_ne_zero_of_witness hnn_terms hterm_nz
  have hbwd_z : ∀ (w : Word) (q : Fin r),
      (¬ ∃ qf, nfaRun D.toNFA q w qf ∧ D.acceptB qf = true) →
      bwdVec nn.rep w q = FieldK.zero := by
    intro w
    induction w with
    | nil =>
      intro q hno
      change (if D.acceptB q then (FieldK.one : K) else FieldK.zero) = FieldK.zero
      cases hacc : D.acceptB q with
      | false => rfl
      | true => exact False.elim (hno ⟨q, rfl, hacc⟩)
    | cons a rest ih =>
      intro q hno
      change FieldK.sumFin r (fun q' => FieldK.mul (nn.rep.mat a q q') (bwdVec nn.rep rest q')) = FieldK.zero
      have hzero : ∀ q' : Fin r, FieldK.mul (nn.rep.mat a q q') (bwdVec nn.rep rest q') = FieldK.zero := by
        intro q'
        change FieldK.mul (if D.transB q a q' then FieldK.one else FieldK.zero) (bwdVec nn.rep rest q') = FieldK.zero
        cases ht : D.transB q a q' with
        | false => simp only [Bool.false_eq_true, ite_false, FieldK.zero_mul]
        | true =>
          simp only [ite_true, FieldK.one_mul]
          exact ih q' (fun ⟨qf, hrun, hacc⟩ => hno ⟨qf, ⟨q', ht, hrun⟩, hacc⟩)
      rw [FieldK.sumFin_ext r _ (fun _ => FieldK.zero) hzero, FieldK.sumFin_zero]
  constructor
  · intro w hw
    rcases hcert.1 w hw with ⟨q0, qf, hi, hrun, hacc⟩
    have hsplit := evalRep_split nn.rep [] w
    simp only [List.nil_append, fwdVec] at hsplit
    rw [hsplit]
    unfold FieldK.dot
    have hnn_terms : ∀ q, OrderedFieldK.le FieldK.zero (FieldK.mul (nn.rep.alpha q) (bwdVec nn.rep w q)) :=
      fun q => OrderedFieldK.mul_nonneg (nn.alpha_nonneg q) (bwdVec_nonneg nn w q)
    have hb0 : bwdVec nn.rep w q0 ≠ FieldK.zero := hbwd_nz w q0 ⟨qf, hrun, hacc⟩
    have hterm_nz : FieldK.mul (nn.rep.alpha q0) (bwdVec nn.rep w q0) ≠ FieldK.zero := by
      change FieldK.mul (if D.initB q0 then FieldK.one else FieldK.zero) (bwdVec nn.rep w q0) ≠ FieldK.zero
      rw [hi]; simp only [ite_true, FieldK.one_mul]; exact hb0
    exact OrderedFieldK.sumFin_ne_zero_of_witness hnn_terms hterm_nz
  · intro w hw
    have hno := hcert.2 w hw
    have hsplit := evalRep_split nn.rep [] w
    simp only [List.nil_append, fwdVec] at hsplit
    rw [hsplit]
    unfold FieldK.dot
    have hzero : ∀ q0 : Fin r, FieldK.mul (nn.rep.alpha q0) (bwdVec nn.rep w q0) = FieldK.zero := by
      intro q0
      change FieldK.mul (if D.initB q0 then FieldK.one else FieldK.zero) (bwdVec nn.rep w q0) = FieldK.zero
      cases hi : D.initB q0 with
      | false => simp only [Bool.false_eq_true, ite_false, FieldK.zero_mul]
      | true =>
        simp only [ite_true, FieldK.one_mul]
        exact hbwd_z w q0 (fun ⟨qf, hrun, hacc⟩ => hno ⟨q0, qf, hi, hrun, hacc⟩)
    rw [FieldK.sumFin_ext r _ (fun _ => FieldK.zero) hzero, FieldK.sumFin_zero]

theorem theorem_triangular_Km_rank_ge_m_nfa (m : Nat)
    (W_pos B_neg : Word → Prop) (u v : Fin m → Word)
    (hdiag : ∀ i : Fin m, W_pos (u i ++ v i))
    (hupper : ∀ i j : Fin m, i.val < j.val → B_neg (u i ++ v j)) :
    ∀ r : Nat, r < m → ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_pos B_neg := by
  intro r hrm A ⟨hpos, hneg⟩
  have hex : ∀ i : Fin m, ∃ q : Fin r,
      (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) q) ∧ (∃ qf, nfaRun A q (v i) qf ∧ A.accept qf) := by
    intro i
    rcases hpos _ (hdiag i) with ⟨q0, qf, hi, hr, ha⟩
    rcases (nfaRun_append A q0 qf (u i) (v i)).mp hr with ⟨qm, hru, hrv⟩
    exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
  rcases fin_exists_choice hex with ⟨q, hq_spec⟩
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
  · exact theorem_triangular_Km_rank_ge_m_nfa m W_pos B_neg u v hdiag hupper

theorem theorem_nonneg_promise_ge_chromatic_dn (K : Type) [OrderedFieldK K]
    {r n : Nat} (nn : NonNegLinearRep K r)
    (W_pos B_neg : Word → Prop)
    (u v : Fin n → Word) (E : Fin n → Fin n → Prop)
    (hcert : NonNegPromiseCertifies nn W_pos B_neg)
    (hdiag : ∀ i, W_pos (u i ++ v i))
    (hedge : ∀ i j, E i j → B_neg (u i ++ v j)) :
    ¬¬ ∃ c : Fin n → Fin r, ∀ i j, E i j → c i ≠ c j := by
  have hdn : ∀ i : Fin n, ¬¬ ∃ q : Fin r,
      fwdVec nn.rep (u i) q ≠ FieldK.zero ∧ bwdVec nn.rep (v i) q ≠ FieldK.zero := by
    intro i hno
    have hnz : FieldK.dot (fwdVec nn.rep (u i)) (bwdVec nn.rep (v i)) ≠ FieldK.zero := by
      rw [← evalRep_split]; exact hcert.1 _ (hdiag i)
    exact FieldK.not_not_exists_nz_of_sumFin_ne_zero _ hnz fun ⟨q, hq⟩ =>
      hno ⟨q, fun h0 => hq (by rw [h0, FieldK.zero_mul]), fun h0 => hq (by rw [h0, FieldK.mul_zero])⟩
  intro hnoCol
  exact fin_forall_dn hdn fun hex => by
    rcases fin_exists_choice hex with ⟨c, hc⟩
    apply hnoCol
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

theorem theorem_nfa_promise_ge_chromatic
    {r n : Nat} (A : PromiseSafeNFA r)
    (W_pos B_neg : Word → Prop)
    (u v : Fin n → Word) (E : Fin n → Fin n → Prop)
    (hcert : NFAPromiseCertifies A W_pos B_neg)
    (hdiag : ∀ i, W_pos (u i ++ v i))
    (hedge : ∀ i j, E i j → B_neg (u i ++ v j)) :
    ∃ c : Fin n → Fin r, ∀ i j, E i j → c i ≠ c j := by
  have hex : ∀ i : Fin n, ∃ q : Fin r,
      (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) q) ∧ (∃ qf, nfaRun A q (v i) qf ∧ A.accept qf) := by
    intro i
    rcases hcert.1 _ (hdiag i) with ⟨q0, qf, hi, hr, ha⟩
    rcases (nfaRun_append A q0 qf (u i) (v i)).mp hr with ⟨qm, hru, hrv⟩
    exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
  rcases fin_exists_choice hex with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro i j hij heq
  rcases (hc i).1 with ⟨q0, hi, hru⟩
  rcases (hc j).2 with ⟨qf, hrv, ha⟩
  rw [← heq] at hrv
  exact hcert.2 _ (hedge i j hij) ⟨q0, qf, hi, (nfaRun_append A q0 qf (u i) (v j)).mpr ⟨c i, hru, hrv⟩, ha⟩

inductive UTerm where
  | var (idx : Nat)
  | lam (body : UTerm)
  | app (fn arg : UTerm)
  deriving DecidableEq, Repr

def UTerm.isClosed : UTerm → Nat → Bool
  | .var i, d => Nat.blt i d
  | .lam b, d => b.isClosed (d + 1)
  | .app f a, d => match f.isClosed d with | true => a.isClosed d | false => false

def UTerm.astSize : UTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize


-- ============================================================================
-- SECTION 3: STRICT GMP ARITHMETIC, `Mat3Op` WFA3 & `DecidableNFA 4` EVALUATORS
-- ============================================================================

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
  | .id => if i.val = j.val then FieldK.one else FieldK.zero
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

def nfa4OfOpDec (acc : Mask4) (opFn : SignedLetter → Nfa4Op) : DecidableNFA 4 where
  initB := fun q => m4_1.get q
  acceptB := fun q => acc.get q
  transB := fun q1 a q2 => nfa4OpTrans (opFn a) q1 q2

def nfa4OfOp (acc : Mask4) (opFn : SignedLetter → Nfa4Op) : PromiseSafeNFA 4 :=
  (nfa4OfOpDec acc opFn).toNFA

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
    exact ⟨q0, qf, h0, hrun, hacc⟩
  · rintro ⟨q0, qf, hi, hrun, hacc⟩
    exact ⟨qf, (evalNfa4Aux_get acc opFn w m4_1 qf).mpr ⟨q0, hi, hrun⟩, hacc⟩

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




-- ============================================================================
-- SECTION 4: OCTAL TABLES & RADIX-TRIE 12-BIT `T2048` SIGNED NFA4 ENGINE
-- ============================================================================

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


-- SECTION 7: RADIX-TRIE 12-BIT UNPACKER + ZERO-CHECK SIGNED `T2048` NFA4 ENGINE
--   (`3.13x` PURE-KERNEL PREFIX SHARING + FUSED `div/mod 2` + ZERO TABLE CHECK!)
-- ============================================================================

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

theorem evalNfa4AuxNat_append (f : Nat → Nfa4Op) (ns1 ns2 : List Nat) (m : Mask4) :
    evalNfa4AuxNat f m (ns1 ++ ns2) = evalNfa4AuxNat f (evalNfa4AuxNat f m ns1) ns2 := by
  induction ns1 generalizing m with
  | nil => rfl
  | cons k rest ih =>
      simp only [List.cons_append, evalNfa4AuxNat_cons]
      exact ih (stepMask4 (f k) m)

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

/-- Zero-`blt` stack step for `+1` (`k = 2`). -/
def fastAtomPos1 : Stack → Stack
  | [] => []
  | [0] => [1, 0]
  | 0 :: 0 :: tail => 0 :: tail
  | 0 :: 1 :: tail => 1 :: 0 :: tail
  | 0 :: (t + 2) :: tail => 1 :: 0 :: (t + 2) :: tail
  | 1 :: rest => 1 :: 1 :: rest
  | (h + 2) :: rest => (h + 2) :: rest

/-- Zero-`blt` stack step for `-1` (`k = 1`). -/
def fastAtomNeg1 : Stack → Stack
  | [] => []
  | 0 :: rest => 0 :: 0 :: rest
  | 1 :: [] => [1]
  | 1 :: [0] => [0]
  | 1 :: 0 :: 0 :: tail => 0 :: 1 :: 0 :: tail
  | 1 :: 0 :: 1 :: tail => 0 :: 1 :: 1 :: tail
  | 1 :: 0 :: (v + 2) :: tail => 0 :: (v + 2) :: tail
  | 1 :: (u + 1) :: tail => (u + 1) :: tail
  | (h + 2) :: rest => (h + 2) :: rest

theorem fastAtomPos1_eq : ∀ s, fastAtomPos1 s = fastAtomPos 1 s
  | [] => rfl
  | [0] => rfl
  | 0 :: 0 :: _ => rfl
  | 0 :: 1 :: _ => rfl
  | 0 :: (t + 2) :: _ => by
      have h1 : Nat.blt (t + 2) 1 = false := by cases h : Nat.blt (t + 2) 1; rfl; have := Nat.blt_eq.mp h; omega
      have h2 : Nat.beq (t + 2) 1 = false := by cases h : Nat.beq (t + 2) 1; rfl; have := Nat.beq_eq.mp h; omega
      simp only [fastAtomPos1, fastAtomPos, h1, h2]
  | 1 :: _ => rfl
  | (h + 2) :: _ => by
      have h1 : Nat.blt 1 (h + 2) = true := Nat.blt_eq.mpr (by omega)
      simp only [fastAtomPos1, fastAtomPos, h1]

theorem fastAtomNeg1_eq : ∀ s, fastAtomNeg1 s = fastAtomNeg 1 s
  | [] => rfl
  | 0 :: _ => rfl
  | 1 :: [] => rfl
  | 1 :: [0] => rfl
  | 1 :: 0 :: 0 :: _ => rfl
  | 1 :: 0 :: 1 :: _ => rfl
  | 1 :: 0 :: (v + 2) :: _ => by
      have h1 : Nat.ble (v + 2) 1 = false := by cases h : Nat.ble (v + 2) 1; rfl; have := Nat.ble_eq.mp h; omega
      simp only [fastAtomNeg1, fastAtomNeg, show Nat.blt 1 1 = false from rfl, h1]
  | 1 :: (_ + 1) :: _ => rfl
  | (h + 2) :: _ => by
      have h1 : Nat.blt 1 (h + 2) = true := Nat.blt_eq.mpr (by omega)
      simp only [fastAtomNeg1, fastAtomNeg, h1]

structure T2048 (α : Type) where
  lo : T1024 α
  hi : T1024 α

def getT2048 {α : Type} (t : T2048 α) (d : α) (k : Nat) : α :=
  match Nat.blt k 1024 with
  | true => getT1024 t.lo d k
  | false => withStrictNat (Nat.sub k 1024) fun k' => getT1024 t.hi d k'

def getT512Unchecked {α : Type} (t : T512 α) (k : Nat) : α :=
  withStrictNat (Nat.mod k 64) fun r =>
  match Nat.div k 64 with
  | 0 => getT64 t.c0 r | 1 => getT64 t.c1 r | 2 => getT64 t.c2 r | 3 => getT64 t.c3 r
  | 4 => getT64 t.c4 r | 5 => getT64 t.c5 r | 6 => getT64 t.c6 r | _ => getT64 t.c7 r

/-- Signed-pair NFA4 table entry for unsigned letter `a`: `posOp` for `+a` (`k=2a`), `negOp` for `-a` (`k=2a-1`).
    Guarantees inverse duality `(invNat k)` SYMBOLICALLY with ZERO table-consistency kernel scan! -/
structure Nfa4SignedOp where
  posOp : Nfa4Op
  negOp : Nfa4Op

def signedOpAt (fS : Nat → Nfa4SignedOp) (k : Nat) : Nfa4Op :=
  match k with
  | 0 => .id
  | k' + 1 =>
      match Nat.beq (Nat.mod (k' + 1) 2) 0 with
      | true => (fS (Nat.div (k' + 1) 2)).posOp
      | false => (fS (Nat.add (Nat.div (k' + 1) 2) 1)).negOp

theorem signedOpAt_even (fS : Nat → Nfa4SignedOp) {k : Nat} (hk : 1 ≤ k)
    (he : Nat.beq (Nat.mod k 2) 0 = true) :
    signedOpAt fS k = (fS (Nat.div k 2)).posOp ∧
    signedOpAt fS (invNat k) = (fS (Nat.div k 2)).negOp := by
  have hm : k % 2 = 0 := Nat.beq_eq.mp he
  cases k with
  | zero => exact False.elim (by omega)
  | succ k' =>
      constructor
      · dsimp only [signedOpAt]; rw [he]
      · have hnz : Nat.beq (k' + 1) 0 = false := rfl
        have hinv : invNat (k' + 1) = k' := by
          unfold invNat; rw [hnz, he]; change (k' + 1) - 1 = k'; omega
        rw [hinv]
        cases k' with
        | zero => exact False.elim (by omega)
        | succ k'' =>
            have hodd : Nat.beq (Nat.mod (k'' + 1) 2) 0 = false := by
              cases hb : Nat.beq (Nat.mod (k'' + 1) 2) 0
              · rfl
              · have h0 := Nat.beq_eq.mp hb; change (k'' + 1) % 2 = 0 at h0; omega
            have hdiv : Nat.add (Nat.div (k'' + 1) 2) 1 = Nat.div (k'' + 2) 2 := by
              change (k'' + 1) / 2 + 1 = (k'' + 2) / 2; omega
            dsimp only [signedOpAt]; rw [hodd, hdiv]

theorem signedOpAt_odd (fS : Nat → Nfa4SignedOp) {k : Nat} (hk : 1 ≤ k)
    (ho : Nat.beq (Nat.mod k 2) 0 = false) :
    signedOpAt fS k = (fS (Nat.add (Nat.div k 2) 1)).negOp ∧
    signedOpAt fS (invNat k) = (fS (Nat.add (Nat.div k 2) 1)).posOp := by
  have hm : k % 2 ≠ 0 := fun h => by
    have h1 : Nat.beq (Nat.mod k 2) 0 = true := Nat.beq_eq.mpr h
    rw [h1] at ho; cases ho
  cases k with
  | zero => exact False.elim (by omega)
  | succ k' =>
      constructor
      · dsimp only [signedOpAt]; rw [ho]
      · have hnz : Nat.beq (k' + 1) 0 = false := rfl
        have hinv : invNat (k' + 1) = k' + 2 := by
          unfold invNat; rw [hnz, ho]; rfl
        rw [hinv]
        have hev : Nat.beq (Nat.mod (k' + 2) 2) 0 = true := Nat.beq_eq.mpr (show (k' + 2) % 2 = 0 by omega)
        have hdiv : Nat.div (k' + 2) 2 = Nat.add (Nat.div (k' + 1) 2) 1 := by
          change (k' + 2) / 2 = (k' + 1) / 2 + 1; omega
        dsimp only [signedOpAt]; rw [hev, hdiv]

/-- Zero-lookup reverse NFA4 evaluator on pre-extracted `List Nfa4Op` (with `m4_0` short-circuit!). -/
def evalNfa4Ops : Mask4 → List Nfa4Op → Mask4
  | m, [] => m
  | m, op :: rest =>
      let m' := stepMask4 op m
      if m'.isZero then m4_0 else evalNfa4Ops m' rest

theorem evalNfa4Ops_m4_0 : ∀ ops : List Nfa4Op, evalNfa4Ops m4_0 ops = m4_0
  | [] => rfl
  | op :: rest => by
      dsimp only [evalNfa4Ops]
      have h0 : stepMask4 op m4_0 = m4_0 := by cases op <;> rfl
      rw [h0]; rfl

theorem evalNfa4Ops_cons (op : Nfa4Op) (ops : List Nfa4Op) (m : Mask4) :
    evalNfa4Ops m (op :: ops) = evalNfa4Ops (stepMask4 op m) ops := by
  dsimp only [evalNfa4Ops]
  cases hz : (stepMask4 op m).isZero with
  | true =>
      have hm0 : stepMask4 op m = m4_0 := Mask4.eq_m4_0_of_isZero hz
      rw [hm0]; simp only [ite_true]; exact (evalNfa4Ops_m4_0 ops).symm
  | false => simp only [Bool.false_eq_true, ite_false]

/-- Fused forward pass sharing ONE `Nat.div/mod 2` between stack step & signed-pair NFA4 lookup! -/
def fwdSignedKilled (fS : Nat → Nfa4SignedOp) :
    List Nat → Bool → Stack → Mask4 → (Bool × Stack × Mask4)
  | [], ok, stk, m4 => (ok, stk, m4)
  | 0 :: rest, _, stk, m4 => fwdSignedKilled fS rest false (fastAtomPos 0 stk) m4
  | 1 :: rest, ok, stk, m4 => fwdSignedKilled fS rest ok (fastAtomNeg1 stk) m4
  | 2 :: rest, ok, stk, m4 => fwdSignedKilled fS rest ok (fastAtomPos1 stk) m4
  | (n + 3) :: rest, ok, stk, m4 =>
      withStrictNat (Nat.div (n + 3) 2) fun q =>
      match Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true => fwdSignedKilled fS rest ok (fastAtomPos q stk) (stepMask4 (fS q).posOp m4)
      | false =>
          withStrictNat (Nat.add q 1) fun a =>
            fwdSignedKilled fS rest ok (fastAtomNeg a stk) (stepMask4 (fS a).negOp m4)

def fwdSignedUnkilled (fS : Nat → Nfa4SignedOp) :
    List Nat → Bool → Stack → Mask4 → List Nfa4Op → (Bool × Stack × Mask4 × Bool × List Nfa4Op)
  | [], ok, stk, m4, ops => (ok, stk, m4, false, ops)
  | 0 :: rest, _, stk, m4, ops => fwdSignedUnkilled fS rest false (fastAtomPos 0 stk) m4 ops
  | 1 :: rest, ok, stk, m4, ops => fwdSignedUnkilled fS rest ok (fastAtomNeg1 stk) m4 ops
  | 2 :: rest, ok, stk, m4, ops => fwdSignedUnkilled fS rest ok (fastAtomPos1 stk) m4 ops
  | (n + 3) :: rest, ok, stk, m4, ops =>
      withStrictNat (Nat.div (n + 3) 2) fun q =>
      match Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true =>
          let stk' := fastAtomPos q stk
          match fS q with
          | ⟨opN, .zero⟩ =>
              let (ok2, stk2, m42) := fwdSignedKilled fS rest ok stk' (stepMask4 opN m4)
              (ok2, stk2, m42, true, [])
          | ⟨opN, .id⟩ => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) ops
          | ⟨opN, invN⟩ => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) (invN :: ops)
      | false =>
          withStrictNat (Nat.add q 1) fun a =>
          let stk' := fastAtomNeg a stk
          match fS a with
          | ⟨.zero, opN⟩ =>
              let (ok2, stk2, m42) := fwdSignedKilled fS rest ok stk' (stepMask4 opN m4)
              (ok2, stk2, m42, true, [])
          | ⟨.id, opN⟩ => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) ops
          | ⟨invN, opN⟩ => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) (invN :: ops)

def fwdSignedSeg (fS : Nat → Nfa4SignedOp) (ns : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4)
    (rk : Bool) (ops : List Nfa4Op) : (Bool × Stack × Mask4 × Bool × List Nfa4Op) :=
  match rk with
  | true =>
      let (ok2, stk2, m42) := fwdSignedKilled fS ns ok stk m4
      (ok2, stk2, m42, true, [])
  | false => fwdSignedUnkilled fS ns ok stk m4 ops

theorem fwdSignedKilled_spec (fS : Nat → Nfa4SignedOp) (h1 : fS 1 = ⟨.id, .id⟩) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4),
      let r := fwdSignedKilled fS ns ok stk m4
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2 = evalNfa4AuxNat (signedOpAt fS) m4 ns
  | [], ok, stk, m4 => by simp [fwdSignedKilled, decWord, evalWord, evalNfa4AuxNat]
  | 0 :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]
      have ih := fwdSignedKilled_spec fS h1 rest false (fastAtomPos 0 stk) m4
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
      · rw [ih.2.1, fastAtomPos_eq]; rfl
      · rw [ih.2.2, evalNfa4AuxNat_cons]; rfl
  | 1 :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]
      have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomNeg1 stk) m4
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2, evalNfa4AuxNat_cons]; dsimp only [signedOpAt]; rw [h1]; rfl
  | 2 :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]
      have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomPos1 stk) m4
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2, evalNfa4AuxNat_cons]; dsimp only [signedOpAt]; rw [h1]; rfl
  | (n + 3) :: rest, ok, stk, m4 => by
      dsimp only [fwdSignedKilled]; rw [withStrictNat_eq]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      cases hp : Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true =>
          dsimp only
          have hs := signedOpAt_even fS (k := n + 3) (by omega) hp
          have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomPos (Nat.div (n + 3) 2) stk) (stepMask4 (fS (Nat.div (n + 3) 2)).posOp m4)
          refine ⟨?_, ?_, ?_⟩
          · rw [ih.1]; simp [List.all, hb]
          · rw [ih.2.1, fastAtomPos_eq]; unfold decWord; rw [List.map_cons, evalWord]; unfold decLetter; rw [hp]; rfl
          · rw [ih.2.2, evalNfa4AuxNat_cons, hs.1]
      | false =>
          dsimp only; rw [withStrictNat_eq]
          have hs := signedOpAt_odd fS (k := n + 3) (by omega) hp
          have ih := fwdSignedKilled_spec fS h1 rest ok (fastAtomNeg (Nat.add (Nat.div (n + 3) 2) 1) stk) (stepMask4 (fS (Nat.add (Nat.div (n + 3) 2) 1)).negOp m4)
          refine ⟨?_, ?_, ?_⟩
          · rw [ih.1]; simp [List.all, hb]
          · rw [ih.2.1, fastAtomNeg_eq]; unfold decWord; rw [List.map_cons, evalWord]; unfold decLetter; rw [hp]; rfl
          · rw [ih.2.2, evalNfa4AuxNat_cons, hs.1]

theorem fwdSignedUnkilled_spec (fS : Nat → Nfa4SignedOp) (h1 : fS 1 = ⟨.id, .id⟩) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4) (ops : List Nfa4Op),
      let r := fwdSignedUnkilled fS ns ok stk m4 ops
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalNfa4AuxNat (signedOpAt fS) m4 ns ∧
      (r.2.2.2.1 = true → ∃ k ∈ ns, signedOpAt fS (invNat k) = .zero) ∧
      (r.2.2.2.1 = false → ∀ m, evalNfa4Ops m r.2.2.2.2 = evalNfa4Ops (evalNfa4AuxNat (signedOpAt fS) m (invWordNat ns)) ops)
  | [], ok, stk, m4, ops => by
      simp [fwdSignedUnkilled, decWord, evalWord, evalNfa4AuxNat, invWordNat]
  | 0 :: rest, ok, stk, m4, ops => by
      dsimp only [fwdSignedUnkilled]
      have ih := fwdSignedUnkilled_spec fS h1 rest false (fastAtomPos 0 stk) m4 ops
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
      · rw [ih.2.1, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, evalNfa4AuxNat_cons]; rfl
      · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf0 m
        rw [ih.2.2.2.2 hf0 m]
        have happ : invWordNat (0 :: rest) = invWordNat rest ++ [invNat 0] := by simp [invWordNat, List.reverse_cons]
        rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons]; rfl
  | 1 :: rest, ok, stk, m4, ops => by
      dsimp only [fwdSignedUnkilled]
      have ih := fwdSignedUnkilled_spec fS h1 rest ok (fastAtomNeg1 stk) m4 ops
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2.1, evalNfa4AuxNat_cons]; dsimp only [signedOpAt]; rw [h1]; rfl
      · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf0 m
        rw [ih.2.2.2.2 hf0 m]
        have happ : invWordNat (1 :: rest) = invWordNat rest ++ [invNat 1] := by simp [invWordNat, List.reverse_cons]
        have hinv1 : signedOpAt fS (invNat 1) = .id := by change (fS 1).posOp = .id; rw [h1]
        rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv1]; rfl
  | 2 :: rest, ok, stk, m4, ops => by
      dsimp only [fwdSignedUnkilled]
      have ih := fwdSignedUnkilled_spec fS h1 rest ok (fastAtomPos1 stk) m4 ops
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, evalNfa4AuxNat_cons]; dsimp only [signedOpAt]; rw [h1]; rfl
      · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf0 m
        rw [ih.2.2.2.2 hf0 m]
        have happ : invWordNat (2 :: rest) = invWordNat rest ++ [invNat 2] := by simp [invWordNat, List.reverse_cons]
        have hinv2 : signedOpAt fS (invNat 2) = .id := by change (fS 1).negOp = .id; rw [h1]
        rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv2]; rfl
  | (n + 3) :: rest, ok, stk, m4, ops => by
      dsimp only [fwdSignedUnkilled]; rw [withStrictNat_eq]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      have step_op : ∀ (opN invN : Nfa4Op) (stk' : Stack)
          (hstk : stk' = stepLetter (decLetter (n + 3)) stk)
          (hfwd : signedOpAt fS (n + 3) = opN)
          (hinv : signedOpAt fS (invNat (n + 3)) = invN),
          let r :=
            match invN with
            | .zero =>
                let (ok2, stk2, m42) := fwdSignedKilled fS rest ok stk' (stepMask4 opN m4)
                (ok2, stk2, m42, true, [])
            | .id => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) ops
            | invN => fwdSignedUnkilled fS rest ok stk' (stepMask4 opN m4) (invN :: ops)
          r.1 = (ok && ((n + 3) :: rest).all (fun k => Nat.ble 1 k)) ∧
          r.2.1 = evalWord (decWord ((n + 3) :: rest)) stk ∧
          r.2.2.1 = evalNfa4AuxNat (signedOpAt fS) m4 ((n + 3) :: rest) ∧
          (r.2.2.2.1 = true → ∃ k ∈ (n + 3) :: rest, signedOpAt fS (invNat k) = .zero) ∧
          (r.2.2.2.1 = false → ∀ m, evalNfa4Ops m r.2.2.2.2 = evalNfa4Ops (evalNfa4AuxNat (signedOpAt fS) m (invWordNat ((n + 3) :: rest))) ops) := by
        intro opN invN stk' hstk hfwd hinv
        cases invN with
        | zero =>
            dsimp only
            have ih := fwdSignedKilled_spec fS h1 rest ok stk' (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, fun _ => ⟨n + 3, List.Mem.head _, hinv⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, hstk]; rfl
            · rw [ih.2.2, evalNfa4AuxNat_cons, hfwd]
        | id =>
            dsimp only
            have ih := fwdSignedUnkilled_spec fS h1 rest ok stk' (stepMask4 opN m4) ops
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, hstk]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfwd]
            · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf0 m
              rw [ih.2.2.2.2 hf0 m]
              have happ : invWordNat ((n + 3) :: rest) = invWordNat rest ++ [invNat (n + 3)] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv]; rfl
        | full =>
            dsimp only
            have ih := fwdSignedUnkilled_spec fS h1 rest ok stk' (stepMask4 opN m4) (.full :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, hstk]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfwd]
            · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf0 m
              rw [ih.2.2.2.2 hf0 m, evalNfa4Ops_cons]
              have happ : invWordNat ((n + 3) :: rest) = invWordNat rest ++ [invNat (n + 3)] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv]; rfl
        | mat r0 r1 r2 r3 =>
            dsimp only
            have ih := fwdSignedUnkilled_spec fS h1 rest ok stk' (stepMask4 opN m4) ((.mat r0 r1 r2 r3) :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, hstk]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfwd]
            · intro ht; rcases ih.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf0 m
              rw [ih.2.2.2.2 hf0 m, evalNfa4Ops_cons]
              have happ : invWordNat ((n + 3) :: rest) = invWordNat rest ++ [invNat (n + 3)] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalNfa4AuxNat_append, evalNfa4AuxNat_cons, hinv]; rfl
      cases hp : Nat.beq (Nat.mod (n + 3) 2) 0 with
      | true =>
          dsimp only
          have hs := signedOpAt_even fS (k := n + 3) (by omega) hp
          have hstk : fastAtomPos (Nat.div (n + 3) 2) stk = stepLetter (decLetter (n + 3)) stk := by
            rw [fastAtomPos_eq]; unfold decLetter; rw [hp]; rfl
          cases hfe : fS (Nat.div (n + 3) 2) with
          | mk opN invN =>
              rw [hfe] at hs
              have hres := step_op opN invN (fastAtomPos (Nat.div (n + 3) 2) stk) hstk hs.1 hs.2
              cases invN <;> exact hres
      | false =>
          dsimp only; rw [withStrictNat_eq]
          have hs := signedOpAt_odd fS (k := n + 3) (by omega) hp
          have hstk : fastAtomNeg (Nat.add (Nat.div (n + 3) 2) 1) stk = stepLetter (decLetter (n + 3)) stk := by
            rw [fastAtomNeg_eq]; unfold decLetter; rw [hp]; rfl
          cases hfe : fS (Nat.add (Nat.div (n + 3) 2) 1) with
          | mk invN opN =>
              rw [hfe] at hs
              have hres := step_op opN invN (fastAtomNeg (Nat.add (Nat.div (n + 3) 2) 1) stk) hstk hs.1 hs.2
              cases invN <;> exact hres

/-- Left-child / right-sibling binary Radix Prefix Trie (`WordTrie`): zero nested `List`s! -/
inductive WordTrie where
  | nil : WordTrie
  | node (edge : Nat) (here : Bool) (child : WordTrie) (sib : WordTrie) : WordTrie

/-- Exact word membership in a Radix Prefix Trie. -/
inductive TrieMem : List Nat → WordTrie → Prop where
  | here (e : Nat) (c s : WordTrie) : TrieMem (unpack72Word e) (.node e true c s)
  | child (e : Nat) (h : Bool) (c s : WordTrie) (w : List Nat) :
      TrieMem w c → TrieMem (unpack72Word e ++ w) (.node e h c s)
  | sib (e : Nat) (h : Bool) (c s : WordTrie) (w : List Nat) :
      TrieMem w s → TrieMem w (.node e h c s)

def checkLeafState (acc : Mask4) (ok : Bool) (stk : Stack) (m4 : Mask4) (rk : Bool) (ops : List Nfa4Op) : Bool :=
  if ok then
    match stackCmp3 [0] stk with
    | .neg =>
        if acc.hit m4 then
          if rk then true else !(acc.hit (evalNfa4Ops m4_1 ops))
        else false
    | _ => false
  else false

/-- Pure-kernel structural Radix-Trie verifier (`3.13x` prefix sharing!). -/
def checkTrieNfa4 (acc : Mask4) (fS : Nat → Nfa4SignedOp) :
    WordTrie → Bool → Stack → Mask4 → Bool → List Nfa4Op → Bool
  | .nil, _, _, _, _, _ => true
  | .node e here child sib, ok, stk, m4, rk, ops =>
      match fwdSignedSeg fS (unpack72Word e) ok stk m4 rk ops with
      | (ok', stk', m4', rk', ops') =>
          let okHere := if here then checkLeafState acc ok' stk' m4' rk' ops' else true
          if okHere then
            if checkTrieNfa4 acc fS child ok' stk' m4' rk' ops' then
              checkTrieNfa4 acc fS sib ok stk m4 rk ops
            else false
          else false

theorem decWord_append (ns1 ns2 : List Nat) :
    decWord (ns1 ++ ns2) = decWord ns1 ++ decWord ns2 :=
  List.map_append

theorem invWordNat_append (ns1 ns2 : List Nat) :
    invWordNat (ns1 ++ ns2) = invWordNat ns2 ++ invWordNat ns1 := by
  simp [invWordNat, List.reverse_append, List.map_append]

theorem checkTrieNfa4_sound_aux (acc : Mask4) (fS : Nat → Nfa4SignedOp) (h1 : fS 1 = ⟨.id, .id⟩) :
    ∀ (t : WordTrie) (pref : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4) (rk : Bool) (ops : List Nfa4Op),
      ok = pref.all (fun k => Nat.ble 1 k) →
      stk = evalWord (decWord pref) [0] →
      m4 = evalNfa4AuxNat (signedOpAt fS) m4_1 pref →
      (rk = true → ∃ k ∈ pref, signedOpAt fS (invNat k) = .zero) →
      (rk = false → ∀ m, evalNfa4Ops m ops = evalNfa4AuxNat (signedOpAt fS) m (invWordNat pref)) →
      checkTrieNfa4 acc fS t ok stk m4 rk ops = true →
      ∀ w, TrieMem w t →
        checkPdNatWord (pref ++ w) = true ∧
        evalNfa4Nat acc (signedOpAt fS) (pref ++ w) = true ∧
        evalNfa4Nat acc (signedOpAt fS) (invWordNat (pref ++ w)) = false := by
  intro t
  induction t with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | node e here child sib ihC ihS =>
      intro pref ok stk m4 rk ops hok hstk hm4 hrkt hrkf hchk w hw
      dsimp only [checkTrieNfa4] at hchk
      rcases hseg : fwdSignedSeg fS (unpack72Word e) ok stk m4 rk ops with ⟨ok', stk', m4', rk', ops'⟩
      rw [hseg] at hchk; dsimp only at hchk
      have hInv' :
          ok' = (pref ++ unpack72Word e).all (fun k => Nat.ble 1 k) ∧
          stk' = evalWord (decWord (pref ++ unpack72Word e)) [0] ∧
          m4' = evalNfa4AuxNat (signedOpAt fS) m4_1 (pref ++ unpack72Word e) ∧
          (rk' = true → ∃ k ∈ pref ++ unpack72Word e, signedOpAt fS (invNat k) = .zero) ∧
          (rk' = false → ∀ m, evalNfa4Ops m ops' = evalNfa4AuxNat (signedOpAt fS) m (invWordNat (pref ++ unpack72Word e))) := by
        cases rk with
        | true =>
            dsimp only [fwdSignedSeg] at hseg
            rcases hk : fwdSignedKilled fS (unpack72Word e) ok stk m4 with ⟨a, b, c⟩
            rw [hk] at hseg; cases hseg
            have hs := fwdSignedKilled_spec fS h1 (unpack72Word e) ok stk m4
            rw [hk] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, fun hf => by cases hf⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2, hm4, evalNfa4AuxNat_append]
            · intro _; rcases hrkt rfl with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_left _ hkm, hkz⟩
        | false =>
            dsimp only [fwdSignedSeg] at hseg
            have hs := fwdSignedUnkilled_spec fS h1 (unpack72Word e) ok stk m4 ops
            rw [hseg] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2.1, hm4, evalNfa4AuxNat_append]
            · intro ht; rcases hs.2.2.2.1 ht with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_right _ hkm, hkz⟩
            · intro hf m
              rw [hs.2.2.2.2 hf m, hrkf rfl, invWordNat_append, evalNfa4AuxNat_append]
      cases hHereB : (if here then checkLeafState acc ok' stk' m4' rk' ops' else true) with
      | false => rw [hHereB] at hchk; cases hchk
      | true =>
          rw [hHereB] at hchk; simp only [ite_true] at hchk
          cases hCB : checkTrieNfa4 acc fS child ok' stk' m4' rk' ops' with
          | false => rw [hCB] at hchk; cases hchk
          | true =>
              rw [hCB] at hchk; simp only [ite_true] at hchk
              cases hw with
              | here =>
                  simp only [ite_true] at hHereB
                  unfold checkLeafState at hHereB
                  cases ok' with
                  | false => cases hHereB
                  | true =>
                      simp only [ite_true] at hHereB
                      cases hcmp : stackCmp3 [0] stk' with
                      | zero => rw [hcmp] at hHereB; cases hHereB
                      | pos => rw [hcmp] at hHereB; cases hHereB
                      | neg =>
                          rw [hcmp] at hHereB
                          cases hacc : acc.hit m4' with
                          | false => rw [hacc] at hHereB; cases hHereB
                          | true =>
                              rw [hacc] at hHereB; simp only [ite_true] at hHereB
                              refine ⟨?_, ?_, ?_⟩
                              · unfold checkPdNatWord isStrictPdBool
                                rw [← hInv'.1, ← hInv'.2.1, hcmp]; rfl
                              · unfold evalNfa4Nat; rw [← hInv'.2.2.1]; exact hacc
                              · cases rk' with
                                | true =>
                                    rcases hInv'.2.2.2.1 rfl with ⟨k, hkm, hkz⟩
                                    have hmI : invNat k ∈ invWordNat (pref ++ unpack72Word e) := by
                                      unfold invWordNat; exact List.mem_map_of_mem (List.mem_reverse.mpr hkm)
                                    have hn0 := evalNfa4AuxNat_m4_0_of_mem (signedOpAt fS)
                                      (invWordNat (pref ++ unpack72Word e)) m4_1 ⟨invNat k, hmI, hkz⟩
                                    unfold evalNfa4Nat; rw [hn0]; exact hit_m4_0 acc
                                | false =>
                                    simp only [Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hHereB
                                    unfold evalNfa4Nat; rw [← hInv'.2.2.2.2 rfl m4_1]; exact hHereB
              | child _ _ _ _ w' hw' =>
                  have hc := ihC (pref ++ unpack72Word e) ok' stk' m4' rk' ops'
                    hInv'.1 hInv'.2.1 hInv'.2.2.1 hInv'.2.2.2.1 hInv'.2.2.2.2 hCB w' hw'
                  simpa [List.append_assoc] using hc
              | sib _ _ _ _ _ hw' =>
                  exact ihS pref ok stk m4 rk ops hok hstk hm4 hrkt hrkf hchk w hw'

theorem checkTrieNfa4_sound (acc : Mask4) (fS : Nat → Nfa4SignedOp) (h1 : fS 1 = ⟨.id, .id⟩)
    {t : WordTrie} (hchk : checkTrieNfa4 acc fS t true [0] m4_1 false [] = true)
    {ns : List Nat} (hmem : TrieMem ns t) :
    checkPdNatWord ns = true ∧
    evalNfa4Nat acc (signedOpAt fS) ns = true ∧
    evalNfa4Nat acc (signedOpAt fS) (invWordNat ns) = false := by
  have h := checkTrieNfa4_sound_aux acc fS h1 t [] true [0] m4_1 false []
    rfl rfl rfl (fun hf => by cases hf) (fun _ _ => rfl) hchk ns hmem
  simpa using h




-- ============================================================================
-- SECTION 5: CONSTRUCTIVE UNIVERSAL `EmThreeFactorObsSchema` & `e_m` DICHOTOMY
--   (ZERO choice PRINCIPLES! Direct `fin_inj_surj` proof for NFA4 + `¬¬` peel for `r_K`!)
-- ============================================================================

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

theorem theorem_triangular_factor_right_injective_dn {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (W B : Word → Prop) (hcert : SignedPromiseCertifies rep W B)
    (m : Word) (u v : Fin r → Word)
    (hdiag : ∀ i : Fin r, W ((u i ++ m) ++ v i))
    (hupper : ∀ i j : Fin r, i.val < j.val → B ((u i ++ m) ++ v j)) :
    ∀ z : Fin r → K, (∀ p : Fin r, matVecWord rep m z p = FieldK.zero) →
      ¬¬ (∀ p : Fin r, z p = FieldK.zero) := by
  intro z hmz
  apply FieldK.triangular_right_annihilator_dn
    (fun i => fwdVec rep (u i ++ m)) (fun j => bwdVec rep (v j)) z
  · intro i; rw [← evalRep_split]; exact hcert.1 _ (hdiag i)
  · intro i j hij; rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij)
  · intro i
    rw [fwdVec_append_vecMatWord, dot_vecMatWord]
    exact FieldK.dot_eq_zero_of_right_zero _ _ hmz

theorem theorem_factor_list_peel_zero_dn {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (W B : Word → Prop) (hcert : SignedPromiseCertifies rep W B)
    (fs : List Word) (tail : Word)
    (hfactors : ∀ m ∈ fs, ∃ (um vm : Fin r → Word),
      (∀ i : Fin r, W ((um i ++ m) ++ vm i)) ∧
      (∀ i j : Fin r, i.val < j.val → B ((um i ++ m) ++ vm j)))
    (hzero : ∀ p : Fin r, bwdVec rep (fs.flatten ++ tail) p = FieldK.zero) :
    ¬¬ (∀ p : Fin r, bwdVec rep tail p = FieldK.zero) := by
  induction fs with
  | nil => exact fun hno => hno hzero
  | cons m rest ih =>
    rcases hfactors m (List.mem_cons_self ..) with ⟨um, vm, hdm, hum⟩
    have hinj := theorem_triangular_factor_right_injective_dn rep W B hcert m um vm hdm hum
    have hzero' : ∀ p : Fin r, matVecWord rep m (bwdVec rep (rest.flatten ++ tail)) p = FieldK.zero := by
      intro p
      have hp := hzero p
      simpa [List.flatten, List.append_assoc, bwdVec_append] using hp
    intro hno
    exact hinj _ hzero' fun hrest0 =>
      ih (fun m' hm' => hfactors m' (List.mem_cons_of_mem _ hm')) hrest0 hno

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
    have hb0 : ¬¬ (∀ p : Fin r, bwdVec rep (fs.flatten ++ tail) p = FieldK.zero) :=
      FieldK.triangular_right_annihilator_dn
        (fun i => fwdVec rep (u i)) (fun j => bwdVec rep (v j))
        (bwdVec rep (fs.flatten ++ tail))
        (fun i => by rw [← evalRep_split]; exact hcert.1 _ (hdiag i))
        (fun i j hij => by rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij))
        (fun i => by rw [← evalRep_split]; exact hcert.2 _ (hann i))
    exact hb0 fun h0 =>
      theorem_factor_list_peel_zero_dn rep W B hcert fs tail hfactors h0 fun htail0 =>
        hcert.1 _ hpre (by rw [evalRep_split]; exact FieldK.dot_eq_zero_of_right_zero _ _ htail0)

theorem theorem_factor_list_peel_nfa {r : Nat}
    (A : PromiseSafeNFA r) (W B : Word → Prop) (hcert : NFAPromiseCertifies A W B)
    (fs : List Word) (tail : Word)
    (hfactors : ∀ m ∈ fs, ∃ (um vm : Fin r → Word),
      (∀ i : Fin r, W ((um i ++ m) ++ vm i)) ∧
      (∀ i j : Fin r, i.val < j.val → B ((um i ++ m) ++ vm j)))
    (hdead : ∀ s : Fin r, ¬ ∃ qf, nfaRun A s (fs.flatten ++ tail) qf ∧ A.accept qf) :
    ∀ s : Fin r, ¬ ∃ qf, nfaRun A s tail qf ∧ A.accept qf := by
  induction fs with
  | nil => exact hdead
  | cons m rest ih =>
    rcases hfactors m (List.mem_cons_self ..) with ⟨um, vm, hdm, hum⟩
    have hex : ∀ i : Fin r, ∃ ab : Fin r × Fin r,
        (∃ q0, A.init q0 ∧ nfaRun A q0 (um i) ab.1) ∧
        nfaRun A ab.1 m ab.2 ∧
        (∃ qf, nfaRun A ab.2 (vm i) qf ∧ A.accept qf) := by
      intro i
      rcases hcert.1 _ (hdm i) with ⟨q0, qf, hi, hr, ha⟩
      rcases (nfaRun_append A q0 qf (um i ++ m) (vm i)).mp hr with ⟨b, hrum, hrv⟩
      rcases (nfaRun_append A q0 b (um i) m).mp hrum with ⟨a, hru, hrm⟩
      exact ⟨(a, b), ⟨q0, hi, hru⟩, hrm, ⟨qf, hrv, ha⟩⟩
    rcases fin_exists_choice hex with ⟨ab, hab⟩
    have hbinj : ∀ i j : Fin r, (ab i).2 = (ab j).2 → i = j := by
      intro i j heq
      by_cases hlt : i.val < j.val
      · exfalso
        rcases (hab i).1 with ⟨q0, hi, hru⟩
        rcases (hab j).2.2 with ⟨qf, hrv, ha⟩
        have hrum := (nfaRun_append A q0 (ab i).2 (um i) m).mpr ⟨(ab i).1, hru, (hab i).2.1⟩
        rw [heq] at hrum
        exact hcert.2 _ (hum i j hlt) ⟨q0, qf, hi, (nfaRun_append A q0 qf (um i ++ m) (vm j)).mpr ⟨(ab j).2, hrum, hrv⟩, ha⟩
      · by_cases hgt : j.val < i.val
        · exfalso
          rcases (hab j).1 with ⟨q0, hi, hru⟩
          rcases (hab i).2.2 with ⟨qf, hrv, ha⟩
          have hrum := (nfaRun_append A q0 (ab j).2 (um j) m).mpr ⟨(ab j).1, hru, (hab j).2.1⟩
          rw [← heq] at hrum
          exact hcert.2 _ (hum j i hgt) ⟨q0, qf, hi, (nfaRun_append A q0 qf (um j ++ m) (vm i)).mpr ⟨(ab i).2, hrum, hrv⟩, ha⟩
        · exact Fin.ext (by omega)
    apply ih (fun m' hm' => hfactors m' (List.mem_cons_of_mem _ hm'))
    intro s ⟨qf, hr_rest, ha⟩
    rcases fin_inj_surj (fun i => (ab i).2) hbinj s with ⟨i, hi_eq⟩
    rw [← hi_eq] at hr_rest
    have hr_full : nfaRun A (ab i).1 (m ++ (rest.flatten ++ tail)) qf :=
      (nfaRun_append A (ab i).1 qf m (rest.flatten ++ tail)).mpr ⟨(ab i).2, (hab i).2.1, hr_rest⟩
    have hflat : (m :: rest).flatten ++ tail = m ++ (rest.flatten ++ tail) := by
      simp [List.flatten, List.append_assoc]
    exact hdead (ab i).1 ⟨qf, hflat.symm ▸ hr_full, ha⟩

theorem theorem_general_factor_list_obs_forces_nfa_gt_r (r : Nat)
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
    ∀ r' < r + 1, ∀ A : PromiseSafeNFA r', ¬ NFAPromiseCertifies A W B := by
  intro r' hr' A hcert
  by_cases hlt : r' < r
  · exact theorem_triangular_Km_rank_ge_m_nfa r W B u v hdiag hupper r' hlt A hcert
  · have heq : r = r' := by omega
    rcases heq with rfl
    have hex : ∀ i : Fin r, ∃ q : Fin r,
        (∃ q0, A.init q0 ∧ nfaRun A q0 (u i) q) ∧ (∃ qf, nfaRun A q (v i) qf ∧ A.accept qf) := by
      intro i
      rcases hcert.1 _ (hdiag i) with ⟨q0, qf, hi, hr, ha⟩
      rcases (nfaRun_append A q0 qf (u i) (v i)).mp hr with ⟨qm, hru, hrv⟩
      exact ⟨qm, ⟨q0, hi, hru⟩, ⟨qf, hrv, ha⟩⟩
    rcases fin_exists_choice hex with ⟨q, hq⟩
    have hinj : ∀ i j : Fin r, q i = q j → i = j := by
      intro i j heq
      by_cases hlt' : i.val < j.val
      · exfalso
        rcases (hq i).1 with ⟨s0, hs0, hru⟩
        rcases (hq j).2 with ⟨sf, hrv, hsf⟩
        rw [← heq] at hrv
        exact hcert.2 _ (hupper i j hlt') ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u i) (v j)).mpr ⟨q i, hru, hrv⟩, hsf⟩
      · by_cases hgt' : j.val < i.val
        · exfalso
          rcases (hq j).1 with ⟨s0, hs0, hru⟩
          rcases (hq i).2 with ⟨sf, hrv, hsf⟩
          rw [heq] at hrv
          exact hcert.2 _ (hupper j i hgt') ⟨s0, sf, hs0, (nfaRun_append A s0 sf (u j) (v i)).mpr ⟨q j, hru, hrv⟩, hsf⟩
        · exact Fin.ext (by omega)
    have hdead : ∀ s : Fin r, ¬ ∃ qf, nfaRun A s (fs.flatten ++ tail) qf ∧ A.accept qf := by
      intro s ⟨qf, hr_fs, ha⟩
      rcases fin_inj_surj q hinj s with ⟨i, hi_eq⟩
      rcases (hq i).1 with ⟨q0, hi, hru⟩
      rw [← hi_eq] at hr_fs
      exact hcert.2 _ (hann i) ⟨q0, qf, hi, (nfaRun_append A q0 qf (u i) (fs.flatten ++ tail)).mpr ⟨q i, hru, hr_fs⟩, ha⟩
    have hdead_tail := theorem_factor_list_peel_nfa A W B hcert fs tail hfactors hdead
    rcases hcert.1 _ hpre with ⟨q0, qf, _, hr_pt, ha⟩
    rcases (nfaRun_append A q0 qf pre tail).mp hr_pt with ⟨s, _, hr_t⟩
    exact hdead_tail s ⟨qf, hr_t, ha⟩

theorem mem_replicate_eq {α : Type} (x : α) : ∀ (n : Nat) (y : α), y ∈ List.replicate n x → y = x
  | 0, _, h => by cases h
  | n + 1, y, h => by
      cases h with
      | head => rfl
      | tail _ hrest => exact mem_replicate_eq x n y hrest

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

private theorem em_obs_factors_spec {m : Nat} {W B : Word → Prop} (S : EmThreeFactorObsSchema m W B) :
    ∀ f ∈ (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]),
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

theorem theorem_general_em_3factor_obs_forces_rK_ge_4_every_field
    (K : Type) [FieldK K] (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    ∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B :=
  theorem_general_factor_list_obs_forces_rK_gt_r K 3 W B S.u S.v S.hdiag S.hupper
    (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]) S.pre S.tail S.hann S.hpre (em_obs_factors_spec S)

theorem theorem_general_em_3factor_obs_forces_nfa_ge_4
    (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    ∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B :=
  theorem_general_factor_list_obs_forces_nfa_gt_r 3 W B S.u S.v S.hdiag S.hupper
    (List.replicate (m + 1) S.m1 ++ [S.m2, S.m3]) S.pre S.tail S.hann S.hpre (em_obs_factors_spec S)

theorem theorem_general_em_3factor_obs_forces_all_ranks_ge_4
    (K : Type) [OrderedFieldK K] (m : Nat) (W B : Word → Prop)
    (S : EmThreeFactorObsSchema m W B) :
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  have h4 := theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K m W B S
  exact ⟨h4, fun r hr nn hcert => h4 r hr nn.rep hcert,
    theorem_general_em_3factor_obs_forces_nfa_ge_4 m W B S⟩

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
  A4 : DecidableNFA 4
  hA4 : NFAPromiseCertifies A4.toNFA W B

structure ActiveEmSideBSchema (m : Nat) (W B : Word → Prop) where
  obs : EmThreeFactorObsSchema m W B
  A4 : DecidableNFA 4
  hA4 : NFAPromiseCertifies A4.toNFA W B

theorem theorem_universal_dormant_vs_active_em_dichotomy (K : Type) [OrderedFieldK K] :
    (∀ (W B : Word → Prop) (DA : DormantSideASchema W B),
      (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
      SignedPromiseCertifies (intMat3Rep K DA.opM) W B ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      NonNegPromiseCertifies (decNfaToNonNeg K DA.A4) W B ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) ∧
      NFAPromiseCertifies DA.A4.toNFA W B) ∧
    (∀ (m : Nat) (W B : Word → Prop) (AB : ActiveEmSideBSchema m W B),
      (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
      SignedPromiseCertifies (decNfaToNonNeg K AB.A4).rep W B ∧
      (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
      NonNegPromiseCertifies (decNfaToNonNeg K AB.A4) W B ∧
      (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) ∧
      NFAPromiseCertifies AB.A4.toNFA W B) := by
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
      exact theorem_nonneg_promise_ge_chromatic_dn K nn W B DA.uG DA.vG DA.Edge hcert DA.hdiagG DA.hedgeG fun ⟨c, hc⟩ =>
        DA.hnot3 (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
          (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
    have hnfa4 : ∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B := by
      intro r hr A hA
      rcases theorem_nfa_promise_ge_chromatic A W B DA.uG DA.vG DA.Edge hA DA.hdiagG DA.hedgeG with ⟨c, hc⟩
      exact DA.hnot3 (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
        (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
    exact ⟨hrk3, hrep3, hnn4, theorem_decNfa_compiles_to_nonneg K DA.A4 W B DA.hA4, hnfa4, DA.hA4⟩
  · intro m W B AB
    have hall := theorem_general_em_3factor_obs_forces_all_ranks_ge_4 K m W B AB.obs
    have hnn := theorem_decNfa_compiles_to_nonneg K AB.A4 W B AB.hA4
    exact ⟨hall.1, hnn, hall.2.1, hnn, hall.2.2, AB.hA4⟩



-- ============================================================================

-- ============================================================================
-- SECTION 6: 36TH ATLAS FAMILY `Cpl_R4L7_zc6e4(8655)` (`46`c / `54` AST, `3,658` WORDS)
--   COUPLED-LEFT-QUARTIC ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   COMPLETES `36 / 36` GLOBAL UNFILTERED ATLAS (`61,014 > 60,000` UNFILTERED WORDS!)
-- ============================================================================

def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utDriverR4L7 : UTerm :=
  (.lam (.app (.app (.var 0) (.app (.var 0) (.app (.var 0) (.var 0)))) (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))))

/-- `46`-cell / `54`-AST zero-Church closed UTLC term `utCplR4L7Zc6E4` (coupled-left-quartic active-`e4` Side-B family). -/
def utCplR4L7Zc6E4 : UTerm := .app utDriverR4L7 utZc6E4Body

theorem utCplR4L7Zc6E4_isClosed : utCplR4L7Zc6E4.isClosed 0 = true := rfl
theorem utCplR4L7Zc6E4_astSize : utCplR4L7Zc6E4.astSize = 54 := rfl

private def a36_d8 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨(.mat m4_4 m4_13 m4_6 m4_4), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_0_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_5 m4_2 m4_4 m4_8)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_2 m4_0 m4_8), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_1_1 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_8 m4_6 m4_1), (.mat m4_4 m4_1 m4_8 m4_2)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_10 m4_3 m4_6), (.mat m4_4 m4_6 m4_4 m4_2)⟩ ⟨(.mat m4_8 m4_8 m4_6 m4_4), (.mat m4_8 m4_3 m4_2 m4_8)⟩ ⟨(.mat m4_1 m4_3 m4_1 m4_13), (.mat m4_7 m4_4 m4_9 m4_8)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_1 m4_5 m4_13), (.mat m4_3 m4_10 m4_4 m4_10)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_1_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_1 m4_2 m4_1 m4_11), (.mat m4_5 m4_7 m4_4 m4_10)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_1 m4_0 m4_4), (.mat m4_7 m4_2 m4_8 m4_1)⟩
private def a36_8_0_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_12 m4_1 m4_3), (.mat m4_9 m4_6 m4_8 m4_4)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_11 m4_6 m4_6), (.mat m4_2 m4_2 m4_9 m4_4)⟩ ⟨.id, .id⟩
private def a36_8_0_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_0_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_0_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_14 m4_14 m4_9 m4_12)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_12 m4_10 m4_14 m4_15)⟩ ⟨.id, (.mat m4_8 m4_8 m4_12 m4_14)⟩ ⟨(.mat m4_1 m4_1 m4_1 m4_7), .id⟩
private def a36_8_0_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_14 m4_13 m4_10 m4_1), .id⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_13), .id⟩ ⟨.id, (.mat m4_15 m4_13 m4_1 m4_15)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_14 m4_13 m4_7), (.mat m4_5 m4_9 m4_5 m4_5)⟩ ⟨(.mat m4_15 m4_0 m4_7 m4_7), (.mat m4_14 m4_14 m4_1 m4_6)⟩
private def a36_8_0_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_8 m4_9 m4_13 m4_8), .id⟩ ⟨(.mat m4_1 m4_9 m4_1 m4_1), (.mat m4_7 m4_1 m4_12 m4_2)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_0_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_10 m4_8 m4_8), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_15 m4_7 m4_0 m4_13), .full⟩
private def a36_8_0_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_10 m4_10 m4_14), (.mat m4_5 m4_2 m4_4 m4_2)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_8 m4_5 m4_3 m4_4)⟩ ⟨.id, (.mat m4_5 m4_12 m4_8 m4_8)⟩ ⟨(.mat m4_7 m4_11 m4_7 m4_7), (.mat m4_2 m4_10 m4_2 m4_3)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_0 m4_2 m4_2 m4_2)⟩ ⟨(.mat m4_2 m4_1 m4_13 m4_7), .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_13 m4_9 m4_8 m4_7)⟩ ⟨.id, .id⟩ ⟨(.mat m4_2 m4_14 m4_12 m4_6), (.mat m4_5 m4_6 m4_12 m4_13)⟩ ⟨.zero, .full⟩
private def a36_8_0_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨(.mat m4_0 m4_7 m4_9 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_5_1 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_5 m4_3 m4_15 m4_14), (.mat m4_14 m4_10 m4_11 m4_15)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_15 m4_8 m4_12 m4_5)⟩ ⟨.id, (.mat m4_7 m4_7 m4_15 m4_1)⟩ ⟨.id, .id⟩ ⟨(.mat m4_13 m4_1 m4_0 m4_13), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_7 m4_6 m4_15), (.mat m4_4 m4_5 m4_2 m4_3)⟩
private def a36_8_0_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, (.mat m4_3 m4_3 m4_3 m4_3)⟩ ⟨.id, (.mat m4_7 m4_3 m4_3 m4_1)⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_11 m4_15 m4_5 m4_1)⟩ ⟨(.mat m4_3 m4_12 m4_3 m4_0), (.mat m4_4 m4_10 m4_1 m4_5)⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a36_8_0_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_6 m4_15 m4_15 m4_14)⟩ ⟨(.mat m4_1 m4_8 m4_1 m4_0), (.mat m4_1 m4_5 m4_1 m4_5)⟩ ⟨.full, (.mat m4_5 m4_5 m4_5 m4_4)⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_9 m4_13 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.full, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_0_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_8 m4_15), .full⟩ ⟨(.mat m4_9 m4_12 m4_15 m4_13), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_0 m4_11 m4_0 m4_11), .full⟩ ⟨(.mat m4_8 m4_9 m4_12 m4_9), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_6 m4_6 m4_15 m4_2), .id⟩ ⟨.zero, .full⟩
private def a36_8_0_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_0_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_13 m4_9 m4_13 m4_13)⟩ ⟨(.mat m4_6 m4_2 m4_7 m4_4), (.mat m4_14 m4_14 m4_14 m4_14)⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_6 m4_15 m4_6), .id⟩ ⟨(.mat m4_7 m4_0 m4_15 m4_0), (.mat m4_8 m4_1 m4_0 m4_1)⟩ ⟨.id, (.mat m4_7 m4_1 m4_14 m4_14)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_0_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_10 m4_14 m4_14 m4_10)⟩ ⟨.full, .id⟩ ⟨(.mat m4_8 m4_2 m4_13 m4_11), (.mat m4_15 m4_13 m4_5 m4_13)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_0), (.mat m4_7 m4_9 m4_3 m4_0)⟩ ⟨.full, (.mat m4_5 m4_1 m4_5 m4_1)⟩
private def a36_8_0_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_0 m4_11), .full⟩ ⟨.id, .id⟩
private def a36_8_0_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .full⟩
private def a36_8_0_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_11 m4_0 m4_0), .full⟩ ⟨(.mat m4_1 m4_1 m4_5 m4_0), .full⟩
private def a36_8_0_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_7 m4_0 m4_0), .full⟩ ⟨(.mat m4_5 m4_5 m4_7 m4_5), .full⟩
private def a36_8_0_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩
private def a36_8_0_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_9 m4_2 m4_11 m4_15), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_0_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_7 m4_9 m4_6 m4_7)⟩ ⟨.id, (.mat m4_14 m4_8 m4_8 m4_0)⟩
private def a36_8_0_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_1 m4_10 m4_9 m4_7)⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_11 m4_15 m4_3), .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_13 m4_15 m4_1 m4_1)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩
private def a36_8_0_7_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_13 m4_4 m4_15), (.mat m4_3 m4_15 m4_13 m4_15)⟩ ⟨.id, (.mat m4_1 m4_1 m4_1 m4_0)⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_3 m4_3 m4_3 m4_3)⟩ ⟨(.mat m4_15 m4_15 m4_14 m4_4), .full⟩ ⟨(.mat m4_4 m4_6 m4_0 m4_4), .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_15 m4_11 m4_0 m4_15), (.mat m4_14 m4_1 m4_8 m4_13)⟩
private def a36_8_0_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_4 m4_1 m4_5), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_1_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_15 m4_0 m4_0 m4_13), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_13 m4_13 m4_15 m4_0), .full⟩
private def a36_8_1_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_3 m4_7 m4_1 m4_15), (.mat m4_13 m4_1 m4_13 m4_4)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_8 m4_9 m4_15 m4_7)⟩ ⟨.id, (.mat m4_7 m4_3 m4_15 m4_6)⟩
private def a36_8_1_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_15), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_8 m4_15 m4_15), (.mat m4_6 m4_4 m4_4 m4_4)⟩ ⟨(.mat m4_15 m4_15 m4_0 m4_13), (.mat m4_8 m4_2 m4_14 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨(.mat m4_0 m4_14 m4_15 m4_7), (.mat m4_3 m4_13 m4_10 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_13 m4_11 m4_15), (.mat m4_3 m4_9 m4_6 m4_4)⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a36_8_1_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩
private def a36_8_1_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_9 m4_13 m4_5 m4_12)⟩ ⟨(.mat m4_14 m4_15 m4_7 m4_15), .full⟩ ⟨.id, .id⟩
private def a36_8_1_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_2 m4_4 m4_8), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_6 m4_15 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_11 m4_15 m4_11 m4_8), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_5 m4_13 m4_15), (.mat m4_11 m4_6 m4_11 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_11 m4_10), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_11 m4_15 m4_0 m4_0), (.mat m4_1 m4_1 m4_14 m4_14)⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.full, .id⟩
private def a36_8_1_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_13 m4_5 m4_1 m4_15)⟩ ⟨(.mat m4_4 m4_7 m4_11 m4_4), (.mat m4_11 m4_12 m4_5 m4_1)⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨(.mat m4_11 m4_7 m4_11 m4_0), .full⟩ ⟨(.mat m4_0 m4_14 m4_0 m4_15), .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a36_8_1_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_11 m4_15 m4_15), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_15), (.mat m4_5 m4_6 m4_5 m4_1)⟩ ⟨(.mat m4_0 m4_15 m4_3 m4_14), (.mat m4_12 m4_0 m4_12 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, (.mat m4_1 m4_2 m4_4 m4_0)⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .full⟩
private def a36_8_1_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_11 m4_13 m4_11 m4_11), .full⟩ ⟨(.mat m4_0 m4_2 m4_14 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_0 m4_14 m4_15 m4_0), .full⟩
private def a36_8_1_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_4 m4_13 m4_12), (.mat m4_12 m4_15 m4_1 m4_15)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, (.mat m4_5 m4_3 m4_13 m4_7)⟩ ⟨.zero, .full⟩
private def a36_8_1_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_15 m4_0 m4_15), .id⟩
private def a36_8_1_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_1_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, (.mat m4_7 m4_15 m4_1 m4_5)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_1_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_1_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_4 m4_4 m4_11 m4_6)⟩ ⟨(.mat m4_0 m4_11 m4_15 m4_7), (.mat m4_7 m4_9 m4_1 m4_11)⟩ ⟨.full, .id⟩ ⟨(.mat m4_11 m4_15 m4_13 m4_7), (.mat m4_15 m4_15 m4_1 m4_3)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a36_8_2_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_2_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_2_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_15), .id⟩ ⟨.zero, .full⟩
private def a36_8_2_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a36_8_2_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_2_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a36_8_2_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a36_8_2_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_0 m4_15 m4_7 m4_6)⟩ ⟨(.mat m4_0 m4_13 m4_15 m4_15), (.mat m4_13 m4_9 m4_1 m4_14)⟩ ⟨.full, .zero⟩ ⟨.full, .zero⟩
private def a36_8_2_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a36_8_2_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_2_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_2_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_2_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_2_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_2_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_2_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_2_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩
private def a36_8_2_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_2_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_2_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_2_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_2_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_2_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_2_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_2_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_2_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_2_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_3_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_3_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_3_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_3_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_3_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_3_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a36_8_3_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_3_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a36_8_3_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a36_8_3_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_8_3_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a36_d64 : T64 Nfa4SignedOp := T64.mk a36_d8 a36_d8 a36_d8 a36_d8 a36_d8 a36_d8 a36_d8 a36_d8
private def a36_64_0_0 : T64 Nfa4SignedOp := T64.mk a36_8_0_0_0 a36_8_0_0_1 a36_8_0_0_2 a36_8_0_0_3 a36_8_0_0_4 a36_8_0_0_5 a36_8_0_0_4 a36_8_0_0_4
private def a36_64_0_1 : T64 Nfa4SignedOp := T64.mk a36_8_0_1_0 a36_8_0_1_1 a36_8_0_1_2 a36_8_0_1_3 a36_8_0_1_4 a36_8_0_1_5 a36_8_0_1_6 a36_8_0_1_7
private def a36_64_0_2 : T64 Nfa4SignedOp := T64.mk a36_8_0_2_0 a36_8_0_2_1 a36_8_0_2_2 a36_8_0_2_3 a36_8_0_2_4 a36_8_0_2_5 a36_8_0_2_6 a36_8_0_2_7
private def a36_64_0_3 : T64 Nfa4SignedOp := T64.mk a36_8_0_3_0 a36_8_0_3_1 a36_8_0_3_2 a36_8_0_3_3 a36_8_0_3_4 a36_8_0_3_5 a36_8_0_3_6 a36_8_0_3_7
private def a36_64_0_4 : T64 Nfa4SignedOp := T64.mk a36_8_0_4_0 a36_8_0_4_1 a36_8_0_4_2 a36_8_0_4_3 a36_8_0_4_4 a36_8_0_0_4 a36_8_0_4_6 a36_8_0_4_7
private def a36_64_0_5 : T64 Nfa4SignedOp := T64.mk a36_8_0_5_0 a36_8_0_5_1 a36_8_0_5_2 a36_8_0_5_3 a36_8_0_5_4 a36_8_0_5_5 a36_8_0_5_6 a36_8_0_5_7
private def a36_64_0_6 : T64 Nfa4SignedOp := T64.mk a36_8_0_6_0 a36_8_0_6_1 a36_8_0_6_2 a36_8_0_6_3 a36_8_0_6_4 a36_8_0_6_5 a36_8_0_6_6 a36_8_0_6_7
private def a36_64_0_7 : T64 Nfa4SignedOp := T64.mk a36_8_0_7_0 a36_8_0_7_1 a36_8_0_7_2 a36_8_0_7_3 a36_8_0_7_4 a36_8_0_7_5 a36_8_0_7_6 a36_8_0_7_7
private def a36_64_1_0 : T64 Nfa4SignedOp := T64.mk a36_8_0_3_2 a36_8_1_0_1 a36_8_0_0_4 a36_8_1_0_3 a36_8_1_0_4 a36_8_1_0_5 a36_8_0_0_4 a36_8_1_0_7
private def a36_64_1_1 : T64 Nfa4SignedOp := T64.mk a36_8_1_1_0 a36_8_1_1_1 a36_8_1_1_2 a36_8_1_1_3 a36_8_1_1_4 a36_8_1_1_5 a36_8_1_1_6 a36_8_0_0_4
private def a36_64_1_2 : T64 Nfa4SignedOp := T64.mk a36_8_1_2_0 a36_8_1_2_1 a36_8_1_2_2 a36_8_1_2_3 a36_8_0_0_4 a36_8_1_2_5 a36_8_1_2_6 a36_8_0_4_0
private def a36_64_1_3 : T64 Nfa4SignedOp := T64.mk a36_8_1_3_0 a36_8_1_3_1 a36_8_0_0_4 a36_8_0_6_2 a36_8_1_3_4 a36_8_1_3_5 a36_8_1_3_6 a36_8_1_3_7
private def a36_64_1_4 : T64 Nfa4SignedOp := T64.mk a36_8_0_0_4 a36_8_0_0_4 a36_8_1_4_2 a36_8_1_4_3 a36_8_1_4_4 a36_8_1_4_5 a36_8_0_0_4 a36_8_1_4_7
private def a36_64_1_5 : T64 Nfa4SignedOp := T64.mk a36_8_0_0_4 a36_8_0_0_4 a36_8_0_0_4 a36_8_1_5_3 a36_8_1_5_4 a36_8_1_5_5 a36_8_0_0_4 a36_8_1_5_7
private def a36_64_1_6 : T64 Nfa4SignedOp := T64.mk a36_8_1_6_0 a36_8_0_4_0 a36_8_1_6_2 a36_8_0_0_4 a36_8_0_0_4 a36_8_0_0_4 a36_8_1_6_6 a36_8_1_6_7
private def a36_64_1_7 : T64 Nfa4SignedOp := T64.mk a36_8_0_0_4 a36_8_0_0_4 a36_8_0_0_4 a36_8_0_6_2 a36_8_1_7_4 a36_8_0_0_4 a36_8_0_0_4 a36_8_0_0_4
private def a36_64_2_0 : T64 Nfa4SignedOp := T64.mk a36_8_0_4_0 a36_8_2_0_1 a36_8_2_0_2 a36_8_0_3_2 a36_8_2_0_4 a36_8_2_0_5 a36_8_2_0_6 a36_8_2_0_7
private def a36_64_2_1 : T64 Nfa4SignedOp := T64.mk a36_8_2_1_0 a36_8_2_1_1 a36_8_2_1_2 a36_8_2_1_3 a36_8_0_6_2 a36_8_0_0_4 a36_8_2_1_6 a36_8_2_1_7
private def a36_64_2_2 : T64 Nfa4SignedOp := T64.mk a36_8_2_2_0 a36_8_0_0_4 a36_8_2_1_0 a36_8_1_6_0 a36_8_0_0_4 a36_8_2_2_5 a36_8_0_0_4 a36_8_0_3_2
private def a36_64_2_3 : T64 Nfa4SignedOp := T64.mk a36_8_2_1_7 a36_8_2_3_1 a36_8_2_1_7 a36_8_2_3_3 a36_8_2_3_4 a36_8_2_3_5 a36_8_2_3_6 a36_8_2_3_7
private def a36_64_2_4 : T64 Nfa4SignedOp := T64.mk a36_8_2_4_0 a36_8_2_4_1 a36_8_2_4_2 a36_8_2_3_6 a36_8_0_4_0 a36_8_2_4_5 a36_8_2_4_6 a36_8_2_4_7
private def a36_64_2_5 : T64 Nfa4SignedOp := T64.mk a36_8_2_5_0 a36_8_2_5_1 a36_8_2_1_0 a36_8_2_5_3 a36_8_2_5_4 a36_8_2_5_5 a36_8_2_5_3 a36_8_2_1_0
private def a36_64_2_6 : T64 Nfa4SignedOp := T64.mk a36_8_2_6_0 a36_8_2_6_1 a36_8_2_6_2 a36_8_2_6_3 a36_8_2_6_4 a36_8_0_5_6 a36_8_2_6_6 a36_8_2_2_0
private def a36_64_2_7 : T64 Nfa4SignedOp := T64.mk a36_8_2_7_0 a36_8_2_7_1 a36_8_2_7_2 a36_8_2_7_3 a36_8_2_7_4 a36_8_2_7_5 a36_8_2_7_6 a36_8_2_7_7
private def a36_64_3_0 : T64 Nfa4SignedOp := T64.mk a36_8_3_0_0 a36_8_3_0_1 a36_8_0_3_1 a36_8_3_0_3 a36_8_3_0_4 a36_8_0_3_1 a36_8_3_0_6 a36_8_3_0_7
private def a36_64_3_1 : T64 Nfa4SignedOp := T64.mk a36_8_3_1_0 a36_8_3_1_1 a36_8_3_0_1 a36_8_3_0_3 a36_8_3_1_4 a36_d8 a36_8_3_1_6 a36_8_3_1_0
private def a36_64_3_2 : T64 Nfa4SignedOp := T64.mk a36_8_3_0_3 a36_8_3_2_1 a36_8_3_0_3 a36_8_3_2_3 a36_8_3_2_3 a36_8_3_1_0 a36_8_3_2_6 a36_8_3_2_3
private def a36_64_3_3 : T64 Nfa4SignedOp := T64.mk a36_8_3_1_0 a36_8_3_3_1 a36_8_3_2_3 a36_8_3_0_0 a36_8_3_3_4 a36_8_3_3_5 a36_8_3_3_6 a36_8_3_3_7
private def a36_64_3_4 : T64 Nfa4SignedOp := T64.mk a36_8_3_4_0 a36_8_2_7_5 a36_8_3_4_2 a36_8_0_3_1 a36_d8 a36_d8 a36_d8 a36_d8
private def a36_d512 : T512 Nfa4SignedOp := T512.mk a36_d64 a36_d64 a36_d64 a36_d64 a36_d64 a36_d64 a36_d64 a36_d64
private def a36_512_0 : T512 Nfa4SignedOp := T512.mk a36_64_0_0 a36_64_0_1 a36_64_0_2 a36_64_0_3 a36_64_0_4 a36_64_0_5 a36_64_0_6 a36_64_0_7
private def a36_512_1 : T512 Nfa4SignedOp := T512.mk a36_64_1_0 a36_64_1_1 a36_64_1_2 a36_64_1_3 a36_64_1_4 a36_64_1_5 a36_64_1_6 a36_64_1_7
private def a36_512_2 : T512 Nfa4SignedOp := T512.mk a36_64_2_0 a36_64_2_1 a36_64_2_2 a36_64_2_3 a36_64_2_4 a36_64_2_5 a36_64_2_6 a36_64_2_7
private def a36_512_3 : T512 Nfa4SignedOp := T512.mk a36_64_3_0 a36_64_3_1 a36_64_3_2 a36_64_3_3 a36_64_3_4 a36_d64 a36_d64 a36_d64
private def a36_1024_0 : T1024 Nfa4SignedOp := T1024.mk a36_512_0 a36_512_1
private def a36_1024_1 : T1024 Nfa4SignedOp := T1024.mk a36_512_2 a36_512_3
private def a36Tbl : T2048 Nfa4SignedOp := T2048.mk a36_1024_0 a36_1024_1

def atlas36Signed (a : Nat) : Nfa4SignedOp :=
  match Nat.blt a 512 with
  | true => getT512Unchecked a36_512_0 a
  | false => getT2048 a36Tbl ⟨.id, .id⟩ a

def atlas36Nfa4OpNat (k : Nat) : Nfa4Op := signedOpAt atlas36Signed k
def atlas36NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_3 (fun l => atlas36Nfa4OpNat (encLetter l))
def atlas36NFA4 : PromiseSafeNFA 4 := atlas36NFA4Dec.toNFA

def atlas36Trie_0 : WordTrie := (.node 16784386 true (.node 2361759842958982514694 false (.node 446848623619 true (.node 1025 false (.node 1180879921479503852550 true (.node 162298900584238812321054604739593 true (.node 4836884158379996202677255 true (.node 3139317302581665983984705775257923404386318076911978286096 true .nil .nil) (.node 141802971749380 true (.node 4836884158379996202677255 true (.node 3139317302581665983990685840905464062894114684481147243536 true .nil .nil) (.node 2748848444210961193685380908183671802891 true .nil (.node 11754759413523460 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 3139317302581665983990685840905464062894114684481147243536 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 26805348258144117173681309336645999730682159785745157539692650196082940273506234085482759886675804900786851167363182940343875413548399304499514856947907936466894051097093055319148739071673218101 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608466265133 false (.node 13818484611621658335449127534095831374573290363219901934246350664255715163266055913695967212217644814402542275731298041141107916095644149415997132187788944412350169189471291619203458750904737819213100180637300235349896448554978019194700866 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267023938573 false (.node 10798265745653762812856125680531493126645778572571605827667274054876891375386655767864488131087941974920884758119499560826122352166081364815682900550163499012735218267662573718823331622473271307162133060203561996586320205922862582573488880217249149394513311379245843490090725604726661847056440393895549931685648200203238281289542484727944449560679497774036906871005900130872198249 false (.node 33557506 true .nil (.node 33670468160340089643965697658252976933899311875695688449902852407562980594732218562935582850015810776021071064095 true .nil .nil)) (.node 8009282562 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 1115137 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869494508554 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3150842882 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048514352139 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true .nil (.node 1477170897218394488215603815299354663872543862344559714713696345310063577305209527026521265700149272231204755437270659828514847391300973067783391677481 true .nil .nil)) .nil) (.node 14423024780179807133184337086682966865417554570462705382698296521012174591943498212169424659142428275982083632734338043406452379835969834022 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 579417287870759941 false (.node 11262005821975649039856262690562978888027148 true .nil (.node 2216819854339 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 19286395848410464972596420168200983202224048213408609634094097 true .nil (.node 11265 true (.node 162298900584238812321398277538825 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 88951845707812862239744073886818785752687318975081126468655113123325045609860118 true .nil (.node 103755140594457574927713980897330599067943278203748438995360060006585632311741462 true .nil .nil))) (.node 51346084900389845878485015182020443536118052965842947087 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 721810441219 true (.node 1025 false (.node 1180879921479503852550 true (.node 3139317302581665983984705775257923404386318076911978286096 true .nil .nil) (.node 1931281130384836073741678466128208098262645413018005611485618470453094992721139706074731560031522220226155757056151823944661309415687958615800370022641749577181224870958 false (.node 646077354390359693483595389288321078308847374102897102946155237221083309661273473664716396525529947335746799594214519500986012065727650576904093978441438591651918476209623471248740675228681010097840889969226261117044690999820592181705524296628748011884090164952806181432221671098543111189805878474872301571823666668349696363836382932237661434853972382307262122951181547540377405096236840781107071339023221741565320885071553502149573896961237216369311452796256920019550781180803020310144204152433612524202971267181478209534565974236754208026593190861439121210307188851230456589270208350133355729284938428163973694854290079018993438410811537357037674250444703503222055996068082547366977370775921783342562031745566344764237166092319306832107472831474609294248024382458842841414519204345798759014058165629064530103674845637046144373932869451787859793731011105253947440665126569863262489212279094587950336158693996410338256320862794307814187417192322235518673203348737597490782557828932233762687766326811656607414018233108485905241454850621615611440235126419089884258504285573524746813274780363068767796091885167904481445785148714869472012630996591747420073022385851303272572020667324483357624560137042477797802615734474556754084685755832920458311453452282234960782804696238513901782891883256083524578950617293898315810970912234629898698200606583290812075163609546486808865192576874367745654317333532316192926091610259222891101822037450157184315923960038746109620359759416269489563653988421020 true .nil (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314654231 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608466674733 false (.node 13818484611621658335449127534095831374573290363219901934246350664255715163266055913695967212217644814402542275731298041141107916095644149415997132187788944412350169189471291619203458750904737819213100180637300235349896448554978019194700866 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267024665613 false (.node 181164836840234239924054797465423854988251582600205506437632632949865460013399007335108376104698717508714266498078597943884993144718414931087512210036611858252445507683720814396622300469864526946861453371776163586119956739932344886153258817002915905208019039884865433335445963067229826767024864679510722642675363954820972544663412807457425266280625040926536378546750123770071136690244715 true .nil (.node 11600677890 true .nil .nil)) .nil)) (.node 1623041 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869495579658 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4552150018 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048515423243 true .nil .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)) (.node 141802971730948 true (.node 4836884158379996202677255 true (.node 3139317302581665983990685840905464062894114684481147243536 true .nil .nil) (.node 2748848444210961193685380908183671802891 true .nil (.node 10487778328652804 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 3139317302581665983990685840905464062894114684481147243536 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 1065483240451 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 1529562507756090034942739297350853599169342207449002687922647514767627769592874543675710811130732964975637879661484478655449994503995931727546214119967776312957796567451727974103955722962749863284662279626488628880138920044863219730608273902287940 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315680279 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608468165677 false (.node 231835701121852672172030469651073127670793000254458750249668822305961612528589885532154600248293266062511362709075545196601253987646498553888457742095087682817991856128304785294366175411018981816307131760191003705316048295039754103281641410530372 true .nil (.node 3419137 true .nil .nil)) (.node 9603582978 true .nil .nil)) (.node 27100621032451 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 4236131271643242680139464822805471179306592032128447232486471574661384197418699548953309374238388205315316578433753331892805270448727952158879809050026903737143106083164863970526163298822141578906805474704368711032074464317 false (.node 66474522279866361064205805364890304792138200782279858372175494397501997833514547923553432588893933747529262032454806637682470474896837497984486863476006815041455735037213349851284368161501047270336800986804404756490972706866938770935153591684412440700459288031146127082081730929819480342034206440426289587685089323654955438644506063209200599612746243972651390710207386850242339366927586049922572137144809687366967227136933335005147363730745246376209664616113069243077998446677274859839223071428252074804421479890771779881722916278625327002630866371189890796794237852381939037322921360923835472531040844182332710094754984528853858710650465070268346977070677444052514057534212700635899826944595102132621000838188162753941740288262756567237925953403667268657185200721352914277696028853900801315140322210069007571923761659750794252818874210070090044800487740031436054208729453685342509314163977754073890300494345073891760141344898036362634555109158019250310525165731307368989373269802567414821761608129027090242011990515698545530667456639005769267066231903840380818960339549546362662279896133839510732845874102299988009293204634895866062906718703003365330634831168504495609469672499253303800986088564551236921495032019172342207729198705382594210841181451464716119517832469107799924452605931303120319542487120035814808204071224449593504181866999888526682136468950601505541231390618740833114265175298053435830607461853393498378421697464507523623805494424780100345259067144622955395417677099972345064849654279361825304847594997171342867539851527431714502488741234092151136495282243787726750950314691829382863027246975023492007696833847037806062638781537494991287638879065444720484873776080873844159904707119574562115034 true .nil (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315358743 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608467696685 false (.node 231835701121852672172030469651073127670793000254458750249668822305961612528589885532154600248293266062511362709075545196601253987646498553888457742095087682817991856128304785294366175411018981816307131760191003705316048295039754103281641410530372 true .nil (.node 2825217 true .nil .nil)) (.node 7984112642 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 521035604447080391044907083389952406489938229759696116491504514466519714349462820438060524693952199101426520738094293377911161795893227971191537891122823728181608300965956286537015874599468392852543919169939486609631710882440560972730707010 false (.node 25085286373068817447300690118173645576596823017150441324573793662355734194241476173237057761256790525271361176400135955479721438729002269336773194558553829580433971869768850055931686194227784246739334962124876364417121523167127999657690865477342376757295545882471887089738733554728364854386291158600655984949263866125324366108515625651309323068546143913623227469421946065162482691152360957404793968939328799854707861691852323744162196336043740386604314907587508512888788229569650896945915394267460017035532105155713858371129298995938748258634212981363034126632971987764539470862954452801037301335782246689486576018468870147393966411172289265966094755805178087904284164637743973892923450769833495507564550154432164412615 true .nil (.node 2433833907321513759750 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315340311 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608467680301 false (.node 231835701121852672172030469651073127670793000254458750249668822305961612528589885532154600248293266062511362709075545196601253987646498553888457742095087682817991856128304785294366175411018981816307131760191003705316048295039754103281641410530372 true .nil (.node 2814977 true .nil .nil)) (.node 7908598786 true (.node 17213426691 true .nil .nil) .nil)) (.node 22117066046467 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 2199623042051 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 206212958211 false (.node 39285124863006067307481941101082777640552770652343828471672648303938298452437351284435249583854714393463837 true .nil (.node 27665714991466638236871189661399737104235321453012924452680180947701345005825396636029129504267057759832425988760719302176692724084784214875829379960304943398327397102055357683410795169308478517 true .nil (.node 390272831593869225476689708136656474646714643549899132302952290476924916480661517824071401039259732911888505924023016802711990928789493509028547228124427491044643854407837160707247045541551728160807805145888827839447548767406465920693709689919617207121579959110177340895630715562445769807 true .nil (.node 115093358293339299441811777199847136627421528646258417888774171222322348862015716174649095881861269580807793357457459827752988670100291353749713404460065719376145769132317065877817289906509909936176746572752163265684638588586895287291297184772021622985573505054180086649512185509992466981906650907885841507920458284525887801861271978232521137498749782361661421546853245829360789980446723179 true .nil .nil)))) (.node 6184288298753355439169049540579277299009477665063820598845903607330505748 false (.node 33557506 true .nil (.node 206212958211 false (.node 12187730672263875109045009197459886284829461402656567297044712974076899262885605645963810998353250133758800024112625355809 true .nil (.node 154217328742584911256404065536706357274870682654198461414909665223678689871388139942254019388289609867384205414497588925011316834755810365930651353088299784270001524398850139974589523030465338884753801161614674627643 true .nil (.node 44966836373002799250809423024252495852301068921102546009752192741290493716667113442248958420996276641247345950394163510696893243199732694201535648198866556752912017282154548960235147654541174353933713351139355431503646043283915308511386728439555979587074688707121412357179703123424165964920114420376719205152017353815 true .nil .nil))) (.node 103755140594457574927714005426427299167784541433349854265556523746659657584739350 false (.node 33557506 true .nil (.node 206212958211 false (.node 3907606769596232571037207862709410133116953914734028720188857594838694557143278964655805274531011999236162524904919819530215024345746469 true .nil (.node 1049468118595129543681917375459617123576025522737123624801903476286198733003838646614285479873506687259259623324023269857103904431758542944245927520917028094878551124139579190391041081474846038321853790223553391570730370230685674934111297 true .nil .nil)) (.node 1740722404863583137398442345256011935809343120357400147436218193298089574170481246864408 false (.node 33557506 true .nil (.node 2636779535166806905989757204468283089350239963883380312352193624102349404233397697000462565570185232396904194669252575218650466496050312204049758907948110711852 true .nil (.node 29204475782435784830091346584510689027224997258222189577719001522630094891808206234336368788506 false (.node 33557506 true .nil (.node 489969798368694168223965868425918301505012395656461628633280875524580356249019494821505164565651915804 false (.node 33557506 true .nil (.node 19056809630868293225092485788048513743883 true (.node 4836884158379996202677255 true .nil (.node 144791108192846852 true .nil .nil)) .nil)) .nil)) .nil))) .nil))) .nil))) .nil))) (.node 4476651764016823839730931408107112082937170887693 false (.node 33557506 true .nil (.node 206212958211 false (.node 12187730672263875109045009197459886284829461402656567297044712974076899262885605645963810998353250133758800024112625355809 true .nil (.node 154217328742584911256404065536706357274870682654198461414909665223678689871388139942254019388289609867384205414497588925011316834755810365930651353088299784270001524398850139974589523030465338884753801161614674627643 true .nil (.node 44966836373002799250809423024252495852301068921102546009752192741290493716667113442248958420996276641247345950394163510696893243199732694201535648198866556752912017282154548960235147654541174353933713351139355431503646043283915308511386728439555979587074688707121412357179703123424165964920114420376719205152017353815 true .nil .nil))) (.node 103755140594457574927714005426427299167784541433349854265556523746659657584739350 false (.node 33557506 true .nil (.node 9367722721227982892024016355953989099408281770869089747260938917663780429991881877626892932947113694241923871274016548725661232490430199012265000 true .nil .nil)) .nil))) .nil)) .nil))))) .nil) .nil)
def atlas36Trie_1 : WordTrie := (.node 79262014798973390169418237960 false (.node 5955886862609579718446063446455751929383695796319461845326046809657871618663080241789685823799789613338244494375300661347854790817671545894 false (.node 1311331732443085949354138575907370462598561930291028119833909811837360078077049486301806142927982614018265757583849186017911059336279584499164685468081988347490754218245381874695237850596658204749556065443897046509676213575270233368902176518179908 true .nil (.node 1740722404863583137398442345256011935809343120357400147436218193298089574170481246864408 false (.node 33557506 true .nil (.node 2636779535166806905989757204468283089350239963883380312352193624102349404233397697000462565570185232396904194669252575218650466496050312204049758907948110711852 true .nil (.node 29204475782435784830091346584510689027224997258222189577719001522630094891808206234336368788506 false (.node 33557506 true .nil (.node 489969798368694168223965868425918301505012395656461628633280875524580356249019494821505164565651915804 false (.node 33557506 true .nil (.node 19056809630868293225092485788048513438731 true (.node 1025 false (.node 1180879921479503852550 true .nil (.node 116839745374121677592538828040181119820690776322231885125318537892528495454283472787871378547363247794609959469482010202360888179782726282226725675605049450006174038316471844397394745979267163188190523037536042276797563963457159597020407876762690652571628421919328726762024834825899114609641090298228189261135578691765183788194936693582472571343937583288319881872120700910780810444990297888916307661160910631017787816274597656076260805139564820808198708243026172082426503725203876104977466387936159657536994498620976900990724766630236448033580510796602924710179779573816419457125396123975948202439519045323887683151656088148977367528782035739907273301038884262174645311940029578219138371198332377619528315700215373706129006312077485726480189558476167427458432981242489073431730961547491848046194986787353610595138756878403860241818525441985531190525540666696142902511 true .nil (.node 2729855500170168695142521983785786247482548346510029845275998460304595308928466490290661726743419076578287902554716685385801282033304371103713097163362572425610013364116934508483055938200120379443972880460814469739116029938980461576708342980425894859105802862119701744838267743192428129945228215855619778312941025311914133063905642202123110644951588466219058250236080032524723659904271822274395671491391845531467001632848459648916780057488723929831303186680450059243367761314769949280720981387237661476268520211636894021077983006823425201726673911054197398988283115590645580844862723702129437281625046589483569886687903693920164980570256884039767867320649946933484998718978643082668340127622722623167221252038679420524562509707824723942386920237605989722220644295663911163008174082079043814643782833368201058426436765148180224248715343837121277604381784141594097655388979955604244708190074102 true .nil .nil))) .nil) .nil)) .nil)) .nil))) .nil)) (.node 2852827986010760306467824206856 false (.node 66919930960813759917216494957426381229992972 false (.node 1025 false (.node 130984275656377045324261452842132156401187843827251542625145225564118710937846461323425001046711899135199277788349428097034894159577522324185755700502625482210122649249683746217177771390683052713033378922110114639075390704158059186370155909397279331507101217204488463212937633521495677823924303679081430824715292395941771191349821645000749229398909006593274864646596387039529616366830700712648129138938173384569340668640025458214774660447880328488247543572591036108024162686227821223595414191501069609560986422934014983941236593810 true .nil (.node 3054053036423714637424909553317000391790882682492552574253145005122261291539042502388338226718378135739414294939570369747056538851863340805302522111587909815572224777443829808714983906095797428263705568886419085258230847106695264600063846967474463354745513843687787733640425286666578847518279904724161412008994274140744367176046112733122332208924510546256814356165138132059647049174263616672786046446914058341330184759516270810586289191443936671597103596068596655684666584267286518099186351767358221041415283781874558366770773944349097699998838888675161241 true .nil (.node 2687892679835112504401222779722915218468429921232464512410220590346218653353959305905434258376944614554086726070395431607316562872548107077796804783277603800119591249389010898510171519625540849018064598541893520028314657399087521510792974556728358603047388023183666606741725562387341336475950689714589989585185385660556509757061851180802152930280052269844972517714929623051753977693837966079826867191790721821725679516638646361302363225715456888461217295773332877810942808310166194923281828334030001653573117543257675985131974883945332464574394330155572861594825768951518763663976249267232771332780756998269494049260325793532358545520735341437441613039269649382762382650546648339997611222183349869805005807336557765 true .nil .nil))) (.node 2433833907321513110534 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314379799 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076240686123 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267627928589 false (.node 38983011682336900984476946103774069069124197256558304287359739444498310578036269884904072389947520029785912129992716147248930437400133569907175334239251818467566267519059793855536930372964798997871408236717963788134094547898798290179736886593980719500997859292693318988537943640398466220849692186555818010774892158452802128684680217243302115783099395437607102973029 false (.node 33557506 true .nil (.node 33670468160340089643965697658252976933899311875695688449902852407562980594732218562935582850015807824279119393823 true .nil .nil)) (.node 8076411906 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 18851825255427 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792163884972924808360294684062632977420578526298168654921811652915848614529954216319812218026746764127133263025627302079259951172012512503834395078702783344302132439676424058403123457006856648645018463104066541849772096690381651907098709063 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3184407554 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048514370571 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true .nil (.node 1477170897218394488215603815299354663872543862344559714713696345310063577305209527026521265700149272231204755437270659828514847391300973067783391677481 true .nil .nil)) .nil) (.node 14423024780179807133184337086682966865417554570462705382698296521012174591943498212169424659142428275982083632734338043406452379835969834022 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9090789794819 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525438313736832197777793837973364620747874719050480208377003399655135714737720347 false (.node 256251754683443262196952661923600411463226620236144091569475170446735460241784520576024 true .nil (.node 33115362538499 true .nil .nil)) (.node 11265 true (.node 1018766710508675825343591886921127990801285803514435526680031886954821517293759792557327385 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258230776255750263421836816565363784678041190190512981759034713452139041920476919699293894154496812561545476594063139681709165402371234001152495727755500739093748535719578582480043268491064842838937425282461225936882115440249140470481947720 true .nil .nil)) (.node 798172851060822868338999590004406602867585771135155348728203329887386819398314216308800948247338299360908828988662796315014128399776530008635484070772425788017330291701117897264826186678358521504126567791841120339884524059245987609185345 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092478327106018739211 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 7814708645772610486073153322902574584135659524588479755490327107945991467846067324251127190163724761087949629509796736037916715785190259650781954218013744003344098950799628623645734112984444948174802428798929451908261495870522926935301311786849614820255379128027631816803986266909481382861184925011605999824703314151102821875517999053582882093392581319319370240752423114885350562035076820906040713850407699416955998162516205538752632976455629430670109295859072802446982934480151898623342249392716013534327688508413102658704 true .nil (.node 182179607065893326067716766698485812590123763542547506030039916765308822362198456794537426171077704320937608553997385993047080145344629466881136141198348382166930313945662501267504080658894552678682938990085657783117030899464700683880104559525896063630167472023201061655224174874331274287357964816738726944688982686998777198047239853904639183270777678223710979371560422244687542855802153337529749108139895108544408219297124643680499044637974489279627670851414873033860363874493257151148868183166121377719943686656304052769298988657320848784015504535 true .nil .nil)) .nil)) (.node 7814708645772610486073153322902574584135659524588479755490327107945991467846067324251127190163724761087949629509796736037916715785190259650781954218013744003344098950799628623645734112984444948174802428798929451908261495870522926935301311786849614820255379128027631816803986266909481382861184925011605999824703314151102821875517999053582882093392581319319370240752423114885350562035076820906040713850407699416955998162516205538752632976455629430670109295859072802446982934480151898623342249392716013534327688508413102658704 true .nil (.node 182179607065893326067716766698485812590123763542547506030039916765308822362198456794537426171077704320937608553997385993047080145344629466881136141198348382166930313945662501267504080658894552678682938990085657783117030899464700683880104559525896063630167472023201061655224174874331274287357964816738726944688982686998777198047239853904639183270777678223710979371560422244687542855802153337529749108139895108544408219297124643680499044637974489279627670851414873033860363874493257151148868183166121377719943686656304052769298988657320848784015504535 true .nil (.node 16667719126821923611553237251992899230850848633573165458589026745714230230390848943916294747714215346310712112868899548549383826641675628131060096753862094427421629301794768391820573494026966904865059525692973181320271565228683041710715554747762683227737056003627064778010690056838429221844002688216478811474234511848226415365896715353701077574055837104689364512428030418361495454184074268378350778034535516943638718149082947638887175244640654240687668795367407623352884222202904121233525210694842023333601277412069686002044831114709858978184445450813972058801172668059490129204372243213767451812 true .nil .nil)))) .nil)) (.node 860905160494994562736131079 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113695982940899749092629575121241101 false (.node 316020439005297552938396719369737337729819861560745818345288780818 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314519063 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076240882731 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267628266509 false (.node 654026407325089572587182371803375971971615588199886087622760418364068168202799355693330761765785772204044681561907877229083111717236519331183780532404123436823148264481050278429815876844190993183872156211596409553703941194520485054776124569554718830903653300891123034427602604650791393855898989347359254823460693119068887118202675895617804149750067706726148889711088766055 true .nil (.node 9763011586 true .nil .nil)) .nil)) (.node 22598261812227 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258230776255750263421836816565363784678041190190512981759034713452139041920476919699293894154496812561545476594063139681709165402371234001152495727755500739093748535719578582480043268491064842838937425282461225936882115440249140470481947720 true .nil .nil)) .nil) .nil)) (.node 3822138370 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048514860043 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10843707032579 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525438313736832197777793837973364620747874719050480208377003399655135714738058267 false (.node 256251754683443262196952661923600411463226620236144091569475170446735460241784520576024 true .nil (.node 40023675446275 true .nil .nil)) (.node 11265 true (.node 1018766710508675825343591886921127990801285803514435526680031886954821517293759792557327385 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258230776255750263421836816565363784678041190190512981759034713452139041920476919699293894154496812561545476594063139681709165402371234001152495727755500739093748535719578582480043268491064842838937425282461225936882115440249140470481947720 true .nil .nil)) (.node 798172851060822868338999590004406602867585771135155348728203329887386819398314216308800948247338299360908828988662796315014128399776530008635484070772425788017330291701117897264826186678358521504126567791841120339884524059245987609185345 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685780447245239495071836692565376955792231442 true .nil .nil)) (.node 55943820430156262567754467700126707145296905070254030244945929820463191692458247989711504732293257124707206104625109410060945625578875320053009380119879830306496254382872891537134997062666968105205254017709040298376514181978793677467901529502206644602297849764854429912980158840588848871997751811886208854761143053752582968741610712517464853799085207481930059053720457816299056912195305426302521442444719755444921643783284 true .nil .nil)) .nil) (.node 461636277505000561995965443534039639256300402654001391046329182301460700657974676173018612641175011462047602245588721308006866172837618708857958368041749513503613224101705565505053300842439852366799867223304421682747223084676681125812564796669960495609306448939596687226718193073621016828047467003433568997551138789577452956179850021822796408155184012467412293076139879223672775741251914103983223288041260930161 true .nil (.node 10785111855480453805483539786128658775375767710452530113159452686566320440405470354452949486155845937234583637707863172250056996960277567655218948588526481526296793304718561681942952208751545894694586444049493384569667048271081658568620179782731736177470758174563932342474703008636947405576931231681377949642368510514774901836298808014919157245024695035134129810366302900419826369173163077413032457292587883326907541886463167029512778872 true .nil (.node 181199352938403680727271164511516841285536845776403509834893131817007523328085463358615875152689668043371658355114506020582379450168105263894241990458200745988826719631455379933470790155498257650513157224404102596350492364714970582938442958998839728538735959961811721852708939113029698423255249699796197210337738893920243354714907027815776095117941149099013104014357661833235089041399034699031176550801886008731883098039031487125899431737558138 false (.node 157164307497756154722655435831172881792305791204241756660735630635774787878169954709556307704701229982556685868681325226757564307098450620138843529022506 true .nil (.node 19056809630868293225092478327106331245579 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) .nil)) (.node 622141914160981573288885995850818813303723114476255533230653471312590321368026614161112633964640123692891099142389916827684070684132081545521415205322067533235949878966123887995840316813455268772138488402515450744183273761727349745279991942617138074300492604403082927877714846270010515578172377160347296186970768667734444359191913250617646866970197832134031251386511142310196611350125068668906016666724422742014974540592688006503032090093504887338340737815078957359887927832366064768599790435050880983216366478954998971304092347480459431006835180571800 true .nil .nil))))) (.node 15081975720662607288793426601240094323063707651848903430832604305622369825059862 false (.node 298308156416081462680983951396393524491561658993676072539490415687305168430886478385332186235683502820381 true .nil (.node 1867011074 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493289994 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132237872148 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) (.node 93547849020908548 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil (.node 306412791623120608226330317252237365902560765101222477207426694986608794582344342649365358315781907465853264293288573032006261389958178472819006025134631316824141297349192223762360009982096676544406553213639736691771 true .nil .nil)))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 1157389876684630526056405226772868392077245418774340183065791323348191221628431747291630891742276882919453469851663899801650949358621597736245333054505 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569534036272434680408135073552686404907562091832792509423641879496794441872946583264878581816968088607 true .nil (.node 473984497657671737239229483231402517693989060510584220318539760920457544050062952341106101240854956568070533294999204798447428384986680898906296589268233261171690261935912530809831500197019213151541087824433876526985708081596425127227287235042477053008607202616612367693711617388076080774813012180631554683713129838543385981479820675555489062134965001888119050871685620173927 true .nil .nil)) .nil) (.node 3909122473526885477366673381969882412200231125624706526321049444221109239394077658215195730169659727729607967587020622018222634530115189037538507382472679546728932282057872148589714093392123063164456911472422819531226734709474489209694383222377973488285710756729160140304421904214837612714797152461455745008274282212758435307630202963860123132770620568645901749348 true .nil .nil)) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) (.node 686782886521750683908045453488815218388190561287428915133466526429663670948741150754322661720199726053530126277363960164672240308629468179582852814325474182654471452025859899040741492083134172064383537515664022152678460 true .nil (.node 10445217010456593798381296633747425805202604032938687709690470579006768078211847185200682568262399255589508643624691943602231922154293099382593168252787226984667698361924835578753871458958355090800264228455665546871094404707181016002745863234 true .nil .nil)))))) (.node 1389214243993519280450712933408561843397583401216212608356547158668481475471852629704832036740625467753006114000135515696792611 false (.node 33557506 true .nil (.node 102554495826821964172388633749214170123475631257506822371307614672607989167368875725963912485829659 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil))) .nil)
def atlas36Trie_2 : WordTrie := (.node 79262014798973390169418237960 false (.node 1521087755873145016052994471248751676936673016337390963695588596720579608226569724237589624016585755 true (.node 4836884158379996202677255 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) (.node 17492630400202230628515867228735297904236947107467877048310291581119986489517488046734391585541147 true .nil (.node 17807914899422212 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) .nil)) .nil) .nil))) (.node 14605851110156081812117829214999561 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976722749133575642102557248524 true (.node 4836884158379996202677255 true (.node 187117892657617687226054599487433319145534486742030 false (.node 316020439005297552938396719369737337729819861560745818345288885266 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314674711 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076241105963 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267628678157 false (.node 654026407325089572587182371803375971971615588199886087622760418364068168202799355693330761765785772204044681561907877229083111717236519331183780532404123436823148264481050278429815876844190993183872156211596409553703941194520485054776124569554718830903653300891123034427602604650791393855898989347359254823460693119068887118202675895617804149750067706726148889711088766055 true .nil (.node 11768507394 true .nil .nil)) .nil)) (.node 27616168145923 true (.node 17213426691 true .nil .nil) .nil)) (.node 4627667970 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048515478539 true .nil .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 13180806972419 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482013619846912191442533837753298397872322843594546017745353678721140481506102740182662771508575506626231708916334713258856104662608925977541720957740089829926325193779 true .nil (.node 11265 true (.node 1018766710508675825343591886921127990801285803514435526680031886954821517293759792557327385 false (.node 4836884158379996219444231 true .nil (.node 798172851060822868338999590004406602867585771135155348728203329887386819398314216308800948247338299360908828988662796315014128399776530008635484070772425788017330291701117897264826186678358521504126567791841120339884524059245987609185345 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685780447245239495071836692565376955792231442 true .nil .nil)) .nil) (.node 165112104815224123698045834494985 false (.node 274104037215493160620918763345618457518051621901 false (.node 298308156416081462680983951396393524491561658993676072539490415687305168430886478385332186235683502820381 true .nil (.node 2244602882 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493513226 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132238285844 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) (.node 113960455884252164 true .nil .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true .nil .nil) .nil) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil (.node 306412791623120608226330317252237365902560765101222477207426694986608794582344342649365358315781907465853264293288573032006261389958178472819006025134631316824141297349192223762360009982096676544406553213639736691771 true .nil .nil)))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 1157389876684630526056405226772868392077245418774340183065791323348191221628431747291630891742276882919453469851663899801650949358621597736245333054505 true (.node 4836884158379996202677255 true .nil .nil) (.node 686782886521750683908045453488815218388190561287428915133466526429663670948741150754322661720199726053530126277363960164672240308629468179582852814325474182654471452025859899040741492083134172064383537515664022152678460 true .nil (.node 10445217010456593798381296633747425805202604032938687709690470579006768078211847185200682568262399255589508643624691943602231922154293099382593168252787226984667698361924835578753871458958355090800264228455665546871094404707181016002745863234 true .nil .nil)))))) (.node 23307147441755975568286188237789058296039430600233631649012889663199282070291149880525801375410300494002606816973939358255518652042277 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092478327106019015691 true (.node 4836884158379996202677255 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) (.node 17492630400202230628515867228735297904236947107467877048310291581119986489517488046734391585541147 true .nil (.node 20905308243561476 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 21781740271769478276417417579330038191806812137921535875344104330931228504747416338119765370005540657643370720709206559377145601653387736359171641898277811636527703636199156324407399575853036578036785256267346125423310727864925068371496998132556337471271301628940548107470007820523150496438248729122219400050403339458509056902743009618931763781481568 true .nil (.node 510081557058905925591366190657235254182415248044289534907467982903800885060312470042258570145839079937330283819210156373243273464485936512279812855688228325774392192155101430957056693698386434847842143612999138882612466133760735664336878843194932883166945785823147181329812766351278878050667080114099527247982338473689143892238839783886438677292763147251920593074799270442087 true .nil .nil))) .nil) (.node 183386712029414267203451863401385044716524062913401492471635615033260512476760014045020035501368538922955664455549021262988695596973397587230328721085132369749800526602457831623726960517349655742461062557351818957278574247897576336758275291062403270697844208115318465972211785945866186244982934180248743141957500556296698521108443757720669 true .nil (.node 4244563316329088796606703726270165324702497658913842496060892245844966096088914086993003348996597141220985127670895382711828364279337642529472967427103667020013659230610140305548582106537978048947796472528650066183463673203796318779218741874677860864818996182844101543725186537821995227458091471497701984417938666070460496015747604508988487111975041640989122901092 true .nil (.node 71356394658245122982571460412719566714682581388450929790259709165490052491328942880161250368808228098064570657104547614390026248270883128616961873504077613166992633330438496914845876767980057237028596924519550561702662149759709505148607802203149778361811542103253623946800216128989886153098098345396721872990074622002424035048265605210133943503526392027986927771432518758 false (.node 157164307497756154722655435831172881792305411914614638686669326484658406400240033536824659011042110755064783416923769217493944919710211479993303871523882 true .nil (.node 19056809630868293225092478327106330584075 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) .nil)) (.node 242551442490850722003755280995871550703094181629001303770672799160690560769084790345440297438087266941339566574104215046489626306418014917811106527030252065532900248219952797482896032580666566132821659626513658619864983325120486919385125690486062819335022459931300819904733394084873807361756637697940907920574634516100854296678069888360297765181329199780725388187369225420783580577328316760753050774309665901219654195269506232441529276558300595107836612385396233405850750770220164 true .nil .nil))))) (.node 165785544366600861120545203395593 false (.node 3213656621295031663111009929718830378602824552643569912848 true .nil (.node 4175778038787 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194402089214934932848686573537426592733080264272913864068117 true .nil (.node 11265 true (.node 187117892657617687226054599487433319145534486742030 false (.node 66919930960813759917216494957426381229992972 false (.node 50856917687519870795781887196108227543441719793744026820394737688861590551137384121508382383023130322758167512352356155919889888993872934 true .nil (.node 2433833907321513624582 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315135511 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076241802283 false (.node 13821638540279288247401210118756863237915941869408413474502144368489022049510876855999098215574592773468193810616462094060890694130478414931220163860481078221796934939189427581763025963849870288552886364932244639835374266319942201068489794 true .nil (.node 41295371750403 true .nil .nil)) (.node 6960397314 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233811751209211342702718044605918539292338037344997946146749852831273591033488371821317150 true .nil .nil)) .nil) .nil)) (.node 19573606315011 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092478327106018739211 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307520624897649088903441833469682149951839454328219283803443176242735713498727714162661012806294930665958116141098782316464412241180877752127982634 true .nil (.node 183319465614985956486029167283598217221708113705773793489674017954377466672555253083314918764429919247476602946348756021097144137000840029904812948589610 true .nil .nil))) (.node 163847023854040678824948812800100984320597705506137985530463512491272159299706704900749345088981271436239941050056447525994368035 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3995794070589191396791903908795274271396664814791348523597077113573403674180467028802149240998113649894272522589429625500803621223291641507683906324231169430608811668860857835378377963908276673063142189098925060890476690598739719210152057697231007921172060687277256292905865126347802349602448514425354860817296072776660369472185644611326114254800402014865198802319624142467063732420433574932688521281780933726713696732501113916450962805546548229806500716061597788758413943348380970454768989200719384207749758253489121852752901157474335025482785866961800212264091 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132239580180 true .nil .nil)) (.node 272268108292604320773533655127054671367179 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true (.node 4836884158379996202677255 true (.node 45683079262113693170587900155959486466805140493 true (.node 4836884158379996202677255 true (.node 19705814087964809139917137786717530821571081044312611385986095114635133013618177043302412855255295466156466092377120 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314871319 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076241404971 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 378307309121522316082849776254820220170816426145299177390357478426541595487087778564987259305245732865699781465993697932433962700595343856957940301314075637031011699604670474898820150780598062329805224133528981922429218663298506458121041784892664655889340608704497971896134159487504752232301135434773731871721702234621541021544381452019551082682748356232692635815020929292624988458492560627088446053990210932520838499444 true .nil .nil)) (.node 33287211576323 true .nil .nil)) (.node 5542325250 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620629662446531746887829123426798991816819636982266358245620300708327096686797911209544733 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 15792952617987 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482013619846912191442533837753298397872322843594546017745353678721140481506346165981834742595884585885996629606580363731899184044559944761239569523061808566315241180211 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil)))) .nil)
def atlas36Trie_3 : WordTrie := (.node 79262014798973390169418237960 false (.node 272268108292604320773533655127054671367179 false (.node 1025 false (.node 4836884158380047780022279 false (.node 187117892657617701666793604828291007565317867246606 false (.node 441819632315766925080481081409170867413879718366090876572175390556228628 false (.node 190582939579730905953028125928575222363287258971449714384313572068711155339464202561221032533783603173070669355077737300896703802968738106407 true .nil (.node 165112104815224123698045834494985 false (.node 274104037215493160620918763345618457518051714061 false (.node 298308156416081462680983951396393524491561658993676072539490415687305168430886478385332186235683502820381 true .nil (.node 2672561154 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493810186 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132238777364 true (.node 4836884158379996202677255 true .nil .nil) (.node 137189084143920132 true .nil .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true .nil .nil) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil (.node 306412791623120608226330317252237365902560765101222477207426694986608794582344342649365358315781907465853264293288573032006261389958178472819006025134631316824141297349192223762360009982096676544406553213639736691771 true .nil .nil)))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 1157389876684630526056405226772868392077245418774340183065791323348191221628431747291630891742276882919453469851663899801650949358621597736245333054505 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092478327106019132427 true (.node 4836884158379996202677255 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) (.node 17492630400202230628515867228735297904236947107467877048310291581119986489517488046734391585541147 true .nil (.node 31886406864096260 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 165785544366600861120545203440649 false (.node 3213656621295031663111009929718830378602824552643569912848 true .nil (.node 5138203151363 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194402089214934932848686573537426592733080264272913864068117 true .nil (.node 11265 true (.node 187117892657617687226054599487433319145534486742030 false (.node 66919930960813759917216494957426381229992972 false (.node 50856917687519870795781887196108227543441719793744026820394737688861590551137384121508382383023130322758167512352356155919889888993872934 true .nil (.node 2433833907321514359814 false (.node 1054332487230657790937483093085180246789182834356253514199736036836049587780252303369888793 true .nil (.node 34387016895491 true .nil .nil)) .nil)) (.node 19056809630868293225092478327106018739211 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307520624897649088903441833469682149951839454328219283803443176242735713498727714162661012806294930665958116141098782316464412241180877752127982634 true .nil (.node 183319465614985956486029167283598217221708113705773793489674017954377466672555253083314918764429919247476602946348756021097144137000840029904812948589610 true .nil .nil))) (.node 163847023854040678824948812800100984320597705506137985530463512491272159299706704900749345088981271436239941050056447525994368035 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 511889387219729576090333400238225752093785160395862558077129030185853947818830387599644759441054999614739595059888043363233227765918683250405793862430035525764431600405941434371097496749446790013341032381591204344322443806280214492100138955994148126512725390286200996938 true .nil (.node 11837755238672928369910187423748984742625213392501382547521085203771380443938963894752297747568351871247249180685120310460555948999257227622180949102437768660199849113772160808684110323192059364853239468982027428375874013732013933655453982242764612266436156917944564403545338317028859172978963537 true .nil .nil))) (.node 4324718346600668931000073041450761799970425292737945720725375497651429417128665240013838649589498273604463563557389190794733766924371849436793660189588615960797631653294517820965592921922449329517948036605339889486759893832110829248603736228954984908268733511 true .nil (.node 100206899174679021198845674302909160271628177449108542092456701966805876235105788693404723111047667286037989297843127813813080920654315288442496182214361891343841207188478493979858635409078941364680730213476194212424339904965167331878097330988585153489420737223238678677222676026635342 true .nil (.node 1686065449149511668861789519639494004411162718178820521893672012773333490011019812810841622587179705483605783113718193782041571816228910473325351021833864079953919841551834641369723370551110787150759781625955830349229877041982782240535397772826721137291579292760892187008141282265178008716368 false (.node 9367722719774017019430126895378403770464966194153767771284622813508150169363086042589508111029629371621600266596618702398660829080247040091358248 false (.node 33557506 true .nil (.node 139716131842842967511227186298895348578137475476087481284463708186636149580593386864855819070332765769030505869662975869481331215903412237764067793923221740002048728023798661253064023596980794738434599480766588994559718938918372662690436541980470157915935500532993148828822926601055868077724753 true .nil .nil)) (.node 19056809630868293225092478327106330141707 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 142266549074440133261445160520586435420923745667533382425659489401755552930731968975617812578223920093756370941406414004380643921563870839870798881837079578449442181552927550016520124473956915257633868958637747940647795878885707687561095551526588913669834919106318441577293212052714272388587680616366499109251915032044698463510551761280636089448982817503161084740929956184244636595500315915732165764379743531929726076780036438940002019373512207780360182646560936173608147450720046344456358687682361201104236950986433758248389481105711302582834027718387101784675678318155287710169174983298319662476792734936037188488919157417526469780681623889620271986793857698579158285238478256188501996913314410886622757747225406042752172412918937998998443454046225918886907669168859927371749239541080221384342536317172698170046015832024693734140092093318262502706478752141797642946483168346351256776728854723581070600863940006567908602088079465579428497027740679584332654019976727841697889220303394176796951451723378998567793960233754447750605920212265759920995022236900066597 true .nil (.node 3318475454188954388016592462069042867605375036066539028243519762559848745586396299827681469359671667187535052649567526013054364057439078069100027641703532888715958161824367944197047178079765260093594606357835602235718378257816625395025911270910220738401571350347579532313209089870289675392433789643257689519236618735777356027686483657631770107104948895941127154622211013050505314693431054651953798362350486577069930466421258317810033833942344270935197870428545329151582102146167182769195043197273357314700007598728040003794473509817028369447152227099367814761442367499340872559658707933984883634809583377418817436517508949604747238913156238477403432471927848791107748602223512411526888645538911593965446649931363083970784598785383858294326182196727476744794854256258113297403343208915550602055631041570989269606826227043528263792643586063472352461983926365269486590610001578570382111838685342555203495410390633946325584253760245577717709286428258671888884545455675634860651528775332550712955867943494890731003973178171412365257281001554939098551215587945518281882291643443659760721737004 true .nil .nil))) (.node 1051842501064834156405266819549811300263933252316062193042563142838382874616788518925501465 false (.node 33557506 true .nil (.node 8327730407884297818614672797852477346547691552405803280142766725220450733935438803723801319022939549030691735128341667025168610567057862148527371521188124418380780698287407234493733858882236167099153964565192997131330903704069415491249355195788750524278610976516792108346398269698554959 false (.node 52583833356037360148808614312937620521734833170055053636871582581031462646523981773575951996998503715705955206376174095202177212305765068952230020566569749260784734858611819053599425506112779697579904645056962788405348606290790647912349990793231789848264364247223185274666255843170489968255020338760762054998181876940609370362298185939660886087849882773492932710347053043959922620729354599215017233519 true .nil (.node 10769945602 true .nil .nil)) .nil)) .nil)) .nil)) (.node 5710673802449383806876578330478393156503959781042739904553995520231170240149707421934680308805777618802486990807558315176112793273209277255844697458820328552743245137446495019843837364746680105124330865976221245445427659556145233914222165708994518280960808938456307255711388113336455051532922137852264798996180667973861213584498704352811910051554431630194813460852172516524881702940270017163389045870 true .nil (.node 775349352233819420889323160837560468219029068729586182614551390351363058051759620397796517245373458114905286988303918598161835791089950611869813255738591586876696371085530956760283122479309549827623531890520470441745636297728767312114012426116710566007223602590442402177809291152478763534891554153864057801831792481564408416775381357396857318639103298594649996367698707006927638592371771834713814186351847762148436113749676588755508878814438170528471927605352246073710719043201074309 false (.node 2917337903127053151964336635118995407007580731269769898879716937289814314011559504648761131963460735170188277607428527540642291146180800804998900195444573145500033428456476980941751299830211513007652104264570541578398139864058882574832411523131385136562640962952461826371786437184996544374202613838034447977980727929353619665524073912450034678417912450414009941278789057704270309779781275618413 true .nil (.node 10031533058 true .nil .nil)) .nil)))))) (.node 2782084501514707018809431487918784107531 false (.node 53929120145029234535907982574845146241503407466159937916827077650 true .nil (.node 4416388510723 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604386750469966082944965297543097540139239980780114241343228742679 true .nil (.node 11265 true (.node 45683079262113693170587900155959486466805140493 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113695982940899749092629575121241101 false (.node 316020439005297552938396719369737337729819861560745818345289942034 false (.node 1054332487230657790937483093085180246789182834356253514199736036836049587780252372106146841 true .nil (.node 34421393415171 true .nil .nil)) (.node 368612307235798563907685780447245239495071836692565376955792231442 true .nil .nil)) (.node 39285124863006067307481941101082777640552770652343828471672648303938298452437351284435249583854714393463837 true .nil .nil)) .nil) (.node 484034395496163082371079780816244778608461809433736004720779797450875940549481529459728732654618 true .nil .nil)) (.node 165112104815224123698045834494985 false (.node 274104037215493160620918763345618457518052566029 false (.node 17780551696782199304162499391817660599444011389832262548177863102394650484972386263926755561571355 false (.node 33557506 true .nil (.node 118237283601601739154689466318357540565498934225881452664467499495468336151076768511583760542005993739633710998752288 true .nil .nil)) (.node 6993957890 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092478327106020142091 true (.node 4836884158379996202677255 true (.node 1174558048723030635119762065804570497270843063661618343385104025507634037365294375433360933387066873156207646 false (.node 33557506 true .nil (.node 118237283601601739154689466318357540565498934225881452664467499495468336151076768511583760542005993739633710998752288 true .nil .nil)) .nil) (.node 1042642021191253103525392247959095114722069925514929118651765083141326099009364130898379801 false (.node 33557506 true .nil (.node 118237283601601739154689466318357540565498934225881452664467499495468336151076768511583760542005993739633710998752288 true .nil .nil)) (.node 117479924153803780 true .nil .nil))) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 4887604345902548909448744687563983863515040676877 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true (.node 4836884158379996202677255 true (.node 45683079262113693170587900155959486466805140493 true (.node 4836884158379996202677255 true (.node 187117892657617687226054599487433319145534486742030 false (.node 316020439005297552938396719369737337729819861560745818345289180178 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315094551 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076241742891 false (.node 13821638540279288247401210118756863237915941869408413474502144368489022049510876855999098215574592773468193810616462094060890694130478414931220163860481078221796934939189427581763025963849870288552886364932244639835374266319942201068489794 true .nil (.node 40195524484099 true .nil .nil)) (.node 6767399938 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233811751209211342702718044605918539292338037344997946146749852831273591033488371821317150 true .nil .nil)) .nil) .nil)) (.node 19092402158595 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685780447245239495071836692565376955792231442 true .nil .nil)) .nil) (.node 165112104815224123698045834494985 false (.node 274104037215493160620918763345618457518051830797 false (.node 298308156416081462680983951396393524491561658993676072539490415687305168430886478385332186235683502820381 true .nil (.node 3310275586 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869494207498 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132239485972 true .nil .nil)) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true .nil (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil .nil)) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092478327106019406859 true (.node 4836884158379996202677255 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) (.node 17492630400202230628515867228735297904236947107467877048310291581119986489517488046734391585541147 true .nil .nil)) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil)) .nil)
def atlas36Trie_4 : WordTrie := (.node 79262014798973390169418237960 false (.node 4887604345902548909448744687563983863515040676877 false (.node 1025 false (.node 4836884158380047780022279 false (.node 3139317302581666253509945689298823642742388903352146807824 false (.node 7412503404402201907731048486715244023510021433209332988897617231514414717539350 false (.node 219727169452659164567798151471209858206918646758856623497863769989409910189500509798115393673638930490251034892638670729899488242851462737641600138566820000812 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) .nil)) .nil) (.node 165785544366600861120545203557385 false (.node 3213656621295031663111009929718830378602824552643569912848 true .nil (.node 7819135433731 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194402089214934932848686573537426592733080264272913864068117 true .nil (.node 11265 true (.node 187117892657617687226054599487433319145534486742030 false (.node 12451839295874037751545231760368597845953471786179713303459946763255415493238860628479929741990205405438939410372553974166271506189704757224266397057491375320063401648105295796243506 true .nil (.node 19056809630868293225092478327106018739211 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307520624897649088903441833469682149951839454328219283803443176242735713498727714162661012806294930665958116141098782316464412241180877752127982634 true .nil (.node 183319465614985956486029167283598217221708113705773793489674017954377466672555253083314918764429919247476602946348756021097144137000840029904812948589610 true .nil .nil))) (.node 163847023854040678824948812800100984320597705506137985530463512491272159299706704900749345088981271436239941050056447525994368035 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2782084501514707018809431487918784166923 false (.node 53929120145029234535907982574845146241503407466159937916827077650 true .nil (.node 5859975832579 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604386750469966082944965297543097540139239980780114241343228742679 true .nil (.node 11265 true (.node 45683079262113693170587900155959486466805140493 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533777617736645723919031211409079940643880178913523241416930649245497044979787969465311762600430623 true .nil (.node 39285124863006067307481941101082777640552770652343828471672648303938298452437351284435249583854714393463837 true .nil .nil)) .nil) (.node 484034395496163082371079780816244778608461809433736004720779797450875940549481529459728732654618 true .nil .nil)) (.node 165112104815224123698045834494985 false (.node 274104037215493160620918763345618457518053639181 false (.node 17780551696782199304162499391817660599444011389832262548177863102394650484972386263926755561571355 false (.node 33557506 true .nil (.node 118237283601601739154689466318357540565498934225881452664467499495468336151076768511583760542005993739633710998752288 true .nil .nil)) (.node 12221619202 true .nil .nil)) (.node 19056809630868293225092478327106021215243 true (.node 4836884158379996202677255 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) (.node 17492630400202230628515867228735297904236947107467877048310291581119986489517488046734391585541147 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 722162126857872358163961835309908776691346273836323443079574286446067209125659584902018017703133631134988416428849278126485611862832448759259205141738067514819035656392757988313893938 true .nil (.node 16778450684200565028040967367204772406820833396027312678513905056692923993622170882676241309143480245307935355333547076290663573235334716385850946069641421086016476074956306589279212727392367384992656648057913 true .nil (.node 54316571363180626684983268656340245779861178378364296247360629058151069031673188389357148937200793899227390845562277525963289020086628666437073207062505821411405724985703744893829098163958116695195839448633109914137000489746383517878612178005584618597345140234949601885419431844516293516881102378027098242460324954960554837270000067194367908513401287920470207084380794314856949732441636744580732520286756406453114814979043939266475126112664522115433665909886 true .nil (.node 1268825162249510506580697205503698491232935689856012305346123931581958521436413678038592564128672231312518213892352295124912185360381115925466803367937722852869370311908766729630523940095026079750231574113856490647613259201369795421589810052951789378009339530350333772161345564787251891466584240917682063559981725354388996652836087181874123482073861630146062027462678070918517800407570457955049101472950435296340061905210232950874084953449038640456752941260480909439686076571389539461 true .nil .nil))))) (.node 6220315810370787958720752416210161913390948779583665149128017432831076308827234069124122474909457264182439236372934943070045499117846603051240598228235566808030706345020463 true .nil (.node 141926124994088174149273382029639500979335960707106756731285910656034981762294738156779239933743418472127433580769315459152367298969702518083583417710267811978391975487634415132077504684356458787894 true .nil (.node 2390923021690130705621871474164583589271575412915886524662704511934233233314712578210955996301856784704639437889670499472622398735158730750802270495699974054280494257689319751370299845644403093371659224120 false (.node 274104037215493160620918763345618457518060272653 false (.node 738394108035710355312956638992166315583876308287940680717329779985046847900815409404877784696276514709407299249237104107361604140127021529535489625498158960452529294151634687205391578391498422398093358351349581939217719623229084983930865847394580220249867995441741467803391496311155125490843834899042090761036854786900723702949252706034712277211251816434510971892667116465403600767661903961020280939471886205159863968336441115740387183316414993764082663680367957954763448114841906231603710708194998052076227361156972771324659210331624143308536703296455172359518035656714637326020232965519355223812165303912269078317146365373400523774637989186999126247203730614231233336782108050108144501428598904864352767679798790621616613396876024467732128460196875410806956535544746995776901316233811605727202387436445158464533803580213208515123241396113528043379175435316330391412567548003096869705314797553215979037551484806637143545833473580843882935189268438317434163361427709866143479739722652050088997034580777602515867535109695803580176112015799873325422172202295797917339536798443918847736738912780624481967754272957127232309076570845467741253229203854707087972107937122700518096706511420410580324625515690346015002338983188943440183488107512905130825004627343042510856178709363955293761113667715982990389439253655485767961404399354911661787455307687341778816148743196242115627663953008032242140130735308972404344153955095390142442842899980057390190185878291373511240861015254656086821231520920771775654399562241296037684135723180023887962370088352521229253973914238501974633468181196027058535099379317287287291721552047919548711673362920044800770214302375826569937554893 true .nil (.node 17784723546461732331667177168587523005917844797107378397001307536184404382407626490193539739157531 false (.node 33557506 true .nil (.node 16745106196933008329492588789106090440017463645630741206556889943657931049175104344188590302414964846134871079307667009394601938508178130601056957396070551842873302665212469556576500895514146844630071 false (.node 7088865915780358563482222579658786571764797263735881578864823288095619799955387088206781695834887320592022421569739247470631278086552535399339605963793343300020906576623953327310560304443737238226357887840072614604838266689631570794090202185856315005910051526302561915034070557635619486954817564928178722698420642533740149850 true .nil (.node 6154859522 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 19056809630868293225092478327106329838603 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 5786773570842268720474944338959456946821756935852605106174153631455066581897379492664129616578248847109069542355459928431554220187633426318458035074954084158538540896602864298003686437932864790360057071357045933939341850048421989689928661800686429279866387448236759313951253732196440085021392708118209623896319662968916078190706046611014230876027675244993062537039457245205990001425791288133865932219808825398289649391537930450789431358176273982349566119188498865087500820306333160494932057629420665518433351594903073179781703683219235931301215640991227675507454239906570251533689157885214373873153029508673994630938645307945591142606814506406109025476317347582391229011924872181203686642742047790273 true .nil (.node 135205848443889509076908656988442493614935305899669303211755730869182622543695043349373067131228821654311021061445972785388559840344638534676631028361852359519826932125593310683769194991544455498446069649441430462617941293445105922759436985155642142621515142893465565789292008498341322138910453393131714917079465140699023633187579375172936755326763329658687329158112715049258764793129400127913146133611209390450203261220813722637063974880547506425872504888690988106184352689399739565752298036141342692130215344665072467357454756664702395235153395742873953167640665754128849913226612083764381171818201678791688484826696774549819957322248943914192546145487536807116368946028279318595462798596546648506397933513162369769603609800 true .nil (.node 224082283034693407809915304073432340077180471000247669883231244408232540058431989541775993485224856426152783782740929733566201825916187174335333906507592447304041807875401114025698710935906312077632976001562948863369865854821457748216978789036167242415202175801380802270837672767903174331549062725086218378318117690794949269901281170971746655694857588296380217529753612919562638634264061495135603382493362168181386504295727338791581609201773306049775761834842029962518199446729879911982345111123145241171311459027633971854947696464491310616853640038488592775790470585938527478567295841142725557479101041686564579684584084494727044808893032384834468147590309963231546313382135713511875535312094098762116593462004909129535078197457800981910180911841146567982025138535430007147169892637481117382504761586326788642840550441096203412760334883312167564936430001349112320185501845291845217423828909851960704048680206204771969802602120233278304185501505281966929788244764550054826315010671176531392629984716733015538428376925023172326476479905822913744320788639380356245253207264969140279382025371431310349776626752635800884 true .nil .nil)))) (.node 1051842501064834156405266819549811300263933252316062193042563142838382874616788518925501465 false (.node 33557506 true .nil (.node 16745106196933008329492588789106090440017463645630741206556889943657931049175104344188590302414964846134871079307667009394601938508178130601056957396070551842873302665212469556576500895514146542920759 false (.node 102328198875150373381192668797944367967387507902308667079733928856882339706526376494634574016073866068149088182259585942964664636807905931840225216656981655892821142348783455064066278088157902255339783779061721798706351576910214148994474971799063334536961110472870535450434795754708259775602415918484951217727343703 true .nil (.node 7514219522 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) .nil)) (.node 8077305046080985118034472811104748013477316468738264239161818466856990573811887535713111857663463822708065916409572862264453066495733069666695222941873046171049969040847579519524339977859790061639965824278978294173735231966248969792280014899834104019062397927070154318809334076114606273572896619138925993274641494 true .nil (.node 1081299466766370403511904292376405540491395447841945155669137295133137522496875682105909787739012635761331421602427577277142032468738425830856244934805507899306140897603871142466459827043949544244495285408444490351279612461949332118430190684525991074208959730905529398613702949072093538942231572904599468114771120357964649056333682446477061583774044152119078140091680384482945489548583741701829741 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076241792043 false (.node 13821638540279288247401210118756863237915941869408413474502144368489022049510876855999098215574592773468193810616462094060890694130478414931220163860481078221796934939189427581763025963849870288552886364932244639835374266319942201068489794 true .nil (.node 41157899232259 true .nil .nil)) (.node 6926832642 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233811751209211342702718044605918539292338037344997946146749852831273591033488371821317150 true .nil .nil)) .nil) .nil)) (.node 1845228284869974612307131714070489615065043158012768764457804248204227141067862411081485129327875663703284992016671085099913811405798366525083438175295746861682618659348881423887472546356337471976138671719310396829204367444711699495938738021792611977027761791466489971203857334911045365037079343021695515058673923508094371996564359258470061209564138979604353309897822298797170158174504051993588150320364954727748873367493234972194511601885242477431946983773682826519636600191743153285 true .nil .nil))))))) (.node 46787136338157223491753544873784260298168077325 false (.node 54019111814058609337535251714884000696537598717380323188030833682 false (.node 33557506 true .nil (.node 206212958211 false (.node 722162126857872358163961835309908776691346273836323443079574286446067209125659584902018017703133631134988416428849278126485611862832448759259205141738067514819035656392757988313893938 true .nil (.node 16778450684200565028040967367204772406820833396027312678513905056692923993622170882676241309143480245307935355333547076290663573235334716385850946069641421086016476074956306589279212727392367384992656648057913 true .nil .nil)) .nil)) (.node 4794463116291 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604476742138995457746592566683136394594274172031334626614432498711 false (.node 33557506 true .nil (.node 206212958211 false (.node 722162126857872358163961835309908776691346273836323443079574286446067209125659584902018017703133631134988416428849278126485611862832448759259205141738067514819035656392757988313893938 true .nil (.node 16778450684200565028040967367204772406820833396027312678513905056692923993622170882676241309143480245307935355333547076290663573235334716385850946069641421086016476074956306589279212727392367384992656648057913 true .nil .nil)) .nil)) (.node 11265 true (.node 766434888325602046880840307179982882816934878959047695 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976722749133575642102557248524 true (.node 4836884158379996202677255 true (.node 19705814087964809139917137786717530821571081044312663977854325615646102302679254551204178107230427285715076595584032 true .nil .nil) (.node 165112104815224123698045834494985 false (.node 274104037215493160620918763345618457518053643277 false (.node 298308156416081462680983951396393524491561658993676072539490415687305168430886478385332186235683502820381 true .nil (.node 12246791170 true .nil .nil)) (.node 19056809630868293225092478327106021219339 true (.node 4836884158379996202677255 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) (.node 17492630400202230628515867228735297904236947107467877048310291581119986489517488046734391585541147 true .nil .nil)) .nil)) .nil)) (.node 12187730672263875109045009197459886284829461402656567297044712974076899262885605645963810998353250133758800024112625355809 true .nil .nil)) .nil) (.node 144463757116339068706056194708181214428047536144773447108506867793150439589044800496319458764782679307931618334 true .nil .nil)) (.node 165785544366600861120545204567049 false (.node 191548861342372397369802589995791338598896536388622 false (.node 33557506 true .nil (.node 33280836649222029171678392691300199903164846826681222298434049151507259194840240134156596350577464645251478223305726009517740657700 true .nil .nil)) (.node 28715998635011 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 90429119308508166725374216249348640332148221314444026895 true (.node 4836884158379996202677255 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true (.node 4836884158379996202677255 true (.node 45683079262113693170587900155959486466805140493 true (.node 4836884158379996202677255 true (.node 187117892657617687226054599487433319145534486742030 false (.node 316020439005297552938396719369737337729819861560745818345289950226 false (.node 1054332487230657790937483093085180246789182834356253514199736036836049587780252681436089369 true .nil (.node 34593267627011 true .nil .nil)) (.node 368612307235798563907685780447245239495071836692565376955792231442 true .nil .nil)) .nil) (.node 165112104815224123698045834494985 false (.node 274104037215493160620918763345618457518052574221 false (.node 298308156416081462680983951396393524491561658993676072539490415687305168430886478385332186235683502820381 true .nil (.node 7027522562 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092478327106020150283 true (.node 4836884158379996202677255 true (.node 19705814087964809140021434046609493019940344581152721856534061418411085893829614640230589985396432537386296948034592 true .nil .nil) (.node 17492630400202230628515867228735297904236947107467877048310291581119986489517488046734391585541147 true .nil (.node 118043045981436932 true .nil .nil))) .nil)) .nil)) .nil) (.node 165785544366600861120545203971081 false (.node 3213656621295031663111009929718830378602824552643569912848 true .nil (.node 16342851097603 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194402089214934932848686573537426592733080264272913864068117 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) (.node 2782084501514707018809431487918784418827 false (.node 53929120145029234535907982574845146241503407466159937916827077650 true .nil (.node 11290509501443 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil)) .nil)
def atlas36Trie_5 : WordTrie := (.node 79262014798973390169418237960 false (.node 90429119308508166725374216249348640332148221314444026895 false (.node 1025 false (.node 4836884158380047780022279 false (.node 52669004477949972694750600143770270098079363215422289237353135122 false (.node 780627720518577790783603203803444110800024613225519199517625790911777757911877410053974027535171702274325358026852884545703653659043480651970600 false (.node 91077429329889854604386750469966082944965297543097540139239980780114241343228742679 true .nil (.node 11265 true (.node 45683079262113693170587900155959486466805140493 true (.node 1025 false (.node 1180879921479503852550 true (.node 1213556416249922681252222239495751291328394045106503763825318134070042811009741573016284748776239065909431326 true .nil .nil) (.node 484034395496163082371079780816244778608461809433736004720779797450875940549481529459728732654618 true .nil .nil)) .nil) .nil) .nil)) (.node 46787136338157223491753544873784260298168214541 false (.node 906290307032613125515445825634979294629961745802812636275401911074556948 true .nil (.node 7887871691779 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346907900869842228817633456755237382849569370147390859798989682747941850137 true .nil (.node 11265 true (.node 766434888325602046880840307179982882816934878959047695 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976722749133575642102557248524 true (.node 4836884158379996202677255 true .nil .nil) (.node 12187730672263875109045009197459886284829461402656567297044712974076899262885605645963810998353250133758800024112625355809 true .nil .nil)) .nil) (.node 144463757116339068706056194708181214428047536144773447108506867793150439589044800496319458764782679307931618334 true .nil .nil)) (.node 1040652728245615822320877734919306583290312613633295514255070054013888957883367988779813913 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil (.node 21772317482090393501638276015340977611758000412572245240031858506421345523622879320458649574548199388738520374983779119294350061887825957453672771408652072554287778978697127391972690696411992623369025627616304206334178671045109734177783722850680037141245580641593175257452378753220407663085427784294060012834894934 true .nil .nil)))) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 212578947147138617603762538628835380947785324890974749388807158856780920799857941220705227911040861322958865438 false (.node 274104037215493160620918763345618457518060063757 false (.node 1025 false (.node 13234773927208142038938938135653322024972445276481994738753609211413692078157236260047524319750397664076579210615606140764004489167030304621350605747102650239976777244551740650823269349213349509301541375280620538969810926112520175735971396879603491596284946297727249746608419907656619519664629008908263544004130976910900106396939697654844912034627641076489452261786722738753675565918468455808427855303729196440301275257259099626092171264515858782063089996236204875769429980222059787762516341380164139908481284734281017734307709832395264862558516494714530288107801087487040437033017007281572985792486722831826417921712073796575330177884502055641374141465874767748685963405016630879028979522390481845498559229234791455511422199109550045795441519897262311620141712414017021913711634961420623564082030132355417264060435053785602608861343681248691985844339588823595265585723073093774557037015765438649475320710946387324036054318785043082940191143183225835121249112633704723755492863192984438540644423743033649335366423832167706 false (.node 33557506 true .nil (.node 12597617752584979369708381109183337817683966543043984812417741446325767808771337375190416084204574807132590214607806056037899172198523538934307895362384809100532781 true .nil .nil)) (.node 11179056824930697658892728146098475366995396819385002725235684002296998684972847223376405399016184251740549422541799411537367686739469688775679776081376099719490304844414888672867232523574613453077658129357908287808320412586455040916972359434165397036875874442966287944378086646533607877573261361865527866920206056817138093421973445665740976374778143298921846393741312501995830721755575068978904598088499893386037343249777647301494153908333209172856893551909931132499567616137700951867400377413671559155742309127595920273315079179895205158315159797386532809910041759412067367104341875473065914884382651903705307239263047332204807187090486008968144842513312150195238352443792681104056363572734839544475003518441543369820128013181248564177989187515091929905302411987399321142498393207906415290734414909311855436718266260679200605376660158133605610576755445856614727036582917663370621903878664718765404522328124395225530838450652234585925175803663269498498973454323363180231238673387247498688885839173301045076103925028192018581652357135048226297273506535975233540431818377572412034125912792874567262370841409140954919676160359956832495031662793209122798839329465716820750791949425916408612903456598289531680788191359139806499394180680935196880132033728971822301088118134380804547636976152041142140950023528 true .nil (.node 4665123596764315502332885375255699773761680435173030604438911292216894706461170971628116291890219977172826968823914847482167614802759658300285528007203992982340130660436030177656353730283071986152544227904978718664383028612794479627168451176814382438396848012959073239657810540492139490085017271641997808086902079503478133481376331983992246520348421512237452912740179203871603813495352742433937840900545017743669266482741698196418305044048502303720584152881850215019649 true .nil (.node 109142111727504345978194175276481683965695104690517746834646046985610962651918627343181293966349327601441333376285251542473182504921137495732830700404696122091177888328006399491662619892636096491936747484344242322484833990071858900869743548808587619034115468993334813358360720709500464504153582585299620862616793469813454091141132092232162384533363448020902582850077726371975136807354128102999311748980737799374906636398424543027090217026774480836646737979163659061337260994534501649114659304584 true .nil (.node 25200147202877638525397622266935961175973080167257062022075768200403897242937947315821345236685052816749458867477432535661182996854461981001862953682759512931646203909055748128778557254499339305518518586597464330039935427228852809751785628667345528659151785114181691074715926519929583366096291906946510775080445996704638004141532344081923673510052351906563393664236461627783129636955607972870905204332617731541682999738131876570120402383199925601300075960391981462601780806514708710935919659768352219504677818676305115327641679173811535882767660191598033921616202611854056263552771526654071777652541522636503965010225465180806499320451152351447853218826970286736496016046603303188992659647166067436417337495193258021164178442847006887830678971588401042394907987570316423130086622543080907607319861345019302601266575930627009812274679034529155521923742165630432959964220445424189614557475813619641003925118456004956995148397063520991764602893866581872955678743978864206931237257409989904 true .nil .nil))))) (.node 17784723546461732331667177168587523005917844797107378397001307536184404382407626490193539739157531 false (.node 33557506 true .nil (.node 2006916294118171313045364478722392137879092209082584884756973529312788283510936412986253669858921216304157 false (.node 827434250485838920712689504699973349525170417723487184702372126638991118500897143284337682838911630115877250285043898839181307344807952437084544892633227175687902058542216411493326187047070147951582895524328195810408505241644063808 true (.node 17213426691 true .nil .nil) (.node 4342369282 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil)) (.node 19056809630868293225092478327106329629707 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 260289880933756709098113867431705058282069452910143539777439199998386661813117345657096168170776162210217850884778470397980680585775144180824062812736559307041302125180555189692634824396635526129884458015580489995208558034863966900306356018233808168139080842591388570119745120265027575641439120082370267025820768076758886225903031610357763755406828920976858998299644603385862549011555903830206118890645262801958854996217004676879477829180384855092580172689458206813279719337620906095373726581103089924860262544360665152763229147330915068830874029175879121920267420499147971477134724143370411570562011389766858069433230480553221064582547119394745907476190435947614177686990509124455817261415718530128250767819592129455199633915631588347247662617350646371800804600334520885880084783574898012849567239280339660007578326903554901203566161195424965897852462237339718322338950000264628582771416318036445412147349276102708851213045306580076033699969831808399233203135718867006393731909999233499765341665593814505865968092075917771759256720575295274900892040784502538251126310321334125110494976008896587097091030870732205549783211458197181802805531003700233360239696755912514036444058148391911962202127843043486231225816582948687628595837244308272097271306516476207755753186897624167457048123134268979433206318957237853949742211697055041381900749436358004 true .nil (.node 192143493232513784981623726209499818001380444711746057946695312895492203407836046815694104681795962601375317510921541166966648578484007600693045333192492198923585405573192150720129398844637537800250381217555237611657659042907138107986820534606215766371431723920871884677567624973044660188541995335597589354584900361106056738592095921056418511904981187511341978302113325712463685585502201897808267748742477680310081854827012504624061163238327654489835802202357492147452698454734319298662997385921556878277440767039996973913501481505205251610961311644842489655428531704575759568717996294964008768198779114328169438439261821936964526599769706711220841956439442216682611053359233313317626953840571613371973467499525795267169324336533005258404372971771960141426476526418862222826452436561072103510120787424420392005414061495266228416288154221328637776250933277454900144814165844786578306758354107247111780853284333534698121181071037171625586362785868086281465973087384353796145735574482088147686216007068181089344583688379553714445460978966909880649108197833608057244025350140544646805954833752732116628770688999590712122992516921352560652287486018208165698392379824663048807809992133569758199960032878910271820665429140778955777701003060461660554898118519277677981517783590568640645677397442773056384728189302183097178347447275195697418501683156543445105449653784144356263677393163247729759358287823301804280273020643169576101567454479231360407761652227099634724120698743125102195646674889354966415123185276250069221382342983635309269502991337873529839590753715259531522129093212979661363639668948092324957647329016167517442158892184480830106841751791964403659546102901567738315982781544932713961545445184486559603839534804915410836404247336937882615270557478903150970254881217569807570832878 true .nil .nil))) (.node 1051842501064834156405266819549811300263933252316062193042563142838382874616788518925501465 false (.node 33557506 true .nil (.node 2006916294118171313045364478722392137879092209082584884756973529312788283510936412986253669858921040339997 false (.node 11982838721354620671704480822307326671793606208693739013867074249880438992393535150377818345701119713937121588270499946477165427772143031970089065168273258608377655817956724381331269782053948282959412975431002143615618109 true .nil (.node 5257022466 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 686782886521750683908045453488815218388190561287428915133466526429663670948741150754322661720199726053530126277363960164672240308629468179582852814325474182654471452025859899040741492083134172064383537515664022152678460 true .nil (.node 90418759569584754162838158764470671039602093532531855412119315097747581005545768187672184544521163687566850728682217117652458876050149849457323499607509053623242960459629670145059820495657212983769575735221177193201743365498825327118781390739598766534542630388268631138303344191499873627037552564157523 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076241148971 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267628747789 false (.node 654026407325089572587182371803375971971615588199886087622760418364068168202799355693330761765785772204044681561907877229083111717236519331183780532404123436823148264481050278429815876844190993183872156211596409553703941194520485054776124569554718830903653300891123034427602604650791393855898989347359254823460693119068887118202675895617804149750067706726148889711088766055 true .nil (.node 12129315842 true .nil .nil)) .nil)) (.node 28441045206019 true (.node 17213426691 true .nil .nil) .nil)) (.node 4761928706 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048515576843 true .nil .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)))))) (.node 786267397833761269512275571815416669714327167704552463 false (.node 907584911034094699028355697725085044352632284096531238296933654316712980 false (.node 33557506 true .nil (.node 206212958211 false (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil)) .nil)) (.node 5928712090627 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346909195473843710391146366627327488599292040685684578401011214491184006169 false (.node 33557506 true .nil (.node 206212958211 false (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil)) .nil)) (.node 11265 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617701666793604828291007565317867246606 true (.node 4836884158379996202677255 true (.node 45683079262113693170587900155959486466805140493 true (.node 4836884158379996202677255 true .nil .nil) .nil) (.node 1040652728245615822320877734932162087644384535837631210993799354834066581833630331462224921 true .nil .nil)) (.node 3907606769596232571037207862709410133116953914734028720188857594838694557143278964655805274531011999236162524904919819530215024345746469 true .nil .nil)) .nil) (.node 42977193447483109077880858196767511694438446785134414196587728335948142061689069778014550360999698059332611829789581503368226 true .nil (.node 735258183587470353266652538194381488528810884962485746255112828598319361951019125937532774485127065469408258422143239743122307960297694177880017713950993963332983862559013696654339001757691140100402587024881057299515 true .nil .nil))) (.node 2782084501514707018809431487918785924107 false (.node 3214426049293830069059609328201123848051035849223133201424 false (.node 33557506 true .nil (.node 9367722721227982892024016355953989099408281770869089747260938917663780429991881877626892932947113694241923871274016548725661232490430199012265000 true .nil .nil)) (.node 41810927248387 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 105141099825826505336804237136093419725027372630793818785882688248057508884 false (.node 1025 false (.node 17961156274430256990844047829018366106250693134190770116484678480515543821974347901099898447199255000040800245728405471456496636810765056153405604344806247935954785646116554845101797157139403750462904555963104402938341666375146882511573581283534022322898944552985164044610629876519952514915742898039621503604321676464955918443810191877720117450589019378306900902539737127922619240280354332466566892660729689336812508789431405343772085429519926129631524043902 false (.node 15909584162808063100092834830505818065443228958423347875298174960391528218108512839364817669069167094840132268602637129919001317227036775778217253797880281746741302270952160793749883742780870105109121224207736090213771697226138630454890819906338512514284615 false (.node 7033542784934779888743839096740905673638644521895614425733094025858122364596294632583638113337707311287777387071014839290373259386635855931976489213195659661595248957671886739093734234482426710196916414706574492208266028362426058126070571919218096003888586295022055586217314097653352463798219147273652023607079477823911494746 false (.node 33557506 true .nil (.node 1037720416986078872551991556335754706967538306040126421004149849075289160382943855881192042493795093690263357859285276751859789210343689582707461446680881612725588865420654310506877943141048607880331770328577608496563908706046990738857741488883322312197709657530015383477284173955053984385273448091342729453082827899907592204659222612332180588203949532906063589379997868577055786733957885109081646917730139443769844382601516845702124093577867463573566246860397070873437848884545700204034664572950920987987097428768587729494860142501026742621924072073984460198622369728224230222780371165795015127140087609156861613352370627368011681296047816911560581372981706728477830826910873276156973840435175414090133111660300885725023432 true .nil .nil)) (.node 1860609 true (.node 17213426691 true .nil .nil) .nil)) (.node 5189895170 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525322504850898279473707080521864778967860013664518279702699763940924166856772635 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 875532893740892102263585203507042204329973671334902577771450608144929498923458867475379646687469998516491160005236391391102833786065270928168233412226173428713358408816939228065135531022591172971117472737953237310285163932476446877985603211312030154930542157863036519859348546874061930408591267342810511383886591593580961017742458116319596670115365861906726773522111279782436942963684854215336607335489261534688717079102389794312639752541222108560032668510010930706203831140707787799076850294106904893210739701421610424351540608945561265897240153794106408539170783447078191745574377571866969267346653681475809064411555760054725562631248501834081813747057656240727932795096611896404818296425069090121994115894174430281462268911090890 false (.node 8098157111536426623194914659756132267433989415705607968456753946100414767455444590290605329361582653879974933710740025335385286304758915603052018390974761830703162363581958605701128938657747759202883701824767492541774037709918000392662509529445845259665666585944863648660900315326041521099425403100912721022048476715068501819995044476975420511 false (.node 3614331627350554003517984941131621596858872655849286071309391673025656178435045488515230904125529409819037272408620619840358684682846459436384674531420583723580955971729331308762803026104740130176048462945858359465795051486565082069252908029838065003783854686560170046809750872225981429690302986709542143287891792679252143424598965763279402140276330265478927267136807521697990244072023006345076976096054660303986 true .nil (.node 2655233 true .nil .nil)) (.node 7447092226 true (.node 17213426691 true .nil .nil) .nil)) (.node 152968205028260182552583324830974088652958536059543308718994257087734967178722871761682847315393564852308303475812918303549706190665438592495064459619557123167621592135072799397463319563601513424588766318062430096518923681960836266760888323191416151657932061443154235907393905644208609078902097475427991353201026863154506969043603524934155766321506564114139305517634088541968455430911513866547198300602550358984446674516607610023776168629761244785123624605296881911815660672369454207323210073875559677947489165015625647217287586896339845909329418983644549906812030039659907572294194595898556458789681235237773823012087070524001344290480155233404478757455993108579711236625474031564613180489469035210053156157243084725998321388507256849687394189985097555409378526439898636600947822255099449849359289942278212704164447794889149227167582687699801543861352701621057683898340626138998850305489554870134975803979684842506758998010228431513627190049717865757291346291076668882478009920725148073200914 true .nil .nil))) (.node 2433833907321513116678 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314392087 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076240702507 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267627955213 false (.node 38983011682336900984476946103774069069124197256558304287359739444498310578036269884904072389947520029785912129992716147248930437400133569907175334239251818467566267519059793855536930372964798997871408236717963788134094547898798290179736886593980719500997859292693318988537943640398466220849692186555818010774892158452802128684680217243302115783099395437607102973029 false (.node 33557506 true .nil (.node 33670468160340089643965697658252976933899311875695688449902852407562980594732218562935582850015807824279287215135 true .nil .nil)) (.node 8185498626 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 19195506551811 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792163884972924808360294684062632977420578526298168654921811652915848614529954216319812218026746764127133263025627302079259951172012512503834395078702783344302132439676424058403123457006856648645018463104066541849772096690381651907098709063 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3251532802 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048514405387 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true .nil (.node 1477170897218394488215603815299354663872543862344559714713696345310063577305209527026521265700149272231204755437270659828514847391300973067783391677481 true .nil .nil)) .nil) (.node 14423024780179807133184337086682966865417554570462705382698296521012174591943498212169424659142428275982083632734338043406452379835969834022 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9296998573059 true .nil .nil)) .nil)) .nil)) .nil)
def atlas36Trie_6 : WordTrie := (.node 68748838915 false (.node 576601524159907845 false (.node 4714689975147295153218432009224 false (.node 88951845709107413687942683844064811264227719757792482805861582970787920468771862 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525438313736832197777793837973364620747874719050480208377003399655135714737746971 false (.node 256251754683443262196952661923600411463226620236144091569475170446735460241784520576024 true .nil (.node 33562181784579 true .nil .nil)) (.node 11265 true (.node 1018766710508675825343591886921127990801285803514435526680031886954821517293759792557327385 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258230776255750263421836816565363784678041190190512981759034713452139041920476919699293894154496812561545476594063139681709165402371234001152495727755500739093748535719578582480043268491064842838937425282461225936882115440249140470481947720 true .nil .nil)) (.node 798172851060822868338999590004406602867585771135155348728203329887386819398314216308800948247338299360908828988662796315014128399776530008635484070772425788017330291701117897264826186678358521504126567791841120339884524059245987609185345 true .nil .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092478327106329117707 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 1060953699105509744450923570180090112009989417607568987395157874861007900939940554874547617799136295744667448302764990770615641492246368623001370521481086645396540539551401239774114433872911775394383917194720444269271191094734062795707543377786975430315276935335903405038667 false (.node 528548661626573557501974281337645788729587573313539786988436543003734783190788479899767881893122282247166530917810953444230551076196802526587661391592809908063084052581382075441 false (.node 12283842787684077929796475033365629470252165240558187160464895811867469539040269783708028782215228947850183515306494708151974339030563585920100782977390169641819867090567327837899528844548206580133605742936292585038919156973333926275961342182018304439780407662680252266341831043415713754390358755531866194632333692311084820710971615452217156735607523957524789170184169088589039272979624961033353060136518775628427138108884465295943281685645751822810577259440079597919779797811547534993516021757433217238908091499974416583962740342170721793247669992241317967838239950567902367 true .nil (.node 7665253378 true (.node 17213426691 true .nil .nil) .nil)) (.node 21464029631491 true (.node 17213426691 true .nil .nil) .nil)) (.node 103871966409043230249583002281956597102813269321156607076268134951014869516363360562893061389743219254912694168411892857603040374964224079335300247760490722071853301565333048083501804817102113350418384948640200235047979297285334835320285102525533007694310587425028609778127999252520544770460745629748197632146571688882625313814349224606459597304867130140689830705697429136083321725635846271851892180748564271193686089466805575898580379335849699383517992076123263 false (.node 4475056120384696785493941630441645901213938258327590522001709758123463225642930916090725921025725274186112239695995795210271299047236698462294399266969710762299681159153114599710243012360799169448716053442610319135483005629915823266598219678104469830081134222903780371531 true .nil (.node 30709509567491 true .nil .nil)) .nil)) .nil)) (.node 1074815403393601830418568107601551993378330946506435332086407377144001808292199333027961779848728365078303702975179952689817225793235035229991685689081389376867413002822584297598328839187758908297974879339547259448917548236095987589926733006505883261415269870236934714948996971817133300308898055251408944920532187005527879390169538407326284907755590392455909879985266088172112755350714751155060160862520930281239190797197592553284131989223036515755132 false (.node 948285112548355048900415589243520382967187700177630655485282835983725083953649570904065231625388091495044962680496998424470503164949224935663774835937039956256228820738325166329734548496059781617469860566134627703632585505485362778668125530238002245 false (.node 7035111306942197970480451678506690810816533489208794267704472258232794457624408142065509016384829520732588913030836054191859408258803536207496179539703906491926859923175681413700744182837133848064829118956790485602132343727453564693597761524860200965204211888642959505325730257786074947386325884139782014764066645658233211994 true .nil (.node 37995863491587 true .nil .nil)) (.node 6398192642 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965821379198084118583659600601450538340475849493990100362906566007875820020829212 true .nil .nil)) .nil) .nil)) (.node 52332870285229743380940702339153708638423195109405063668512523715782971191448626021940261126845637221012593338674539307797392282435316141264467501013225133857032628267255017814679032503841689524391253358377926505405841758687620665331639952388949920285070653111819480178217487129473351550422308383340373664229888374130924214298122434545913050186238442264672027444345800859610626817041024743248738055358454902948164121732793400018739007789545262863644562628931814722960475169981915175776744274510158381667122591415655897979478907689936010561373846405641240312464480939954823358264179264050946809574109680143748114255972751874696035187795131064489884067549189912605712125562167853143825316476129239288397648934670641040050621640 false (.node 185344829286655306091466961083324736212467124960787261937209177171485314825260912591757705769005918607115504306886469921407940920703723675041716444656448697674785586250330062320219944838201345126509621204646586430295816667301734802527843122206181641193503923871975176440451183171642085030934175857604456674616610985468216463987094027891519928261809686837579193538447829317090886163192196863076237652579657789477228138049370319558898595311343223471754096947689222581764014291430744658031325867559709300792341859191371811959745494541899511352958972782516060782502248646618261977244940427333746415971753692823269465073362650263286143451734145289552908580809440023478969250467200495259383151297177633801291141904096815531533060216075667407637709 true .nil (.node 9108507650 true .nil .nil)) .nil))) .nil)) (.node 644589825087657881568805610217746973463069502639659949485932823397661800512190263417810734227793257379523620505631 false (.node 344522244633162149716929195443718858569577073214598643482651000797082621996993210386052401042018494483394190941490846142905493031524090102700422722001037130553184463466073189497044815272128591355006007 false (.node 528548661626573557501974281337645788729587573313539786988436543003734783190788479899767881893122282247166530917810953444230551076196802526587661391592809908063084052581381778481 false (.node 948285112548355048900415589243520382967187700177630655485282835983725083953649570904065231625388091495044962680496998424470503164949224935663774835937039956256228820738325166329734548496059781617469860566134627703632585505485362778668125530237979717 false (.node 7035111306942197970480451678506690810816533489208794267704472258232794457624408142065509016384829520732588913030836054191859408258803536207496179539703906491926859923175681413700744182837133848064829118956790485602132343727453564693597761524860200965204211888642959505325730257786074947386325884139782014764066645658233211994 true .nil (.node 37720910056451 true .nil .nil)) (.node 6280729602 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965821379198084118583659600601450538340475849493990100362906566007875820020829212 true .nil .nil)) .nil) .nil)) (.node 17683241724931 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 29646630119218315208769694213191560252396131593292056624457434207371232913155020895376535954070868657537792596043557515044655092116804337295568119422196446921494506918674014801341891402413858076770555544950079546306364244522109403909547093673271516393840376240037259748595898699834166485861380241202199354228032144882236949411348682222535734970099567747663838704781359326156246221996606571 false (.node 266734130405467557042476035978892201257582799096559913277727947123257114031489546065969820083720998417503371220588433457033115568592351583379173235116583750385027000853604948503389538071203182306809190120852608629195869304532755808031452875024346699123450172904521 false (.node 185344829286655306091466961083324736212467124960787261937209177171485314825260912591757705769005918607115504306886469921407940920703723675041716444656448697674785586250330062320219944838201345126509621204646586430295816667301734802527843122206181641193503923871975176440451183171642085030934175857604456674616610985468216463987094019241107581498710091831259318566050473621609106285964441247634511756211633575566474089848104417124729672860751804450226709384236954321068971537537909564494969837024599149317798591794643809846278153011450860040253602251912331574453514030462974444109036738920611601557085826586257761665635206988097755065932452407975042521832357530413989273998866757980523017142688165932774609216414903088673831367293852958330061 true .nil (.node 8991044610 true .nil .nil)) (.node 25107202409475 true (.node 17213426691 true .nil .nil) .nil)) (.node 682199174920696438760152018955782273291884402724963170665293829132526082425254147701436490018079709683283150195128272232970808264008638052551810027569762964707369794480941928326488354883237762197048813129344874120273588294631707165305972007725783144448526658966908809664977508833501211965727619020114360038490925238969288489818336272443576270101729804770855356697392368409885844077009969702587946427283799644644491263850748807869881012099992930409244914995418619507755139517924530262696013136343432928759333356639298214297110357279817714327715152702687772916316743884862622 true .nil (.node 5348595762041122609950720093097047269108158078915098089193073499914387723106161600869256109909382591889055943402138173198202193868943488021239481960831362563754807008809458708267588648093772181192914556574067616016855363459388635330032260545176199286015030127364739727941754398301504437081369541844350137003122626069925230481952317561845431843776749915467151953951345619325733926539610562464711397845428016575252452100618582311230248735854131729932296479286290186917495348228412018127406980246304117187121121439259131045008 true (.node 4836884158379996202677255 true .nil .nil) .nil)))) .nil)) (.node 255066025420838678953990 false (.node 4038322299907 false (.node 2433833907321512983558 false (.node 1054332487230657790937483093085180246789182834356253514199736036836049587780218174105535513 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048513557515 true (.node 4836884158379996202677255 true .nil (.node 129305482030638084 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true .nil .nil) .nil) (.node 1477170897218394488215603815299354663872543862344559714713696345310063577305209527026521265700149272231204755437270659828514847391300973067783391677481 true .nil (.node 722162126857872358163961835309908776691346273836323443079574286446067209125659584902018017703133631134988416428849278126485611862832448759259205141738067514819035656392757988313893938 true .nil (.node 16778450684200565028040967367204772406820833396027312678513905056692923993622170882676241309143480245307935355333547076290663573235334716385850946069641421086016476074956306589279212727392367384992656648057913 true .nil .nil)))) .nil) (.node 14423024780179807133184337086682966865417554570462705382698296521012174591943498212169424659142428275982083632734338043406452379835969834022 true .nil (.node 6220315810370787958720752416210161913390948779583665149128017432831076308827234069124122474909457264182439236372934943070045499117846603051240598228235566808030706345020463 true .nil (.node 141926124994088174149273382029639500979335960707106756731285910656034981762294738156779239933743418472127433580769315459152367298969702518083583417710267811978391975487634415132077504684356458787894 true .nil .nil)))) (.node 82665714508459175248495426168934883895029360971731792955035851562839865621389898879858484526717350019085447595250682913 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 6238058832899 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525438313736832197777793837973364620747874719050480208377003399655135714737155099 false (.node 15273794810977176558789769525742555347873367085227018092243383553429571404563478 false (.node 33557506 true .nil (.node 5364015047028057799728207825142621682372502122411488271 true .nil .nil)) (.node 21635878667267 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233811751209211342702718044605918539292338037344997946146749852831273591033488371821317150 true .nil .nil)) .nil) .nil)) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4966328939523 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869492890634 true (.node 4836884158379996202677255 true .nil (.node 60887059406519300 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) .nil) (.node 82665714508459175248495426168934883895028550427107131741667886565944804806034925989965825042769073815997392203343203361 true .nil .nil)) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil .nil))) (.node 786267397833761269512275571815416669714327167705805839 false (.node 907584911034094699028355697725085044352632284096531238296933654316712980 false (.node 33557506 true .nil (.node 206212958211 false (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil)) .nil)) (.node 31671825587203 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1146062857874589937112712199 false (.node 33557506 true .nil (.node 206212958211 false (.node 7964113525850931164060028496904 true .nil (.node 180872270402847790125733905261187342445114596767905625103 true .nil (.node 1569651974685675066096053641884915130477113702333670240000148914856835766792315675999996848635264630418402986957912363524175348098084 true .nil (.node 36262151307959573793894470942677340206787558907215496621495582089093858370269014678090840645939877113252828792303298146914395313796087623370478940367142007851 true .nil (.node 18835168541755909851277437435608219937733529937119257686932090053242785975726205621494635780355956818284640292605663841245600392432776015770326657460483731289683727699823521861885815055045156066959073199835135184163171352149054 true .nil (.node 69382291799691902327527987397808905176315795786767768280708123463209241914372632498853468772887388671780206375059122102311797789619983927329424179176244112036741562236020314728176840882856221698683368041634626618 true .nil (.node 435042518381313340780980259526743949851163356691796737250309583735170892691805376180037470476061894017917036817749464978659879051444917456548398962558095955361239386285478111439436549696749401718524249255793963288954066294843232244034625519226860876869 true .nil (.node 1628262412469261899902465837240751245221607694505247217776768335466807854460943436093639578240725179232209914269537388416778788411679532074405468334770577788249907643953404237535758256887475735998415423445372737697464806728931907586765889 true .nil (.node 13394831202780319307866560156377768442425461889281151214910354385573916669641769153391947729227410694982475175132056630126278928401764184491297046614226803830717843262230455464517802392003618763608196952870475461281085215395679859514596451344794328707325235190518358498250722447386690116410542606288418646534605910 true .nil (.node 6833260148470620909757838888952196826688347637195224747041609343592878119985045106787708465154711182602603817983802152974231956475664347231395407580457713366569138701489892234289422153540578729512687181401301858083875329884018104829437348907158758513792181468692142137507951190487331514459582796750661687369303770395330280402400445206483350867164551346222520897412739263489039192015660235231964007534 true .nil (.node 312514621915563510834857033683724627541435861412144495000333919644561699106951585179008012286948585682862050097442936689111089325594305540153933448882537269313696830367403285516647539823009185983722662506876939957410750561783430435890393314949163922091769887381780663890678921409019714405328515417146255105214066260246521181828821656024157 true .nil .nil))))))))))) (.node 67703388249882910177363975 false (.node 18581438257687556 true .nil (.node 389362135893739404163762771496436808823819 true .nil (.node 521169554317235419923385035952249982269839347620805912908193017339493059298325 false (.node 15273794810977176558789769525742555347873367085227018092243383553429571404563478 false (.node 33557506 true .nil (.node 78056692248036529049978821787846706608153612 false (.node 8867575062619935914099042944446452329006656308397092730898989384266947264305027537590064104383401443673678277178792613099799909204386214497906938101613155874514502776313196210015394867 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525322504850898279473707080521864778967860013664518279702699763940924166856772635 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 14590017741827 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820115649805359586346669470638040917183610399621886045680687625335046072917830958508585711775917609744917758168176879337248179720491754297994714486804111003629026422073205042072028953677780864686745245975376209841014421573301231428233507573776578590542923 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 8506506423299 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233811751209211342702718044605918539292338037344997946146749852831273591033488371821317150 true .nil .nil)) .nil) .nil)) .nil))) .nil))) .nil)) .nil)) .nil)
def atlas36Trie_7 : WordTrie := (.node 5446844186266213650151840190808429954059 false (.node 5576547761488487998625374790206680087922700 false (.node 600867586718706921480822699681758482493790696633863998911705770404602714720691476233049492961306 false (.node 139575754321584322177654829697579722106684727748061690718551575133229669896992678167811334397103237009302104999533228246758013622193767462 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true (.node 4836884158379996202677255 true .nil .nil) (.node 1477170897218394488215603815299354663872543862344559714713696345310063577305209527026521265700149272231204755437270659828514847391300973067783391677481 true .nil (.node 722162126857872358163961835309908776691346273836323443079574286446067209125659584902018017703133631134988416428849278126485611862832448759259205141738067514819035656392757988313893938 true .nil .nil))) .nil) (.node 14423024780179807133184337086682966865417554570462705382698296521012174591943498212169424659142428275982083632734338043406452379835969834022 true .nil (.node 6220315810370787958720752416210161913390948779583665149128017432831076308827234069124122474909457264182439236372934943070045499117846603051240598228235566808030706345020463 true .nil .nil))) .nil) .nil) .nil)) (.node 3113330995537952866719283585458027670884757461479822883649775843085096885859914947332895039207018224596145694709113888 true .nil (.node 67460963208783992968920666321141213996984046640613520538118645729892384824039274452588401949101554917627029626639339542055601604608805583205415 true .nil (.node 5374999855872917906754179269875083871493791590395004600692237335322574749172660140371067509691534694450805624348120136044666866683734386858917691880891772502410493950497839 false (.node 907584911034094699028355697725085044352632284096531238296933654316712980 false (.node 33557506 true .nil (.node 102554495826821964172388633749214170123475631257506822371307614672607989167368875725963912485829659 true .nil (.node 10926691628395674019219229978458523356661842479972255088692232545940546794597077752430846715947912433918184360347001268236966635701305498674381864 false (.node 4475056120384696785493941630441645901213938258327590522001709758123463225642930916090725921025725274186112239695995795210271299047236698462294399266969710762299681159153114599710243012360799169448716053442610319135483005629915823266598219678104469830081134210771260109899 true (.node 17213426691 true .nil .nil) (.node 20604784446467 true (.node 17213426691 true .nil .nil) .nil)) .nil))) (.node 12012240227331 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346909195473843710391146366627327488599292040685684578401011214491184006169 false (.node 33557506 true .nil (.node 102554495826821964172388633749214170123475631257506822371307614672607989167368875725963912485829659 true .nil (.node 2667649323338787602348444818959600428872520136711976340012752086411266307274677185652062186510720809062056728600342106503165682544264039916583 true (.node 4836884158379996202677255 true .nil .nil) .nil))) (.node 11265 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 33702522437429673891015297067656769220719016109642905344876025600101773412553589495476697145417157943779123681468822568063143892924944801107117613432281603115176809982584826114198124384263235957964235365039701050 true .nil (.node 763186089828116389508796679821691280581163172473532530852314625595987779935605137210267872755425579253558013456315948942660097915406523588128746293925739739514215505148943794703342536878462548856932592773909854230116950925856995161420865 true .nil (.node 3619059444454248509649527129797396614786115970326039605104947781511466094367381306006978759607122207361929464240365862194630878675019108985581077857440601612799039680409971717168677000872960212648063173065323090155998641972885952504163207602224109260202898503 false (.node 54019111814058609337535251714884000696537598717380323188030833682 false (.node 33557506 true .nil (.node 91169029936557414230271358886579325000556393738891200580647266054836420022254711750410860169888211990055120796798102126686273554604778556802759565364715054992746492537943048261705432397405436463190549869109925483152807848991901723976434754 false (.node 135772869696332401751544821225423125055035221019952023405480878727443968744941921198901019213274116762429791242667444864784860531898474032392977513355629412479492250186886516736761768797613597444601331611370427842915008482210782845914869869138359492856470579596632581993221978958879681841158182535747671001824326399993488434197966108227081086759330913 true .nil (.node 29850264382467 true .nil .nil)) .nil)) (.node 17098949954563 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346907900869842228817633456755237382849569370147390859798989682747941850137 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 23464516298196430569511665901420193119623525201951604416038268356617262961242285691772028646512963963044656267672946837954243949486079537929118841102295186696716321732255982142221605089746590479534514316376718673261046847391772556905140386914400660259264530070440471624930311273509753965868879137874 true .nil (.node 540839471780512140705155687525464741660670198226689505270441702702740084072746063823546005776531094145520128469389116945344333286584546921733767221821128222294062829422525252851429847841974382967978341559182164876188008208756854815373837279401306416566872281044495110373690504928920861892534947211527285220685022471282242649 true .nil (.node 152677864985622050485435158603501572359892808503140505500497303760500328768766347724617253231213406714478939722037442515455891884446609705062208609371417712455618450495155452110236114969665109444698427281458342018283194523443285015011487040934400954139938450568720372162852192223066617574988994232210971233158950264095842279376015674469469 false (.node 53929120145029234535907982574845146241503407466159937916827077650 true .nil (.node 24522910639107 true (.node 17213426691 true .nil .nil) .nil)) (.node 996040781915176121200594791350957110121872818142617065149346090761186260491628608526169622096480062735359248077513142341454653622090281064162465288094293734049115606554005612792522668989818052680189522431699289903148391686826921490283097813512536099487267170007191145413650957784768860898034255675630825900979185873184172459020972598305944019017819661366694267767418378879439976 true .nil (.node 22969210303075856604834890907716148054167649022813390577405444262021510402183104085648780264776072934889671710012923704378134093956458788308067864167043538063982576088551941811442100478215845084351878903053427559702112510965098448544857068588534576716893507695005788614203097378381536945589763702703995642378329298262666268285233478535391257794135816272200465665574581822406392606572122372099563774293103 true .nil (.node 386145803726562119698433092720187373261449937120645293023642716298613328302237709773052832208312861275754544865377913009634607139659827386092070362774158022808751184284084825403019700010185265190649831494065987591781649125830116773296008742953708183948228537881757365436995690496295630996089101682714572209939337226796272989579174685726893364554239875558670567270971056845688660233346196404103559585393870034033 false (.node 3213656621295031663111009929718830378602824552643569912848 true .nil (.node 35624361858051 true .nil .nil)) (.node 2509127350740599471652848312687049734167018501570946954700947286680553075889057417770205924470705725487633178224900687280469712010175473542357534857403000636843621390434024475453492954920864168634001227700874664475920281208567351775002856023445213258004298398492975221665762927965569059676091172561959573070174958660226804546322751707021770066506923722488127353433337900257287619401771859104731267498696045990005502426399772477752567721725806510279804 true .nil (.node 473540576037573630909982269775155570520659453321259901100840502424464880332820821922938060505229671480790917057952634515470867775789786460300187907482687344316522903443442028039912470522540563235732260170113205048717175758341731023936 true .nil (.node 58471705949082493474998157145389877922208216685402291525959939627448116440921555034306544097410736536181016895912776565402859234212108194263009119100940398290715865159092542668346975968852785004874672580580811586158846448380777070832976448078624989215990488233794127736123619761567356246416896604981467855861143204013998946014206022947177015336929400792080894261976617984212697812486561587058634823394512263381802375098790331552563936825312118415133118962689060143738782758019 true .nil (.node 11216666475204605142380338717652764558433616678998137184222981964963249235738043794449757880570417564780666131655287790365243761629316979166483677704524972118845266667172744846233261900450967794953302556215273940509692761233850471544553023831489496061656970311 true .nil (.node 47503674147512895613388745189328570284039618125205664308974961497521903976098109619232450021670184727867962544067152084798074144047313361785002634308115939409380798155930066474071444718305335966772464045887792856420276723001724243681977981301737900319955998079597915947965111710954194821868266801889880532116968660893411555725605066129319075558480195748327460991561224245992843141483488572897304523387638593105055594155124 true .nil (.node 1118508211336048413086887775370724400614554859726110655181492758288559833209389636306272568773363424117410653618197983164276672675461439483762136351709355605465223949233734952775437438461724380718871719674652586818969100280428462491128118899170639719974318043093327728063256550238845028540686945161334983019290753380578326313379109901611662382771884742998685490881583422800015829285913201550997229175780886150840265452948078778529265649754625291387 true .nil .nil))))))))))))))))))) (.node 18581438257687556 true .nil (.node 389362135893739404163762771496436808823819 true .nil (.node 15448911754566050247394664324706903118601876197101435343317563261766306725225241821427302111102460380988096560395945396218382350802081378022705793670727074859 false (.node 33557506 true .nil (.node 78056692248036529049978821787846706608028684 false (.node 8867575062619935914099042944446452329006656308397092730898989384266947264305027537590064104383401443673678277178792613099799909204386214497906938101613155874514502776313193254272318515 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346909195473843710391146366627327488599292040685684578401011214491184006169 false (.node 33557506 true .nil (.node 2667649323338787602348444818959600428872520136711976340012752086411266307274677185652062186510720809062056728600342106503165682544264040537127 true .nil .nil)) (.node 11265 true (.node 12858643671374503870589206684418599643820366339165694829218833 true .nil .nil) .nil)) .nil)) .nil) (.node 12321553392643 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820115649805359586346669470638040917183610399621886045680687625335046072917830958508585711775917609744917758168176879337248179720491754297994714486804111003629026422073191564806589137682351360919766657812961378143568497355372546979640943925297967456586827 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 3113330995537952866719283585458027670884757461479822883649775843085096885859914947332895039207018224596145694709113888 true .nil (.node 67460963208783992968920666321141213996984046640613520538118645729892384824039274452588401949101554917627029626639339542055601604608805583205415 true .nil (.node 5374999855872917906754179269875083871493791590395004600692237335322574749172660140371067509691534694450805624348120136044666866683734386858917691880891772502410493950401583 false (.node 1025 false (.node 857987457462610554436191861301792497914357184454052538381582518572364749547296409251408263081159532870829908176908142596716220460043669521413510981454666123186385757403581105133634460445303638274691976907534227683664030527528966948892466049312174286680944046308048118454725811045649005835282237771459209091305241500078134878049044757396046089572353707579734672381793534661131368 true .nil (.node 19830139052910502356206301536922790880459259265982685341307715627007686274604941932924812973308159859396670957957249250715622802114414992060288684932638485857171256070738334260446568195915611759105096732594545602866141345267131082346543425882485174940692517417894136065752392558056604607466269455626766335159504074087721964549858101313306255109243353694854436731893599940853283126896830006073183157892207 true .nil .nil)) (.node 907584911034094699028355697725085044352632284096531238296933654316712980 false (.node 33557506 true .nil (.node 206212958211 false (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil)) (.node 10926691628395674019219229978458523356661842479972255088692232545940546794597077752430846715947912433918184360347001268236966635701305498674207784 false (.node 4475056120384696785493941630441645901213938258327590522001709758123463225642930916090725921025725274186112239695995795210271299047236698462294399266969710762299681159153114599710243012360799169448716053442610319135483005629915823266598219678104469830081134206406323053643 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091345289906687545651484348350099471969278852091801173206184702593126632474 true .nil .nil)) .nil) (.node 17408263119875 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil))) .nil)) (.node 33702522437429673891015297067656769220719016109642905344876025600101773412553589495476697145417157943779123681468822568063143892924944801107117613432281603115176809982584826114198124384263235957964235365039701050 true .nil (.node 763186089828116389508796679821691280581163172473532530852314625595987779935605137210267872755425579253558013456315948942660097915406523588128746293925739739514215505148943794703342536878462548856932592773909854230116950925856995161420865 true .nil (.node 3619059444454248509649527129797396614786115970326039605104947781511466094367381306006978759607122207361929464240365862194630878675019108985581077857440601612799039680409971717168677000872960212648063173065323090155998641972885952504163207602224109260202757191 false (.node 1025 false (.node 42124759528908217489293662789151588745997204728577720206467189494992409058662836984981060113283586625028473891629605035074761079170165155168418418861436453151941278701560995863087590927180773192757044343803799949575646928528116025019837749338096559633090304086534373807503786091903665294325650290933239127380827266688412996347155297540935312223131527851369600324673075951801607032503629625198693823417714522058162140329081961347388163203423553301596262575975016964007966306725335535343960926671826784586129886158502211215596461884398927536051508882436524357400757141089468407604810281771467731218343768241195502787524061647387430219634658751077281008820 true .nil (.node 970605630630487709692116886762874090308747372658059118409521209849388605104077687652004696870913866184853926948288447355455994764062493227756376568709275611015509871674551344651074131587509756993602532401305439513988027875759270382106797962582204835445345400568634362750977603214301386139338924420132175208982991422191186908187299823377239588575192929014839727013279515206522412480267315302471869064907879694433418726055210563885423661879098424246430318261789425112028477299383091536156470228469334900459187929443407180613009746865750984837800659159405017129914167824308639184734537978109456511064758381578775149508195544203654663439117950351125083559400249386706298357405463739 true .nil .nil)) (.node 54019111814058609337535251714884000696537598717380323188030833682 false (.node 33557506 true .nil (.node 91169029936557414230271358886579325000556393738891200580647266054836420022254711750410860169888211990055120796798102126686273554604778556802759565364715054992746492537943048261705432397405436463190549869109925483152807848991901723976176706 false (.node 135772869696332401751544821225423125055035221019952023405480878727443968744941921198901019213274116762429791242667444864784860531898474032392977513355629412479492250186886516736761768797613597444601331611370427842915008482210782845914869869138359492856470579596632581993221978958879681841158182535747671001824326399993488434197966108227074865850991713 true .nil (.node 24832223804419 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 23464516298196430569511665901420193119623525201951604416038268356617262961242285691772028646512963963044656267672946837954243949486079537929118841102295186696716321732255982142221605089746590479534514316376718673261046847391772556905140386914400660259264530070440471624930311273509753965868879137874 true .nil (.node 540839471780512140705155687525464741660670198226689505270441702702740084072746063823546005776531094145520128469389116945344333286584546921733767221821128222294062829422525252851429847841974382967978341559182164876188008208756854815373837279401306416566872281044495110373690504928920861892534947211527285220685022471282242649 true .nil (.node 152677864985622050485435158603501572359892808503140505500497303760500328768766347724617253231213406714478939722037442515455891884446609705062208609371417712455618450495155452110236114969665109444698427281458342018283194523443285015011487040934400954139938450568720372162852192223066617574988994232210971233158950264095842279376015674272861 false (.node 1025 false (.node 441727450035172649346378031842027841825250910495250657552291295039143299478030209753938706270459992832691736350075930183588681902964801960281410247823068200435138325565099723888238164549977486219181450878248820992208215549438070184412153004460575414980076574124121137341895895849490464469365150067582769853239949878387265090418149215718732552604628691987050957432125192307273036886353078158740016026021559273237060908579208900528477431857311221061729700931373852940174989603724536540842100922031803530061745660854389268534934472116637895446714745831744253680657156629756636837190729702819734429264003927788206569895528409360177957127346115647212732283862359474344297680126315769065989161821079165169357789268915771695213987316699133092779154382150176171774894257059193539806261636587637974643326788926484930354351620167269794463065436674215381460793879071709637826437167368381054569690382873227003901215994 true .nil (.node 10317064401979953474440129109033767681996400421355075318952518121958468620197802103202608153847351492638914330500835216738646694781940312060868629140701804008555248946406025181448327600304275929634838965580862497080293147795285265390525097392046465714666004125464355207524650933900767407826672998350328253996867468420920101344905687080585137633608651121466152306228117068416788674971983542038934792444485745226021870968387275220983364469409876794848655107093758154146359850803007122200895465055986094351875156674877624820087975587279680130642966966643627703359629218252890310838252550524874677021345937507373029227596893239317464017339829587011654985807901590247477047238816144328998648961242591566214348911230845844947162610834182255409305919154273621957244449673055282676419185452360710114557651239319101853406240566426180887641584888352705476267154845907265234310949376458570219634647506238349950411975955688890685131232309687553 true .nil .nil)) (.node 3214426049293830069059609328201123848051035849223133201424 false (.node 33557506 true .nil (.node 3115773856351551811195734517967941668796762251824806427786328020371486253257903945688419226482237086507786971549852783453989438644208797407965188841768548811972436222520180677507410166557032327641905489891217398709980646546750884281968279586409647187540972802131443939501185909263437301113330852434427326143720983033758924954483161001053 true .nil .nil)) .nil)) (.node 996040781915176121200594791350957110121872818142617065149346090761186260491628608526169622096480062735359248077513142341454653622090281064162465288094293734049115606554005612792522668989818052680189522431699289903148391686826921490283097813512536099487267170007191145413650957784768860898034255675630825900979185873184172459020972598305944019017819661366694267767418378879439976 true .nil (.node 22969210303075856604834890907716148054167649022813390577405444262021510402183104085648780264776072934889671710012923704378134093956458788308067864167043538063982576088551941811442100478215845084351878903053427559702112510965098448544857068588534576716893507695005788614203097378381536945589763702703995642378329298262666268285233478535391257794135816272200465665574581822406392606572122372099563774293103 true .nil (.node 386145803726562119698433092720187373261449937120645293023642716298613328302237709773052832208312861275754544865377913009634607139659827386092070362774158022808751184284084825403019700010185265190649831494065987591781649125830116773296008742953708183948228537881757365436995690496295630996089101682714572209939337226796272989579174685726893364554239875558670567270971056845688660233346196404103559585393869728881 false (.node 1025 false (.node 994298324867280175125284000085779297273392604888660537947445227717432186590425449366255141747682224251994027678361010571809630347118241876330127955789063318997444881876192443061752691651023122215717852707698414414451475859475422463973453666939710692917226926451726740518738923608392208965646009621486428050272752811785344420002579012378108272457483942397846795895574305302640383126068099262094517279748307972835864789987079380101042705074542239027639051059461026399237576883715455692362005835643070736965897583273474582331519619102677047482937845949953741869886997925490980677856685583939683876363384998195510681208707465449244441694855612833989112831404774329697332665767212916154123238214322943512584242837234978405414764441194321723977072451123809231298044872250885176791356716619170955602147889755978586048914884754123466693834652098768870112874659660107518055777574715685428158444378075644038626741740063588794639299354984011380771124420284098283269130448319721224336209337185772303593428294014297558877891868409144079278787593915586133867953268864006867594932875918870026821039539538324611601466738983743209497675906385859769447738 true .nil (.node 23185529052939814225786774186917081418254246933344758871050215448685273102669242903702665870710412499690281560801319621547956348116919298356518849043859730003624964871798052227596427119967455847752082666353856910210882236917656122809726073811232169760526623951237585654712509278037422380272958537873117250573179107581847567583325253815789053539777949488630784991938944531286509510744274244133621137319784695340574638979421445830254717617271030746335205610646719812059781076520500064685147801384489529859962699958083922826689426486641302729371989720311225986385748576187254229496223127368140563243591904614029533461075183298331977082015698703490550806656103761585949693324700495445869450131808515582864173727509070639152176198245189885208137448730022203813470457083071055517833176744638493934109371488311130782475983812875982208787875224303725825369150535264138889236317040753261831594507317987324440135049351216828280211402701978601192094715833249201034939875875250930539604050227164879174798702593024404413355758191790928417105156651536091488237286274461568401148943643027469212790386314311131301742066482822062209809363167307399145749906087227920420240799839553 true .nil .nil)) (.node 3213656621295031663111009929718830378602824552643569912848 true .nil .nil)) (.node 2509127350740599471652848312687049734167018501570946954700947286680553075889057417770205924470705725487633178224900687280469712010175473542357534857403000636843621390434024475453492954920864168634001227700874664475920281208567351775002856023445213258004298398492975221665762927965569059676091172561959573070174958660226804546322751707021770066506923722488127353433337900257287619401771859104731267498696045990005502426399772477752567721725806510279804 true .nil (.node 473540576037573630909982269775155570520659453321259901100840502424464880332820821922938060505229671480790917057952634515470867775789786460300187907482687344316522903443442028039912470522540563235732260170113205048717175758341731023936 true .nil (.node 58471705949082493474998157145389877922208216685402291525959939627448116440921555034306544097410736536181016895912776565402859234212108194263009119100940398290715865159092542668346975968852785004874672580580811586158846448380777070832976448078624989215990488233794127736123619761567356246416896604981467855861143204013998946014206022947177015336929400792080894261976617984212697812486561587058634823394512263381802375098790331552563936825312118415133118962689060143738782758019 true .nil (.node 11216666475204605142380338717652764558433616678998137184222981964963249235738043794449757880570417564780666131655287790365243761629316979166483677704524972118845266667172744846233261900450967794953302556215273940509692761233850471544553023831489496061656970311 true .nil (.node 47503674147512895613388745189328570284039618125205664308974961497521903976098109619232450021670184727867962544067152084798074144047313361785002634308115939409380798155930066474071444718305335966772464045887792856420276723001724243681977981301737900319955998079597915947965111710954194821868266801889880532116968660893411555725605066129319075558480195748327460991561224245992843141483488572897304523387638593105055594155124 true .nil (.node 1118508211336048413086887775370724400614554859726110655181492758288559833209389636306272568773363424117410653618197983164276672675461439483762136351709355605465223949233734952775437438461724380718871719674652586818969100280428462491128118899170639719974318043093327728063256550238845028540686945161334983019290753380578326313379109901611662382771884742998685490881583422800015829285913201550997229175780886150840265452948078778529265649754625291387 true .nil .nil)))))))))))))))))))))) (.node 6145 false (.node 9217 false (.node 19811877512724464394605431816 true .nil (.node 15361 true (.node 4836884158379996202677255 true .nil (.node 1478310777396228 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 17409 false (.node 19811877512724464394605431816 true .nil (.node 23553 true (.node 4836884158379996202677255 true .nil (.node 2463816885564420 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) .nil))
def atlas36Trie_8 : WordTrie := (.node 6145 false (.node 1379659584294977758077452745190409 true .nil (.node 19457 false (.node 19811877512724464394605431816 true .nil (.node 29697 true (.node 4836884158379996202677255 true .nil (.node 3167676167982084 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 27649 false (.node 19811877512724464394605431816 true .nil (.node 39937 true (.node 4836884158379996202677255 true .nil (.node 3871569818532868 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 31745 false (.node 19811877512724464394605431816 true .nil (.node 48129 true (.node 4836884158379996202677255 true .nil (.node 4575429084173316 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 44033 false (.node 19811877512724464394605431816 true .nil (.node 60417 true (.node 4836884158379996202677255 true .nil (.node 5420060231470084 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 50177 false (.node 19811877512724464394605431816 true .nil (.node 68609 true (.node 4836884158379996202677255 true .nil (.node 6123850769243140 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 70657 false (.node 19811877512724464394605431816 true .nil (.node 91137 true (.node 4836884158379996202677255 true .nil (.node 7390797477602308 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 93185 false (.node 19811877512724464394605431816 true .nil (.node 109569 true (.node 4836884158379996202677255 true .nil (.node 8657744185959428 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 111617 false (.node 19811877512724464394605431816 true .nil (.node 128001 true (.node 4836884158379996202677255 true .nil (.node 9924690885929988 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil))))))))) (.node 66919930960813759917216494957426381229954060 false (.node 2433833907321513042950 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314275351 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076240530475 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267627627533 false (.node 38983011682336900984476946103774069069124197256558304287359739444498310578036269884904072389947520029785912129992716147248930437400133569907175334239251818467566267519059793855536930372964798997871408236717963788134094547898798290179736886593980719500997859292693318988537943640398466220849692186555818010774892158452802128684680217243302115783099395437607102973029 false (.node 33557506 true .nil (.node 33670468160340089643965697658252976933899311875695688449902852407562980594732218562935582850015807824277097114655 true .nil .nil)) (.node 6675096578 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 15518007585795 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792163884972924808360294684062632977420578526298168654921811652915848614529954216319812218026746764127133263025627302079259951172012512503834395078702783344302132439676424058403123457006856648645018463104066541849772096690381651907098709063 true .nil (.node 11265 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 2613826562 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048513952779 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132239334420 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true (.node 4836884158379996202677255 true .nil .nil) (.node 1477170897218394488215603815299354663872543862344559714713696345310063577305209527026521265700149272231204755437270659828514847391300973067783391677481 true .nil (.node 722162126857872358163961835309908776691346273836323443079574286446067209125659584902018017703133631134988416428849278126485611862832448759259205141738067514819035656392757988313893938 true .nil .nil))) .nil) (.node 14423024780179807133184337086682966865417554570462705382698296521012174591943498212169424659142428275982083632734338043406452379835969834022 true .nil (.node 6220315810370787958720752416210161913390948779583665149128017432831076308827234069124122474909457264182439236372934943070045499117846603051240598228235566808030706345020463 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7544173609987 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525438313736832197777793837973364620747874719050480208377003399655135714737419291 false (.node 256251754683443262196952661923600411463226620236144091569475170446735460241784520576024 true .nil (.node 27375574461443 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1018766710508675825343591886921127990801285803514435526680031886954821517293759792557327385 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258230776255750263421836816565363784678041190190512981759034713452139041920476919699293894154496812561545476594063139681709165402371234001152495727755500739093748535719578582480043268491064842838937425282461225936882115440249140470481947720 true .nil .nil)) (.node 798172851060822868338999590004406602867585771135155348728203329887386819398314216308800948247338299360908828988662796315014128399776530008635484070772425788017330291701117897264826186678358521504126567791841120339884524059245987609185345 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 5653767054339 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493077002 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132237515796 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 135218209383312388 true .nil .nil))) (.node 77076304383314948 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true .nil .nil) .nil) .nil) (.node 82665714508459175248495426168934883895029570844893535590640056785250193868222882931705691000239671535956461937798155297 true .nil .nil)) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 1157389876684630526056405226772868392077245418774340183065791323348191221628431747291630891742276882919453469851663899801650949358621597736245333054505 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) (.node 686782886521750683908045453488815218388190561287428915133466526429663670948741150754322661720199726053530126277363960164672240308629468179582852814325474182654471452025859899040741492083134172064383537515664022152678460 true .nil .nil))))) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil))
def atlas36Trie_9 : WordTrie := (.node 3504881175810975981787948245026317051737877746819143672703055869325663569267537221828766252903498644169531615957259589985847834033969302023848615847757289248779319612534893134397810883028917812278 false (.node 907584911034094699028355697725085044352632284096531238296933654316712980 false (.node 33557506 true .nil (.node 206212958211 false (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil)) .nil)) (.node 39817449890819 true .nil .nil)) (.node 67703388249882910177363975 false (.node 4098597239854875991857895959540216218329126951463404840645354257191955 false (.node 2433833907321513094150 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314351127 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608466238509 false (.node 13818484611621658335449127534095831374573290363219901934246350664255715163266055913695967212217644814402542275731298041141107916095644149415997132187788944412350169189471291619203458750904737819213100180637300235349896448554978019194700866 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267023893517 false (.node 10798265745653762812856125680531493126645778572571605827667274054876891375386655767864488131087941974920884758119499560826122352166081364815682900550163499012735218267662573718823331622473271307162133060203561996586320205922862582573488880217249149394513311379245843490090725604726661847056440393895549931685648200203238281289542484727944449560679497774036906871005900130872198249 false (.node 33557506 true .nil (.node 33670468160340089643965697658252976933899311875695688449902852407562980594732218562935582850015810776020777374751 true .nil .nil)) (.node 7807896578 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 1082369 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869494449162 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3058541570 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048514292747 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true .nil (.node 1477170897218394488215603815299354663872543862344559714713696345310063577305209527026521265700149272231204755437270659828514847391300973067783391677481 true .nil .nil)) .nil) (.node 14423024780179807133184337086682966865417554570462705382698296521012174591943498212169424659142428275982083632734338043406452379835969834022 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8781434678275 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525438313736832197777793837973364620747874719050480208377003399655135714737663003 false (.node 256251754683443262196952661923600411463226620236144091569475170446735460241784520576024 true .nil (.node 32015532053507 true .nil .nil)) (.node 11265 true (.node 1823522621099922658204340039969574385694483688509999535201675073422479652519437230641264524351115086071467980397058502246552344834228022317737316103638910768419304656093633393519491678772654637646986816749833252068145174558998444571516271447329313383944948205086194102058500177021957232205800504082080200099541963528830401489001693231189086 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 6375531348995 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493234698 true (.node 4836884158379996202677255 true .nil (.node 15252045367263058380076636236421490852412270155497723678797546244076924152128534 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 9460935682 true .nil .nil)) (.node 89324555811898372 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 11133662864446302288207887353592896925130738683310978278207277879800108830823768454414543865838288171087620188075211874754968702182652238481249025673306126465068081038962082445166872137956412872525938519082299636866713789198674327589676926523133442967069825961032 true .nil .nil)))) (.node 1389214243993519280450712933408561843397583401216049775731057182768667078774184162334413375824689410709825626772624387858236451 false (.node 33557506 true .nil (.node 102554495826821964172388633749214170123475631257506822371307614672607989167368875725963912485829659 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 39268378194763953933983799324329945811525992297137162869299193410482740104602769457007433702092208935251572865222293531507737635 false (.node 2433833907321513278470 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314637847 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608466652205 false (.node 13818484611621658335449127534095831374573290363219901934246350664255715163266055913695967212217644814402542275731298041141107916095644149415997132187788944412350169189471291619203458750904737819213100180637300235349896448554978019194700866 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267024632845 false (.node 181164836840234239924054797465423854988251582600205506437632632949865460013399007335108376104698717508714266498078597943884993144718414931087512210036611858252445507683720814396622300469864526946861453371776163586119956739932344886153258817002915905208019039884865433335445963067229826767024864679510722642675363954820972544663412807457425266280625040926536378546750123770071136690244715 true .nil (.node 11466417154 true .nil .nil)) .nil)) (.node 1590273 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869495536650 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4468241410 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048515380235 true .nil .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 12665259863043 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482013619846912191442533837753298397872322843594546017745353678721140481506069129089053252488152077272372954176677364030360616714473429660127373666293994774274299137075 true .nil (.node 11265 true (.node 1823522621099922658204340039969574385694483688509999535201675073422479652519437230641264524351115086071467980397058502246552344834228022317737316103638910768419304656093633393519491678772654637646986816749833252068145174558998444571516271447329313383944948205086194102058500177021957232205800504082080200099541963528830401489001693231189086 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 8918907194371 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493742602 true (.node 4836884158379996202677255 true .nil (.node 8745136235208901586823215738338714526669117410031875809739747701818690589770020194353577272616440449847665192712748777986354614206325769102290018899005335260333874292071766967436971059 true .nil (.node 131980422307634180 true .nil .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true .nil .nil) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 348490851163098295277951949419101044402834491838045107795821300034264899200595138025216574048024229857645461051985849724437114929441264526828770051376252957225200601096104029257099482163 false (.node 2433833907321513565190 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315051543 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608467272749 false (.node 231835701121852672172030469651073127670793000254458750249668822305961612528589885532154600248293266062511362709075545196601253987646498553888457742095087682817991856128304785294366175411018981816307131760191003705316048295039754103281641410530372 true .nil (.node 2329601 true (.node 17213426691 true .nil .nil) .nil)) (.node 6549236738 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233811751209211342702718044605918539292338037344997946146749852831273591033488371821317150 true .nil .nil)) .nil) .nil)) (.node 18439390915587 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 12802732379139 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869494481930 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2508797950979 false (.node 19811877512724464394605431816 true .nil (.node 195585 true (.node 4836884158379996202677255 true .nil (.node 14710865244961796 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 419669624801223306688624513100466879036118388507845444992754997189667488522005009586160221838261003969133605074587866337297588133299762192992117842420728889261902693894116035718773365395758767093979479031794745362708316014934833431886847071612587929556912743399471614298387662407900499153255603881041076709101628349284173856104918514895370608718217729856092987513122697362022542583951851342301267178839146321732868347625855185219332411230084469755004 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 166973966804360658544796442297353 false (.node 157164307497756154722655435831172881792306320800594172160128519713649363873669627925971086530832074476670766381816488570961565371222586385481377230359594 true .nil (.node 19056809630868293225092478327106332169227 true .nil .nil)) .nil)) .nil))))) .nil))
def atlas36Trie_10 : WordTrie := (.node 67703388249882910177363975 false (.node 419669624801223306688624513100466879036118388507845444992754997189667488522005009586160221838261003969133605074587866337297588133299762192992117842420728889261902693894116035718773365395758767093979479031794745362708316014934833431886847071612587929556912743399471614298387662407900499153255603881041076709101628349284173856104918514895370608718217729856092987513122697362022542583951851342301267178839146321732868347625855185219332411230084469755004 false (.node 17584411093156815240136155459416982751678029821939767190555600830556988203462545290329102615589915 true .nil (.node 120295498823146500 true .nil .nil)) (.node 239957933219382930562539562282737795382815760306458642991975335231739909865973157586787847784310261637110096191217643720014137492179708582167535525531704752122167654533129734493267216580497188677167901163726092531576785972481849637991335429154548284653428644595890290948704922121317936354287291163829208853959019800298644508473940712621765965056778977492781515433742583861300328 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518061648909 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 10350390274 true .nil .nil)) (.node 19056809630868293225092478327106331214859 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) .nil)) (.node 82285241173019652 true (.node 17213426691 true .nil .nil) .nil))) (.node 8667256188104036559822064582127575992482524530336337750531524992887055234468587588854439639074490060947085251460681139563381438375575594021707450019973750246394001108390446817099108704892473649747103203681399615420324450423638766628210821495826016157358558727754367557372526630133429255950387817554 true (.node 4836884158379996202677255 true (.node 187117892657617687227916461476569853992285094544398 false (.node 21716759206325052169907881797867385562555595643992305372524908225879497659413 true .nil (.node 368612307235798563907685780447251243088314517587010865342172892178 true .nil .nil)) .nil) (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518060985357 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 7111433218 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092478327106330551307 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 119450833307720708 true .nil .nil))) .nil)) (.node 57648756741762052 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 18414489442959047630865159522948515607193052169491921814170931537811258395699185431107789389025161367265875373654204796844125559665132598437061952147184417670183000186060912269034446786693824091417622461479877690 true (.node 4836884158379996202677255 true (.node 187117892657617687227916461476569853992285094544398 false (.node 316020439005297552938396719369737337729829532967302735378687269906 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315758103 false (.node 2917337903127053151964336635118995407007580731269769898879716937289814314011559504648761131963460735170188277607428527540642291146180800804998900195443986360229940001280357953984167829144062774275288304346455670890962904587130930952538525489454688358977263130820239701212548222639434040247130638505429334933924354062356386384379323023289795044241763528994051920304400271876972381186158854409325 true .nil (.node 9981178882 true .nil .nil)) (.node 28303530734595 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685780447251243088314517587010865342172892178 true .nil .nil)) .nil) (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518060542989 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 4845845506 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869495186442 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092478327106330108939 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 81440575657593860 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 40192221475974148 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) .nil)) .nil) .nil))) (.node 2463140112089091147667022730518385637632873877245532539146392437584641129827827672170596776532906512446569021614425120 true (.node 4836884158379996202677255 true (.node 187117892657617687227916461476569853992285094544398 false (.node 316020439005297552938396719369737337729829532967302735378686845970 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315115031 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076241769515 false (.node 13821638540279288247401210118756863237915941869408413474502144368489022049510876855999098215574592773468193810616462094060890694130478414931220163860481078221796934939189427581763025963849870288552886364932244639835374266319942201068489794 true .nil (.node 40779807857667 true .nil .nil)) (.node 6876478466 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233811751209211342702718044605918539292338037344997946146749852831273591033488371821317150 true .nil .nil)) .nil) .nil)) (.node 19436083454979 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685780447251243088314517587010865342172892178 true .nil .nil)) .nil) (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518060239885 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 3377396738 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869494232074 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132239543316 true .nil .nil)) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true .nil (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil .nil)) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092478327106329805835 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 56804091226336260 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 28648241697033220 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) .nil)) .nil) .nil))) (.node 17736978976240644 true (.node 4836884158379996202677255 true (.node 187117892657617687227916461476569853992285094544398 false (.node 316020439005297552938396719369737337729829532967302735378686546962 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314691095 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076241126443 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267628712973 false (.node 654026407325089572587182371803375971971615588199886087622760418364068168202799355693330761765785772204044681561907877229083111717236519331183780532404123436823148264481050278429815876844190993183872156211596409553703941194520485054776124569554718830903653300891123034427602604650791393855898989347359254823460693119068887118202675895617804149750067706726148889711088766055 true .nil (.node 11936328706 true .nil .nil)) .nil)) (.node 28062953831427 true (.node 17213426691 true .nil .nil) .nil)) (.node 4711574530 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048515527691 true .nil .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 13455752008707 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482013619846912191442533837753298397872322843594546017745353678721140481506120054988461614640308788414583188630703650740202265120739333171361233198788078191928884071475 true .nil (.node 11265 true (.node 1018766710508675825343591886921127990801285803514435526680031886954821517293759792557327385 false (.node 4836884158379996219444231 true .nil (.node 798172851060822868338999590004406602867585771135155348728203329887386819398314216308800948247338299360908828988662796315014128399776530008635484070772425788017330291701117897264826186678358521504126567791841120339884524059245987609185345 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685780447251243088314517587010865342172892178 true .nil .nil)) .nil) (.node 15252045367263058380076636236421490852412270155497723678797546244076924150696982 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 2336906242 true (.node 1025 false (.node 33557506 true .nil (.node 19056809630868293225092485788048513410059 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) .nil) .nil)) .nil) .nil)) .nil)) .nil)))))) .nil)
def atlas36Trie_11 : WordTrie := (.node 67703388249882910177363975 false (.node 17736978976240644 false (.node 166973966804360658544796442297353 false (.node 77153427491527722885350761564877279719196797370690106713716753 false (.node 997083295739271143507771869493568522 false (.node 909092746213856838946141972328516034399658597705369679520313132238386196 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) (.node 118465430312324100 true .nil .nil)) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true .nil .nil) .nil) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil (.node 311800486061071442276551596600638080617944090485740849612447764928121784635276506326606358938995380616782052867943263815740462131535110208450697452228155841304033808594596736712797459372367991329374059992569249532987 true .nil .nil)))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 1157389876684630526056405226772868392077245418774340183065791323348191221628431747291630891742276882919453469851663899801650949358621597736245333054505 true (.node 4836884158379996202677255 true .nil .nil) (.node 686782886521750683908045453488815218388190561287428915133466526429663670948741150754322661720199726053530126277363960164672240308629468179582852814325474182654471452025859899040741492083134172064383537515664022152678460 true .nil (.node 10614522064416433848309105370621207741458232662216240065325531812508589336203310499516656432737653563752903530128814568751429180914841985660685422704517883761262912102249896306910658331051912437033061212449654525529637629604789609683327388738 true .nil .nil)))))) (.node 23307147441755975568286188237789058296039430600237334861588694959240722294551032213441588463447243634964993084380004144549191080741925 true .nil .nil)) .nil) .nil)) (.node 19056809630868293225092478327106329596939 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 39347555960548356 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 22031414392740868 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687227916461476569853992285094544398 false (.node 21716759206325052169907881797867385562555595643992305372524911745382202453013 true .nil (.node 368612307235798563907685780447251243088314517587010865342172892178 true .nil .nil)) .nil) .nil)) .nil) .nil)) (.node 521169554317235419923385035952249982269839347620805912908193017339493059238933 false (.node 340617006294241216816801779120588827485946592883338310922668021061549585685930455057805369616536427498776752725044373300258 false (.node 528548661626573557501974281337645788729587573313539786988436543003734783190788479899767881893122282247166530917810953444230551076196802526587661391592809908063084052581381387313 false (.node 42522575102595079949098661962446815229517698176154212479086844702583129674179892190284217534064219846433940652917885661467704737069690925751472244026674406808455479541567223485132382959385878902631403881529 false (.node 1122730136434659985903283254663653201993974878258190 false (.node 7033542784934779888743839096740905673638644521895614425733094025858122364596294632583638113337707311287777387071014839290373259386635855931976489213195659661595248957671886739093734234482426710196916414706574492208266028362426058126070571919218096003888586295022055586217314097653352463798219147273652023607079477823911494746 false (.node 33557506 true .nil (.node 1037720416986078872551991556335754706967538306040126421004149849075289160382943855881192042493795093690263357859285276751859789210343689582707460971825155708779881838071335831082027989678695434454748056323795955570732475225877615209920699883358241447453467717630518478083401433661457613620081038494692344515769885738918700469784744423555456305157285036547153202074956957980247320355028312819526811170712775388324508905316423565066805137565070508033656485407910002515856903610970549143277375923322187951281756891515807546038592914900235865408092706539962157295628567599244573187486264350730116840705021285175296502016666086220555256996060690211710544402683502435795341432331982456033451271293922459600390088713894343506660552 true .nil .nil)) (.node 1846273 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978791227827527020399628 false (.node 419325310405623791842487554461162734676392882419156686526803508891629842378163823012441934131671757741724783958842519175521100059676381123512755604964727550263813729475479210239693175723381867889453716215896039343007346613851402085637912841132891235661757700958428353388651028739576038562436454542862296984438100198488 false (.node 33557506 true .nil (.node 3686723520197002104310938208924691774966001055844793729236207898748351256241107364108671768909868737616844775073180346509572974903589999878500963635512391167312631557414739647032139031870350881613049015767877218966346807050891561379524788665862639656214404939500499294457349050149665462670477024471811925059782398349562111775869518662203344428555110150190271372297548177541429864949943679252808877972338109958936590645596728823598185926351904309757413331114972854563385321253744544070932852275394817280727778526704901219613042999769173107143061303220172191309995011280371090820505198101737029265190056034959433725685111218605277665162632088086299351003003251563886923343391911530484228483857130783597112855748 true .nil .nil)) (.node 31018839516163 true .nil .nil)) .nil)) (.node 4283634690 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346909195473843710391146366627327488599292040685684578401011214491184006169 false (.node 33557506 true .nil (.node 2667649323338787602348444818959600428872520136711976340012752086411266307274677185652062186510720809062056728600342106503165682544264040512551 true .nil .nil)) (.node 11265 true (.node 12858643671374503870589206684418599643820366339165694829218833 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 12218440612867 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820115649805359586346669470638040917183610399621886045680687625335046072917830958508585711775917609744917758168176879337248179720491754297994714486804111003629026422073191321972977609466217495987028304873098047842713615837932390503089726562262316805524555 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 7131714104323 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177654829697579722106684727748061690718551575133229669896992678167811334397103237009302104999533228246758013622193443878 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132239133716 true .nil (.node 127193972894442500 true .nil .nil))) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true .nil .nil) .nil) (.node 722162126857872358163961835309908776691346273836323443079574286446067209125659584902018017703133631134988416428849278126485611862832448759259205141738067514819035656392757988313893938 true .nil (.node 16778450684200565028040967367204772406820833396027312678513905056692923993622170882676241309143480245307935355333547076290663573235334716385850946069641421086016476074956306589279212727392367384992656648057913 true .nil .nil))) .nil) (.node 6220315810370787958720752416210161913390948779583665149128017432831076308827234069124122474909457264182439236372934943070045499117846603051240598228235566808030706345020463 true .nil (.node 141926124994088174149273382029639500979335960707106756731285910656034981762294738156779239933743418472127433580769315459152367298969702518083583417710267811978391975487634415132077504684356458787894 true .nil .nil))) (.node 82665714508459175248495426168934883895029303075687174296938139777347361277435972244866151706435330290293443638685862945 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 5374999855872917906754179269875083871493791590395004600692237335322574749172660140371067509691534694450805624348120136044666866683734386858917691880891772502410493950399535 false (.node 2833251880309353908460387797121454017731119296228795088199478833686974358100891773590147506309351354877213472306155588256197070387972749282989761506470400681838393876850695458150676102331953692271178377968270934082620 false (.node 266734130405467557042476035978892201257582799096559913277727947123257114031489546065969820083720998417503371220588433457033115568592351583379173235116583750385027000853604948503389538071203182306809190120852608629195869304532755808031452875024346699123450172320841 false (.node 21644468544496709785425516650007879665085675322533395936919144437145452408700660470660421277513536716377030251555643146221765951700164847080717069004682178283153976571062691406545100584994740658977293349071395070282537981593191486129423950457307162712362788361518452603431726234568618107995217 false (.node 1122730136434659985903283254663653201993976120433678 false (.node 3614331627350554003517984941131621596858872655849286071309391673025656178435045488515230904125529409819037272408620619840358684682846459436384674531420583723580955971729331308762803026104740130176048462945858359465795051486565082069252908029838065003783854686560170046809750872225981429690302986709542143287891792679252143424598965763279402140276330265478927267136807521697990244072023006345076976096054660303986 true .nil (.node 2640897 true .nil .nil)) (.node 29972592967414005477402956768215855305979593905625786411045384384610653058546891110367742780109693453707167243152424572804861040705723881398973563038081105105248910654286876589438803661387534142152238741178762084092199666496533588919187408875025685145031240176520504528057426233284986477695521618620227252860702784796983016951978199427285242752592566316863133132654561800716085063128271279365317048242889956516653478370075249851468881776220064189564 true .nil .nil)) (.node 6096124930 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091345289906687545651484348350099471969278852091801173206184702593126632474 true .nil .nil)) .nil) .nil)) (.node 17305150340099 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 9950068542467 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266573531570343885551245373774021899470136422027581399283880193500678539696638347486358868506715586539340233029752285728678419637879513661203432618536347771049324696583216331506159982697046105147553626261481502895168 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3619059444454248509649527129797396614786115970326039605104947781511466094367381306006978759607122207361929464240365862194630878675019108985581077857440601612799039680409971717168677000872960212648063173065323090155998641972885952504163207602224109260202755143 false (.node 1407032098544896304563015239325196868783806579459340656954177623484914723680301571555241709645739809692960442524450977883891156337272519608918939644843230055912854503717468836296735498703223078229742270037868961622660137431162266635682341149944767415245653805692759286975532887528562447747535114022845524 false (.node 135772869696332401751544821225423125055035221019952023405480878727443968744941921198901019213274116762429791242667444864784860531898474032392977513355629412479492250186886516736761768797613597444601331611370427842915008482210782845914869869138359492856470579596632581993221978958879681841158182535747671001824326399993488434197966108227074728370084961 true .nil (.node 24729111024643 true (.node 17213426691 true .nil .nil) .nil)) (.node 14211917972483 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680035726364841873373777778108177647294367114968656883966723692819283584769677262076144628745137360759610188885928544205588557450036233114549472610407365240676767543793042564251761381507159965217756054809267153045432001681145924799381504533964338950710490635551081060103162731984653132496588401881898072 true .nil (.node 11265 true (.node 766434888325602046880840307179982882816934878959047695 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 1060953699105509744450923570180090112009989417607568987395157874861007900939940554874547617799136295744667448302764990770615641492246368623001370521481086645396540539551401239774114433872911775394383917194720444269271191094734062795707543377786975430315276935335903404848203 false (.node 528548661626573557501974281337645788729587573313539786988436543003734783190788479899767881893122282247166530917810953444230551076196802526587661391592809908063084052581381796913 false (.node 65165656730861826457980251465751830796055465813702032897221324637763699581372468590038293172507308420465181772196401684148229395361942633587577871556117634034652374101820050611199523810430443950526960534355652337923800562335732187857204569439917389247706963016 true .nil (.node 6347850754 true (.node 17213426691 true .nil .nil) .nil)) (.node 17958195145731 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 152677864985622050485435158603501572359892808503140505500497303760500328768766347724617253231213406714478939722037442515455891884446609705062208609371417712455618450495155452110236114969665109444698427281458342018283194523443285015011487040934400954139938450568720372162852192223066617574988994232210971233158950264095842279376015674270813 false (.node 2861400178356281692627437530880003820924465817564875174170732648366875482945907997783309735772778561323869812414836175674353096362537269092611598013689439896628738860207771804923376751582644181370510994568806490154473189845300652906108723558497912354712785764813600895095404415309645246481873652702398358652380713340801037324935650475429305733871648168599305468653649243865284128655360069157997 true .nil (.node 20226684677123 true (.node 17213426691 true .nil .nil) .nil)) (.node 103871966409043230249583002281956597102813269321156607076268134951014869516363360562893061389743219254912694168411892857603040374964224079335300247760490722071853301565333048083501804817102113350418384948640200235047979297285334835320285102525533007694310587425028609778127999252520544770460745629748197632146571688882625313814349224606459597304867130140689830705697429136083321725635846271851892180748564271193686089466805575898580379335849699383517992075848831 false (.node 4475056120384696785493941630441645901213938258327590522001709758123463225642930916090725921025725274186112239695995795210271299047236698462294399266969710762299681159153114599710243012360799169448716053442610319135483005629915823266598219678104469830081134216373567267915 true .nil (.node 25382155830275 true (.node 17213426691 true .nil .nil) .nil)) (.node 4236131271643242680139464822805471179306592032128447232486471574661384197418699548953309374238388205315316578433753331892805270448727952158879809050026903737143106083164863970526163298822141578906805474704368711032074462269 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315348503 false (.node 7696796649564528350692573117970021078520712563061524484441054646464478054608771414514840922169912007161537915848816266989312898716390789779791679840168380283646311470 true .nil (.node 7942159362 true (.node 17213426691 true .nil .nil) .nil)) (.node 22220178824195 true (.node 17213426691 true .nil .nil) .nil)) (.node 26535737575891507689875320250837447154401157399590847039246118740658406643325154673491223942638067176248809726722605744913817129194353011012329719248733832670393734385622615974333434098999625294318851700078787756362303701894197446290678458853059953471763099637376719992944275826792443908414185530068442498309118392528085237518891265245889359815037854138617597050665418549036635428804442275225881417863263836111821882199156 true .nil (.node 2505571669611591543898908618578370572498772104921007806941396562357334987624689126077074193478185635558657282314557120039066054006276967418425224515784602131764258665178974019097249433511351474960503616775627127730088634503538685014305965304264642357916996618963120247391775179937799742858738586648609752505130237222679013667377552402456732871232764675208213064626342095287039665476927658804221885981336518653679634126617736861981610401544172253255963962168913972866934057247523181135395402345649267147399005343703775193007895059874504638410509953104544414456655550726963497314751717737018333130296895369807241655412059284004935250010396670571698 true .nil (.node 1505495867555238367518032328884348084223059560742160528422754170428231127571160603808527821301938897270552011553283141164037711374749793722262574098399406010036755566797010308135105204082678448750471039379568211557422174753277058278788872645278623759795034820541564308361168324759985815870725939076267203677489144060180291524050781612247127633167523644185128612953032452354663565602671415418034625434390245822487278696265371641224758024368215713810685471798759114275315356196743489510368503453219769930395246355967612644748443806695195796 true .nil .nil))))))))))) .nil)
def atlas36Trie_12 : WordTrie := (.node 67703388249882910177363975 false (.node 5348595762041122609950720093097047269108158078915098089193073499914387723106161600869256109909382591889055943402138173198202193868943488021239481960831362563754807008809458708267588648093772181192914556574067616016855363459388635330032260545176199286015030127364739727941754398301504437081369541844350137003122626069925230481952317561845431843776749915467151953951345619325733926539610562464711397845428016575252452100618582311230248735854131729932296479286290186917495348228412018127406980246304117187121121439259130520720 true (.node 4836884158379996202677255 true .nil .nil) (.node 16667719126821923611553237251992899230850848633573165458589026745714230230390848943916294747714215346310712112868899548549383826641675628131060096753862094427421629301794768391820573494026966904865059525692973181320271565228683041710715554747762683227737056003627064778010690056838429221844002688216478811474234511848226415365896715353701077574055837104689364512428030418361495454184074268378350778034535516943638718149082947638887175244640654240687668795367407623352884222202904121233525210694842023333601277412069686002044831114709858978184445450813972058801172668059490129204372243213767449764 true .nil .nil)) (.node 4098597239854875991857895959540216218329126951463404840645354257157139 false (.node 2433833907321513032710 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314256919 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608466089005 false (.node 13818484611621658335449127534095831374573290363219901934246350664255715163266055913695967212217644814402542275731298041141107916095644149415997132187788944412350169189471291619203458750904737819213100180637300235349896448554978019194700866 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267023604749 false (.node 10798265745653762812856125680531493126645778572571605827667274054876891375386655767864488131087941974920884758119499560826122352166081364815682900550163499012735218267662573718823331622473271307162133060203561996586320205922862582573488880217249149394513311379245843490090725604726661847056440393895549931685648200203238281289542484727944449560679497774036906871005900130872198249 false (.node 33557506 true .nil (.node 33670468160340089643965697658252976933899311875695688449902852407562980594732218562935582850015810776018788672543 true .nil .nil)) (.node 6448534530 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 887809 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869494041610 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132239197204 true .nil .nil)) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true .nil (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil .nil)) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2496355330 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048513885195 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true (.node 4836884158379996202677255 true .nil .nil) (.node 1477170897218394488215603815299354663872543862344559714713696345310063577305209527026521265700149272231204755437270659828514847391300973067783391677481 true .nil (.node 722162126857872358163961835309908776691346273836323443079574286446067209125659584902018017703133631134988416428849278126485611862832448759259205141738067514819035656392757988313893938 true .nil .nil))) .nil) (.node 14423024780179807133184337086682966865417554570462705382698296521012174591943498212169424659142428275982083632734338043406452379835969834022 true .nil (.node 6220315810370787958720752416210161913390948779583665149128017432831076308827234069124122474909457264182439236372934943070045499117846603051240598228235566808030706345020463 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7269220176899 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525438313736832197777793837973364620747874719050480208377003399655135714737374235 false (.node 256251754683443262196952661923600411463226620236144091569475170446735460241784520576024 true .nil (.node 26447584619523 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1823522621099922658204340039969574385694483688509999535201675073422479652519437230641264524351115086071467980397058502246552344834228022317737316103638910768419304656093633393519491678772654637646986816749833252068145174558998444571516271447329313383944948205086194102058500177021957232205800504082080200099541963528830401489001693231189086 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 5550645879811 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493040138 true (.node 4836884158379996202677255 true (.node 1354173232781838759290690224701645931583328885886289162892516987270189635781053053485014533827705847688578553060113929370536995 true .nil .nil) (.node 15252045367263058380076636236421490852412270155497723678797546244076924151796758 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 7791117314 true (.node 17213426691 true .nil .nil) .nil)) (.node 74260798475406340 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true .nil .nil) .nil) .nil) (.node 82665714508459175248495426168934883895029400775262468282478028415365962357858223441415713340661238582629950315388996641 true .nil .nil)) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 11133662864446302288207887353592896925130738683310978278207277879800108830823768454414543865838288171087620188075211874754968702182652238481249025673306126465068081038962082445166872137956412872525938519082299636866713789198674327589676926523133442967069825961032 true .nil .nil)))) (.node 786267397833761269512275571815416669714327167706133519 false (.node 907584911034094699028355697725085044352632284096531238296933654316712980 false (.node 33557506 true .nil (.node 206212958211 false (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil)) .nil)) (.node 38442665962499 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 39268378194763953933983799324329945811525992297137162869299193410482740104602769457007433702092208935251572865222293531507676195 false (.node 2433833907321513184262 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314488343 false (.node 1879100744522589929368303983879399677373220840591192501084241857046991712550969583621787334514138673623422342736527408932937719413181345161081953085978608466433069 false (.node 13818484611621658335449127534095831374573290363219901934246350664255715163266055913695967212217644814402542275731298041141107916095644149415997132187788944412350169189471291619203458750904737819213100180637300235349896448554978019194700866 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267024225293 false (.node 181164836840234239924054797465423854988251582600205506437632632949865460013399007335108376104698717508714266498078597943884993144718414931087512210036611858252445507683720814396622300469864526946861453371776163586119956739932344886153258817002915905208019039884865433335445963067229826767024864679510722642675363954820972544663412807457425266280625040926536378546750123770071136690244715 true .nil (.node 9477714946 true .nil .nil)) .nil)) (.node 1301505 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869494934538 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3671104514 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048514778123 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10362544829443 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525438313736832197777793837973364620747874719050480208377003399655135714737994779 false (.node 256251754683443262196952661923600411463226620236144091569475170446735460241784520576024 true .nil (.node 38855108690947 true .nil .nil)) (.node 11265 true (.node 1823522621099922658204340039969574385694483688509999535201675073422479652519437230641264524351115086071467980397058502246552344834228022317737316103638910768419304656093633393519491678772654637646986816749833252068145174558998444571516271447329313383944948205086194102058500177021957232205800504082080200099541963528830401489001693231189086 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 7406692692995 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493453834 true (.node 4836884158379996202677255 true .nil (.node 15252045367263058380076636236421490852412270155497723678797546244076924152536086 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 11449637890 true .nil .nil)) (.node 109174109617433604 true .nil .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true .nil .nil) .nil) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil .nil))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 11133662864446302288207887353592896925130738683310978278207277879800108830823768454414543865838288171087620188075211874754968702182652238481249025673306126465068081038962082445166872137956412872525938519082299636866713789198674327589676926523133442967069825961032 true .nil .nil)))) (.node 23307147441755975568286188237789058296039430600230717645674551069592902877430914602165837765151722284720729098359331001827710839295013 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 719163323516710607755247842398998252845300317778264561546414166314486820198049993282008889776309271255616929242104051919282360676529033145165570085560645593343998050155544031869834956212493507303325025651887906003883765854779309646005942866448783975805602916075616637896692124742168850269535033979462833432513431287573869668189425973236311161488662979964330202146944959646226922815554810245980789785326964226578390908279898221476869867044086369274582141 false (.node 13818484611621658335449127534095831374573290363219901934246350664255715163266055913695967212217644814402542275731298041141107916095644149415997132187788944412350169189471291619203458750904737819213100180637300235349896448554978019194700866 false (.node 33557506 true .nil (.node 106484041024451434073949117841104581950839606866380531903782990799371342001338032585279981589637920838454375530099702721649213640053898703074100431980871684668914907596229840937254702485553029982864425663315199484606587549245876127295252990370881135320791091919749675310370545029640318751215928588729175019750726129218111683640172497824853089367170164236817344855732944632546564846505514520401755647227259892155336298430067691187342456 true .nil .nil)) (.node 1922049 true (.node 17213426691 true .nil .nil) .nil)) .nil))))
def atlas36Trie_13 : WordTrie := (.node 348490851163098295277951949419101044402834491838045107795821300034264899200595138025216574048024229857645461051985849724437114929441264526828770051376252957225200601096104029257099387955 false (.node 2433833907321513415686 false (.node 1054332487230657790937483093085180246789182834356253514199736036836049587780229344276274201 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620629662446531746887829123426798991816819636982266358245620300708327096686797911209544733 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 15174317900803 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482013619846912191442533837753298397872322843594546017745353678721140481506310517852248889089374888086449465488761963035010030160173812303375867850315950173957031726131 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 10500017345539 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869494074378 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true .nil (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil .nil)) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2508797934595 false (.node 19811877512724464394605431816 true .nil (.node 177153 true (.node 4836884158379996202677255 true .nil (.node 13303249801284612 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 419669624801223306688624513100466879036118388507845444992754997189667488522005009586160221838261003969133605074587866337297588133299762192992117842420728889261902693894116035718773365395758767093979479031794745362708316014934833431886847071612587929556912743399471614298387662407900499153255603881041076709101628349284173856104918514895370608718217729856092987513122697362022542583951851342301267178839146321732868347625855185219332411230084469509244 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518062083085 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 12481733634 true .nil .nil)) (.node 19056809630868293225092478327106331649035 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) .nil)) (.node 99178895196466180 true (.node 17213426691 true .nil .nil) .nil))) (.node 239957933219382930562539562282737795382815760306458642991975335231739909865973157586787847784310261637110096191217643720014137492179708582167535525531704752122167654533129734493267216580497188677167901163726092531576785972481849637991335429154548284653428644595890290948704922121317936354287291163829208853959019800298644508473940712621765965056778977492781515433742583861138536 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518061292557 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 8571485186 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092478327106330858507 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 143946442677425156 true .nil .nil))) .nil)) (.node 68770317863656452 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 8667256188104036559822064582127575992482524530336337750531524992887055234468587588854439639074490060947085251460681139563381438375575594021707450019973750246394001108390446817099108704892473649747103203681399615420324450423638766628210821495826016157358558727754367557372526630133429255950387704914 true (.node 4836884158379996202677255 true (.node 187117892657617687227916461476569853992285094544398 false (.node 316020439005297552938396719369737337729829532967302735378687575058 false (.node 1054332487230657790937483093085180246789182834356253514199736036836049587780251925270119449 true .nil (.node 33974607725571 true .nil .nil)) (.node 368612307235798563907685780447251243088314517587010865342172892178 true .nil .nil)) .nil) (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518060739597 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 5852785666 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869495823370 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092478327106330305547 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 98334229681040388 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 47935154820361220 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 1044750440123755228995748871 false (.node 19811877512724464394605431816 true .nil (.node 238593 true (.node 4836884158379996202677255 true .nil (.node 17385564936653828 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 18414489442959047630865159522948515607193052169491921814170931537811258395699185431107789389025161367265875373654204796844125559665132598437061952147184417670183000186060912269034446786693824091417622461479806010 true (.node 4836884158379996202677255 true (.node 187117892657617687227916461476569853992285094544398 false (.node 316020439005297552938396719369737337729829532967302735378687046674 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315420183 false (.node 2917337903127053151964336635118995407007580731269769898879716937289814314011559504648761131963460735170188277607428527540642291146180800804998900195431077084287884603405739360917331474048790522163284706147928515767387728494715995262073032748567359252098950823911352947709307502637058949451547181188116847964684128988417254199194803461764523092366487257754975458867846983676417952126465587809389 true .nil (.node 8261018626 true (.node 17213426691 true .nil .nil) .nil)) (.node 23182545177603 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685780447251243088314517587010865342172892178 true .nil .nil)) .nil) (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518060381197 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 4040293378 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869494666250 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092478327106329947147 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 67925652348230660 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) .nil)) (.node 33575669158687748 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) .nil)) .nil) .nil))) (.node 2463140112089091147667022730518385637632873877245532539146392437584641129827827672170596776532906512446569021614386208 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834354112106913631872006747013846375703208233283743141343854265648160 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314891799 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076241431595 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 378307309121522316082849776254820220170816474611010217181236863624264541613500092998881599564756781394588744645694052388219313631656038631217682848241324483216441612519966621188567862703136555518465643326297193348737344727238387324601802400954038026075818562708817112343805065163715910224132753480923740605854929676158665257917633995755948794796092685959678306164213859205148768164395256646363884728654804768444242726004 true .nil .nil)) (.node 33734030822403 true .nil .nil)) (.node 5626237954 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620629662446531746887829123426798991816819636982266358245620300708327096686797911209544733 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 16067914431491 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208482013619846912191442533837753298397872322843594546017745353678721140481506366536341598087456747270342880723388190878415835843407066306165733113336059441933377075153971 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil) .nil) .nil))))))))
def atlas36Trie_14 : WordTrie := (.node 2463140112089091147667022730518385637632873877245532539146392437584641129827827672170596776532906512446569021614386208 false (.node 190582939579730905953028125928575222363287259167526667230860382058262922861206928682039549770657336568740007759466348338832267561709894372391 true .nil (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518060127245 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 2798420994 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493875722 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132238906388 true (.node 4836884158379996202677255 true .nil .nil) (.node 142961039682028548 true .nil .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true .nil .nil) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil (.node 311800486061071442276551596600638080617944090485740849612447764928121784635276506326606358938995380616782052867943263815740462131535110208450697452228155841304033808594596736712797459372367991329374059992569249532987 true .nil .nil)))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 1157389876684630526056405226772868392077245418774340183065791323348191221628431747291630891742276882919453469851663899801650949358621597736245333054505 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092478327106329693195 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 47090489304935428 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 24706389037863940 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) .nil)) .nil) .nil))) (.node 17736978976218116 true (.node 4836884158379996202677255 true (.node 187117892657617687227916461476569853992285094544398 false (.node 316020439005297552938396719369737337729829532967302735378686442514 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483314535447 false (.node 112003132374441023431319235794508437953783323800038844411625972810208303484378432251321514517911593533958336278004303740417593351068486623899130076240903211 false (.node 823833855407195582830978043005279495591875426137948839336761496573032262892179301738685263131534622518312562144783860091024082549242878850175152055053775204527195390414561485157193300953499691996150396164193429937086955685612094528 false (.node 33557506 true .nil (.node 319720211447957622988713254043020110267628293133 false (.node 654026407325089572587182371803375971971615588199886087622760418364068168202799355693330761765785772204044681561907877229083111717236519331183780532404123436823148264481050278429815876844190993183872156211596409553703941194520485054776124569554718830903653300891123034427602604650791393855898989347359254823460693119068887118202675895617804149750067706726148889711088766055 true .nil (.node 9905658882 true .nil .nil)) .nil)) (.node 22941968274435 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258230776255750263421836816565363784678041190190512981759034713452139041920476919699293894154496812561545476594063139681709165402371234001152495727755500739093748535719578582480043268491064842838937425282461225936882115440249140470481947720 true .nil .nil)) .nil) .nil)) (.node 3889267714 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525369551571115665902443136382042873908259688750884428359288019438212912487859227 false (.node 33557506 true .nil (.node 19056809630868293225092485788048514901003 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 11049932588035 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525438313736832197777793837973364620747874719050480208377003399655135714738084891 false (.node 256251754683443262196952661923600411463226620236144091569475170446735460241784520576024 true .nil (.node 40607958819843 true .nil .nil)) (.node 11265 true (.node 1018766710508675825343591886921127990801285803514435526680031886954821517293759792557327385 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258230776255750263421836816565363784678041190190512981759034713452139041920476919699293894154496812561545476594063139681709165402371234001152495727755500739093748535719578582480043268491064842838937425282461225936882115440249140470481947720 true .nil .nil)) (.node 798172851060822868338999590004406602867585771135155348728203329887386819398314216308800948247338299360908828988662796315014128399776530008635484070772425788017330291701117897264826186678358521504126567791841120339884524059245987609185345 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685780447251243088314517587010865342172892178 true .nil .nil)) .nil) (.node 166973966804360658544796442297353 false (.node 274104037215493160620918763345618457518059959309 false (.node 298378148439274519062563871467661288375252960415546662560224688816993568154999349673298898008429136186397 true .nil (.node 1942529026 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869493322762 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 909092746213856838946141972328516034399658597705369679520313132237952020 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) (.node 97348826685643780 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640924115939881001174011489025160310389744240913693112787989 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949972694750600143770270098079363215422289237353135122 true (.node 4836884158379996202677255 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 61183327371404143169848718775776816511396811637513023877409412128845029904960665835306008 true .nil (.node 1414375776251655557264733273058674315974025982705071324382628610448879903821113857738914494321260190457517356102687 true .nil (.node 311800486061071442276551596600638080617944090485740849612447764928121784635276506326606358938995380616782052867943263815740462131535110208450697452228155841304033808594596736712797459372367991329374059992569249532987 true .nil .nil)))) .nil) (.node 575452394420522439649680022056017286077247445547642037408748446018513142053909 true .nil (.node 12600700608238679229606258769657654311305134511978661385384411416710306184726986359027437339460629443612 true .nil (.node 1157389876684630526056405226772868392077245418774340183065791323348191221628431747291630891742276882919453469851663899801650949358621597736245333054505 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569534036272434680408135073552686404907562091832792509423641879496794441872946583264878581816968088607 true .nil (.node 481677034240930791510983568230004177067440464046008687290977856368600497655763621451661786703990548479609413944706895148371581052888941986945439856556901213949782194396141111602672649156360590068244051195860529027265631453631488484006227389024175620153188984162776919189217375037650381210605245825792581300998844908968009361868544139127507837460114791727311823770259132779623 true .nil .nil)) .nil) (.node 3977996391352428479838942892754092954134550824606501286007982391486712202159044640692785668318603912422753451263148468369376974239278455681638473822003594416348360208429925807574113555907896673501559516309529001362696958594440830131725031190873278534384202760635868120460920806660649392762868878366050672025824102463994724329938750814939696032316659279049185561700 true .nil .nil)) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil .nil)) (.node 686782886521750683908045453488815218388190561287428915133466526429663670948741150754322661720199726053530126277363960164672240308629468179582852814325474182654471452025859899040741492083134172064383537515664022152678460 true .nil (.node 10614522064416433848309105370621207741458232662216240065325531812508589336203310499516656432737653563752903530128814568751429180914841985660685422704517883761262912102249896306910658331051912437033061212449654525529637629604789609683327388738 true .nil .nil)))))) (.node 1389214243993519280450712933408561843397583401216382677987614466830509845356084140069491527030603127331439067326647138105951267 false (.node 33557506 true .nil (.node 102554495826821964172388633749214170123475631257506822371307614672607989167368875725963912485829659 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092478327106329525259 true (.node 4836884158379996202677255 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) (.node 17646988838344952646188944969220206943768865183689075682108779041038402578146778208333225600748571 true .nil (.node 32731003643261956 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140175792484752215037613422321637630896065979494632284527628102100149006074025722698985130963242016 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 19919698997429252 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687227916461476569853992285094544398 false (.node 316020439005297552938396719369737337729829532967302735378687607826 false (.node 1054332487230657790937483093085180246789182834356253514199736036836049587780252922021383193 true .nil (.node 34799484793859 true .nil .nil)) (.node 368612307235798563907685780447251243088314517587010865342172892178 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 28013782513246346258579463663138346095597099349578118031698873755041239566377918046444891637272989856076175003421646755051680397062895289046648273787143286124771970543549776515969676311552326760986500418082859315971793572013708100616472702800201358483983989887402646669226691818649841334682308808766810803320327055526556864336306367473801408119082076822415551895936203171195354172083433173044469121646011714403821579003857079986419130678550529654132052633647396286772653822872791125348180789899279520427470297625769845465215461896330903161297090921430193736346203562826589315430089889 false (.node 1122730136434659985903283254663653201993974877977614 false (.node 7033542784934779888743839096740905673638644521895614425733094025858122364596294632583638113337707311287777387071014839290373259386635855931976489213195659661595248957671886739093734234482426710196916414706574492208266028362426058126070571919218096003888586295022055586217314097653352463798219147273652023607079477823911494746 false (.node 33557506 true .nil (.node 44755728909908680782721965991766111668886906797966356843283384508172479670669630473956748148522649329328883139981317194698615339832547322570295344169 false (.node 13031147151827638071060466039812376725838510451290529977743318469317625738311283816187531214822429287536203323410292206631798123839156660506162854838326646303315674082353658272260019868973476561649672615305942382749718158815050463260287529743611748736522526964332695209047232183396135601324929655166812581729186641460566553447655526460717461796244432057721842233034147292626023180566901745785748439892235548184812216030170768682336126083394435013518853471600343346513017496394380416773502214145446568846413809004599233541510210554081635228186743178249585665366421929916894367 true .nil (.node 10962932738 true .nil .nil)) .nil)) (.node 1518593 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143507771869495368714 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 1011126425389944234707852337494804742379064142612572039968014014138437973205782955882124088478160285044614198516990241707342484703306693792030387137654453520314326403952191309515383488560108646789090396489272936753092857967908068478627758660240123700369654335730410880428279579966655550451044004601273796965248449460352976621028628575421171423810919773825930989374803046 true .nil .nil)) .nil)))
def atlas36Trie_15 : WordTrie := (.node 521169554317235419923385035952249982269839347620805912908193017339493059195925 false (.node 340617006294241216816801779120588827485946592883338310922668021061549585685930455057805369616536427498776752725044373201954 false (.node 528548661626573557501974281337645788729587573313539786988436543003734783190788479899767881893122282247166530917810953444230551076196802526587661391592809908063084052581381246001 false (.node 948285112548355048900415589243520382967187700177630655485282835983725083953649570904065231625388091495044962680496998424470503164949224935663774835937039956256228820738325166329734548496059781617469860566134627703632585505485362778668125530237371461 false (.node 5361779424745715812514370786492881524977090122932228434969008760765004043519037279835896108824232935778865468657073746950284283348425536478495157214027276483786588042265172625280585088106261967621493377095000515640715887518669350461648808606004375511831422599561948973436373716555076644767161661905474080019788006373349053584758641583668587816325762760974910781698636066301569586447947277001886022745615636048650670239005864272533512362133365525758035444717607584897 false (.node 47291425388216911253659709190683939967052137414127386276235459306170050369096358530725391885343742470684097298620685739533806562258348769658903672960211025130805899576567760359594969463712557837019514505472813526615542569107089406170235824886636174543936183272374991172970260780651589992954150349800022857483279532339931195532646350416444209607236352034110088970372374141142897942446133586805131225010134652127267999294707517057042793969419037198689041543285206104841812929666464759725387484826158602792532562005245502931127284296426217323964962114113231654043 true .nil (.node 10971325442 true .nil .nil)) (.node 25519645133827 true (.node 17213426691 true .nil .nil) .nil)) (.node 3528453122 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346909195473843710391146366627327488599292040685684578401011214491184006169 false (.node 33557506 true .nil (.node 2667649323338787602348444818959600428872520136711976340012752086411266307274677185652062186510720809062056728600342106503165682544264039949351 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 10018838359043 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 213899221110820790036801132893084228055842864357979583096712863111522733540770721119675360163752686732750218657802015101909463245783969839286696803933158340202680272340680061804512690927574069 false (.node 15226748090759790130053713665564460407473691998860869435655128056140825773476886 true .nil (.node 37480282799107 true .nil .nil)) (.node 11265 true (.node 187117892657617687227916461476569853992285094544398 false (.node 14543559006105565498015334172365967031443372504127865362294224413685426531845951987892093956013041285401022957671113327788990883496378148635398522986614480851244454120433952761517688343569809438387560900249614920735217522172368229986933009970712520858416915292485223067244408517973835068570463600491461680075768297031557106638668830303970097619444267726345230070258797486541928 true .nil (.node 19056809630868293225092478327106329117707 false (.node 4836884158379996219444231 true .nil (.node 558239201108258183200600583501336985230720696756246480283628801355023591448557041522776737938841536886602421372698073027385528662458144947751750741600274174438302346325557850037803135090150925145156553245662643408148104257863398337818454144087095162298290080247478879651060990098698866356363403863109814338219997943241378905 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 6134946049027 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177654829697579722106684727748061690718551575133229669896992678167811334397103237009302104999533228246758013622193163302 true (.node 4836884158379996202677255 true (.node 19705814087964809140113214739564077631560632811834406703975144132882976036074923889608566718268362849473817751850016 true .nil .nil) (.node 166973966804360658544796442297353 false (.node 157164307497756154722655435831172881792306111780304305288971237549876249622674191490224233690363581527774300015213253370810097102011730141066807388146730 true .nil (.node 19056809630868293225092478327106331804683 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 104669272703831044 true .nil .nil))) (.node 11265 true (.node 215732242341683068330030871296300815659195234743540002138066235128851 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666253509945689298823642742388903352146807824 true (.node 4836884158379996202677255 true (.node 766434888325602046880840307179982882816934878959047695 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 722162126857872358163961835309908776691346273836323443079574286446067209125659584902018017703133631134988416428849278126485611862832448759259205141738067514819035656392757988313893938 true .nil (.node 16778450684200565028040967367204772406820833396027312678513905056692923993622170882676241309143480245307935355333547076290663573235334716385850946069641421086016476074956306589279212727392367384992656648057913 true .nil .nil))) .nil) (.node 6220315810370787958720752416210161913390948779583665149128017432831076308827234069124122474909457264182439236372934943070045499117846603051240598228235566808030706345020463 true .nil (.node 141926124994088174149273382029639500979335960707106756731285910656034981762294738156779239933743418472127433580769315459152367298969702518083583417710267811978391975487634415132077504684356458787894 true .nil (.node 13017423119143679507404441239302168001009118908031680649472053902955159615813309551886010331632923526093134281592592083043359684152998514105192327182164756619922240872552438509252199481162523159133877028538229667971131763983108713546914900673603 true .nil .nil)))) (.node 82665714508459175248495426168934883895028481675554147085176853820672455897589638110912429818684175388056887504922479649 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 5374999855872917906754179269875083871493791590395004600692237335322574749172660140371067509691534694450805624348120136044666866683734386858917691880891772502410493950323759 false (.node 2833251880309353908460387797121454017731119296228795088199478833686974358100891773590147506309351354877213472306155588256197070387972749282989761506470400681838393876850695458150676102331953692271178377968270933939260 false (.node 266734130405467557042476035978892201257582799096559913277727947123257114031489546065969820083720998417503371220588433457033115568592351583379173235116583750385027000853604948503389538071203182306809190120852608629195869304532755808031452875024346699123450172124233 false (.node 21644468544496709785425516650007879665085675322533395936919144437145452408700660470660421277513536716377030251555643146221765951700164847080717069004682178283153976571062691406545100584994740658977293349071395070282537981593191486129423950457307162712362788361518452603431726234568618107995217 false (.node 1122730136434659985903283254663653201993976120042510 false (.node 3614331627350554003517984941131621596858872655849286071309391673025656178435045488515230904125529409819037272408620619840358684682846459436384674531420583723580955971729331308762803026104740130176048462945858359465795051486565082069252908029838065003783854686560170046809750872225981429690302986709542143287891792679252143424598965763279402140276330265478927267136807521697990244072023006345076976096054660303986 true .nil (.node 2180097 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978791227827528262183948 false (.node 215477448093394228178186195209884932019267297393961378563392592753971417530812101946884376182471494176021038901842787545184427110766779008374460086558512774838628078432617352828641625330814298444265140509263473073863532358158027156883060939887543520570225422433530972572045337873035005200505252979655366866545758056476574221126446218771668680380101962711951907739820678704514817640578397029150258158898288 true .nil (.node 36621096352771 true .nil .nil)) .nil)) (.node 4996901890 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346907900869842228817633456755237382849569370147390859798989682747941850137 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 14280687789059 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 187951983690921276984470526330715910918967889693182140951449094149161594996940174430312475576867784625530239299861835303481073526426295639321704747549036471276610986658874062888750803484677201004462240765206670272799361868236185617481713607819714957375592647513390081558262532979964812902765075978862030349192295237311245998441730543336897265159638113 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 8300297640963 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266573531570343885551245373774021899470136422027581399283880193500678539696638347486358868506715586539340233029752285728678419637879513661203432618536347771049324696583216331506159982697046105147553626261481502504000 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870589206684418599643820366339165694829218833 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617701666793604828291007565317867246606 true (.node 4836884158379996202677255 true .nil .nil) (.node 511889387219729576090333400238225752093785160395862558077129030185853947818830387599644759441054999614739595059888043363233227765918683250405793862430035525764431600405941434371097496749446790013341032381591204344322443806280214492100138955994148126512725390286200996938 true .nil .nil)) .nil) (.node 4324718346600668931000073041450761799970425292737945720725375497651429417128665240013838649589498273604463563557389190794733766924371849436793660189588615960797631653294517820965592921922449329517948036605339889486759893832110829248603736228954984908268733511 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 3619059444454248509649527129797396614786115970326039605104947781511466094367381306006978759607122207361929464240365862194630878675019108985581077857440601612799039680409971717168677000872960212648063173065323090155998641972885952504163207602224109260202638407 false (.node 1407032098544896304563015239325196868783806579459340656954177623484914723680301571555241709645739809692960442524450977883891156337272519608918939644843230055912854503717468836296735498703223078229742270037868961622660137431162266635682341149944767415245653805692759286975532887528562447747535114022646868 false (.node 8092693668385291203948546721066422763766957582232476675837092323746917769011373591357530308560974404956685974756923011826566489452032687210618109307028616218536630284004599853561029958582734909331877923689510097677410154474424293393782965489528148940591250633992706656051992115907650103638063820347051084150333786010354067933438188327972269151 false (.node 662978843874442381102660851844926748287361955659196914269372123266804754083806791402268924865564328470951866175246459600631668046931646650491016298469759503049716854661326047281837330391838464959392627361167334716414628936142127362883913114190354754168038959202058961195842417352578426833563630544030917970765062240048678831555986842755372013523292937910246017051656193127 false (.node 1122730136434659985903283254663653201993977932776462 false (.node 6686092538140392341721280490273134675102352390168468112002637213848988920283952884797155887656055262837371133254183843782887966843872623426362361595826570772098110488499128095834596523299869860964236396829885749214573627888967545959739548182889086617749521345963138834780243435616510949352679104406631560277075168843464346390493245716221677709389855981891683566771849812227184007166733608130736412267917819410525626763472403291301505179884886030256888795814059441085936137318348885126 true .nil (.node 3126273 true .nil .nil)) (.node 52956987908272679933042940598249104004641132266720081187130523979427530010671746890954455582156309674827489395672095974445737377297819031415279468236945739504190883564336067734211260406300516755635795984024160490400707013850718324632953456366784701084900291205778645505040834685037778855548693553428489896125355755819885968903224033366471845698302749060237031878273145717699643200144671790879141340634291308958970275936053419371951513250100294613001613156133553467357045145600362706439826369427954526818106520602843024528 true .nil .nil)) (.node 7254098946 true (.node 17213426691 true .nil .nil) .nil)) (.node 20295454493699 true (.node 17213426691 true .nil .nil) .nil)) (.node 11806031444995 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680035726364841873373777778108177647294367114968656883966723692819283584769677262076144628745137360759610188885928544205588557450036233114549472610407365240676767543793042564251761381507159965217756054809267153045432001681145924799381504533964338950710490635551081060103162731984653132496588401881355352 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 766434888325602046880840307179982882816934878959047695 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 1060953699105509744450923570180090112009989417607568987395157874861007900939940554874547617799136295744667448302764990770615641492246368623001370521481086645396540539551401239774114433872911775394383917194720444269271191094734062795707543377786975430315276935335903404704843 false (.node 528548661626573557501974281337645788729587573313539786988436543003734783190788479899767881893122282247166530917810953444230551076196802526587661391592809908063084052581381588017 false (.node 948285112548355048900415589243520382967187700177630655485282835983725083953649570904065231625388091495044962680496998424470503164949224935663774835937039956256228820738325166329734548496059781617469860566134627703632585505485362778668125530237670469 false (.node 441673028163819834209988246729989724713597711687161827835757635011765157011768633901271864937146427742057603566852430863940773700402150787459472059349979881659944925101245551516815113640020015570431948039424610323372947149162948615771875606612121697904578843403048230636650468691640763112779120783884818066190686684202966872445155296144791936352253119057344741157114098322172632161216173409407388085655745175821569228176567108939048635058505851726687090290068918597478483889380856019790597601689758815906386419564938978179266319894298641120044238129343212147438251690920697087142195716765144512717697692640663352460645161977692822958132434336066457337082265611560668973762507881481647713690426656153471583206694251088721634502405124419216861726680514656888786540076573827444762126840141097620975885137502025748729786020805068747358310461359377771501781558231874212390704430737163277728547679936795933559285095287585700512471987026337582776075802804131555405761595707640499327864577730733938024353134197225158024225992589970716 true .nil (.node 31293776163843 true .nil .nil)) (.node 5206678530 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 14761883560963 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 152677864985622050485435158603501572359892808503140505500497303760500328768766347724617253231213406714478939722037442515455891884446609705062208609371417712455618450495155452110236114969665109444698427281458342018283194523443285015011487040934400954139938450568720372162852192223066617574988994232210971233158950264095842279376015674104925 false (.node 41638852829874401397354632075876053145103881507600820247472913591873300653910089717585793343791426178706312383508137655362269962825481621149979735691004896894864779609019341368160919978729277228856677459681035400055016941700896901691284780950778984038519931561511488618204085146275541723034601494180946009180926388083040908167250024786761870693177452901717413168133487399104111064170 false (.node 247887975197956468861810857745836520193058722173091598422775345369815326939814905853274888941904957618083989984050600095856901492178181868653742760700355248141762325115466217126206865791464034867437398525938800359036163223689119513596768255245609133445634247580246270704432430761944892907451217072517946542816509464214224545597190710967844677198094003015160154989825258215352220607609368200678661593953092491946731171165301 true .nil (.node 29540934429699 true .nil .nil)) (.node 16892741172227 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 103871966409043230249583002281956597102813269321156607076268134951014869516363360562893061389743219254912694168411892857603040374964224079335300247760490722071853301565333048083501804817102113350418384948640200235047979297285334835320285102525533007694310587425028609778127999252520544770460745629748197632146571688882625313814349224606459597304867130140689830705697429136083321725635846271851892180748564271193686089466805575898580379335849699383517992075650175 false (.node 4475056120384696785493941630441645901213938258327590522001709758123463225642930916090725921025725274186112239695995795210271299047236698462294399266969710762299681159153114599710243012360799169448716053442610319135483005629915823266598219678104469830081134211046213530699 true (.node 17213426691 true .nil .nil) (.node 20776650265603 true (.node 17213426691 true .nil .nil) .nil)) (.node 4236131271643242680139464822805471179306592032128447232486471574661384197418699548953309374238388205315316578433753331892805270448727952158879809050026903737143106083164863970526163298822141578906805474704368711032074267709 false (.node 62843113376537429746239369695495381759952475688234181058391096403363322483315057687 false (.node 7696796649564528350692573117970021078520712563061524484441054646464478054608771414514840922169912007161537915848816266989312898716390789779791679840168380281984887854 true (.node 17213426691 true .nil .nil) (.node 6582799362 true (.node 17213426691 true .nil .nil) .nil)) (.node 18542495304707 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 386145803726562119698433092720187373261449937120645293023642716298613328302237709773052832208312861275754544865377913009634607139659827386092070362774158022808751184284084825403019700010185265190649831494065987591781649125830116773296008742953708183948228537881757365436995690496295630996089101682714572209939337226796272989579174685726893364554239875558670567270971056845688660233346196404103559585393869476977 false (.node 5054446348201368813315638183682064045591378688719467194329090925570260157042544929238524339838386180295382071609110342940610591237049064806074206938107859429611123147059056838857735496829382745566435478338276265316672925422773657883890797727628594973609363426218689601405776255262547371213054026356563020871909315966644829548890920408026756362486577217501917231270735525619328582761525168036651376204717302540856691781526369167342414016067965207721222187818832936065 true .nil (.node 24316701856771 true (.node 17213426691 true .nil .nil) .nil)) (.node 36460866534785477326643138346529603186336638535736824370417111820386125875297717372844260440298030670363474670951212756904221227251065537252364804091988511671141294430402544372151160983941393714638304907939558728395621212309032635156559485829561051765878752033504428216718590992063396593712075069904818556171525229331440840431278810173632997193384867208198019428911241925191129346449854475274651281962527990307420755949245894764049595710009049118612368506276310259519000206601386615299203583645419961938736455976377695231464095702896951674636656434515962820393259618532661949790078764446928589754634527632257110314269947179199301592239 false (.node 135772869696332401751544821225423125055035221019952023405480878727443968744941921198901019213274116762429791242667444864784860531898474032392977513355629412479492250186886516736761768797613597444601331611370427842915008482210782845914869869138359492856470579596632581993221978958879681841158182535747671001824326399993488434197966108227081361712751713 true .nil (.node 30022130201603 true .nil .nil)) (.node 982381891111151183743010207469696803749387799384302599304731333948336380918422453873916574991290404130897171609913827390743930985485356614874101832898128265565607195184676840335346413329325730198313307649971527805891621100194191483138792199696279493136581420116611544632850405102984737026706681003281140247017092463549987194532887967640187529424414767708945556296664063753408604728460472552942351246118146716792565223949237231431995327401881675857228222258370418815629437475603088517 false (.node 4598702638836367302259848211102323515367203732651426831 true .nil (.node 19056809630868293225092478327106020852747 true (.node 4836884158379996202677255 true (.node 194548402498834978735836341009520243268816481581156903258583373217553205741724708097632461247857989922086676523503251718193491605296987522414967192463098924179272596151280739691601652288634833606377354102983063347960297021176315211192206539220729448384965840335426989349580094762815372946472632908379429181342874599969884978803191460537787984261992422839100878714097738934886896044761415613676493417342386261714067996094963700261887904665712853601964908044343757323077439611471640506292280477189439651224131530327114122388899192601998811050805830761138000655256415303638063735911585 true .nil .nil) .nil) .nil)) (.node 16667719126821923611553237251992899230850848633573165458589026745714230230390848943916294747714215346310712112868899548549383826641675628131060096753862094427421629301794768391820573494026966904865059525692973181320271565228683041710715554747762683227737056003627064778010690056838429221844002688216478811474234511848226415365896715353701077574055837104689364512428030418361495454184074268378350778034535516943638718149082947638887175244640654240687668795367407623352884222202904121233525210694842023333601277412069686002044831114709858978184445450813972058801172668059490129204372243213766816932 true (.node 4836884158379996202677255 true .nil .nil) .nil)))))))))))

def atlas36Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas36Trie_0
  | ⟨1, _⟩ => atlas36Trie_1
  | ⟨2, _⟩ => atlas36Trie_2
  | ⟨3, _⟩ => atlas36Trie_3
  | ⟨4, _⟩ => atlas36Trie_4
  | ⟨5, _⟩ => atlas36Trie_5
  | ⟨6, _⟩ => atlas36Trie_6
  | ⟨7, _⟩ => atlas36Trie_7
  | ⟨8, _⟩ => atlas36Trie_8
  | ⟨9, _⟩ => atlas36Trie_9
  | ⟨10, _⟩ => atlas36Trie_10
  | ⟨11, _⟩ => atlas36Trie_11
  | ⟨12, _⟩ => atlas36Trie_12
  | ⟨13, _⟩ => atlas36Trie_13
  | ⟨14, _⟩ => atlas36Trie_14
  | ⟨15, _⟩ => atlas36Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas36 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas36Trie c) ∧ w = decWord ns
def B_Atlas36 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas36Trie c) ∧ w = invWord (decWord ns)

theorem Atlas36_inv_iff (w : Word) : B_Atlas36 w ↔ W_Atlas36 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

def atlas36ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 89, .neg 64, .neg 73, .pos 1, .pos 64, .neg 72, .neg 98, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 100, .neg 64, .neg 73, .neg 81, .neg 91, .pos 1, .pos 81, .pos 73, .pos 64, .neg 90, .neg 106, .pos 1, .pos 90, .neg 64, .neg 73, .neg 81, .pos 1, .pos 73, .pos 64, .neg 89, .neg 99, .neg 123, .neg 129, .neg 139, .neg 151, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 89, .neg 64, .neg 73, .pos 1, .pos 64, .neg 72, .neg 98, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas36ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 13, .neg 21, .neg 29]
  | ⟨1, _⟩ => [.pos 1035, .pos 857, .pos 708, .pos 587, .pos 98, .pos 72, .neg 64, .neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .pos 99, .pos 89, .neg 64, .neg 73, .neg 1, .pos 81, .pos 73, .pos 64, .neg 90, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 106, .pos 90, .neg 64, .neg 73, .neg 81, .neg 1, .pos 91, .pos 81, .pos 73, .pos 64, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 112, .pos 100, .neg 64, .neg 73, .neg 81, .neg 91, .neg 1, .pos 101, .pos 91, .pos 81, .pos 73, .pos 64, .neg 107, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 125, .pos 107, .neg 64, .neg 73, .neg 81, .neg 91, .neg 101, .neg 1, .pos 108, .pos 101, .pos 91, .pos 81, .pos 73, .pos 64, .neg 118, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 126, .pos 118, .neg 119, .neg 491]
  | ⟨2, _⟩ => [.pos 137, .pos 128, .pos 122, .pos 116, .pos 98, .pos 72, .neg 64, .neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .pos 99, .pos 89, .neg 64, .neg 73, .neg 1, .pos 81, .pos 73, .pos 64, .neg 90, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas36ObsM1 : Word := [.pos 1]
def atlas36ObsM2 : Word := [.pos 72]
def atlas36ObsM3 : Word := [.neg 64]
def atlas36ObsPre : Word := [.pos 3, .neg 5]
def atlas36ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas36ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 97, .neg 64, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 89, .neg 64, .neg 73, .pos 1, .pos 64, .neg 72, .neg 98, .pos 1, .pos 72, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 73, .pos 64, .neg 97, .neg 121, .neg 127, .neg 135, .neg 148, .neg 168, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 97, .neg 64, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7]
  | ⟨2, _⟩ => [.pos 2, .neg 4]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas36ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 98, .pos 72, .neg 64, .neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 99, .pos 89, .neg 64, .neg 73, .neg 1, .pos 81, .pos 73, .pos 64, .neg 90, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 106, .pos 90, .neg 64, .neg 73, .neg 81, .neg 1, .pos 91, .pos 81, .pos 73, .pos 64, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 112, .pos 100, .neg 64, .neg 73, .neg 81, .neg 91, .neg 1, .pos 101, .pos 91, .pos 81, .pos 73, .pos 64, .neg 107, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 125, .pos 107, .neg 64, .neg 73, .neg 81, .neg 91, .neg 101, .neg 1, .pos 108, .pos 101, .pos 91, .pos 81, .pos 73, .pos 64, .neg 118, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 126, .pos 118, .neg 119, .neg 1031]
  | ⟨1, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 137, .pos 128, .pos 122, .pos 116, .pos 98, .pos 72, .neg 64, .neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .pos 99, .pos 89, .neg 64, .neg 73, .neg 1, .pos 81, .pos 73, .pos 64, .neg 90, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas36ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 97, .neg 64, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 98]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 90, .neg 64, .neg 73, .neg 81, .pos 1, .pos 73, .pos 64, .neg 89, .neg 99, .pos 1, .pos 89, .neg 64, .neg 73, .pos 1, .pos 64, .neg 72, .neg 98, .neg 116, .neg 122, .neg 128, .neg 137, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 98]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 98]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas36ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 64, .neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 99, .pos 89, .neg 64, .neg 73, .neg 1, .pos 81, .pos 73, .pos 64, .neg 90, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 106, .pos 90, .neg 64, .neg 73, .neg 81, .neg 1, .pos 91, .pos 81, .pos 73, .pos 64, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 112, .pos 100, .neg 64, .neg 73, .neg 81, .neg 91, .neg 1, .pos 101, .pos 91, .pos 81, .pos 73, .pos 64, .neg 107, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 125, .pos 107, .neg 64, .neg 73, .neg 81, .neg 91, .neg 101, .neg 1, .pos 108, .pos 101, .pos 91, .pos 81, .pos 73, .pos 64, .neg 118, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 126, .pos 118, .neg 119, .neg 1031]
  | ⟨1, _⟩ => [.neg 64, .neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 64, .neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 151, .pos 139, .pos 129, .pos 123, .pos 99, .pos 89, .neg 64, .neg 73, .neg 1, .pos 81, .pos 73, .pos 64, .neg 90, .neg 1, .pos 106, .pos 90, .neg 64, .neg 73, .neg 81, .neg 1, .pos 91, .pos 81, .pos 73, .pos 64, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas36ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 98, .pos 72]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 90, .neg 64, .neg 73, .neg 81, .pos 1, .pos 73, .pos 64, .neg 89, .neg 99, .pos 1, .pos 89, .neg 64, .neg 73, .pos 1, .pos 64, .neg 72, .neg 98, .neg 116, .pos 1, .pos 98, .pos 72]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 72, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 98, .pos 72]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas36ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 99, .pos 89, .neg 64, .neg 73, .neg 1, .pos 81, .pos 73, .pos 64, .neg 90, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 106, .pos 90, .neg 64, .neg 73, .neg 81, .neg 1, .pos 91, .pos 81, .pos 73, .pos 64, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 112, .pos 100, .neg 64, .neg 73, .neg 81, .neg 91, .neg 1, .pos 101, .pos 91, .pos 81, .pos 73, .pos 64, .neg 107, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 125, .pos 107, .neg 64, .neg 73, .neg 81, .neg 91, .neg 101, .neg 1, .pos 108, .pos 101, .pos 91, .pos 81, .pos 73, .pos 64, .neg 118, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 126, .pos 118, .neg 119, .neg 706]
  | ⟨1, _⟩ => [.neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 73, .pos 64, .neg 89, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 151, .pos 139, .pos 129, .pos 123, .pos 99, .pos 89, .neg 64, .neg 73, .neg 1, .pos 81, .pos 73, .pos 64, .neg 90, .neg 1, .pos 106, .pos 90, .neg 64, .neg 73, .neg 81, .neg 1, .pos 91, .pos 81, .pos 73, .pos 64, .neg 100, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas36Trie_0_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_0 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_1_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_1 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_2_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_2 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_3_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_3 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_4_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_4 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_5_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_5 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_6_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_6 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_7_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_7 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_8_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_8 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_9_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_9 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_10_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_10 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_11_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_11 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_12_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_12 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_13_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_13 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_14_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_14 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas36Trie_15_ok : checkTrieNfa4 m4_3 atlas36Signed atlas36Trie_15 true [0] m4_1 false [] = true := Eq.refl true

private theorem atlas36Trie_all_ok : ∀ c : Fin 16, checkTrieNfa4 m4_3 atlas36Signed (atlas36Trie c) true [0] m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas36Trie_0_ok
    | 1, _ => exact atlas36Trie_1_ok
    | 2, _ => exact atlas36Trie_2_ok
    | 3, _ => exact atlas36Trie_3_ok
    | 4, _ => exact atlas36Trie_4_ok
    | 5, _ => exact atlas36Trie_5_ok
    | 6, _ => exact atlas36Trie_6_ok
    | 7, _ => exact atlas36Trie_7_ok
    | 8, _ => exact atlas36Trie_8_ok
    | 9, _ => exact atlas36Trie_9_ok
    | 10, _ => exact atlas36Trie_10_ok
    | 11, _ => exact atlas36Trie_11_ok
    | 12, _ => exact atlas36Trie_12_ok
    | 13, _ => exact atlas36Trie_13_ok
    | 14, _ => exact atlas36Trie_14_ok
    | 15, _ => exact atlas36Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem atlas36_obs_diag : ∀ i : Fin 3, W_Atlas36 (atlas36ObsU i ++ atlas36ObsV i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas36_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas36 (atlas36ObsU i ++ atlas36ObsV j) :=
  fin3_lt_cases
    ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩

private theorem atlas36_obs_ann : ∀ i : Fin 3, B_Atlas36 (atlas36ObsU i ++ ((List.replicate (4 + 1) atlas36ObsM1 ++ [atlas36ObsM2, atlas36ObsM3]).flatten ++ atlas36ObsTail))
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas36_obs_pre : W_Atlas36 (atlas36ObsPre ++ atlas36ObsTail) :=
  ⟨⟨7, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩

private theorem atlas36_obs_p1_diag : ∀ i : Fin 3, W_Atlas36 ((atlas36ObsP1 i ++ atlas36ObsM1) ++ atlas36ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas36_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas36 ((atlas36ObsP1 i ++ atlas36ObsM1) ++ atlas36ObsQ1 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))), by rfl⟩

private theorem atlas36_obs_p2_diag : ∀ i : Fin 3, W_Atlas36 ((atlas36ObsP2 i ++ atlas36ObsM2) ++ atlas36ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas36_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas36 ((atlas36ObsP2 i ++ atlas36ObsM2) ++ atlas36ObsQ2 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩

private theorem atlas36_obs_p3_diag : ∀ i : Fin 3, W_Atlas36 ((atlas36ObsP3 i ++ atlas36ObsM3) ++ atlas36ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨9, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas36_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas36 ((atlas36ObsP3 i ++ atlas36ObsM3) ++ atlas36ObsQ3 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, coupled-left-quartic active `e4`) instantiation on `Cpl_R4L7_zc6e4(8655)`! -/
def atlas36ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas36 B_Atlas36 where
  u := atlas36ObsU; v := atlas36ObsV; hdiag := atlas36_obs_diag; hupper := atlas36_obs_upper
  m1 := atlas36ObsM1; m2 := atlas36ObsM2; m3 := atlas36ObsM3; pre := atlas36ObsPre; tail := atlas36ObsTail
  hann := atlas36_obs_ann; hpre := atlas36_obs_pre
  p1 := atlas36ObsP1; q1 := atlas36ObsQ1; hdiag1 := atlas36_obs_p1_diag; hupper1 := atlas36_obs_p1_upper
  p2 := atlas36ObsP2; q2 := atlas36ObsQ2; hdiag2 := atlas36_obs_p2_diag; hupper2 := atlas36_obs_p2_upper
  p3 := atlas36ObsP3; q3 := atlas36ObsQ3; hdiag3 := atlas36_obs_p3_diag; hupper3 := atlas36_obs_p3_upper

theorem atlas36NFA4_certifies : NFAPromiseCertifies atlas36NFA4 W_Atlas36 B_Atlas36 := by
  constructor
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas36Signed rfl (atlas36Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_3 atlas36Nfa4OpNat ns hpd.1).mp hc.2.1
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas36Signed rfl (atlas36Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_3 (signedOpAt atlas36Signed) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `Cpl_R4L7_zc6e4(8655)`! -/
def atlas36SideBSchema : ActiveEmSideBSchema 4 W_Atlas36 B_Atlas36 where
  obs := atlas36ObsE4Schema
  A4 := atlas36NFA4Dec
  hA4 := atlas36NFA4_certifies

/-- `[机证]` 36TH ATLAS FAMILY `Cpl_R4L7_zc6e4(8655)` (`46`c / `54` AST, `3,658` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic), 100% constructively! -/
theorem theorem_Atlas36_CplR4L7Zc6E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCplR4L7Zc6E4.isClosed 0 = true ∧
    utCplR4L7Zc6E4.astSize = 54 ∧
    (∀ w, B_Atlas36 w ↔ W_Atlas36 (invWord w)) ∧
    (∀ w, W_Atlas36 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas36 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas36 B_Atlas36) := by
  refine ⟨utCplR4L7Zc6E4_isClosed, utCplR4L7Zc6E4_astSize, Atlas36_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas36 B_Atlas36 atlas36ObsE4Schema⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas36Signed rfl (atlas36Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas36Signed rfl (atlas36Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 36TH ATLAS FAMILY CROWN JEWEL (`Cpl_R4L7_zc6e4(8655)`, `46`c / `54` AST, `3,658` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]` (pushing cumulative Atlas
    to `36 / 36` and `61,014 > 60,000` unfiltered words!), 100% constructively! -/
theorem theorem_Atlas36_CplR4L7Zc6E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplR4L7Zc6E4.isClosed 0 = true ∧
    utCplR4L7Zc6E4.astSize = 54 ∧
    (∀ w, B_Atlas36 w ↔ W_Atlas36 (invWord w)) ∧
    (∀ w, W_Atlas36 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas36 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas36 B_Atlas36) ∧
    SignedPromiseCertifies (decNfaToNonNeg K atlas36NFA4Dec).rep W_Atlas36 B_Atlas36 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas36 B_Atlas36) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas36NFA4Dec) W_Atlas36 B_Atlas36 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas36 B_Atlas36) ∧
    NFAPromiseCertifies atlas36NFA4 W_Atlas36 B_Atlas36 := by
  have hbase := theorem_Atlas36_CplR4L7Zc6E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas36 B_Atlas36 atlas36SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track71E1Atlas36SideB
