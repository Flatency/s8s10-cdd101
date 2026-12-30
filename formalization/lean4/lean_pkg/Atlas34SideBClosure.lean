/-!
# Sprint 70E1 Pillar 2 (34th Atlas Family — SMASHING `55,000` UNFILTERED WORDS (`55,726` TOTAL!) & ALL-TIME RECORD `3,436`w!):
# `Cpl_R2L7_zc6e4(8109)` (`42`c / `50` AST, `3,436` Unfiltered Words, Coupled-Left-Square Active-`e4` `1^5` Side B)
# Universal Constructive Arbitrary-`m` `e_m` Dichotomy & Exact Side-B `4 = r_K = r_+ = r_NFA` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **UNIVERSAL ARBITRARY-`m` `e_m` DICHOTOMY**: For EVERY `m : Nat` and EVERY `[FieldK K]`,
  `EmThreeFactorObsSchema m W B` forces `4 <= r_K` and `4 <= r_NFA`; over EVERY `[OrderedFieldK K]`,
  `theorem_universal_dormant_vs_active_em_dichotomy` unifies dormant Side A (`r_K = 3 < 4`) and active-`e_m`
  Side B (`4 = r_K = r_+ = r_NFA`) across ALL `m`.
* **34TH ATLAS FAMILY `Cpl_R2L7_zc6e4(8109)` (`42`c / `50` AST, `3,436` UNFILTERED WORDS — ALL-TIME SINGLE-FAMILY RECORD!)**:
  `utCplR2L7Zc6E4 = (lam x. (R_2 x)(L_7 x)) zc6_e4` (zero Church numerals, coupled-left-square active-`e4`!)
  stays `K_4`-free (`omega = 3`) across its `+636w / +2,760st` post-`H_7` lag (`W = 1,082 -> 1,718`),
  triggers `28 / 28` `EmThreeFactorObsSchema 4` (`mid = [1, 1, 1, 1, 1, 53, -48]`), and is certified by a
  contracted `170`-custom 4-state NFA (`init = 1, acc = 3`, `0 / 3,436` errors), pushing the Pure-Kernel
  Global Unfiltered Atlas to **`34 / 34` (`55,726 > 55,000` unfiltered words, `0` exceptions, `e1..e9`)**!
-/

namespace Track70E1Atlas34SideB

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
-- SECTION 6: 34TH ATLAS FAMILY `Cpl_R2L7_zc6e4(8109)` (`42`c / `50` AST, `3,436` WORDS)
--   COUPLED-LEFT-SQUARE ACTIVE-`e4` `1^5` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   COMPLETES `34 / 34` GLOBAL UNFILTERED ATLAS (`55,726 > 55,000` UNFILTERED WORDS!)
-- ============================================================================

def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utDriverR2L7 : UTerm :=
  (.lam (.app (.app (.var 0) (.var 0)) (.app (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))))

/-- `42`-cell / `50`-AST zero-Church closed UTLC term `utCplR2L7Zc6E4` (coupled-left-square active-`e4` Side-B family). -/
def utCplR2L7Zc6E4 : UTerm := .app utDriverR2L7 utZc6E4Body

theorem utCplR2L7Zc6E4_isClosed : utCplR2L7Zc6E4.isClosed 0 = true := rfl
theorem utCplR2L7Zc6E4_astSize : utCplR2L7Zc6E4.astSize = 50 := rfl

private def a34_d8 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_0_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨(.mat m4_4 m4_13 m4_6 m4_4), .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_0_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_8 m4_6 m4_1), (.mat m4_4 m4_1 m4_8 m4_2)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_0_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_2 m4_10 m4_3 m4_6), (.mat m4_4 m4_6 m4_4 m4_2)⟩ ⟨(.mat m4_8 m4_8 m4_6 m4_4), (.mat m4_8 m4_3 m4_2 m4_8)⟩
private def a34_8_0_1_1 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_1 m4_3 m4_1 m4_13), (.mat m4_7 m4_4 m4_9 m4_8)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_1 m4_5 m4_13), (.mat m4_3 m4_10 m4_4 m4_10)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_0_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_2 m4_1 m4_11), (.mat m4_5 m4_7 m4_4 m4_10)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_0_1_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨(.mat m4_8 m4_1 m4_0 m4_4), (.mat m4_7 m4_2 m4_8 m4_1)⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨(.mat m4_1 m4_12 m4_1 m4_3), (.mat m4_9 m4_6 m4_8 m4_4)⟩
private def a34_8_0_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_0_1_5 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_11 m4_6 m4_6), (.mat m4_2 m4_2 m4_9 m4_4)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_0_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_0_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_0_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_0_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_0_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_0_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_0_2_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_0_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_14 m4_14 m4_9 m4_12)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_0_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_12 m4_10 m4_14 m4_15)⟩ ⟨.id, (.mat m4_8 m4_8 m4_12 m4_14)⟩ ⟨(.mat m4_1 m4_1 m4_1 m4_7), .id⟩ ⟨.id, .id⟩
private def a34_8_0_3_2 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_14 m4_13 m4_10 m4_1), .id⟩ ⟨(.mat m4_0 m4_0 m4_0 m4_13), .id⟩ ⟨.id, (.mat m4_15 m4_13 m4_1 m4_15)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_0 m4_14 m4_13 m4_7), (.mat m4_5 m4_9 m4_5 m4_5)⟩ ⟨(.mat m4_15 m4_0 m4_7 m4_7), (.mat m4_14 m4_14 m4_1 m4_6)⟩ ⟨.zero, .full⟩
private def a34_8_0_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨(.mat m4_8 m4_9 m4_13 m4_8), .id⟩ ⟨(.mat m4_1 m4_9 m4_1 m4_1), (.mat m4_7 m4_1 m4_12 m4_2)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_10 m4_8 m4_8), .full⟩
private def a34_8_0_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_15 m4_7 m4_0 m4_13), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_3_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_2 m4_10 m4_10 m4_14), (.mat m4_5 m4_2 m4_4 m4_2)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_3_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, (.mat m4_8 m4_5 m4_3 m4_4)⟩ ⟨.id, (.mat m4_5 m4_12 m4_8 m4_8)⟩ ⟨(.mat m4_7 m4_11 m4_7 m4_7), (.mat m4_2 m4_10 m4_2 m4_3)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_0 m4_2 m4_2 m4_2)⟩ ⟨(.mat m4_2 m4_1 m4_13 m4_7), .id⟩
private def a34_8_0_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_13 m4_9 m4_8 m4_7)⟩ ⟨.id, .id⟩ ⟨(.mat m4_2 m4_14 m4_12 m4_6), (.mat m4_5 m4_6 m4_12 m4_13)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_12 m4_7 m4_15), .id⟩ ⟨(.mat m4_7 m4_0 m4_15 m4_11), (.mat m4_4 m4_14 m4_14 m4_14)⟩ ⟨(.mat m4_15 m4_0 m4_8 m4_0), (.mat m4_9 m4_9 m4_9 m4_8)⟩
private def a34_8_0_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_0 m4_7 m4_9 m4_4), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_5 m4_3 m4_15 m4_14), (.mat m4_14 m4_10 m4_11 m4_15)⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_4_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_15 m4_8 m4_12 m4_5)⟩ ⟨.id, (.mat m4_7 m4_7 m4_15 m4_1)⟩ ⟨.id, .id⟩ ⟨(.mat m4_13 m4_1 m4_0 m4_13), .id⟩ ⟨.id, .id⟩
private def a34_8_0_4_6 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_8 m4_7 m4_6 m4_15), (.mat m4_4 m4_5 m4_2 m4_3)⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_3 m4_3 m4_3 m4_3)⟩ ⟨.id, (.mat m4_7 m4_3 m4_3 m4_1)⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_11 m4_15 m4_5 m4_1)⟩ ⟨(.mat m4_3 m4_12 m4_3 m4_0), (.mat m4_4 m4_10 m4_1 m4_5)⟩ ⟨.zero, .full⟩
private def a34_8_0_4_7 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, (.mat m4_6 m4_15 m4_15 m4_14)⟩ ⟨(.mat m4_1 m4_8 m4_1 m4_0), (.mat m4_1 m4_5 m4_1 m4_5)⟩ ⟨.full, (.mat m4_5 m4_5 m4_5 m4_4)⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_9 m4_13 m4_0), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_14 m4_14 m4_14 m4_2)⟩ ⟨(.mat m4_2 m4_7 m4_11 m4_15), (.mat m4_14 m4_4 m4_1 m4_1)⟩ ⟨(.mat m4_15 m4_11 m4_0 m4_9), .id⟩ ⟨(.mat m4_11 m4_7 m4_10 m4_11), (.mat m4_2 m4_4 m4_14 m4_2)⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a34_8_0_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_8 m4_15), .full⟩ ⟨(.mat m4_9 m4_12 m4_15 m4_13), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_0 m4_11 m4_0 m4_11), .full⟩ ⟨(.mat m4_8 m4_9 m4_12 m4_9), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_6 m4_6 m4_15 m4_2), .id⟩ ⟨.zero, .full⟩
private def a34_8_0_5_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_0_5_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_13 m4_9 m4_13 m4_13)⟩ ⟨(.mat m4_6 m4_2 m4_7 m4_4), (.mat m4_14 m4_14 m4_14 m4_14)⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_6 m4_15 m4_6), .id⟩ ⟨(.mat m4_7 m4_0 m4_15 m4_0), (.mat m4_8 m4_1 m4_0 m4_1)⟩ ⟨.id, (.mat m4_7 m4_1 m4_14 m4_14)⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_0_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, (.mat m4_10 m4_14 m4_14 m4_10)⟩ ⟨.full, .id⟩ ⟨(.mat m4_8 m4_2 m4_13 m4_11), (.mat m4_15 m4_13 m4_5 m4_13)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_0), (.mat m4_7 m4_9 m4_3 m4_0)⟩ ⟨.full, (.mat m4_5 m4_1 m4_5 m4_1)⟩
private def a34_8_0_6_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_0 m4_11), .full⟩ ⟨.id, .id⟩
private def a34_8_0_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, (.mat m4_12 m4_4 m4_1 m4_1)⟩ ⟨.id, .id⟩ ⟨(.mat m4_4 m4_15 m4_7 m4_5), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_11 m4_0 m4_0), .full⟩ ⟨(.mat m4_1 m4_1 m4_5 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_7 m4_0 m4_0), .full⟩ ⟨(.mat m4_5 m4_5 m4_7 m4_5), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_6_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_9 m4_2 m4_11 m4_15), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_7 m4_9 m4_6 m4_7)⟩ ⟨.id, (.mat m4_14 m4_8 m4_8 m4_0)⟩ ⟨.id, (.mat m4_1 m4_10 m4_9 m4_7)⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_11 m4_15 m4_3), .id⟩
private def a34_8_0_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_13 m4_15 m4_1 m4_1)⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_13 m4_4 m4_15), (.mat m4_3 m4_15 m4_13 m4_15)⟩ ⟨.id, (.mat m4_1 m4_1 m4_1 m4_0)⟩ ⟨.zero, .full⟩
private def a34_8_0_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, (.mat m4_3 m4_3 m4_3 m4_3)⟩ ⟨(.mat m4_15 m4_15 m4_14 m4_4), .full⟩ ⟨(.mat m4_4 m4_6 m4_0 m4_4), .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_15 m4_11 m4_0 m4_15), (.mat m4_14 m4_1 m4_8 m4_13)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_4 m4_1 m4_5), .full⟩
private def a34_8_0_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨(.mat m4_4 m4_14 m4_15 m4_9), (.mat m4_1 m4_4 m4_0 m4_5)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a34_8_0_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_15 m4_0 m4_0 m4_13), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_0_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨(.mat m4_13 m4_13 m4_15 m4_0), .full⟩ ⟨.zero, .full⟩
private def a34_8_1_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_3 m4_7 m4_1 m4_15), (.mat m4_13 m4_1 m4_13 m4_4)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, (.mat m4_8 m4_9 m4_15 m4_7)⟩ ⟨.id, (.mat m4_7 m4_3 m4_15 m4_6)⟩ ⟨.zero, .full⟩
private def a34_8_1_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_15), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_8 m4_8 m4_15 m4_15), (.mat m4_6 m4_4 m4_4 m4_4)⟩ ⟨(.mat m4_15 m4_15 m4_0 m4_13), (.mat m4_8 m4_2 m4_14 m4_0)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a34_8_1_0_4 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_14 m4_15 m4_7), (.mat m4_3 m4_13 m4_10 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_13 m4_11 m4_15), (.mat m4_3 m4_9 m4_6 m4_4)⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_0_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_7), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_0_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, (.mat m4_9 m4_13 m4_5 m4_12)⟩ ⟨(.mat m4_14 m4_15 m4_7 m4_15), .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_1_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩
private def a34_8_1_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_4 m4_6 m4_15 m4_0), .full⟩
private def a34_8_1_1_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_11 m4_15 m4_11 m4_8), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_5 m4_13 m4_15), (.mat m4_11 m4_6 m4_11 m4_8)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_2_1 : T8 Nfa4SignedOp := T8.mk ⟨(.mat m4_0 m4_15 m4_11 m4_10), .id⟩ ⟨.id, .id⟩ ⟨(.mat m4_11 m4_15 m4_0 m4_0), (.mat m4_1 m4_1 m4_14 m4_14)⟩ ⟨.full, .id⟩ ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨.id, (.mat m4_13 m4_5 m4_1 m4_15)⟩ ⟨(.mat m4_4 m4_7 m4_11 m4_4), (.mat m4_11 m4_12 m4_5 m4_1)⟩
private def a34_8_1_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨(.mat m4_11 m4_7 m4_11 m4_0), .full⟩ ⟨(.mat m4_0 m4_14 m4_0 m4_15), .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩
private def a34_8_1_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_11 m4_15 m4_15), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_2_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.full, .id⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_15), (.mat m4_5 m4_6 m4_5 m4_1)⟩ ⟨(.mat m4_0 m4_15 m4_3 m4_14), (.mat m4_12 m4_0 m4_12 m4_12)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_1_3_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩
private def a34_8_1_3_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_3_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_11 m4_13 m4_11 m4_11), .full⟩ ⟨(.mat m4_0 m4_2 m4_14 m4_0), .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨(.mat m4_0 m4_14 m4_15 m4_0), .full⟩
private def a34_8_1_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_4_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_12 m4_4 m4_13 m4_12), (.mat m4_12 m4_15 m4_1 m4_15)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.id, (.mat m4_5 m4_3 m4_13 m4_7)⟩ ⟨.zero, .full⟩
private def a34_8_1_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨(.mat m4_8 m4_15 m4_0 m4_15), .id⟩
private def a34_8_1_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_1_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_1_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.full, .id⟩ ⟨.id, (.mat m4_7 m4_15 m4_1 m4_5)⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_5 m4_14 m4_5 m4_5)⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_6_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, (.mat m4_4 m4_4 m4_11 m4_6)⟩ ⟨(.mat m4_0 m4_11 m4_15 m4_7), (.mat m4_7 m4_9 m4_1 m4_11)⟩ ⟨.full, .id⟩ ⟨(.mat m4_11 m4_15 m4_13 m4_7), (.mat m4_15 m4_15 m4_1 m4_3)⟩ ⟨.zero, .full⟩
private def a34_8_1_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_1_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_1_7_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨(.mat m4_0 m4_15 m4_15 m4_15), .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_1_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_1_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_1_7_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_1_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩
private def a34_8_2_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_2_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_2_1_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_2_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_2_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_2_1_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.full, (.mat m4_0 m4_15 m4_7 m4_6)⟩ ⟨(.mat m4_0 m4_13 m4_15 m4_15), (.mat m4_13 m4_9 m4_1 m4_14)⟩ ⟨.full, .zero⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩
private def a34_8_2_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_2_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_2_2_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_2_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_2_2_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_2_3_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.full, .zero⟩ ⟨.zero, .full⟩
private def a34_8_2_3_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_3_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_2_3_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_2_4_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_2_4_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_2_4_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_2_4_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_2_4_6 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_2_5_0 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_2_5_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_2_5_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_2_5_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_5_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_2_5_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_2_6_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_6_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_6_3 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_6_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_2_6_7 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_2_7_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_2_7_1 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_7_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_7_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_7_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_2_7_7 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_0_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_3_0_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_0_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_0_3 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_0_4 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_0_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_1_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_1_2 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩
private def a34_8_3_1_5 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_1_6 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩
private def a34_8_3_2_0 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_2_1 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.zero, .full⟩
private def a34_8_3_2_2 : T8 Nfa4SignedOp := T8.mk ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_8_3_2_4 : T8 Nfa4SignedOp := T8.mk ⟨.zero, .full⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.zero, .full⟩ ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨.id, .id⟩
private def a34_d64 : T64 Nfa4SignedOp := T64.mk a34_d8 a34_d8 a34_d8 a34_d8 a34_d8 a34_d8 a34_d8 a34_d8
private def a34_64_0_0 : T64 Nfa4SignedOp := T64.mk a34_8_0_0_0 a34_8_0_0_1 a34_8_0_0_2 a34_8_0_0_3 a34_8_0_0_3 a34_8_0_0_3 a34_8_0_0_6 a34_8_0_0_7
private def a34_64_0_1 : T64 Nfa4SignedOp := T64.mk a34_8_0_1_0 a34_8_0_1_1 a34_8_0_1_2 a34_8_0_1_3 a34_8_0_1_4 a34_8_0_1_5 a34_8_0_1_6 a34_8_0_1_7
private def a34_64_0_2 : T64 Nfa4SignedOp := T64.mk a34_8_0_2_0 a34_8_0_2_1 a34_d8 a34_8_0_2_3 a34_8_0_2_4 a34_8_0_2_5 a34_8_0_2_6 a34_8_0_2_7
private def a34_64_0_3 : T64 Nfa4SignedOp := T64.mk a34_8_0_3_0 a34_8_0_3_1 a34_8_0_3_2 a34_8_0_3_3 a34_8_0_3_4 a34_8_0_3_5 a34_8_0_3_6 a34_8_0_3_7
private def a34_64_0_4 : T64 Nfa4SignedOp := T64.mk a34_8_0_4_0 a34_8_0_4_1 a34_8_0_4_2 a34_8_0_4_3 a34_8_0_4_4 a34_8_0_4_5 a34_8_0_4_6 a34_8_0_4_7
private def a34_64_0_5 : T64 Nfa4SignedOp := T64.mk a34_8_0_5_0 a34_8_0_5_1 a34_8_0_5_2 a34_8_0_5_3 a34_8_0_5_4 a34_8_0_5_5 a34_8_0_5_6 a34_8_0_5_7
private def a34_64_0_6 : T64 Nfa4SignedOp := T64.mk a34_8_0_6_0 a34_8_0_6_1 a34_8_0_6_2 a34_8_0_6_3 a34_8_0_6_4 a34_8_0_6_5 a34_8_0_6_6 a34_8_0_6_7
private def a34_64_0_7 : T64 Nfa4SignedOp := T64.mk a34_8_0_7_0 a34_8_0_7_1 a34_8_0_7_2 a34_8_0_7_3 a34_8_0_0_3 a34_8_0_7_5 a34_8_0_7_6 a34_8_0_7_7
private def a34_64_1_0 : T64 Nfa4SignedOp := T64.mk a34_8_0_0_3 a34_8_1_0_1 a34_8_1_0_2 a34_8_1_0_3 a34_8_1_0_4 a34_8_1_0_5 a34_8_1_0_6 a34_8_1_0_7
private def a34_64_1_1 : T64 Nfa4SignedOp := T64.mk a34_8_1_1_0 a34_8_1_1_1 a34_8_1_1_2 a34_8_0_0_3 a34_8_1_1_4 a34_8_0_0_3 a34_8_1_1_6 a34_8_1_1_7
private def a34_64_1_2 : T64 Nfa4SignedOp := T64.mk a34_8_1_2_0 a34_8_1_2_1 a34_8_1_2_2 a34_8_0_0_3 a34_8_1_2_4 a34_8_0_0_3 a34_8_1_2_6 a34_8_1_2_7
private def a34_64_1_3 : T64 Nfa4SignedOp := T64.mk a34_8_1_3_0 a34_8_1_3_1 a34_8_1_3_2 a34_8_1_3_3 a34_8_1_3_4 a34_8_0_0_3 a34_8_1_3_6 a34_8_0_0_3
private def a34_64_1_4 : T64 Nfa4SignedOp := T64.mk a34_8_0_0_3 a34_8_0_0_3 a34_8_1_4_2 a34_8_1_4_3 a34_8_1_4_4 a34_8_0_0_3 a34_8_1_4_6 a34_8_1_1_0
private def a34_64_1_5 : T64 Nfa4SignedOp := T64.mk a34_8_1_5_0 a34_8_1_5_1 a34_8_0_0_3 a34_8_0_0_3 a34_8_1_5_4 a34_8_0_0_3 a34_8_0_0_3 a34_8_0_0_3
private def a34_64_1_6 : T64 Nfa4SignedOp := T64.mk a34_8_0_0_3 a34_8_1_6_1 a34_8_1_6_2 a34_8_0_0_3 a34_8_0_0_3 a34_8_0_0_3 a34_8_1_6_6 a34_8_1_6_7
private def a34_64_1_7 : T64 Nfa4SignedOp := T64.mk a34_8_1_6_1 a34_8_0_0_1 a34_8_1_7_2 a34_8_1_7_3 a34_8_1_7_4 a34_8_1_7_5 a34_8_1_7_6 a34_8_1_7_7
private def a34_64_2_0 : T64 Nfa4SignedOp := T64.mk a34_8_2_0_0 a34_8_2_0_1 a34_8_2_0_2 a34_8_0_0_3 a34_8_1_6_1 a34_8_0_0_3 a34_8_1_7_5 a34_8_0_0_3
private def a34_64_2_1 : T64 Nfa4SignedOp := T64.mk a34_8_0_0_3 a34_8_2_1_1 a34_8_1_5_0 a34_8_0_0_3 a34_8_1_1_0 a34_8_2_1_5 a34_8_2_1_6 a34_8_2_1_7
private def a34_64_2_2 : T64 Nfa4SignedOp := T64.mk a34_8_2_2_0 a34_8_2_2_1 a34_8_0_0_1 a34_8_2_2_3 a34_8_2_2_4 a34_8_2_1_5 a34_8_2_2_6 a34_8_0_0_1
private def a34_64_2_3 : T64 Nfa4SignedOp := T64.mk a34_8_1_2_0 a34_8_2_3_1 a34_8_2_2_4 a34_8_0_2_4 a34_8_2_3_4 a34_8_2_3_5 a34_8_2_3_6 a34_8_1_2_0
private def a34_64_2_4 : T64 Nfa4SignedOp := T64.mk a34_8_2_4_0 a34_8_2_4_1 a34_8_1_7_5 a34_8_2_4_3 a34_8_2_4_4 a34_8_0_0_7 a34_8_2_4_6 a34_8_1_1_0
private def a34_64_2_5 : T64 Nfa4SignedOp := T64.mk a34_8_2_5_0 a34_8_2_5_1 a34_8_2_5_2 a34_8_2_5_3 a34_8_2_5_4 a34_8_2_5_0 a34_8_2_4_3 a34_8_2_5_7
private def a34_64_2_6 : T64 Nfa4SignedOp := T64.mk a34_8_0_1_7 a34_8_2_6_1 a34_8_2_6_2 a34_8_2_6_3 a34_8_2_6_4 a34_d8 a34_8_0_1_7 a34_8_2_6_7
private def a34_64_2_7 : T64 Nfa4SignedOp := T64.mk a34_8_2_7_0 a34_8_2_7_1 a34_8_2_7_2 a34_8_2_2_1 a34_8_2_7_4 a34_8_2_7_5 a34_8_0_1_7 a34_8_2_7_7
private def a34_64_3_0 : T64 Nfa4SignedOp := T64.mk a34_8_3_0_0 a34_8_3_0_1 a34_8_3_0_2 a34_8_3_0_3 a34_8_3_0_4 a34_8_3_0_5 a34_8_3_0_5 a34_8_3_0_1
private def a34_64_3_1 : T64 Nfa4SignedOp := T64.mk a34_8_3_1_0 a34_8_3_0_5 a34_8_3_1_2 a34_d8 a34_8_2_6_7 a34_8_3_1_5 a34_8_3_1_6 a34_8_2_6_4
private def a34_64_3_2 : T64 Nfa4SignedOp := T64.mk a34_8_3_2_0 a34_8_3_2_1 a34_8_3_2_2 a34_8_3_2_0 a34_8_3_2_4 a34_d8 a34_d8 a34_d8
private def a34_d512 : T512 Nfa4SignedOp := T512.mk a34_d64 a34_d64 a34_d64 a34_d64 a34_d64 a34_d64 a34_d64 a34_d64
private def a34_512_0 : T512 Nfa4SignedOp := T512.mk a34_64_0_0 a34_64_0_1 a34_64_0_2 a34_64_0_3 a34_64_0_4 a34_64_0_5 a34_64_0_6 a34_64_0_7
private def a34_512_1 : T512 Nfa4SignedOp := T512.mk a34_64_1_0 a34_64_1_1 a34_64_1_2 a34_64_1_3 a34_64_1_4 a34_64_1_5 a34_64_1_6 a34_64_1_7
private def a34_512_2 : T512 Nfa4SignedOp := T512.mk a34_64_2_0 a34_64_2_1 a34_64_2_2 a34_64_2_3 a34_64_2_4 a34_64_2_5 a34_64_2_6 a34_64_2_7
private def a34_512_3 : T512 Nfa4SignedOp := T512.mk a34_64_3_0 a34_64_3_1 a34_64_3_2 a34_d64 a34_d64 a34_d64 a34_d64 a34_d64
private def a34_1024_0 : T1024 Nfa4SignedOp := T1024.mk a34_512_0 a34_512_1
private def a34_1024_1 : T1024 Nfa4SignedOp := T1024.mk a34_512_2 a34_512_3
private def a34Tbl : T2048 Nfa4SignedOp := T2048.mk a34_1024_0 a34_1024_1

def atlas34Signed (a : Nat) : Nfa4SignedOp :=
  match Nat.blt a 512 with
  | true => getT512Unchecked a34_512_0 a
  | false => getT2048 a34Tbl ⟨.id, .id⟩ a

def atlas34Nfa4OpNat (k : Nat) : Nfa4Op := signedOpAt atlas34Signed k
def atlas34NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_3 (fun l => atlas34Nfa4OpNat (encLetter l))
def atlas34NFA4 : PromiseSafeNFA 4 := atlas34NFA4Dec.toNFA

def atlas34Trie_0 : WordTrie := (.node 16784386 true (.node 2361759842958982514694 false (.node 446823400451 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 38819406812236231087422427207123389340302978214239155880751617569610008643832063148842422072996367105066462844041627289447544945700 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786431511 false (.node 1865917114381707028338836011739714860989448812048772010095807452233027401647386738557475562543923244762375635223750001477630905085949160489530492768273978990158893 false (.node 13713535935413343411340159025557156975854356299111992151155826631966875490078778079375651830374350822847669309390183252436155169125441780833196742965411400120413141492377414171353901431787516263244770262743976526966432580964718961993188418 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821497473590285 false (.node 179578955573908387334919766013757252858619846769417427772121267541835264687377109476879043708471833351307528022584993480801376046682490435569592376454381973598981582396395579237068903604559716884420407825021194870324702222696466020190940344816000668923752083630407776944952519245802631413922271901030118845971182295866245029461033327891625295704434713926274627681305603839263103074176107 true .nil (.node 10694464514 true .nil .nil)) .nil)) (.node 1473537 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713800866826 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 4132596738 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892820710411 true .nil .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 11462366948355 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481959619697747506118190507820822013851471820272033795512903228853781169228376004537880121855440103150265926577199361427012361096370434743951433172589610783757500943411 true .nil (.node 11265 true (.node 1823522621099922658192756981684234478055638931304935802544374724936700486492744029638123719905918154195364812009488191078229325067475599060496948992819647258728836235380821945900720661106330708001235034737711012748287984574076026923491110987146151632489763816745625523161606030813577514222867311697974786755904967869945035303013883192544350 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 5499921194240523626389288084923406917805071794937244530768263179135013695847079033220663513383667506875311863804687928793377168211757567771850843687315600903246413406841508431144814436320308 false (.node 1865917114381707028338836011739714860989448812048772010095807452233027401647386738557475562543923244762375635223750001477630905085949160489530492768273978989968429 false (.node 13713535935413343411340159025557156975854356299111992151155826631966875490078778079375651830374350822847669309390183252436155169125441780833196742965411400120413141492377414171353901431787516263244770262743976526966432580964718961993188418 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821497473215501 false (.node 179578955573908387334919766013757252858619846769417427772121267541835264687377109476879043708471833351307528022584993480801376046682490435569592376454381973598981582396395579237068903604559716884420407825021194870324702222696466020190940344816000668923752083630407776944952519245802631413922271901030118845971182295866245029461033327891625295704434713926274627681305603839263103074176107 true .nil (.node 8848403458 true .nil .nil)) .nil)) (.node 1211393 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713800299530 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3410985986 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892820143115 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 5950512420323772133217476685559057477638759498126271716405188146572023815145621772827109408982929822852362430762603327579170 false (.node 3312503293242572755953950453966239164842864889261150065488930415953575653483285855339161508648616620381044022144217480876439225602011836403068886616099129187574633187174197129434485548213316908670675429026755950364705315793320218098208175595514694266992710187331969195686141546367027980114585221443841796387542253972047529257260560129233554084847424007572712026397733753852509270661778710331945523320434692092744843276869654371818510868068121375232634783790076949612057693060852780166 false (.node 1252647201450173545452261307724627831418321958791782163931666097317432851179832891809285663115402616466633833014715748495720195772055909796328227153394150693706733940256647767289693937427887946367709037546397811022589517577010529549835096515916834023840353177935132832946935079817509967 false (.node 179578955573908387334919766013757252858619846769417427772121267541835264687377109476879043708471833351307528022584993480801376046682490435569592376454381973598981582396395579237068903604559716884420407825021194870324702222696466020190940344816000668923752083630407776944952519245802631413922271901030118845971182295866245029461033327891625295704434713926274627681305603839263103074176107 true .nil (.node 10744812546 true .nil .nil)) (.node 1477633 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713800883210 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2416535861596715942918 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786275863 false (.node 1865917114381707028338836011739714860989448812048772010095807452233027401647386738557475562543923244762375635223750001477630905085949160489530492768273978989952045 false (.node 13713535935413343411340159025557156975854356299111992151155826631966875490078778079375651830374350822847669309390183252436155169125441780833196742965411400120413141492377414171353901431787516263244770262743976526966432580964718961993188418 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821497473201165 false (.node 179578955573908387334919766013757252858619846769417427772121267541835264687377109476879043708471833351307528022584993480801376046682490435569592376454381973598981582396395579237068903604559716884420407825021194870324702222696466020190940344816000668923752083630407776944952519245802631413922271901030118845971182295866245029461033327891625295704434713926274627681305603839263103074176107 true .nil (.node 8764482562 true .nil .nil)) .nil)) (.node 1201153 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713800264714 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3335472130 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892820108299 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9193986487299 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525329732143994275284233945727385408117418914761793339700272005777628257312242715 false (.node 254430072718833557863207397564531121533681995590359262276184651921813919767123239898136 true .nil (.node 35933708628995 true .nil .nil)) (.node 11265 true (.node 1823522621099922658192756981684234478055638931304935802544374724936700486492744029638123719905918154195364812009488191078229325067475599060496948992819647258728836235380821945900720661106330708001235034737711012748287984574076026923491110987146151632489763816745625523161606030813577514222867311697974786755904967869945035303013883192544350 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 1649707844611 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 206212958211 false (.node 30682404779585435831378331945646359630084984187777041761968002792681156165532224439646308527357962074721309 true .nil (.node 23387382397652420065624275652087165629000633829575117117880296940902053111259389282778724988915095981953530326342002681084620849587847148745565769711598872423637008260395881257498202525908601909 true .nil (.node 343868026987270859284933503288026724025055226111873923362976135867824593131441185404819137784730294329946160825513930277049963352248839874758450788013628938292967199381998854286341534832505387081242073365818728077470741598980397658245479769279315558160945560538154951424497634703566703695 true .nil (.node 105432804646513717011703361978147703158810317072408747774337908379377822944136016490768522496051413026229247094110464114103204170632864713039386261994178945215231293984718392655252542191130314288197789901667247222367590487799537618538427988384570935272701196365822112387427811547615679594902326442925042225622044737098730268288098324823011559258889652859567589228831967034362280647535365227 true .nil .nil)))) (.node 6184288298753355439169048307225370165528050070409990027000128506511229972 false (.node 33557506 true .nil (.node 206212958211 false (.node 9766280237134760222380576736234021937403689035450447276850485369153227854318845114815779914406622007516408491461492870177 true .nil (.node 131993582112793319936377679773372352743849668036417788533057079121593414364702386226702585686307731198223806393715227038602052924414737372914518473379275705819006670633601910453014579678443452140130430610784082988091 true .nil (.node 40913127300327274140921432546119873984256225170243623414447099672272891687265993418445817105257442612391100583685283675879013203761211661003844552530076544405408694023458452763816343822750280059632598592202117818241170307584590837183918187291629014398739169190904057163089045817621073333172950487902186970831841659991 true .nil .nil))) (.node 103755140594457574927713984733059961276150304795321660623769823615169033123398678 false (.node 33557506 true .nil (.node 206212958211 false (.node 3226029064762256959594360366296747685214138019889084651014691175898577336963041801326142205360669502802992143497527809209370840571841573 true .nil (.node 925438994463889653827544989106437097592011320213549705466698379457329000167012854899163442849926903646703701065597510520370261874604931040774832189924689905459806639241284934083004933724876805152662571961268649276345791743295364066708545 true .nil .nil)) (.node 1740722404863583137398441972367909632511561993530888498916853156033331955949875148882968 false (.node 33557506 true .nil (.node 2636779534955779814301970070851919146406249189561156925446252715528943257437127865541531108165006799652604288503039483184163247762622913525351395736605455027244 true .nil (.node 29204475782435784830091340112701567225826930753032873327227711615920174780650633966721171457050 false (.node 33557506 true .nil (.node 489969798368694168223965759845211907207869547566268412470961123271009454805699381966158668368638379036 false (.node 33557506 true .nil (.node 19056809630868293225092481564892819127307 true (.node 4836884158379996202677255 true .nil (.node 132825053538853892 true .nil .nil)) .nil)) .nil)) .nil))) .nil))) .nil))) .nil))) (.node 3243297856883342412136277577535266307836351611917 false (.node 33557506 true .nil (.node 206212958211 false (.node 9766280237134760222380576736234021937403689035450447276850485369153227854318845114815779914406622007516408491461492870177 true .nil (.node 131993582112793319936377679773372352743849668036417788533057079121593414364702386226702585686307731198223806393715227038602052924414737372914518473379275705819006670633601910453014579678443452140130430610784082988091 true .nil (.node 40913127300327274140921432546119873984256225170243623414447099672272891687265993418445817105257442612391100583685283675879013203761211661003844552530076544405408694023458452763816343822750280059632598592202117818241170307584590837183918187291629014398739169190904057163089045817621073333172950487902186970831841659991 true .nil .nil))) (.node 103755140594457574927713984733059961276150304795321660623769823615169033123398678 false (.node 33557506 true .nil (.node 206212958211 false (.node 3226029064762256959594360366296747685214138019889084651014691175898577336963041801326142205360669502802992143497527809209370840571841573 true .nil (.node 925438994463889653827544989106437097592011320213549705466698379457329000167012854899163442849926903646703701065597510520370261874604931040774832189924689905459806639241284934083004933724876805152662571961268649276345791743295364066708545 true .nil .nil)) (.node 1740722404863583137398441972367909632511561993530888498916853156033331955949875148882968 false (.node 33557506 true .nil (.node 2636779534955779814301970070851919146406249189561156925446252715528943257437127865541531108165006799652604288503039483184163247762622913525351395736605455027244 true .nil (.node 29204475782435784830091340112701567225826930753032873327227711615920174780650633966721171457050 false (.node 33557506 true .nil (.node 489969798368694168223965759845211907207869547566268412470961123271009454805699381966158668368638379036 false (.node 33557506 true .nil (.node 19056809630868293225092481564892818850827 true (.node 1025 false (.node 1180879921479503852550 true .nil (.node 107234933860647810563161707934250537733641214513797315705088869565646975943062227578598552919752418440386106693742389582725679036682196461585383965018149853155713183255302739195419673327271148767195326483193710592380497052027334069350187026965050637532824758973690256597651928065131803576661970485104695829035785146976913666895670732388882770134376381210714887355375444927347446925908191281668643440429798693497324918832330234498114187356893442225232820768188514132350960773766420069059365541593476138913571951925498357212115850974499333122783823920216488888727317006925542664373216008863823364592107296990070996823590036592313124868120053899116186873236748566141789476834850962313558758162321595215904943448324195500352772583165733357658376268495961090611426530426272942202162632661483007037446568219832826359297119833173645143095677304981691254847257929114964589807 true .nil (.node 2515662124514709527702195808290063096967439572262665937403328293243075418402850185222977149111251593346898917075978502827098047590783852570675244258787915257429568578927810980766164022733718165507695179319337111042396615599183196266593132151341688361395384538122492036660848128733351159845777834832513204056588336644714874029556321602589490422004467169040675575284385049247643514532746716598437303001251093902778952329194170424380681711383522707540813535455037039324057476466650730051966564159209360418974682187424384626713764391395450023990720487388232479448251906721821840352089027432177514637474728064527504505009622121753794101034392648955586704956739170979289462560238678134521479704382321276899333309408571451959562155425846606469098919468881567058280473808541596039192613420496577796262368258445125913909200934618709625268955175341235661821120706307911739932109871896662415188756018422 true .nil .nil))) .nil) .nil)) .nil)) .nil))) .nil))) .nil))) .nil)) (.node 46831692022695204216054341161896418263946450974751519388617787329856420884 false (.node 1025 false (.node 120195336029977149923634312390859256589638306758235453507534113980304918327465833447232762482510935070968435245789405487963956131253377856680731069152744715636679603665348532287120295150689119412635208694567008298462972862069497371718793015132813471823787958997555957262408131773673498830943148121366445759095944292643672219390931059512789791689510324790650115649528916857386194825858646669053852161570361416188347107794368558992679845559363726039285542987505962891349819803077511809692776519958388559083865506595451532463536620690 true .nil (.node 2813450288202835226670554469990647867456108551550004928508652187144793360733824042677760079130869331432167576231993405279605283742865922291771309057400932264834217482600647061090192422769900579746094442159903387137237409230291418976412118838941243292140604684987425610079957870665764954067393784470335753486909576194122812616284513025612962636952190025906404458496585340402489492763158061832034278548336744600668431454184695983147237504281582673198230772881065143478921171426652164700503970729118101102735938458061356393426129347397587195775061305507984537 true .nil (.node 2476476464410128542998641440812934364613701305919838230622038377801907031163872012393353724179192304724433286334479365681640599558682504999301663649831202963195380357273733521717430490248386902754482960957791214336203450167242339213683542506183766912576604661917078869938246403186107639042865378407180023691307129265510984952568871708244742592914892619460058248758200091150696225381970081998240001626417757988031374516775293940990913974420262779032101656998614400543783614822548705465920253922167137647283754769427458510660019392812145878693310625891235968769649020880663810987226843960708433521846303972236752273119514888323055394390826849862934654883775510731187133010841280387112652221272952996598884186097454277 true .nil .nil))) (.node 97720679978143810683812058177970374819522438991057563863103324756723618415055163630613620953432233853350727697468058099342149874594072261671610977322900141478704640586592913784691508988068186424674013285048168661700156580292214384626386957975745813554216915555761273971249105357621055942793242274084017713819219815551816127679279167432914324373744822305693624436154627109080773118697285294909043576837876351211744310714095816445375233940472882105459972117136720626230989359908308502347515016 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821498068515853 false (.node 38638579021855865878015064704120968802077319691299368137713404673393573352950132982286296455999578766453149083324785717788323019211777256554801067622963384789156836540130574474279173533606464169811425426297758039933475815781509424407134977327981211865023203028919781545686483160272193109879522923688509917826172872966461057539728319953521756644026343094696842101861 false (.node 33557506 true .nil (.node 33670468160340089643965690196582733950460297115570668214610954202555088008432199232809496623461577831947296658463 true .nil .nil)) (.node 7363179522 true .nil .nil)) .nil)) .nil)) .nil)))) .nil) .nil)
def atlas34Trie_1 : WordTrie := (.node 79262014798973390169418237960 false (.node 2100005699620338426794794288136 false (.node 316020438983071315504139201227545787284229612718519775006789329938 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786167319 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839889146923 false (.node 86101057766178586197387390220577396677194853619388024102805668683641023274444681159324465933471626120999820426513175089558321436165402696712268491725346961007723800110243649040056452639440772428774369480673233304914496853755598886775271951497516332158739151808246878477789590411563359719921814610 true .nil (.node 17167711388675 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792058936299370231733713436025955619877156247821090476166319481008352130942214213444282119430328127455290379749205055215094580131952711050491334492435291568505216855976624585537660093279331435033502476341727448386087952471801800616497384519 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2848775170 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892819700747 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666179998317526611824879782823351148930556944 true .nil (.node 1266143805530607354599239872355363889550320475438618806140290198513793745846278069621342832955849366064991663402783441095087448712602609896440735992873 true .nil .nil)) .nil) (.node 11631282517834818295698229566342705021543682184963045566001975675128385933192750474120120149892644780002659037598783965161974566806846704678 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7922231452675 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525329732143994275284233945727385408117418914761793339700272005777628257311968283 false (.node 254430072718833557863207397564531121533681995590359262276184651921813919767123239898136 true .nil (.node 30193962476547 true .nil .nil)) (.node 11265 true (.node 1018766710508675825337120656978354838785369826210463753139969024968584676056200220625601561 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258125827582195686795255568528686427134618911713434803003542541544642558332736916823763795558078175889702593317640892817543794362311432547809435141488008963296832952019779109614579904763539629227421438520122132473197971221669289179880623176 true .nil .nil)) (.node 693224177506246241757751553327049059445307294056976593236031422390903231658311340778702351828701627518025552566415932149643088339975076665574897803280649991101746591901645031801462459153144909988139805452747656655740305479394697007860801 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475652543757681675 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 7171643278841324554819654429070005603861546233928431732299604368822370601726551176654988343411076378193809469612776159558547578140848066645733586779669721963051374287670522446298974579085638984607023597789551888541431235989559170924731645780744352859041492241960596070994132241686190737235058963865750574275119526980269457915272871609835513503754662103401158716403300419432083088760252370699441478961292630866807106953658852100621613281561127377490991262658356229220765939994159849620357722982116111409046287492191461065872 true .nil (.node 167838673020855467449562777962315058687984316788063056082833442869217104610447559537378258901593760211087635190654343492120523118424960432468813135124380338763303265161022274380121521973997234458621322014817969746026887583721473744450707744382080910789572527668481143443130992852665446503672502134588554906186532661569833621349759505459170077635169604087667221391691941246523558256922481686780648860221021022696183437295761608891727234046907993533958011607512849360050419595946747629857295277444681840318076002990832652680760163825148830819901518999 true .nil .nil)) .nil)) (.node 7171643278841324554819654429070005603861546233928431732299604368822370601726551176654988343411076378193809469612776159558547578140848066645733586779669721963051374287670522446298974579085638984607023597789551888541431235989559170924731645780744352859041492241960596070994132241686190737235058963865750574275119526980269457915272871609835513503754662103401158716403300419432083088760252370699441478961292630866807106953658852100621613281561127377490991262658356229220765939994159849620357722982116111409046287492191461065872 true .nil (.node 167838673020855467449562777962315058687984316788063056082833442869217104610447559537378258901593760211087635190654343492120523118424960432468813135124380338763303265161022274380121521973997234458621322014817969746026887583721473744450707744382080910789572527668481143443130992852665446503672502134588554906186532661569833621349759505459170077635169604087667221391691941246523558256922481686780648860221021022696183437295761608891727234046907993533958011607512849360050419595946747629857295277444681840318076002990832652680760163825148830819901518999 true .nil (.node 15357762965092091172635973874169742681201867016735208810391672858398223453451854592950562850424617360218716664523271284285667104917780399612052835061977866055817869521261845505524450808584606697434449588191501474476513181180583323753627407452344759881205747595740764761742798621030125384373750868356969932039246966657676276569876371555784968457405379638825164230936927982329350125386972322745005664018638924025888499049298197733566877803326108371902376016994304138292045913729422559736915833143710768416928059417957041669990017638249426662087531527880837193279604011467404059080681306932150338724 true .nil .nil)))) .nil)) (.node 619082206687450926952887303 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113695230118613358670749902091322381 false (.node 316020438983071315504139201227545787284229612718519775006789418002 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786304535 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839889331243 false (.node 817578427000326610852477674608201127916196786900176687181590346157106069431953071383774257848021751739103229891909076565237024669091520404109929656564551736407360508405563516396263971109667818369680619394370983609630468353038484544 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821498068827149 false (.node 648247786182744582702488391795013583721712441161982819909935536300933433154288618272541369482339428873798036051141928141049737571088136777107313348541063266698798704510463316159068138674798908373186963644889566951700549392142592419314175455786643635401257122228041421664795996260249202598160490067673647609511952743098877917932450605177344471916265067789837374459155057767 true .nil (.node 8940710914 true .nil .nil)) .nil)) (.node 20604792833027 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258125827582195686795255568528686427134618911713434803003542541544642558332736916823763795558078175889702593317640892817543794362311432547809435141488008963296832952019779109614579904763539629227421438520122132473197971221669289179880623176 true .nil .nil)) .nil) .nil)) (.node 3461327874 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892820173835 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9503341603843 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525329732143994275284233945727385408117418914761793339700272005777628257312279579 false (.node 254430072718833557863207397564531121533681995590359262276184651921813919767123239898136 true .nil (.node 36655531656195 true .nil .nil)) (.node 11265 true (.node 1018766710508675825337120656978354838785369826210463753139969024968584676056200220625601561 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258125827582195686795255568528686427134618911713434803003542541544642558332736916823763795558078175889702593317640892817543794362311432547809435141488008963296832952019779109614579904763539629227421438520122132473197971221669289179880623176 true .nil .nil)) (.node 693224177506246241757751553327049059445307294056976593236031422390903231658311340778702351828701627518025552566415932149643088339975076665574897803280649991101746591901645031801462459153144909988139805452747656655740305479394697007860801 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685728713687262545671674515583018238503554066 true .nil .nil)) (.node 51349379043299481859190977181913954817256264961666651430759856344141634891278148796506848057924547068101513617675151788844295035865018396936171049388261208183762072344938330656464708853210659285621750216414832856803939091251904361014039230850067942260111578869308829619322150615437508006831362437078499159577766729366898811923350241284153022960516470485738384195897396984264963320284875278643950178137677974054708488043636 true .nil .nil)) .nil) (.node 423097437818548638133362929343222345655574981561016108302425442225779320273372798701674923591127787670621844688392695591060641919083448884042715691284282921551362101689647996837898013255198417702270838074676339197553544364065905944827734437168052835884698244866764847200832679128790628005303446082722922451802971259492441479615225024450701244433946362544284887413962358368305929820836248459278059770661737200753 true .nil (.node 9902761392307823424102280374169524526433286277478006289788202194504723148817940906134853784130417007111666618253473538778297592272361396557496698793995954160131380376787834996078349920725316975943052101320607796634664403482615053280412126077041217909512294810248909288403277162976515484564977290235626644250584173651915544489217454874715662772181467913947314767989298640320045294360303660205241402268988313662083005320247434414674424952 true .nil (.node 166395968630056415530675397005045462818031063199400401153047814121583820262106498897822346851137409390050572969652008991665842017687523071494798697649406469772758495210369145287756210815188001415172215225023559648277959032527592037231434189038869474405250941070611888029572948272401969431142759842109475277497808448955289538881736196610303784392244193549803731696349507928620880396551532678901949137803070930958073057390506744405531947945690234 false (.node 157164307486702530388638134445436824929724792705445064881060841729843410312578714581314971378439542270710864795783015215888411625423834051524726745992234 true .nil (.node 19056809630868293225092475652544044848139 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) .nil)) (.node 571193026655308265996686399416989313069020976414224589825883641412725969084491081680441479982690170847849301084705121899795082936899705631896864225681177919165161031640548356680380215078307408054497735286349787078688519220165473614163768545082529432198202377425556049243901981092500766302748554296439066201150725745686667530676744796151334918187614522170140980981298672692856559800026218979655579628127376287241023866160654726312367396528685636627497270238703855314674120512838366264429375551870681696692594297985158601161248503861063662548371223088280 true .nil .nil))))) (.node 164359282528833701818372804576265 false (.node 274104037196214972690998247183436105429482275853 false (.node 296207882958229358815458372035338633426296973106334438731076025575786901246888078791246315823062723857437 true .nil (.node 1590117378 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713798720522 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560305972244 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) (.node 85382600081904644 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil (.node 277454426885692989043735339246061291118320091886405550467682951897008695186107116808328690714365279901906992115077602534977808448268887854067073059414216077035146069153641829654368720476932713752772784246185806269499 true .nil .nil)))) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 965542808472360414665608676518926476151245365734290053013031475541245445184054412382237032614166701422178753572057572864035851080128931578909093710889 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533911100643282035888151556135267396735456721955463671501057461728876280266321477887618483885181983 true .nil (.node 431379302119504508518895035466456064773487409004880020670113080472955948352027145754286134537749995200095028151093196575240843014529754685640649412940999941830380880873462229131669858973463321268991294639833845635830935045436059682104691736063132934463872214143034993474526980301371723955197171368897171005870726941971620557413803637516908679894122262849053902757390106758247 true .nil .nil)) .nil) (.node 3538855788267521966883271553948663162873176407905335226532882579795809203817256792903240076253166210131888688268641648323071585779647535391270837020760220060522731568605988808316753006214336745555212016387918907981837568791416896238927779325591575407116636087743020556396000409683908958305453659589109098480231151296766996620177751938119205204899012490604585159780 true .nil .nil)) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) (.node 595754420491065494303040530837761737683449212150113109180431381927902416877785481331968553682342625458927227036475533104582153422608054257893933023591029968372185621847344838919434715418742096960591343668601568448482364 true .nil (.node 9507432071606727855919706058346395673376206504393511462052929296622294650866457734019854440421907300981702909596788964956168044888738024533887302984069085068380827362208007507129416849557255541006340836046658563378381099341971228148797279298 true .nil .nil)))))) (.node 1379627640946696728146735480206762945221853372829736352201314348579264728372453591077898266852590453569390901476290354611225635 false (.node 33557506 true .nil (.node 102554495818614309074790488268730679628592369468047279391941738462323397674007925295297911662545947 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475652543757865995 true (.node 4836884158379996202677255 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) (.node 17379974157842457464107904007907374297023358718470242677330296517117591466548324117020093471263771 true .nil (.node 13584759204891652 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 10548735180316962997217867709168649 true .nil .nil))) .nil)
def atlas34Trie_2 : WordTrie := (.node 79262014798973390169418237960 false (.node 10548735180316962997217867709168649 false (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976480926179768098466774004748 true (.node 4836884158379996202677255 true (.node 187117892657617687225301777201042897265861456823310 false (.node 316020438983071315504139201227545787284229612718519775006789512210 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786454039 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839889536043 false (.node 817578427000326610852477674608201127916196786900176687181590346157106069431953071383774257848021751739103229891909076565237024669091520404109929656564551736407360508405563516396263971109667818369680619394370983609630468353038484544 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821498069212173 false (.node 648247786182744582702488391795013583721712441161982819909935536300933433154288618272541369482339428873798036051141928141049737571088136777107313348541063266698798704510463316159068138674798908373186963644889566951700549392142592419314175455786643635401257122228041421664795996260249202598160490067673647609511952743098877917932450605177344471916265067789837374459155057767 true .nil (.node 10879077378 true .nil .nil)) .nil)) (.node 25141553751043 true (.node 17213426691 true .nil .nil) .nil)) (.node 4216507394 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892820771851 true .nil .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 11806056627203 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481959619697747506118190507820822013851471820272033795512903228853781169228392300825690797744130250715773201602487773174161688586375523867546268222987717477406968122419 true .nil (.node 11265 true (.node 1018766710508675825337120656978354838785369826210463753139969024968584676056200220625601561 false (.node 4836884158379996219444231 true .nil (.node 693224177506246241757751553327049059445307294056976593236031422390903231658311340778702351828701627518025552566415932149643088339975076665574897803280649991101746591901645031801462459153144909988139805452747656655740305479394697007860801 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685728713687262545671674515583018238503554066 true .nil .nil)) .nil) (.node 164359282528833701818372804576265 false (.node 274104037196214972690998247183436105429482337293 false (.node 296207882958229358815458372035338633426296973106334438731076025575786901246888078791246315823062723857437 true .nil (.node 1959310338 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713798925322 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560306359316 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) (.node 103824435322606596 true .nil .nil))) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true .nil .nil) .nil) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil (.node 277454426885692989043735339246061291118320091886405550467682951897008695186107116808328690714365279901906992115077602534977808448268887854067073059414216077035146069153641829654368720476932713752772784246185806269499 true .nil .nil)))) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 965542808472360414665608676518926476151245365734290053013031475541245445184054412382237032614166701422178753572057572864035851080128931578909093710889 true (.node 4836884158379996202677255 true .nil .nil) (.node 595754420491065494303040530837761737683449212150113109180431381927902416877785481331968553682342625458927227036475533104582153422608054257893933023591029968372185621847344838919434715418742096960591343668601568448482364 true .nil (.node 9507432071606727855919706058346395673376206504393511462052929296622294650866457734019854440421907300981702909596788964956168044888738024533887302984069085068380827362208007507129416849557255541006340836046658563378381099341971228148797279298 true .nil .nil)))))) (.node 23146310931733175494611060846292586592783201956307102353402162845777783567910452859562729498594678210600717782473049214096865711098917 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475652543757896715 true (.node 4836884158379996202677255 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) (.node 17379974157842457464107904007907374297023358718470242677330296517117591466548324117020093471263771 true .nil (.node 16682152549024772 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil)) (.node 20007376797135240750336646642246237604637937219397851837743463890342810424789735412621179399748111912699077197867168977975911511696409596029407000910052654671076653683208104421798896632257869411504104464477419496440930198692854630519976142815126397090944761833261659652867015144574641088081010810372014684299370094104731982473163771018297166829026400 true .nil (.node 467476361520738709484788504366246536461817728077243957559099088800104300294259405306829248158456293426344136248741940229053532142231499991562286617151436771485654759543646628305133633661052427878208932122459834673162955945519473101782677944550320604947305888566129214351711725200784310674681724853013674859082746382243822676539328887176352432231885526730351817506025382098023 true .nil .nil))) .nil) (.node 165580286961300046691193997165582936865096283591693180913489439371246967929785313448005617388642771799822262434455603003836002805815504022267528047793318128361309963980270295942449388703109606512656133062677705353776993050195724392867421279921536343510792600035943920408619226363650490945880000407831611375576101215588046440724929488452701 true .nil (.node 3874309244826486760081037098153077614034065241252257540077736313402407911902737937403222552069461197061057927369360457219167008076990926673647062117963155984802957543396838151497505932276773425399278259149409002553177389854133326143183978302986554000209328754941557896026554486921552123697279267568166143016339743520975198656789290663212687701599806108469431383140 true .nil (.node 65144562125766524053740461848807512901852786335940304081379809725219846242669681404445186546109532101529533473370431037855740260411172569813145801737080485178879085612496488603065696759946186847556420378721933321107605032165209950487443190251953237771972395977168222219932363306510157705592539664634850282053706753022438512432792438823762668034411199353986059306392355942 false (.node 157164307486702530388638134445436824929724445121142814353743114086715085490698662980297732947098677591647078028847298253838778997972073105756678019615786 true .nil (.node 19056809630868293225092475652544044241931 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) .nil)) (.node 222874369514517394072240795878545132028344368714204787150215945037667177347307270841403635849472735132909128539377711652246977575273552347945825111155897954600326207269236020767086350496047524859838889785153102511050128712905877308226521594053321405384646321371125511003044913181130065742060909161442565161071012206321138060217393688356242678022542792881696025639693603931910313997190946105506448424053048446757365390496760795855915512781420314579958767897860306416586918276893828 true .nil .nil))))) (.node 164795037547805162388377036827657 false (.node 3192964376390609304368266061958099118515270685876912393232 true .nil (.node 3144734168067 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194381396970030510489943829669665861472992710406147206548501 true .nil (.node 11265 true (.node 187117892657617687225301777201042897265861456823310 false (.node 66919930956107171067138243941268580427119628 false (.node 50175339982685896233496229825153042741732323469720203563875744540008862697052454531647025877118326547449452640632983663368823166189177894 true .nil (.node 2416535861596716362758 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786884119 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839890177067 false (.node 13716689866724711620819962082079505694493663392330234719009972460992538461770873980468999619155956101625310534194215229895519654070676961588159577592989302424881351239389954716299662236324656677036899602593151176151230047740090910467165250 true .nil (.node 37927227960323 true .nil .nil)) (.node 6356243458 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809929527246732998384299341559470002408492720352161317456562312748669493013710540639262 true .nil .nil)) .nil) .nil)) (.node 17889492448259 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092475652543757681675 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307509189921274305049115421065528661925505203753938220845385106992751890937243225940401991780175801220862638755323623004119697128983685963205053482 true .nil (.node 183319465614985956486029126659393947670907735694204030821542039402208786125945406092971176950958617965566937379304346489758689789833728309141599005183018 true .nil .nil))) (.node 123222819584489878446937243037432852342045536825591375683473168749458687998424795235182300679449932981892773938335684312050961443 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2883579579739956898296679911618250038062832334535373753142124442859004653027898706144378889556370741597416377503365830468371450843770152530274943392676263378645790148301854308959496663480776840660228199864835297280229806127224944770381480295080852789448593151845398787075292301039182891702733798919630782957833096577403670305156123532935288465193161490715660583684267841676409851498867010679844108433111690848201476413272063292534805529571420662998050618394371761995406680384695349083100981648709306089138521623950310852998797305449845275182584484567264385666203 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560307616788 true .nil .nil)) (.node 198756480129917322010574089574851455116299 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true (.node 4836884158379996202677255 true (.node 45683079262113693170346077202151942831021896717 true (.node 4836884158379996202677255 true (.node 187117892657617687225301777201042897265861456823310 false (.node 316020438983071315504139201227545787284229612718519775006789649426 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786638359 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839889806379 false (.node 817578427000326610852477674608201127916196786900176687181590346157106069431953071383774257848021751739103229891909076565237024669091520404109929656564551736407360508405563516396263971109667818369680619394370983609630468353038484544 false (.node 33557506 true .nil (.node 378307309121522316082849692418611655059438327773904397395308247786746718147273710614332145036417119396924541229242479590229660812278805782726135928709318985853999803588361216374533092715186329028182672976747785628012658631921074791643928114670041242036609476384981623486820973362166511328133532156002485668277470515665400398600209740469414795895961549156833311750467432061788832979449128296538856478996286357474765704308 true .nil .nil)) (.node 30365811514371 true .nil .nil)) (.node 5055638530 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620627840764567137183495378162439922526890092357620573416327010189802175146323249928866845 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 14315072707587 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481959619697747506118190507820822013851471820272033795512903228853781169228627578480957430887094256192784484780089217773630104223323998089446699263110382866971150519347 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685728713687262545671674515583018238503554066 true .nil .nil)) .nil) (.node 15013210032901432570686044662511179934427682700394574420466349209915972494251030 false (.node 296207882958229358815458372035338633426296973106334438731076025575786901246888078791246315823062723857437 true .nil (.node 2345323522 true .nil .nil)) .nil)) .nil) .nil) .nil) .nil) .nil))) .nil)
def atlas34Trie_3 : WordTrie := (.node 79262014798973390169418237960 false (.node 198756480129917322010574089574851455116299 false (.node 1025 false (.node 4836884158380047780022279 false (.node 187117892657617697609677674989172192665356361415694 false (.node 143378668057010575946585048799488398093509267428516164314583546346893438880193192644536174846322591925277 false (.node 18836286007348973483093929363938914971603760967291798291472 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713799193610 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560306834452 true (.node 4836884158379996202677255 true .nil .nil) (.node 125223029489927172 true .nil .nil))) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true .nil .nil) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil (.node 277454426885692989043735339246061291118320091886405550467682951897008695186107116808328690714365279901906992115077602534977808448268887854067073059414216077035146069153641829654368720476932713752772784246185806269499 true .nil .nil)))) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 965542808472360414665608676518926476151245365734290053013031475541245445184054412382237032614166701422178753572057572864035851080128931578909093710889 true .nil .nil)))) .nil) .nil) .nil)) .nil)) (.node 19056809630868293225092475652543758013451 true (.node 4836884158379996202677255 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) (.node 17379974157842457464107904007907374297023358718470242677330296517117591466548324117020093471263771 true .nil (.node 27240901190028292 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 164795037547805162388377036872713 false (.node 3192964376390609304368266061958099118515270685876912393232 true .nil (.node 4107159280643 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194381396970030510489943829669665861472992710406147206548501 true .nil (.node 11265 true (.node 187117892657617687225301777201042897265861456823310 false (.node 66919930956107171067138243941268580427119628 false (.node 50175339982685896233496229825153042741732323469720203563875744540008862697052454531647025877118326547449452640632983663368823166189177894 true .nil (.node 2416535861596717038598 false (.node 1046870816987674351922722968064944954890977826463667214180405910749823033550680500385039385 true .nil (.node 31465616833539 true .nil .nil)) .nil)) (.node 19056809630868293225092475652543757681675 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307509189921274305049115421065528661925505203753938220845385106992751890937243225940401991780175801220862638755323623004119697128983685963205053482 true .nil (.node 183319465614985956486029126659393947670907735694204030821542039402208786125945406092971176950958617965566937379304346489758689789833728309141599005183018 true .nil .nil))) (.node 123222819584489878446937243037432852342045536825591375683473168749458687998424795235182300679449932981892773938335684312050961443 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 467510822388793696772501462823659949470606731852082210680107962941734384887287699762769145185508267226280209766082274187000676027814781788466238126186140987008998595789981979339288188889303038952977251697858880101018245604827123197489886847278056292465532491171866508362 true .nil (.node 10859583915153800547600628220938168354167199783267851439693353904251453894941030994848600183245160796705211557424836527722412788143059535166054336156405037551797829003782654917208558992625325196928990014114824982157024063008737482885668105605400132943855107674208229860479167196023976898653598801 true .nil .nil))) (.node 3814100872252963276221784299329044515249704557828323298157006603074172058357375227512629733789066032678752430793945308585461715180431912251501684885988079114962300110114798309285712097745572306656427993795712152432097375438176640292080118338246503074984524871 true .nil (.node 88877955846028055035419440563448431729236010720075741140293556491617875860180591630907669200364405908666665801787543558627079082248880599602781787094292508625983255695378835064420482055296796341218874981750115446680470235638326143898058319503759606891916771061690690010384954789213262 true .nil (.node 1495997319872975420929296296126073638138084180257823749234225253896681767112818797850763049764001921770989576614518508726586898796903837124768673236595114111109749932034579154219091737093583323148815168642557354063331574923837793032097679588719322219707190191610722109553958753137545497805904 false (.node 9367722719115169667520411875572015340907824581421211098641378354663557300706351502192113856133918256098296585192696704607618504537507023602844712 false (.node 33557506 true .nil (.node 139716131842842967511227152241102737089297048747118202891462331624330374959491985970521112387585413739889507403809442554553050221771449535166836848002507717341627478959758917070394979295809989365465177448192068494810466252383564487616890979177334740985527176055386647710060319528896921969411153 true .nil .nil)) (.node 19056809630868293225092475652544043830283 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 131048758481559674822937430615096875016901821786486212006331017099299337268966673637591229321342146152340736019358796984258697943132402715153735392301657547583898980377181882389924769551354310326082108014925372692254173325144151247085345378588569872267057676822666042336052982852160815998368852229816542482395049273392675989764563320331548770129526691182124032003045989299606562484913337850557254939583870848324164496572595141049906778027278939316782999580447655664621551621102768283800358428975507306261784445797125311510388064737740356561812155590042725913166201250345467450908756724352138156414164118555730872791117183215362024397411011487480375439240016239228981725251796763813605965160995138411659716022526552281011251936926168770405075696412322515051151549086316716086038965847337549784263675795365326515460083755056303227226854175435879959014787871849012830487075960862390288133093016690955914506186293376786319377597755640340760196328853130617204127123021494202829754173797237705494573624614392949522250429824348688167560179318548937629150426842224250149 true .nil (.node 3068310194857519179101016153564344301523434871243539767929657340138138603287311159369343471594253822379691437099026320694608747241573219004021300837470921749591739109572275876694450757220663987351140899005473367684851009880661774869719502820647715144041439395452583071764206047879425940163008428601249374932448403502528908202330548111735853418576247672946173043425388979973562611148800947071939045936014354676334634343288224626478851416097871043836800838688522777435831322653567414616851953618886052215709888623598431702004278021208403481655894688372585781807517784816006991338457077632225611347968427407518137384032543963264993018479467602115235332821336535100838829682414393156237794855351330161118387342715330777456373635883421217702223947332406459970265378774876345532956826499189290884279491998195889142459390193885277057524191061137021855732926754126166770567300814269750470598209408234522986516700061875809142795095709334498684675555775024128993022625185410361489842245848002408530243555487861486369060287633835756700419240945476478718074706423258001335585335051149079640172148012 true .nil .nil))) (.node 1044381680902634882883247638826530940361842772164542886095448969332743280999957991681688601 false (.node 33557506 true .nil (.node 8327730407884297818614670767849846904831948801703345947948833204765938219993828890950746082519615515463918888795938644084516180859294506023337653160244686445094792780861790005588232236850857100812505331527714043546346798681233196712547002981742307006450127128087678415182847948160406607 false (.node 52091675690926702124929249379021189171756995046592422646558710506022135940126667564114895706295533270685128827823063348105367431817600769957821077790013853048783359385539947173663493331042535326558431977568808676040651525342078043698904053344032594346185826751747898439036476440643697384288813749610389098788838125057685615864651159829302963334764525712840857356447046838688476114686078856338100718703 true .nil (.node 9947644930 true .nil .nil)) .nil)) .nil)) .nil)) (.node 5218516137338725782997213396561961806526121657580108914241123445221843533752393212473624018102807173781660612254447568079303012785044978261435754682264432340741869664374623139907905189676435734102858198488067133080730578607432629700776228259795322778882271442981020420081608710809662467566715548701891842786836916090937459086851678242453987298469074569542738106952166311253435196896994274286472531054 true .nil (.node 707256437514306576702322762833159073672500347937029572675426622676506600590931178316822549908299487290203814115147207321935259990217827124980164257169764671037652409128346392162916515718106056041537719612500624303399973684395386343258636951376573520809070384704687918038302862565627567228980147740813723758652668416561540834644859841362504374916851585410635799762001519922901503842284460230479242565553678211554916323909768579207178217430543965982324996378527866305100654279873289349 false (.node 2896870078811131503881579295634833495784297496061946441062550355370712640905418385679341264279392469033202553679251543079398806874656857263269937869542961031505591542350738911700236517139222331174862435460264568749465615565346955441894163196939801479258735972770248796994737929315110512706366136065834403499176577975838284975460582125857728063605872383867641411159590026173959082408051667373165 true .nil (.node 9209232386 true .nil .nil)) .nil)))))) (.node 2765466554666085988143601245590900630539 false (.node 53581943051434081603726911262026328159409374219551375120723348498 true .nil (.node 3385344640003 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604039573376370930012784226230278722057145947533505678547125013527 true .nil (.node 11265 true (.node 45683079262113693170346077202151942831021896717 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 45683079262113695230118613358670749902091322381 false (.node 316020438983071315504139201227545787284229612718519775006790501394 false (.node 1046870816987674351922722968064944954890977826463667214180405910749823033550680569121297433 true .nil (.node 31499993353219 true .nil .nil)) (.node 368612307235798563907685728713687262545671674515583018238503554066 true .nil .nil)) (.node 30682404779585435831378331945646359630084984187777041761968002792681156165532224439646308527357962074721309 true .nil .nil)) .nil) (.node 358851400398949661260730195538823570725472163280682168236737728089532714263136625286790734941210 true .nil .nil)) (.node 164359282528833701818372804576265 false (.node 274104037196214972690998247183436105429483230221 false (.node 17655365643395743299451969387253441418784676379342939778034450148092919662409310268834013689938971 false (.node 33557506 true .nil (.node 118237283592999019071268834842253931410062516215413666199900712785763690639819626224678633697217052683136958680009760 true .nil .nil)) (.node 6389804034 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092475652543758965771 true (.node 4836884158379996202677255 true (.node 1174558048723030635113047230496985903712056956310558214743165554369297714403249000086080727721885955790996510 false (.node 33557506 true .nil (.node 118237283592999019071268834842253931410062516215413666199900712785763690639819626224678633697217052683136958680009760 true .nil .nil)) .nil) (.node 1035927185883668509966606140608034986080131454376592795689719707794045893344183213533168665 false (.node 33557506 true .nil (.node 118237283592999019071268834842253931410062516215413666199900712785763690639819626224678633697217052683136958680009760 true .nil .nil)) (.node 107343903592158212 true .nil .nil))) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 3562940029372284557353741517814869788821349895181 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true (.node 4836884158379996202677255 true (.node 45683079262113693170346077202151942831021896717 true (.node 4836884158379996202677255 true (.node 187117892657617687225301777201042897265861456823310 false (.node 316020438983071315504139201227545787284229612718519775006789798930 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786843159 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839890117675 false (.node 13716689866724711620819962082079505694493663392330234719009972460992538461770873980468999619155956101625310534194215229895519654070676961588159577592989302424881351239389954716299662236324656677036899602593151176151230047740090910467165250 true .nil (.node 36827380694019 true .nil .nil)) (.node 6163246082 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809929527246732998384299341559470002408492720352161317456562312748669493013710540639262 true .nil .nil)) .nil) .nil)) (.node 17408288291843 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685728713687262545671674515583018238503554066 true .nil .nil)) .nil) (.node 15013210032901432570686044662511179934427682700394574420466349209915972494357526 false (.node 296207882958229358815458372035338633426296973106334438731076025575786901246888078791246315823062723857437 true .nil (.node 2974643202 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713799564298 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560307522580 true .nil .nil)) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 4836884158379996202677255 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true .nil (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil .nil)) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil)) .nil)
def atlas34Trie_4 : WordTrie := (.node 79262014798973390169418237960 false (.node 3562940029372284557353741517814869788821349895181 false (.node 1025 false (.node 4836884158380047780022279 false (.node 3139317302581666179998317526611824879782823351148930556944 false (.node 7412503404402201907731048486715244023510021429152217059058498416614453211708438 false (.node 143378668057010575946585048799488398093509267428516164314583546346893438880193192644536174846322591925277 false (.node 67794261565138627679686582057007975856230838982133315625738460572750477006465003527109651014918572401592259638614922221816444799594392305453068069119886799302906182744524893958465689055284128846910903305144766788196863037 true .nil (.node 19056809630868293225092475652543758269451 true (.node 4836884158379996202677255 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) (.node 17379974157842457464107904007907374297023358718470242677330296517117591466548324117020093471263771 true .nil (.node 50047007713371140 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 164795037547805162388377036989449 false (.node 3192964376390609304368266061958099118515270685876912393232 true .nil (.node 6684978775043 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194381396970030510489943829669665861472992710406147206548501 true .nil (.node 11265 true (.node 187117892657617687225301777201042897265861456823310 false (.node 12451839294998279406438082099235391147196199857829617819221717851638640728423214134601319415639619084082322405899447686228902282325677835819616181122121951731911072171471865758354482 true .nil (.node 19056809630868293225092475652543757681675 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 157164307509189921274305049115421065528661925505203753938220845385106992751890937243225940401991780175801220862638755323623004119697128983685963205053482 true .nil (.node 183319465614985956486029126659393947670907735694204030821542039402208786125945406092971176950958617965566937379304346489758689789833728309141599005183018 true .nil .nil))) (.node 123222819584489878446937243037432852342045536825591375683473168749458687998424795235182300679449932981892773938335684312050961443 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 2765466554666085988143601245590900689931 false (.node 53581943051434081603726911262026328159409374219551375120723348498 true .nil (.node 4828931955715 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604039573376370930012784226230278722057145947533505678547125013527 true .nil (.node 11265 true (.node 45683079262113693170346077202151942831021896717 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533698336296446785720553643502887047645852055763641763178004157101231223059439003418348387485879327 true .nil (.node 30682404779585435831378331945646359630084984187777041761968002792681156165532224439646308527357962074721309 true .nil .nil)) .nil) (.node 358851400398949661260730195538823570725472163280682168236737728089532714263136625286790734941210 true .nil .nil)) (.node 164359282528833701818372804576265 false (.node 274104037196214972690998247183436105429484221453 false (.node 17655365643395743299451969387253441418784676379342939778034450148092919662409310268834013689938971 false (.node 33557506 true .nil (.node 118237283592999019071268834842253931410062516215413666199900712785763690639819626224678633697217052683136958680009760 true .nil .nil)) (.node 11332189186 true .nil .nil)) (.node 19056809630868293225092475652543759957003 true (.node 4836884158379996202677255 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) (.node 17379974157842457464107904007907374297023358718470242677330296517117591466548324117020093471263771 true .nil .nil)) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 641229347072320023790666069173935739735759991221471449125476966272256985773654780491200389330493287361061793308337935229726108407595026702858897527121361522835150502999532769332468786 true .nil (.node 15172802406717742296110142273855392030243419542172735742237787489091294067418930410680939180876245824640373458673709929315733565259481334583936245795111332956592317333231451666674661167206902082942842953544761 true .nil (.node 50149403185690897943839943671622875885321437184893606953033132368127409341421289631175270910516358794564122743547675984213799554901103018157359015336582100077100735626457029835136130373798245150065552019274012659372168094621759410640229553194495182755682036771572231857416630930547225365888627754466539070305872817340249621599418455788860999143596134930385556481047241983091408376813376399836623527010391097092654574572112457469787633754571694261528634510462 true .nil (.node 1168765046280921254179540654162576231163913272867679264553600676536679758881795457893807156881426582491395732776832846521260540823390648023973720170368381250446871638106864667739901734392993041948335205085633522621837692569075588098464996373048733788335039294554951815651631987714479906462713957635238656585486920530976968453543380521679634172601935571936432585130736230603304291429382081274325841305966900937292620522145405503736289762590803506726288472749760603343028007913769677957 true .nil .nil))))) (.node 5314343649207488074560594802681742673034350128233917525047810055760813037554504932811616675821650926009776613750913747350744974982980472338140512348349098367904921747233839 true .nil (.node 122650097597203183554539278470630788684450146836252625207685267104730466596184682479134979226417462318341305609994272370607791121555946182808283566906789746175950150887191014398304288970611475100726 true .nil (.node 2067524946430673491256048956188725677218420418268770655598847417334990300597608294335091863254736435906040351120335914166802918578233819342520145434002248993050714438933567120296650885506266353520573678648 false (.node 274104037196214972690998247183436105429490975757 false (.node 717787161221192657502004279868634390961930459153801400350361818390393997744576138697243395942028196578999563454496106331397109213051746028509519587647455254766071805352562111034442439176943749848345784590916353578471229434414703409209894083467207052872255025181723703944112381848676496903437719912557767119946796073317731699100341060092579369311057476861239237195469784420781410400502281939461424875683397548900239723460709036873195982535757188565453612344478360876468036741652576470627387132554479132471669298008221225412901282872351804122417122712800871665751253608498822821434574131740098298435387393327905468620705857708797810836371254169641818080221777730810878746770191629893441471573975541849876902424289310437275162611719301812079171863940802038916465899867409871164027673309766111109244446375191263678886523365525786200292048908910412035298401305142792239768825258999734001706113406034208365157564591983741158976910595020387753175797879368835568086994129350611280600444311005963336631734257353431838442343925931077352764650754998745189550325032927047145133918126548995747890108011400367216510007928903257258013543378184854899801376695815863118479499279081889894362200080359434239298730923310632863699350146661452983246770162361857041765873129079337571697880907918739290266736531519612049693231031072114508584621497462404784632895271414052214754378084078324527275113630056685464690902714142278323974473353628758662337769587514064235150855632564288927629588660175297128052212228635368343179437342490401053946672508059635900390955016350908479363742259568198207382249451411535789623009343596201973747686036695571784756823159713753691454774867224892128442191309 true .nil (.node 17659537493075276326956647164023303825258509786616730839870932172974571366824901788969988052223003 false (.node 33557506 true .nil (.node 16745106196933008329492585078244096176894487891847988315096663009255523968308435735002965318100591674830947570484589637771257833444630268370940678823733072897769796934812570589325047523538261177881655 false (.node 7025603627526847871493532785536922846486542747328515286837113309852237248016060422229133219023236045922018254027615221525109384603982084630367852194218713419874874846281017042991964720907059222166428904701768519537183558641317983346400415648950214233884077417627717789396046487255952334819160057973973249698242641183948237914 true .nil (.node 5668172802 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 19056809630868293225092475652544043535371 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 5342204486222910522015367363781223315571500332498562476922125325749197880015245738949445691077199978904542787970470857457186681719728725541648840311572535200039023014907215183576539102750437443383376681979540597194449133618509089486691026032372104853536200679028669212895426146305950591839059423644217187304717521440356691960329393844177561901491562074862443737016640807296655287106629506011922026564079531453132980838146660850411339351079254090267302627784212888877722527882765708927480812819126158312727895209263852989858503087954843833627344720889469464064693693373651787433056384551827004197218212237023833983763855719329602266447618624521683444131814706426546663017780156351339568553442918452417 true .nil (.node 124531299480379133451557602970655084799576633359361481958543254910708281168067017861511116395238272836068406779002261283310760408159020873520930222333521610154418188584825466485798442604189191812545736990504766648284580020870668697270638785322534459289242345954386211945671591420390372953180310050239485748075197893196454798932255894629799019775086501768548472256325495952884004057751904617442198250000767940594014593409406865141060625556390994759592650697906770647099302158126908412092631299843113343357274694958798922466596509822242623661962763799272073183456916984072433875878644143887323847896116188290742727922836509073182254432279373340110466824896154644305475119794039757692668577444861929418263081967869584246428415176 true .nil (.node 206891266457694705581549362699039863761222640244434169855087199275749242217721947096779006526642653594811432997056813636382263313792436937797784349837133837345335073758345257268639236680696817907222484603137164085304316145391637949593544079994931303538597148577925646624529858808056878577328286694891011365628561628224186821278708454304939285486518954579680161184113086692555775575311276880025389513477362537968951357522676264719607764952819568601708058205656132257175951427612569935529291052659103923623621206961298340234099786838452119411761713261689273750720689392648672768025857174887303374076285965131855413510080276146797103919690924870312410340742341873066357544919764465116101207430292017944045660653674213515976407988493725303794334505524952988394428748183746415221799240972939548473305616684704177467718303028296230700121101793520623016217540378149627561816560679734335283696088798549951332420644373759331641936463954630852887119710810057135083124998116076868731573735054360283308631327133676509809282286630688258413469788334356207314240670010463846762874788970874104062886204100784066607276287858919345460 true .nil .nil)))) (.node 1044381680902634882883247638826530940361842772164542886095448969332743280999957991681688601 false (.node 33557506 true .nil (.node 16745106196933008329492585078244096176894487891847988315096663009255523968308435735002965318100591674830947570484589637771257833444630268370940678823733072897769796934812570589325047523538260884542519 false (.node 101430621891459015376862550898927567982757749282007464736654919321395744402841034673668950586650670916320312788944154355967311621896124513682109365147660977288152352056646391117193973344129781010606110150215479782600576214027664448609314102397764467915275932096064015110712921227604427674437655501482417501644000343 true .nil (.node 6910065666 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) .nil)) (.node 7179728062389627113704354912087948028847557848437061896082808931370395270126545714747488428240268670879290523094141275267100051583951651508579371432552367566381178748710515572652035233831668816906292195432736278067959869083699269407119145498535237397377219550263633979087459549010774172408136202136392277191298134 true .nil (.node 969524678454490975848965171917933300131292415627754367628895842656910199234872065839616138372572742936718497281888034348767616105252100193399516958527595991035238205888680539507442972390789586223953912094723097563450071764853406956509261494704056006247669334685342845915931451742665297035698950267528414818710655989514167160065628913769086265610445625786879396299060024710463478502476869010678893 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839890166827 false (.node 13716689866724711620819962082079505694493663392330234719009972460992538461770873980468999619155956101625310534194215229895519654070676961588159577592989302424881351239389954716299662236324656677036899602593151176151230047740090910467165250 true .nil (.node 37789755442179 true .nil .nil)) (.node 6322678786 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809929527246732998384299341559470002408492720352161317456562312748669493013710540639262 true .nil .nil)) .nil) .nil)) (.node 1709051955532958987046236700654425625130232058995789885734310980470030123721028970611245463297155964012527853989310676422356863986307099840910177425446265535526381856877005150868051083751490543123979672964039733759822900772948667266040465334131950043613773194940807463544029925787773481982793815238757513822375582901023186163297385540463166496169572173132625543037224073087606500996536150540134668493849909933694214972750300581971275762445490130106935198859017362547887533873663757445 true .nil .nil))))))) (.node 46486032709202857544820462493282435924404411405 false (.node 53646223711755311556408425203235481331500333959762102581932852242 false (.node 33557506 true .nil (.node 206212958211 false (.node 641229347072320023790666069173935739735759991221471449125476966272256985773654780491200389330493287361061793308337935229726108407595026702858897527121361522835150502999532769332468786 true .nil (.node 15172802406717742296110142273855392030243419542172735742237787489091294067418930410680939180876245824640373458673709929315733565259481334583936245795111332956592317333231451666674661167206902082942842953544761 true .nil .nil)) .nil)) (.node 3763419245571 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604103854036692159965465740171487875229236907273716406008334517271 false (.node 33557506 true .nil (.node 206212958211 false (.node 641229347072320023790666069173935739735759991221471449125476966272256985773654780491200389330493287361061793308337935229726108407595026702858897527121361522835150502999532769332468786 true .nil (.node 15172802406717742296110142273855392030243419542172735742237787489091294067418930410680939180876245824640373458673709929315733565259481334583936245795111332956592317333231451666674661167206902082942842953544761 true .nil .nil)) .nil)) (.node 11265 true (.node 766434888325602046876783191250143764002034917453216783 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976480926179768098466774004748 true (.node 4836884158379996202677255 true (.node 19705814087964809139837856346518592623093513138119770979826202465764624063752762406938356186881461238751701481032736 true .nil .nil) (.node 164359282528833701818372804576265 false (.node 274104037196214972690998247183436105429484225549 false (.node 296207882958229358815458372035338633426296973106334438731076025575786901246888078791246315823062723857437 true .nil (.node 11357361154 true .nil .nil)) (.node 19056809630868293225092475652543759961099 true (.node 4836884158379996202677255 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) (.node 17379974157842457464107904007907374297023358718470242677330296517117591466548324117020093471263771 true .nil .nil)) .nil)) .nil)) (.node 9766280237134760222380576736234021937403689035450447276850485369153227854318845114815779914406622007516408491461492870177 true .nil .nil)) .nil) (.node 109227876066828538364205500410451186050317345856481069598713581632673489607020215653310283988351584083189435422 true .nil .nil)) (.node 164795037547805162388377037941769 false (.node 190315507435238915942207936165219492823795717112846 false (.node 33557506 true .nil (.node 33280836646800578736549277804635767441938982479255449931227929131313031589916568725589835819429433561304850097063334476866608172068 true .nil .nil)) (.node 26241384240131 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 67438692172154606723992417507483546137986859919586030607 true (.node 4836884158379996202677255 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true (.node 4836884158379996202677255 true (.node 45683079262113693170346077202151942831021896717 true (.node 4836884158379996202677255 true (.node 187117892657617687225301777201042897265861456823310 false (.node 316020438983071315504139201227545787284229612718519775006790509586 false (.node 1046870816987674351922722968064944954890977826463667214180405910749823033550680878451239961 true .nil (.node 31671867565059 true .nil .nil)) (.node 368612307235798563907685728713687262545671674515583018238503554066 true .nil .nil)) .nil) (.node 164359282528833701818372804576265 false (.node 274104037196214972690998247183436105429483238413 false (.node 296207882958229358815458372035338633426296973106334438731076025575786901246888078791246315823062723857437 true .nil (.node 6423368706 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092475652543758973963 true .nil .nil)) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil)) .nil)
def atlas34Trie_5 : WordTrie := (.node 79262014798973390169418237960 false (.node 67438692172154606723992417507483546137986859919586030607 false (.node 1025 false (.node 4836884158380047780022279 false (.node 52669004477949971370086283613505918003076193466308214543662353426 false (.node 124361170716391092281615870368094779475136707703293513961649869913441194213429825659928 false (.node 7412503404402201907731048486715244023510021429152217059058498416614453211708438 false (.node 780627720518577790783603203803444110800024612610288164205918205573170730598634149000596950113444665012930745692158219117154157306156169506831400 false (.node 4836884158379996202677255 true (.node 19705814087964809139908777804249719855532381360324798249320473029413451522849619576228194962427268607671998833757216 true .nil .nil) (.node 17379974157842457464107904007907374297023358718470242677330296517117591466548324117020093471263771 true .nil (.node 107907025419791364 true .nil .nil))) (.node 164795037547805162388377037382665 false (.node 3192964376390609304368266061958099118515270685876912393232 true .nil (.node 14864971187203 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 5428637822263828194381396970030510489943829669665861472992710406147206548501 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 2765466554666085988143601245590900933643 false (.node 53581943051434081603726911262026328159409374219551375120723348498 true .nil (.node 9950144072707 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 91077429329889854604039573376370930012784226230278722057145947533505678547125013527 true .nil (.node 11265 true (.node 45683079262113693170346077202151942831021896717 true (.node 1025 false (.node 1180879921479503852550 true (.node 1204953696166502049776118630340314873317926258641936977115613488558785668722836446171495807719742313590688798 true .nil .nil) (.node 358851400398949661260730195538823570725472163280682168236737728089532714263136625286790734941210 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 46486032709202857544820462493282435924404548621 false (.node 900034282796440601129160333854525569162548706915064103631245159291685908 true .nil (.node 6753715033091 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346901644845606056293247171263456929124101957108503111266345525996158979097 true .nil (.node 11265 true (.node 766434888325602046876783191250143764002034917453216783 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 11153095522976976480926179768098466774004748 true (.node 4836884158379996202677255 true .nil .nil) (.node 9766280237134760222380576736234021937403689035450447276850485369153227854318845114815779914406622007516408491461492870177 true .nil .nil)) .nil) (.node 109227876066828538364205500410451186050317345856481069598713581632673489607020215653310283988351584083189435422 true .nil .nil)) (.node 1034435216174441001265371156617290733827416126433865101928191802941504784726669604406955033 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil (.node 234228011554994096360222015727719126708502305548938694477544289687457523636634022900924901493485953196349615488015233875640504321139446689333782470884659381814555208079360875648415397783905985948726 true .nil (.node 5558768340402215885199289762274620890424453585872239031574722815620526829686042766242366364642668406346129852396129635037292882661434074886708470631654230275813597027926638634364284872120520697316699253656249717218946855997 true .nil .nil))))) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 177342205755678998190461321743625272231943694155282976111875014364958519481673924413145809239700050338383922206 false (.node 274104037196214972690998247183436105429490779149 false (.node 1025 false (.node 50119008902871891100555933070862316058225162240486036907574990349573388478559332489513864014383142121264818789982997144964889386275668173597085649906198227570511157977869364211979343478854428780222139055706563453141568175173615083743262629001216387773027994165908191090526552519440924600015249337643475585546478379252547465007452190798184478475356007521 true .nil (.node 1189961607889885260880762129468051418125014720477470237753581755272850088259292933235332060332409329021661248059136815679296953567655709885990008164618721611454910048293659121556171889296489709792345107811657875382986367134253855056275699055370273652872737565587200064853452596328814980208831141287499051325180277266066437518747553362866772404333454749879007034490229287708275816 true .nil (.node 177070425281471689189157566178245799932160160250474814504279401758425271299980629338111542509412799351044309284766609849274144144024602074131016636600964216770884000522342828097756800884353195471665796878232866734229012705194333372568781567526063289777528198302161030070149800824789900398813591065033907722399381341511980795336121308363811953997877750302180760484028525576451620524721258150268760234335631661681734834187925957410762487184576698852812089081149002802607292353332226427234756428572095511244027670237640385888192631399580139186451054221365639890303848706503681235024292140687014124300358426507218855713893230212131223408479408 true .nil (.node 4919062076456939119219938629832024216025158515143079054304018938957546465790743475523069472994376106769990268571749341206287762004478618825792088980863221925215991343092330072294681197593744554041448199857370699664135587314905511475525085754422899029759304768571053082655145861008163174200301036868059142319805962003736059031375589297529444896295621745326389207909308412475151746916961708653160216658629607558001653792933513635801135881274198679768139585850422122684843732807033878730828717852715654985052934049442258729818927056918666962433895851327904171008105191681183520505720298687116837443343461931900770310487236076503974188480103505502532062074549078690248674261222381425907164509195185203330193805832473716320931868407425685714180796946649394165414571103280730839977429445090325739587869856149192964134538751272108844470966940292926580626822564987579909687291584120839917631875760298850834903058389183986334046077724629835622622909248391058325849427930050648547350447037059405608499252046650938005151664618974770822195928108318 true .nil (.node 2183731102511442802845880862368740707244042700289948158595580377582271064985729947047549285110186061578563585055755156791812971126337268226964821168591865951797178866870080057880147767280239463877364161622153822768172076959614278497928112562845504462655012501750366835849619829606977840055749367773844562580177345324772109999828892154080627636892332426175371486199389435262110275691824600315942970570070545791710027749140771221281176340659279606988220756009523438281014602216831033914578585055611436914550375469119749599189208023154413317202254848366909764161438432805330560156627777204912219715211601490194829310322542582228039154286833253347395573633704017574894404066778919042770827047224569010469645732669745259080886060227249495479007102575322918040610618509774863151367743413973842868980965020555028115994259980196133774652365393951842223006992694317377053805146200517043290051567876456872717524124668836818963703342295572114508321091254078316764960563178454944796103312389088767982089357116294468549070804626632205724681440911198046526178458584913340909234995025004575036289119647506241809197296107515077078905031341759803895537884617940618267865945290552470219253167612668015488503205184462914864308412841803515740758016219607576531365555579763891216207201511963264028381751507777604054568527944544172415919417203832142427243477397456945027651256162201458054266592494218187896954116836872746336755460448193947286930746301078101057821161343709158106515 true .nil (.node 10750662789166718611322594775158190857625613271760551831892372613724866442280148601524633932179702072130698074287664812247565311194113184274454245401486821704262114884180631887126302371533337654702732231039073087582551293930712729683591747907752085196573425087959240744363012305049844033812921359096231310639048219263196140764391028820389934198440464321717861742657306576894968789073751084214526702437643337223637236612172466575468976949984812883662710383582912379264940573797492264978763683228375340708772567117144230159534373408399378201791370015571481214343295207441137486901322958794431157578395045525013968427132407189117301024238844933467373382879579463840254913874981253360839406132474788148160950121049754121362625225314868324880345402891385843751420172692194377275670977932086776241779502937066009376088825303368163272619204794225188780789704560381488983481554382641080619062915271417537544554229482220358367333045518969451564308824368476524992295857252748053972997899105012825843040072597298515238646392907861527526305120442246847728745866444914531290795562204148704076214803698044889904167691029279366360401834870282019557506132317097719402362763393545881228732905478863844755755143782069008275282125454528910718696641629084562598203156236054138093052360305986413960035980141106330678554867884493328552174284842605032819305414728303709395737271622439050924593314318666823176701546979690839500376237253384964228359600966395761244592072911751541455588756 true .nil .nil)))))) (.node 17659537493075276326956647164023303825258509786616730839870932172974571366824901788969988052223003 false (.node 33557506 true .nil (.node 206212958211 false (.node 6522330941048500605330630730039575306144222330839757503410926418024881490552126025321525325617099305260327303756704800 true .nil (.node 153603333827107312344364201270632132494142225146827928645806756267942296596149071984374148873499731981739063067221683048984450170280625519473703 true .nil .nil)) (.node 2006916294118171313045364033972187873748558587763945353902039182338421822096836521196931399313305654535197 false (.node 820989305563440432179803441728476092580536863102661842001408002654576335767806571125173725847484862849758584186687899882894076003275181340316573541770877497718608923150671047645539995999924485782687699920345419442966703544529984576 true (.node 17213426691 true .nil .nil) (.node 3981558786 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true .nil .nil) .nil)) .nil) .nil)) .nil))) .nil)) (.node 19056809630868293225092475652544043338763 true (.node 1025 false (.node 1180879921479503852550 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 237682422061641271398015617185368388082195264213411921288542808208648261202848471739885653092055080113862711038222712712744625126654444873563094516931661614990588464163130138471353758978886647906185110033652609746216539106338523704928227985301022659982953159445497749486730952753814675374432163117817328664272006771329139248351825246949204020950188147184768169312090584125983977496230253019223941697748460916573619507111222808822958355646142035745333281912632685899186670207927478624432191965460790715803913115303439883172943061154988510388062459813511578529611338196429127466564235221071394160230691582389529496201720990354481380109080314707521294470809991981577300296534077048439049767958894814474001286012639921591115695005451020802531182154766729709292973563397970104124772709429516390140042425375924039054427977631286794046707102764093380666709904777430147280540102861869976213244291100075398770837524531979378053041684041591453304176880473385350609090110218137527274236339456272852599605929619737790709482503768304948222396390181032618012095101410210892372418821286027385172240843274784246513816949741680101343817275138547790819829608285434324710986781594426935546229931903169174144840719959596338452350195255051474155685673249341910747086812104784671178355338551526528844161388031761847643788839464616047597119246966532962346267393614941556 true .nil (.node 176438198673195201697503301968331697254770794621375976618957185726509972489935279608361026233973916449646813128742445640289386055270910396721212525097451508253353067629592413313228635970434968603683906192393535358459184168025889593023689179158528689009676843348476251126293702863852735901451117554392679027580119505109771544418987415840327992744616324547247394562640810903640510362714309158857905431599564171392491106237108732129418670522869638621280200867688071901156790798138711086525249513501020101924167957062030199062012565483030226328587544175341265536600392525937555707610064960713422100200689659759224037241623756262617188739469296788158781984984121272717104832781685702142037200289009618392510877814393953710448222901917664157380489355899984670519790901746448969111737541305078191752108281268254886941691770415038041293094408830189424835888372885871055844146329105194490256760968516271293987075198379384340788282993819562449492299879445673045611196851516125277946204061012971277844999523388480699278772404104552885099273124607736868573281135209853259739000910034877228326962160227815845214396628296845759735781608488224550726249765444539817908686013370790990255344275573515920394527473411873963368408164031116204931446956645545313204971589247003887894222410256453796176520726082596101407123359644025863264787254893030873450579943190921188994753658360789298382061047973044265680966411839844429647692602035476181797905716241305660551828628190109815670374256444332326266918352701542293297438368880635799016714484503826313697473745579760167269435534001830853178125678171821465133040633144187191858527910953276757182759054218450411442996713340538439632216631080901174916768774570993488976794863181320230941272005500644814705791582230448821446143640017783706827394795448026042631982574 true .nil .nil))) (.node 1044381680902634882883247638826530940361842772164542886095448969332743280999957991681688601 false (.node 33557506 true .nil (.node 2006916294118171313045364033972187873748558587763945353902039182338421822096836521196931399313305486953501 false (.node 11891810255323935482099475899656273191088864859556423207914039105378677738322579480955464237663262613342518689029611519417075340886121618048400145377538814394095369987778209321209963005389556207855620781583939689911422013 true .nil (.node 4845861890 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 595754420491065494303040530837761737683449212150113109180431381927902416877785481331968553682342625458927227036475533104582153422608054257893933023591029968372185621847344838919434715418742096960591343668601568448482364 true .nil (.node 79031527550786632727848326123816113082052776727905587126261834408496296462680552546500282361376073789552588333731059501605619253318120713844592891008481334037959618590316010419835557694433947976463624663081907310296990729646804718774317148361045071875007417112514331280232542101895046629984193185932371 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839889579051 false (.node 817578427000326610852477674608201127916196786900176687181590346157106069431953071383774257848021751739103229891909076565237024669091520404109929656564551736407360508405563516396263971109667818369680619394370983609630468353038484544 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821498069281805 false (.node 648247786182744582702488391795013583721712441161982819909935536300933433154288618272541369482339428873798036051141928141049737571088136777107313348541063266698798704510463316159068138674798908373186963644889566951700549392142592419314175455786643635401257122228041421664795996260249202598160490067673647609511952743098877917932450605177344471916265067789837374459155057767 true .nil (.node 11239885826 true .nil .nil)) .nil)) (.node 25966430811139 true (.node 17213426691 true .nil .nil) .nil)) (.node 4350768130 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892820870155 true .nil .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 8122126191252337868526861004827183338614332043612237274866051625272428286218140713346361524925278147785218929949078145247347260794089365266155353014998932405306763400711962055056177002110890621560343996729819023440194366525 true .nil (.node 189660896047925315241702491717398959252261908602194270444119109726832295938046675703828418304943424478417942562777568258138554787578734172209279999198957968528515148760769789563681149772058166739000772735941598678915632423688257718225803198301484100 true .nil .nil)))))))) (.node 780841572793253306726094438832124298464381810262664207 false (.node 901113101912293300961850508408834553062725574176420080724666039119381524 false (.node 33557506 true .nil (.node 206212958211 false (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil (.node 234228011554994096360222015727719126708502305548938694477544289687457523636634022900924901493485953196349615488015233875640504321139446689333782470884659381814555208079360875648415397783905985948726 true .nil .nil))) .nil)) (.node 4897668213763 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902723664721908993079861438011238108002133975764467243438946875986674713 false (.node 33557506 true .nil (.node 206212958211 false (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil (.node 234228011554994096360222015727719126708502305548938694477544289687457523636634022900924901493485953196349615488015233875640504321139446689333782470884659381814555208079360875648415397783905985948726 true .nil .nil))) .nil)) (.node 11265 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617697609677674989172192665356361415694 true (.node 4836884158379996202677255 true (.node 45683079262113693170346077202151942831021896717 true (.node 4836884158379996202677255 true .nil .nil) .nil) (.node 1034435216174441001265371156630146238181488048638200798666921103761682408676931947089366041 true .nil .nil)) (.node 3226029064762256959594360366296747685214138019889084651014691175898577336963041801326142205360669502802992143497527809209370840571841573 true .nil .nil)) .nil) (.node 33059013259075307016947771806149265775561329444813398611978699699981682946681596615816734431837125166476894353378959419247650 true .nil (.node 678023136977015159544342567320830396914548370381376166505181121395115048527809276429371700132142478359004221706505940937885874117183981257400779725546980535309824400921730953351224322601848322427132872448639427120187 true .nil .nil))) (.node 2765466554666085988143601245590902334475 false (.node 3193732681955938434822971300007482061350904358598671860752 false (.node 33557506 true .nil (.node 9367722720546405187190040744511141602995619322966273852415994848489614011051764657446655769617450625071581374840846167318269222169586015238360104 true .nil .nil)) (.node 38442783458307 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 322088722351012555487692366229606544608973550986517048675440766727276720030741 false (.node 15590144061948414189917543288262169747642027099175546553657714415611648152210746068566313861786453894745790048992056214048810024977778405716152572297158095024097210175847638680388916404161738827331678750906305673136451420681887671673905623525846174151721832245228924136915839179002283439507309563989192080621377767008319538287569109878815919232598032726888113370803809963228955418157929696125622960802863626139477810000109939452975592456592199192001257596030 false (.node 15788586577783715123037623615385697513857831714989171065601074193538123893856745354781051356466609392582905173515734501857665927303535584636477093669783281725243413677661756910964558286102927150750451896876802381203568161028437341006064564803111081869683783 false (.node 6971861764002157749721541415596529452543293825719416091805464674337307591093086644974267840715576271952091830102885018253035124820288590915760095550961905480885229552864914245896763467341911189265979663299623108971454721746046339880859871736417060617369185425828960543251956419128088686472018758322335662246658809038412711002 false (.node 33557506 true .nil (.node 1037720416986078872551991326369711307398872330512954042689547625965271913843236386335210789824721901905053249141270928321744797709501583535744151183038477962106947608878869103772863975758995863957333577025408441357479234429527385414751373685101897967052716939134462727783001814658468884302280013361957478738643183488997112175123816274050314364618765676419429614427841741678169511499235147974743459603927001897733274019101129200623866249679862709103984260221198370057436622044390609502539067198151619456070864551991835172977882228954820219834845801290671982614132990112237786864675523900115890657705093569205310767822594394193795813458168179970539715640448646347428866466509531507212018726649573498875939755862706140167015624 true .nil .nil)) (.node 1713153 true (.node 17213426691 true .nil .nil) .nil)) (.node 4778734594 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525213925911351047109243340595585152165383130172339232068099794550953654395866139 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 74903027354197155338604328433929895992661627497714229487300573251076867926874344338501651945630882274833829274924197303487497212721876835264426202933705314740701742712664805236385356770592006331008936441112315983571816360109949787916949596821768000138826724189139849295502541847658907678861565921689437703023866420050449567319993528726759693831633771484217418761665525616462187223624977349188255457334575953276371663101246653871862545482769442148426407272049546102779445189923185793926785589232025436725005810776853270517887499470358321624481824914186249167226837223987537891230932313972183250059136154843385868493517599666529838387772068881073206253431157619906282849750807353862331003592021806546990806158902161269596724910412210427955493788086709591796427744519670195987394799259698723252701754201931087583507205638333552197828337321459220607610328883852569030227429583416929602181523171460689231761207269734808317638621921306890269146461215340892992332652935573907322140418200239062243536323928957651699504327854269616382475849879414956327029237310241681189559515864591857124811970727581316859727045279015546315666917575677349671914685363527418744043664066733494783203247116014764718897144519563907821395012529552940440949759496406780798937280950313598510297780451631426539140693829532594338689501453389772948566908447638269960062012987658612346667757707319145089581823400784626894877988628477816016546039289699490297861461617594671365809089215254414785355919000455812029299908677019 true .nil .nil)) .nil)) .nil)
def atlas34Trie_6 : WordTrie := (.node 68748838915 false (.node 576601524159907845 false (.node 3526112750053252173603440428040 false (.node 66919930956107171067138243941268580427121676 false (.node 1025 false (.node 778520845552436148146372017475242836340433531661141231513383282640083066574697096404331018727267226872576397184098454701601115593938345594662197139394680537678943134406427338074913219091767263533252724636340966227687610012128153630205067481445941472773321914660562582750380671575266141773343935866113680700662062058801219299432013929833110681001637553154017668272834455564998334980258791147652295810932127120817391327057516916161207612562840908801481327628737543948201801530139003237554867432734082324031054038254748396383545898621213342390592392814253889916249264665692629104015643376250603718758297395165096117066761414920267770799162938719855114171597546043475383909442235195970141093719971237371606862450071939563776172742749386 false (.node 32878772968276190346531923673246439096902346081366441487194252574439112861191298244983422348630655145367542511019830658942075490267085800045825830212735028444310907890779968443329824981875713745377855562511098419259466557764864793680993421540712453880068446082345421740970622741819586933029226785652867132465989366434992450651022697495215248602208 true .nil (.node 6842938370 true (.node 17213426691 true .nil .nil) .nil)) (.node 139811771115787541872706404803273096188316891062043975075888737677898171891789315842337926292058849440210376860991240749855137320576327477031137047247816990302923928892741934059065994361798017874092475265578183189131233474038330373414284580652068379161600613651852305391360496973381304924265951346118398711342749108708369199614840526168108816681344504323952157239114629102056834696918667257583157443672277949474709246892820359391056082493598300369980746851255298310920338289066118324691819142407292176747034215980526148033268267129597214081584160933102617667275489074782735348041877928893694476248039010241695730731762466854671077079584634397266662986272856523367248611349243471639554640304108630655355148008602930621910166515517516766610118756668423315666849394951512670323607800167692540864189013055951513401527066811957799246822827244825433031493980326175422214734097237014696239368097727949613837602313933439265243358957536133853527123870980348832201617305244960910239099708789048690392338 true .nil .nil)) (.node 2416535861596715875334 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786179607 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839889163307 false (.node 817578427000326610852477674608201127916196786900176687181590346157106069431953071383774257848021751739103229891909076565237024669091520404109929656564551736407360508405563516396263971109667818369680619394370983609630468353038484544 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821498068542477 false (.node 38638579021855865878015064704120968802077319691299368137713404673393573352950132982286296455999578766453149083324785717788323019211777256554801067622963384789156836540130574474279173533606464169811425426297758039933475815781509424407134977327981211865023203028919781545686483160272193109879522923688509917826172872966461057539728319953521756644026343094696842101861 false (.node 33557506 true .nil (.node 33670468160340089643965690196582733950460297115570668214610954202555088008432199232809496623461577831947464479775 true .nil .nil)) (.node 7472266242 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 17511392685059 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792058936299370231733713436025955619877156247821090476166319481008352130942214213444282119430328127455290379749205055215094580131952711050491334492435291568505216855976624585537660093279331435033502476341727448386087952471801800616497384519 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 2915900418 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892819735563 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666179998317526611824879782823351148930556944 true .nil (.node 1266143805530607354599239872355363889550320475438618806140290198513793745846278069621342832955849366064991663402783441095087448712602609896440735992873 true .nil .nil)) .nil) (.node 11631282517834818295698229566342705021543682184963045566001975675128385933192750474120120149892644780002659037598783965161974566806846704678 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8128440230915 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525329732143994275284233945727385408117418914761793339700272005777628257311994907 false (.node 254430072718833557863207397564531121533681995590359262276184651921813919767123239898136 true .nil (.node 30640781722627 true .nil .nil)) (.node 11265 true (.node 1018766710508675825337120656978354838785369826210463753139969024968584676056200220625601561 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258125827582195686795255568528686427134618911713434803003542541544642558332736916823763795558078175889702593317640892817543794362311432547809435141488008963296832952019779109614579904763539629227421438520122132473197971221669289179880623176 true .nil .nil)) (.node 693224177506246241757751553327049059445307294056976593236031422390903231658311340778702351828701627518025552566415932149643088339975076665574897803280649991101746591901645031801462459153144909988139805452747656655740305479394697007860801 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 19056809630868293225092475652544042894347 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 67703388249882910177363975 false (.node 921452984096274452313280333220237559307236843939647406635594183844692270345137712345157835500305933523234217115735638376178275644661532944023962748620830766930566623605557673979418009870285370171643664997809600093862874505363379904034917908158057545344391212128424281703499 false (.node 524837799632310434526220498584754328502653170906458920319827357378750468817617175976259058815750658903061467369948723327951978738717857423081930991693842656609712076695774028849 false (.node 12190420150302825896238743165032285733629305036514179543617595618847102856055723752447576643981334512684879380872296893122903047496546163997966370612114629183757253869306711383690384124348084229995125810160177401355414548821093116462516356847873874000072710750208219574843006721925427228191162913318653222241696266377093382289634983658691262444481009830210721463480661574232468427158083625637600078672982477044605668319186151429274232300811646208088382899720422242606546165854602515998804413949175271898795202879975020894226226164660661503127221167026920200353759706786827423 true .nil (.node 7061099522 true (.node 17213426691 true .nil .nil) .nil)) (.node 19779915764739 true (.node 17213426691 true .nil .nil) .nil)) (.node 92394935085226047798925946952152661790186320353760126361192329133478718501843526537916313628044700640300291212028112747469867711362173828865889233367293838970983979900388990145332839393811465511702659247640653771890785970008836738232236172251860643355644365635456379258409682830915054525410323695730747818603969750090249722034628496124675223927117676199993890803307446260301785410854617853218457184508376631856272816971408663666471810624555570498503633303587967 false (.node 4440998327773207945067212661163252899837375952552969420600815423416780478290901775092260067492410345905118107733293197979325378333214038041045335227225528093255379988347741630288210437840299420196029518634435245589920202494498892858273742071603351067474063470885769944139 true .nil (.node 28234895172611 true .nil .nil)) .nil)) .nil)) (.node 933492066284018760074144017930060447244580829347201273230110197174257095880823437854677332647708096909786678319772037914266816466866367607090609344137354984542690410173289116479213866414131239236163358624569381486649254965310507132859602634341137287332535710652148683685500863334945331536938434446764132413998920496403179310783847288080177354359638788966552903985721668745860119897202756417762586305880873573321225550652619136821790721833134812437628 false (.node 941073094474298663320399738275152296653856737315009299850527894111759894720121941255393705157435500179702351898892790189842338997336362876682108263360457523181641917089328581748280423051293322488692515902339769903022247488740490733245304664030340165 false (.node 6973430287329341550169237248234856928160537948864924138244414372936622766763071356167817543574235688407928959373328094200058429131274834073714334909581943485588597233936314344939428019168967852708891873892873133104157933364710923093383917715169314776302468925933176233384543251429697988461131988090326279748315824199714212954 true .nil (.node 35074463429635 true .nil .nil)) (.node 5911505922 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965712800258536886219195860675170911537998966001811052728306596617905307559922716 true .nil .nil)) .nil) .nil)) (.node 46550501737746926861727523559924580255873346582468754590444770156689036180907459292822365592695140239022098318497752295321211242450964618109983746007373585197088666189766146839946489648964371453790000571201988920511887414250606033529128007963136901331832840694860940611909788890556623740867985348165375319395629276123833508811273519271474342390197857470121657100387669239009110185986019445890898433747716341173963737521580405235916141610686121534287539871039026299156690449012087437906059322783481518015832194754978958708118862167183371208702368542971071662390749488540830234193005879883408393610892014536481566457958801184802445900916008096199280869154606615971444282592001185347729564385856304320625895679565391050642672840 false (.node 183717247398877765910755415140034285306737656090898689761571642193437235953757838335641959349310715490643008362799490966946506076732084461869416248127613748343811717775556734975468962761182584272605199218995397210801010033886839075549291669640014885349439688894293486894496501463253868370686395568966789169357446500300429740179280945987462286199567928695283966422948696302532466861135488605099904902691543889014213483323038512299745648589870479930726682157341042290727691697465143303959503415726435264316076700281308536759239378170712149542113855483976667513115606640188104946897654336066148845498347402420020775957094617945280084904723076931719567213016721602325292857796286659262035955595083375185511255396720531311737986172299706506415309 true .nil (.node 8395275266 true .nil .nil)) .nil))) .nil)) (.node 500276575014312164405032966430536165462406451875395207592128898961661943228938044404130023607893615494385555736607 false (.node 272743734586900977015585288640867552608929147092359499501554847067557781680965663265563862634073225607927342320731079553417198380048444586914392007188181229097583228171653354509761105491700760999365687 false (.node 524837799632310434526220498584754328502653170906458920319827357378750468817617175976259058815750658903061467369948723327951978738717857423081930991693842656609712076695773750321 false (.node 941073094474298663320399738275152296653856737315009299850527894111759894720121941255393705157435500179702351898892790189842338997336362876682108263360457523181641917089328581748280423051293322488692515902339769903022247488740490733245304664030317637 false (.node 6973430287329341550169237248234856928160537948864924138244414372936622766763071356167817543574235688407928959373328094200058429131274834073714334909581943485588597233936314344939428019168967852708891873892873133104157933364710923093383917715169314776302468925933176233384543251429697988461131988090326279748315824199714212954 true .nil (.node 34799509994499 true .nil .nil)) (.node 5794042882 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965712800258536886219195860675170911537998966001811052728306596617905307559922716 true .nil .nil)) .nil) .nil)) (.node 16205361814531 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 24649602688379314220143316480223329849666882360205939082870061602633180204734202575164226739464666202171306521337506735203997911208251501057311061193452681302520218443901427711520748831553325855421214703961068592970213737560981911283043638651750437802421210297662185309322242845688678956649240733288907290134854092003598980264882050329684303380940088210223678929629338515546580410304642155 false (.node 264704127775025841299725333521560007324062344584045971667815174068020610707455979293123487680698057765073663457232308267314754625154378297391255809499354844883404969474538661854756500592249597322704167284633829926843655258089237979547604445910653535573128668337225 false (.node 183717247398877765910755415140034285306737656090898689761571642193437235953757838335641959349310715490643008362799490966946506076732084461869416248127613748343811717775556734975468962761182584272605199218995397210801010033886839075549291669640014885349439688894293486894496501463253868370686395568966789169357446500300429740179280937337049939436468333688964091450551340607050686983907732989658179006323519675103459435121772609865576726139279060909199294593888774030032648943572308210423147385191325112841533432884580534645772036640263498229408484953372938305066872024032817413761750647653014031083679536183009072549367174670091696518921384050141701154039639109260312881327952921983175821440593907316994722709038618868878757323517892057107661 true .nil (.node 8277812226 true .nil .nil)) (.node 23113733430275 true (.node 17213426691 true .nil .nil) .nil)) (.node 588776537032760046084699258424178273951120943016587676256000654707489199917657591892645266995682213713413628358099635076211444095438998369081187256411362822227576585803207636492933170971299100214832861971655086274634864369566013882576114761902304247091092775079695532674678242843329258991237002425772904001485001560234304209793893307409492333447139903975042778898226188486525255540531603882028499156182075228035447298685298947633091664271715811168526394889154043175695790971398693274725499961786559819901884425802670531776879389418553224716077384388900040405556101741585566 true .nil (.node 4909776828397397926667679420298863627738479511255983355182057931100467629986436924500605515209417168854377236245105041492038651129939292380237921032949354425937549371872145278072262856432482392048470975282265568174776177273557249865669808946777190066284888765697486205542680042487753386990788862477802365590258648613657180653497939169099562285791467597492008155457602064769945107296479793847102468580093158570289850443670599792447005457469595032215660507157380932646399507858354651459122170065050536965053416081320366019728 true (.node 4836884158379996202677255 true .nil .nil) .nil)))) .nil)) (.node 12821414949973057191833513821942793 false (.node 2416535861596715748358 false (.node 1046870816987674351922722968064944954890977826463667214180405910749823033550648708195431449 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892818969611 true (.node 4836884158379996202677255 true .nil (.node 119169461468992516 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666179998317526611824879782823351148930556944 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true .nil .nil) .nil) (.node 1266143805530607354599239872355363889550320475438618806140290198513793745846278069621342832955849366064991663402783441095087448712602609896440735992873 true .nil (.node 641229347072320023790666069173935739735759991221471449125476966272256985773654780491200389330493287361061793308337935229726108407595026702858897527121361522835150502999532769332468786 true .nil (.node 15172802406717742296110142273855392030243419542172735742237787489091294067418930410680939180876245824640373458673709929315733565259481334583936245795111332956592317333231451666674661167206902082942842953544761 true .nil .nil)))) .nil) (.node 11631282517834818295698229566342705021543682184963045566001975675128385933192750474120120149892644780002659037598783965161974566806846704678 true .nil (.node 5314343649207488074560594802681742673034350128233917525047810055760813037554504932811616675821650926009776613750913747350744974982980472338140512348349098367904921747233839 true .nil (.node 122650097597203183554539278470630788684450146836252625207685267104730466596184682479134979226417462318341305609994272370607791121555946182808283566906789746175950150887191014398304288970611475100726 true .nil .nil)))) (.node 82133710445447034038816387657017442984888261328305765997164971161568533142282149294569239201665912178868839909618093089 true .nil .nil)) .nil) .nil)) .nil)) .nil) (.node 5207014956035 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525329732143994275284233945727385408117418914761793339700272005777628257311462427 false (.node 15165214104582879415941679332526393028121113514325574772130528206933374391026710 false (.node 33557506 true .nil (.node 5364015047028057799728206636429970918898725582980195343 true .nil .nil)) (.node 19951764800515 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809929527246732998384299341559470002408492720352161317456562312748669493013710540639262 true .nil .nil)) .nil) .nil)) (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3935285068803 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713798341642 true (.node 4836884158379996202677255 true .nil (.node 55256081992395780 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 4836884158379996202677255 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) .nil) (.node 82133710445447034038816387657017442984887497824217357443501396990386132106389741795607850134196777005424287732419529761 true .nil .nil)) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil .nil)) .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) .nil)) .nil)
def atlas34Trie_7 : WordTrie := (.node 324657212800809389750701468516361 false (.node 102776123812223071193724592872695676838276981031464085108823727608757645965351899609693797607612190699785745438 false (.node 1025 false (.node 46529037983333236866186879574471514728914613440033130779953047163468157543814941363977717326538173368810884694772809840396136974596977702 true .nil (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil .nil))) (.node 780841572793253306726094438832124298464381810263860239 false (.node 901113101912293300961850508408834553062725574176420080724666039119381524 false (.node 33557506 true .nil (.node 206212958211 false (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil .nil)) .nil)) (.node 29197211192323 true .nil .nil)) .nil)) (.node 742392834 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 206212958211 false (.node 6775400875087463300385464318984 true .nil (.node 155580480441780895432204482071639760524675165348840879119 true .nil (.node 1381065748760603953194551811095301391961844096477292770665348827345871493897899658292538384077241732037924502500989773593469044061220 true .nil (.node 32078024660545044060451597922661285763121742054606337647202093705492888630208059865122391610222389657664886788774473512952263335641823956591241289578871534635 true .nil (.node 16983982113811021731183769726931708679434383247895299139178639759597065894134284485492745740851498514832220765029736623282398311792275097650796126166660636649616697817832793883257326495722717418152353198463047271869258051783742 true .nil (.node 62805556455122260417111111592880171595851035047734279420956458595743222720048268121111716879902003462293599593563159956631012276240717704791488981007022627041831410092093722049211465337992472287901554160664022074 true .nil (.node 396550249260121741539324227021984057937588069844865364171223878130894333202833488145752915032644157860234451263048437895249566310284150251059643388866167315042632997640873968996001925473326047351542957357033848604226410632632567656835189720594820117573 true .nil (.node 1491510401434334402301586966665222642243691622650100316119383560007897625573993077912090578323761830931662811774630470350310511769768123179886919574094511842104543035111919512200728457332196342659705867360247846950185729932520621623751745 true .nil (.node 12267076448705375167665722371105267160063369634198617378161872555400984405789694684111422950872084454642241862614648611276213637706150921231331420687886550683174321990339753574652200078197576382751359858880916789714643518945076109359772266721423872572290673474129872744185177390473015276727003002334189090827822166 true .nil (.node 6272401504297546710242765442480303857887416896679019401224070017826823906627415382779125964077559924543586875954495421457495010066587628623947120646309909572560188584777236225536539265826223762586978058725632080674756455557263171515724241138879137314664560580936462177605320412746403245141072560082891178726058819410815952128152464279649405132881702363003230868673351554565607350232862741526095371374 true .nil (.node 286694235048375610625463683467963196731538541015319956792033636810814462907464861108809236896355630956072930662660916133507676046426347712912230268971289645265397176335715965940336491526726403038510180844168258893206730247514439029782779957942213256481568600959309035760353391630245931502345568194034185875106169033378483598130275592189021 true .nil .nil))))))))))) (.node 67703388249882910177363975 false (.node 14358282563156996 true .nil (.node 307674424543810671880344441795664765006859 true .nil (.node 412587961479312926363492789973037351814035058933937236176799139832035633632277 false (.node 15165214104582879415941679332526393028121113514325574772130528206933374391026710 false (.node 33557506 true .nil (.node 78056692248036529049978804489800981810899980 false (.node 8805317129395992739100258968384117676223968821382577101332532657452490425454427966663709101708553006558985299342581640197289184926877057044248941944741804119954967208533559235988261939 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525213925911351047109243340595585152165383130172339232068099794550953654395866139 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) (.node 13215267396611 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820088794276410393804466540856905056375811118641215121076472149822729606130077351645405655432800832167998142583696235571999936656360501692373156842195625644357876229211847490856018448223772304259077421491290932870556243018968876682752327946445506417265739 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 7372349764611 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892819227659 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666179998317526611824879782823351148930556944 true (.node 4836884158379996202677255 true .nil .nil) (.node 1266143805530607354599239872355363889550320475438618806140290198513793745846278069621342832955849366064991663402783441095087448712602609896440735992873 true .nil (.node 641229347072320023790666069173935739735759991221471449125476966272256985773654780491200389330493287361061793308337935229726108407595026702858897527121361522835150502999532769332468786 true .nil .nil))) .nil) (.node 11631282517834818295698229566342705021543682184963045566001975675128385933192750474120120149892644780002659037598783965161974566806846704678 true .nil (.node 5314343649207488074560594802681742673034350128233917525047810055760813037554504932811616675821650926009776613750913747350744974982980472338140512348349098367904921747233839 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2522156572899010692804115267757257196744161173823810904123516048250312452880557407732657423866441990287877081107985440 true .nil (.node 56025986834000179266712531718453565674303235027682541032218075847980134824188562723909173035837391500054149146680825773907416773560286624887847 true .nil (.node 4469027689304772649001790902469942214527384752728777386676322876097888622910134768420671250567603213956405344108317861562593542103913804948338980968057970878052101400298543 false (.node 901113101912293300961850508408834553062725574176420080724666039119381524 false (.node 33557506 true .nil (.node 102554495818614309074790488268730679628592369468047279391941738462323397674007925295297911662545947 true .nil (.node 10926691628395674019219227557027856580976503988195432354597133827334316158727721795191366380274412095131662162202611023135045329887495234348018728 false (.node 4440998327773207945067212661163252899837375952552969420600815423416780478290901775092260067492410345905118107733293197979325378333214038041045335227225528093255379988347741630288210437840299420196029518634435245589920202494498892858273742071603351067474063459681180765259 true (.node 17213426691 true .nil .nil) (.node 18920670579715 true (.node 17213426691 true .nil .nil) .nil)) .nil))) (.node 10671874798595 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902723664721908993079861438011238108002133975764467243438946875986674713 false (.node 33557506 true .nil (.node 102554495818614309074790488268730679628592369468047279391941738462323397674007925295297911662545947 true .nil (.node 2667649323338787602348444227790004048089966793993025477196565875814042030939385203904142182684182640413003457568996831820079426242064268219431 true (.node 4836884158379996202677255 true .nil .nil) .nil))) (.node 11265 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 28769940786160886954063061367267247768353707059335007114877546673772467241174859974520433083501574315659894543779925020169676479987045761368847208858115112008678473688752006738464694630989230632767089686532492346 true .nil (.node 658237413619801646189135041761669337988997572347368682571707427099041249423909971961632327399648397450167796547787041262811204666739593791770798378798355862730010040752411208001035923158939392842420947242908700246877811491576955545859137 true .nil (.node 3123453333506564002142031412675278955235223755356815579247337172322866650023248793105042137775349587139832842327249360798546663968482662211187175118859325855567098425755116578342251835112807628638047832191597821027040134540386482659473649713138864252800185415 false (.node 53646223711755311556408425203235481331500333959762102581932852242 false (.node 33557506 true .nil (.node 91169029936557414230271338683218581095227186179713938516565576727945700392541607310548904060109420362093737244758254713160102462044017546209319824092793759558845554414074931878663386282160967373108792518850061704091076141277407573211132994 false (.node 134579785235762206399056497113509569340785361859703398830546674042746321963740849293616082321101143662634071701787324991866377343724302959036316927420456123895192169890450823232646303898614906411888532580618462982387690279043941270241524415129513488855793399888511104457176688923339717064364557168352417458583149856988811843995244980109718099919148129 true .nil (.node 27375649987587 true .nil .nil)) .nil)) (.node 15621070044163 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346901644845606056293247171263456929124101957108503111266345525996158979097 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 20684430351217739378259585095714769889322107366654085079412771735301702308241357550433344851164257911795585166462106494363373211328111550772859125440760650823074680567171492088430098695415200904052639626414920026615549125902900131124684039668882565890797326010810884061590329209379787158244435321938 true .nil (.node 479158450847890091593581207489607829018056885902339050285446337891451746903240967176250571158403358308056709414190511276772660206835526900698183309500927366771696788932827094898513746836241169240050603041578828629911870064810421705725689824967572793201661300873999350855664022738866378311685212611835419853454149889223046233 true .nil (.node 135316201055122773982790455579761195050017199728414450884833056152314833559569068174410276344185948720714399703289068777569995940039937304455578560436039151538456342603000073982947912170875232571896753817447452426876771926569662981363272999783090811534763248844066228020370082105213976643121562042523968211896938322156183121684941486744669 false (.node 53581943051434081603726911262026328159409374219551375120723348498 true .nil (.node 22529441659907 true (.node 17213426691 true .nil .nil) .nil)) (.node 899091606827887737664460640637238787188051181997486009324328253116593314358742676536667525470920356655392487881565195403680235185860653167870336097240244652641498682774515232132943760455007046959680660854447895377688959738246527670083935641361333278624742863183131223970183379075285034816236176038069381145198970797496986810872151167431182342621334995099625844816632846414396520 true .nil (.node 20953321049161295923361867408016743942848691161293339814945782976775089862718028098939818617574908992839318472007386321029485461231177764851215749363235148493461585581629209117346951925500219683268734668362255621118423343958164081968417427287583695145701347060936527741430581854705628405696501483745592498550078457115802919385089338637832920410560878986487375556351302294197031259319167415802690944382063 true .nil (.node 352324794281558689600252979292654535414563736183025313050892287629196517684795605487623453517503138368564285715059603133119525720323118994855395752653867048371973294015492643683923468189187831261591286709497502685024361894094705407419900369885134238437918281417280416814142678692231799426055224490610147650853705962693658862598094019531339265669128300529808340481068503972542111687441857645244665261276924515441 false (.node 3192964376390609304368266061958099118515270685876912393232 true .nil (.node 32702961796099 true .nil .nil)) (.node 2299298810623064995241710979549217152141555600954038870338118166726878277481692491712831864444649301576450839124552021463027308524171382045364685592593380603946241012159089769150354456793295763591167241882567543495001417090041767390294429384258638082340254716456670807030839982664780667609969899970784398380210853064902417231548299635152621380047794604928797084055315179800033476936678012542084721853691333225163711422704827691939258209661348753847420 true .nil (.node 435498195896747367798013666762958005500438935466024607440095469299712886160622979379010870794225211130968700537441770578295886432149043287854681473358056343311722877201150389797827630720143814535901236060450337875815898354526309289024 true .nil (.node 53667672372273077829565028408930973777671021251935379978911389095515047281117497663644701606191223644847611708169179244566720235114957671838080130268163818018194015595630385173626119455068646659104142314130851179812861100242060402386091699512647905733806030815737473423825356399410491818898718915335221879137409506033645083116507598382719191616610030255385860850652683605210929132807279017856899684524900030683614884510265064095924616602473844627424874824419660784127809959043 true .nil (.node 10345684522816685623374285115755184055817136484351437981531476386236518213262949696150450748809628375516141808782936015838200412389465420229001701757039224424567932198279374226662131039952705879339263798348671323742277407883919109179130202404169825931537429575 true .nil (.node 43612320940261161978394259525778925977828184806114833458487163737884626625601933536348320660162514185490686398665702058489821268979667202518867279599081390600561495899779941785767922842242540896009151091769065066531186684572429612952451143572779852991092473251525683647408251111298629698184450925434289152346577940376574704332446158534324355760869778863327695020241139636611567414111522359877385026835403927256827655658612 true .nil (.node 1029649510446149045227684251984149554116796928566804460853213713673738797133636273126300897321719923845973511229535525072217096965187504997417215401226016279679009523303350775342279414082767674189426769736003143260039653006324712035437340364158979312044829198514125681826034102255355059841983674052283562841326656533863689176184093760188892605623997545046288450888656118645198117299851524157283167798550058084294605522193501702466508819644500948091 true .nil .nil))))))))))))))))))))) .nil))) (.node 14358282563156996 true .nil (.node 307674424543810671880344441795664765006859 true .nil (.node 12230252045786874706987368354005684224416850355375237596894684319317674148689293677432420152610136204403110328401903040813633212937173712924767580297369748523 false (.node 33557506 true .nil (.node 78056692248036529049978804489800981810785292 false (.node 8805317129395992739100258968384117676223968821382577101332532657452490425454427966663709101708553006558985299342581640197289184926877057044248941944741804119954967208533556383374750771 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902723664721908993079861438011238108002133975764467243438946875986674713 false (.node 33557506 true .nil (.node 2667649323338787602348444227790004048089966793993025477196565875814042030939385203904142182684182640413003457568996831820079426242064268823591 true .nil .nil)) (.node 11265 true (.node 12858643671374503870515695056255912645057406773613491612967953 true .nil .nil) .nil)) .nil)) .nil) (.node 10981187963907 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820088794276410393804466540856905056375811118641215121076472149822729606130077351645405655432800832167998142583696235571999936656360501692373156842195625644357876229211834802799816098930777861523498480383431924650888683732720700782951220727832759899262027 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) .nil)) (.node 2522156572899010692804115267757257196744161173823810904123516048250312452880557407732657423866441990287877081107985440 true .nil (.node 56025986834000179266712531718453565674303235027682541032218075847980134824188562723909173035837391500054149146680825773907416773560286624887847 true .nil (.node 4469027689304772649001790902469942214527384752728777386676322876097888622910134768420671250567603213956405344108317861562593542103913804948338980968057970878052101400204335 false (.node 1025 false (.node 763459793060069718827540888793807083264589217350088101179025058238488684088211968174889077324028316722571226848061870098415240091149869292562990417591277818803859507302613823953518836590606370162602026145040271403392151186264681583223075558430202124573326184745528351206910991219913463947113010772694615137658951916210611413523410995539198143482135956122816923286059189362986088 true .nil (.node 17954834946731341808220068930493829844147151100383132891888050444275156561108607716832204285181566128960410877559551405442854046724872790493086574127798845171874724208809241073030616564612798764582330564804629949726613253761942157546096263150267864968731115663086676657698556931222232783121106233729843895815599327421584276599105873984294336850891798225504616540328297943943944001170244749287031148917871 true .nil .nil)) (.node 901113101912293300961850508408834553062725574176420080724666039119381524 false (.node 33557506 true .nil (.node 206212958211 false (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil .nil)) (.node 92360182890996659199914475004376429808601991767293272870492505898730685549495218330750572229402153810700713284691763562772675730727759396568866965190019942466663506684803688405826692958910656558678033697048187471176449348409812748359390894833330894430529719736165315076877085615945341201698724917409496882845214980907369601979991547897116952600608035717739428977293687653275838682661329735651914613118310732036400243 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091339033882451373127098062858319018243811439052913424673540545841343761434 true .nil .nil)) .nil) .nil))) .nil)) .nil))))))) .nil)) .nil)
def atlas34Trie_8 : WordTrie := (.node 5446844185117144106675704688816779428875 false (.node 1693907798495725341094772619448592519688637699701820802974322374413037703420927750927509370802071262174116571179777881694094446673468032678144966872398943928285360329446920119037850017286204494697689084289241036359923677216747377913416360126939721856531939679676513042051260430956526414548365458855512518523346400688616076222760908886361801386122481613176532517885215249939490334910170226855018566766 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) (.node 28769940786160886954063061367267247768353707059335007114877546673772467241174859974520433083501574315659894543779925020169676479987045761368847208858115112008678473688752006738464694630989230632767089686532492346 true .nil (.node 658237413619801646189135041761669337988997572347368682571707427099041249423909971961632327399648397450167796547787041262811204666739593791770798378798355862730010040752411208001035923158939392842420947242908700246877811491576955545859137 true .nil (.node 3123453333506564002142031412675278955235223755356815579247337172322866650023248793105042137775349587139832842327249360798546663968482662211187175118859325855567098425755116578342251835112807628638047832191597821027040134540386482659473649713138864252800046151 false (.node 1025 false (.node 38516271518068904383638839863296685030807029481602237463926762380886320466138710578034371622526842429876604741989677764177379319721072494116016948426020485407237546053598487281076688057136666275980047346856344898926508081940388513588378357312417515844854787334191897138339316041144096101069116247762500237907250452957261922550896170284883512294517912263404491482630106692373232118853629935424231824622392644229164680646240495767827484264575350180373695090160924586699442496677534096574872858637014701280046672363519902893944254683628379138123534663612799722585703243548682662885273967476421241502264401914788923082583020555827733592138652244715422129332 true .nil (.node 891070178938461083317335218944021342565034121530528884323402652545775122334226746041458574141190878769061120555781219853225021941995170881653413795958326694651380554839911780414170416588219984155919927288269114618512108130572785220002174191744635373807836830049770256946080351265397721133734728636057116136693449248345782103370855583605514920927591167210190974506927624677293217133311557876198114098485534818597966936401627711963037685816552903679519620918338597033070091792996911427803113474952334347147263462906161250663272601854839961068669722364338387706111320422508836536161727044610527847887317642516565990157956887025489778125317803072246462795823908873534364970356061371 true .nil .nil)) (.node 53646223711755311556408425203235481331500333959762102581932852242 false (.node 33557506 true .nil (.node 91169029936557414230271338683218581095227186179713938516565576727945700392541607310548904060109420362093737244758254713160102462044017546209319824092793759558845554414074931878663386282160967373108792518850061704091076141277407573210893378 false (.node 134579785235762206399056497113509569340785361859703398830546674042746321963740849293616082321101143662634071701787324991866377343724302959036316927420456123895192169890450823232646303898614906411888532580618462982387690279043941270241524415129513488855793399888511104457176688923339717064364557168352417458583149856988811843995244980109712325796476001 true .nil (.node 22838754825219 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil)) (.node 20684430351217739378259585095714769889322107366654085079412771735301702308241357550433344851164257911795585166462106494363373211328111550772859125440760650823074680567171492088430098695415200904052639626414920026615549125902900131124684039668882565890797326010810884061590329209379787158244435321938 true .nil (.node 479158450847890091593581207489607829018056885902339050285446337891451746903240967176250571158403358308056709414190511276772660206835526900698183309500927366771696788932827094898513746836241169240050603041578828629911870064810421705725689824967572793201661300873999350855664022738866378311685212611835419853454149889223046233 true .nil (.node 135316201055122773982790455579761195050017199728414450884833056152314833559569068174410276344185948720714399703289068777569995940039937304455578560436039151538456342603000073982947912170875232571896753817447452426876771926569662981363272999783090811534763248844066228020370082105213976643121562042523968211896938322156183121684941486560349 false (.node 1025 false (.node 406044265786161708368435292659114040493595717322896883463376148421071036462209709139712013500875182507831889423179677283393534668827442026933456793966555119584281017501942764716855221792751572451123286630586177740804860020137989594855479549565694302080501274983939025520141793111020095829029688479015524908788098396441824220099867171249375970223049313178777716598721857982983609038888331158119729102608267591099706725056563776105897079231691104527943333818905096427496841043614182483661929117605525464473453369098721555924558604101575859455331841709044043942315004535523486210785586721831968716153841802766182735819905781580731405146059063657067518647317842579774981573813248893238620329250870028990333838298809000404111920554454430969920379483555837954270242556067838392545268052037715147684488352423500868609059127840284515148023457645646412236463943010580520140437349873449358207708630973857036635634938 true .nil (.node 9460278214645579991300571849322495624190367766020003786731761591888238576253811363131350306932411557195569430225967806321493347164685200833077935318454525271904279991288010816721944643583498524348607001288832373675678041904739103312883566708591260299494767512171920666158842145724324694894945315809617383094446417577776480147010393410527028155737465094451835975326273456074420926517865463962714289216367156484416710897363876400033795735109967467765191574489311552428022191865283304839978032430568170779550098675398352940005684238754457327430720239923758830110265559777242134747310880581141894175155289340720347001032874598462198884589072151915163735715143620768056072347427450159890872413412160704294677777212663057430854877491663128626588939735451997568911773821833859228587178605554879904864349820005080717138179455534534686813844310736043088495195539725012500455126402641904625713260175079122238448649108263605840638373672269057 true .nil .nil)) (.node 3193732681955938434822971300007482061350904358598671860752 false (.node 33557506 true .nil (.node 3115773856351551811195733850523783280883822850750601868117545098295786837465633663229103116250604048486456489138784380925269350360433914811724472555520087035500704312857237829315149495215233595620011947029121611600032225297208988295135558609392621101789990744841531903474902846455177258769301500806163341301024942396951176541450864958557 true .nil .nil)) .nil)) (.node 899091606827887737664460640637238787188051181997486009324328253116593314358742676536667525470920356655392487881565195403680235185860653167870336097240244652641498682774515232132943760455007046959680660854447895377688959738246527670083935641361333278624742863183131223970183379075285034816236176038069381145198970797496986810872151167431182342621334995099625844816632846414396520 true .nil (.node 20953321049161295923361867408016743942848691161293339814945782976775089862718028098939818617574908992839318472007386321029485461231177764851215749363235148493461585581629209117346951925500219683268734668362255621118423343958164081968417427287583695145701347060936527741430581854705628405696501483745592498550078457115802919385089338637832920410560878986487375556351302294197031259319167415802690944382063 true .nil (.node 352324794281558689600252979292654535414563736183025313050892287629196517684795605487623453517503138368564285715059603133119525720323118994855395752653867048371973294015492643683923468189187831261591286709497502685024361894094705407419900369885134238437918281417280416814142678692231799426055224490610147650853705962693658862598094019531339265669128300529808340481068503972542111687441857645244665261276924238961 false (.node 1025 false (.node 913111614715682724059634762289795518089538524044112441683733479446675684009379532162368849056302853438937524637559017082870201509593468270778114611331258413113514503770100279641636371917733151451399876287389796738038915322358909984200459413821583009489454723271548359660325198250256633346087351482020798182086198439655597825472620927200948586178611462536059258487624227746829213826309268768292405170349774778626032358064311869879648489084831250616261075130974353152502048131591089927234071407520863619908120528019749097177450327669958221797500275474773165756662328972724221757480910477622817183450553522536193922343068315369123601277883461380966469611769710701512376034970223739521884915738555949365300982804336066081287982482959786432570503451949491862401293747379186213721019527623684338362270831460224414611620883104411693175279478477224455197491320275796163920780736019267884756470945995551407471123937655977906201945809249680076938250075452938353115583169259889824888284431625678058425968683252960701172679766409086941302339096689493896948045286096210045482497824784248153052301560164278486640013284549762335622026866445101904264506 true .nil (.node 21375014032817558819921626067522040958909251617081762806993587309438678936773858601256280015663736933151735216555012901851023976503827473346497382436331619158344239467953032720816528391904336472259844060390134422674741201691562421436406531443054923719328155285904777744973355491447222547278399578318370003605174162562040425895982771111753928537824367818399150718837461251085735370971038484373982863069827670238772097233506748244504094168959783200646196541536704899273559547354376780986824373031431327678325016598458787568263666358822856759524742592317845748409344420817393396662654212938386786909731005396083147118006277175855703048139443859570511845702706782234589319785399339700201162865775803015846873628351040007510086879064946373412108500822015828980709289749259261083361331700403464711352025528614779166084621358053167588768478750559677797071372579333894682199567943425411229644586197815164924135643513553689216774375946735092202266411375154969224022209099023605829306193056676144474396919705512871466159726138041630450562689078418424837414583303733781605927631081507566012456908198712980828592816821385379338935361828870291310088798396646595520254284150081 true .nil .nil)) (.node 3192964376390609304368266061958099118515270685876912393232 true .nil .nil)) (.node 2299298810623064995241710979549217152141555600954038870338118166726878277481692491712831864444649301576450839124552021463027308524171382045364685592593380603946241012159089769150354456793295763591167241882567543495001417090041767390294429384258638082340254716456670807030839982664780667609969899970784398380210853064902417231548299635152621380047794604928797084055315179800033476936678012542084721853691333225163711422704827691939258209661348753847420 true .nil (.node 435498195896747367798013666762958005500438935466024607440095469299712886160622979379010870794225211130968700537441770578295886432149043287854681473358056343311722877201150389797827630720143814535901236060450337875815898354526309289024 true .nil (.node 53667672372273077829565028408930973777671021251935379978911389095515047281117497663644701606191223644847611708169179244566720235114957671838080130268163818018194015595630385173626119455068646659104142314130851179812861100242060402386091699512647905733806030815737473423825356399410491818898718915335221879137409506033645083116507598382719191616610030255385860850652683605210929132807279017856899684524900030683614884510265064095924616602473844627424874824419660784127809959043 true .nil (.node 10345684522816685623374285115755184055817136484351437981531476386236518213262949696150450748809628375516141808782936015838200412389465420229001701757039224424567932198279374226662131039952705879339263798348671323742277407883919109179130202404169825931537429575 true .nil (.node 43612320940261161978394259525778925977828184806114833458487163737884626625601933536348320660162514185490686398665702058489821268979667202518867279599081390600561495899779941785767922842242540896009151091769065066531186684572429612952451143572779852991092473251525683647408251111298629698184450925434289152346577940376574704332446158534324355760869778863327695020241139636611567414111522359877385026835403927256827655658612 true .nil (.node 1029649510446149045227684251984149554116796928566804460853213713673738797133636273126300897321719923845973511229535525072217096965187504997417215401226016279679009523303350775342279414082767674189426769736003143260039653006324712035437340364158979312044829198514125681826034102255355059841983674052283562841326656533863689176184093760188892605623997545046288450888656118645198117299851524157283167798550058084294605522193501702466508819644500948091 true .nil .nil)))))))))))))))) (.node 6145 false (.node 9217 false (.node 19811877512724464394605431816 true .nil (.node 15361 true (.node 4836884158379996202677255 true .nil (.node 1478276392477700 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 17409 false (.node 19811877512724464394605431816 true .nil (.node 23553 true (.node 4836884158379996202677255 true .nil (.node 2322976259251204 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 19457 false (.node 19811877512724464394605431816 true .nil (.node 27649 true (.node 4836884158379996202677255 true .nil (.node 2745223092446212 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 29697 false (.node 19811877512724464394605431816 true .nil (.node 41985 true (.node 4836884158379996202677255 true .nil (.node 3589888599479300 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 44033 false (.node 19811877512724464394605431816 true .nil (.node 54273 true (.node 4836884158379996202677255 true .nil (.node 4575291586479108 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 56321 false (.node 19811877512724464394605431816 true .nil (.node 68609 true (.node 4836884158379996202677255 true .nil (.node 5560660213740548 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 70657 false (.node 19811877512724464394605431816 true .nil (.node 82945 true (.node 4836884158379996202677255 true .nil (.node 6405291352644612 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 84993 false (.node 19811877512724464394605431816 true .nil (.node 95233 true (.node 4836884158379996202677255 true .nil (.node 7249922483164164 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) .nil)))))))) (.node 316020438983071315504139201227545787284045855993938351372233929746 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786073111 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839888997419 false (.node 817578427000326610852477674608201127916196786900176687181590346157106069431953071383774257848021751739103229891909076565237024669091520404109929656564551736407360508405563516396263971109667818369680619394370983609630468353038484544 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821498068243469 false (.node 38638579021855865878015064704120968802077319691299368137713404673393573352950132982286296455999578766453149083324785717788323019211777256554801067622963384789156836540130574474279173533606464169811425426297758039933475815781509424407134977327981211865023203028919781545686483160272193109879522923688509917826172872966461057539728319953521756644026343094696842101861 false (.node 33557506 true .nil (.node 33670468160340089643965690196582733950460297115570668214610954202555088008432199232809496623461577831945341508639 true .nil .nil)) (.node 6070942722 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 14040127675395 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 22526217161299963792058936299370231733713436025955619877156247821090476166319481008352130942214213444282119430328127455290379749205055215094580131952711050491334492435291568505216855976624585537660093279331435033502476341727448386087952471801800616497384519 true .nil (.node 11265 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 2286588930 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892819309579 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560307371028 true .nil .nil)) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666179998317526611824879782823351148930556944 true (.node 4836884158379996202677255 true .nil .nil) (.node 1266143805530607354599239872355363889550320475438618806140290198513793745846278069621342832955849366064991663402783441095087448712602609896440735992873 true .nil (.node 641229347072320023790666069173935739735759991221471449125476966272256985773654780491200389330493287361061793308337935229726108407595026702858897527121361522835150502999532769332468786 true .nil .nil))) .nil) (.node 11631282517834818295698229566342705021543682184963045566001975675128385933192750474120120149892644780002659037598783965161974566806846704678 true .nil (.node 5314343649207488074560594802681742673034350128233917525047810055760813037554504932811616675821650926009776613750913747350744974982980472338140512348349098367904921747233839 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 6410016951299 true (.node 1025 false (.node 33557506 true .nil (.node 489969798368694168223965828606491180114394186465806971167490034750591265160360478807844579910475752476 false (.node 254430072718833557863207397564531121533681995590359262276184651921813919767123239898136 true .nil (.node 24900960066563 true (.node 17213426691 true .nil .nil) .nil)) .nil)) .nil) .nil)) .nil)))
def atlas34Trie_9 : WordTrie := (.node 66919930956107171067138243941268580427080716 false (.node 11411767957456850577972638045767280487312396 true (.node 1018766710508675825337120656978354838785369826210463753139969024968584676056200220625601561 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258125827582195686795255568528686427134618911713434803003542541544642558332736916823763795558078175889702593317640892817543794362311432547809435141488008963296832952019779109614579904763539629227421438520122132473197971221669289179880623176 true .nil .nil)) (.node 693224177506246241757751553327049059445307294056976593236031422390903231658311340778702351828701627518025552566415932149643088339975076665574897803280649991101746591901645031801462459153144909988139805452747656655740305479394697007860801 true .nil .nil)) .nil) (.node 4622723177475 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713798519818 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560305642516 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 123252154729319428 true .nil .nil))) (.node 70178173984924676 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true .nil .nil) .nil) .nil) (.node 82133710445447034038816387657017442984888442253445199303720320491232609217138170028920279265047223831343852273883155489 true .nil .nil)) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil .nil))) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 965542808472360414665608676518926476151245365734290053013031475541245445184054412382237032614166701422178753572057572864035851080128931578909093710889 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) (.node 595754420491065494303040530837761737683449212150113109180431381927902416877785481331968553682342625458927227036475533104582153422608054257893933023591029968372185621847344838919434715418742096960591343668601568448482364 true .nil .nil))))) (.node 780841572793253306726094438832124298464381810264200207 false (.node 901113101912293300961850508408834553062725574176420080724666039119381524 false (.node 33557506 true .nil (.node 206212958211 false (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil .nil)) .nil)) (.node 36449306100739 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 67703388249882910177363975 false (.node 4098597034107156998091978993308993786332892118151553457339257520923667 false (.node 2416535861596715858950 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786148887 false (.node 1865917114381707028338836011739714860989448812048772010095807452233027401647386738557475562543923244762375635223750001477630905085949160489530492768273978989763629 false (.node 13713535935413343411340159025557156975854356299111992151155826631966875490078778079375651830374350822847669309390183252436155169125441780833196742965411400120413141492377414171353901431787516263244770262743976526966432580964718961993188418 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821497472898061 false (.node 10703739856118463715012059570178821853317013190353955493695811482777313273392743437104168159274568161446304799472391216802679064672141697142695926216505883550583218478941653921429449534687979035640979279578995398898404969137696386587079783965110818679556374766254888590869457676756538833017484659017927577851485150806083978978457053178049641591574830646888889532167053451494163561 false (.node 33557506 true .nil (.node 33670468160340089643965690196582733950460297115570668214610954202555088008432199232809496623461580643157691843615 true .nil .nil)) (.node 7203742722 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 994305 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713799805962 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2731303938 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892819649547 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666179998317526611824879782823351148930556944 true .nil (.node 1266143805530607354599239872355363889550320475438618806140290198513793745846278069621342832955849366064991663402783441095087448712602609896440735992873 true .nil .nil)) .nil) (.node 11631282517834818295698229566342705021543682184963045566001975675128385933192750474120120149892644780002659037598783965161974566806846704678 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7647278019587 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525329732143994275284233945727385408117418914761793339700272005777628257311939611 false (.node 254430072718833557863207397564531121533681995590359262276184651921813919767123239898136 true .nil (.node 29540917658627 true .nil .nil)) (.node 11265 true (.node 1823522621099922658192756981684234478055638931304935802544374724936700486492744029638123719905918154195364812009488191078229325067475599060496948992819647258728836235380821945900720661106330708001235034737711012748287984574076026923491110987146151632489763816745625523161606030813577514222867311697974786755904967869945035303013883192544350 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 5344487472131 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713798677514 true (.node 4836884158379996202677255 true .nil (.node 15143476144727485569704778447341658749827531588188509245726011519740157315703830 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 8747703298 true .nil .nil)) (.node 82426425413508100 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil .nil))) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 9288164971267595927711745889266713098835398354605913598939249961092995542597995074877988391099804849273329993252365800045945283158906064195602020826307934946426981096301347316244806229771981576623624425370001826798622434692544194151834784446899926082895772388424 true .nil .nil)))) (.node 1379627640946696728146735480206762945221853372829620560112077032383841157387444903170044996867924813005351443892282441481585699 false (.node 33557506 true .nil (.node 102554495818614309074790488268730679628592369468047279391941738462323397674007925295297911662545947 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1855828653059 false (.node 19811877512724464394605431816 true .nil (.node 140289 true (.node 4836884158379996202677255 true .nil (.node 10628447038786564 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 304047235851005701203363804222186082497942425612813939193409040178127976873004566770943815196063640574673686085980583545057899218648372035898979627330965663496447525499107138284550068316827578898536568437835465322907153581629467110211641758218796276570021428150549676185276992825715686449570593154206436309946368041095895678317506315985518059938809834966649265066941258951300530864835497383896899152041628804404352148231737783069878071914605906771068 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 165785389579266615565181450716169 false (.node 157164307486702530388638134445436824929725297642100361255204837968171720020039600353062986667211744338269744220723414856703756320708486776795878612012074 true .nil (.node 19056809630868293225092475652544045728779 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 110159478261500932 true .nil .nil))) (.node 174514430442739640691441426646584060529143813965928899779829865955531148105387553978576583881326823764463430647092965571728147427341357572200825093458393642824712742356727108797607504487224896077054222972913299892811023726031672637053259710296645387306853389391951092993317270616355469287562398673719997324095995180312777555340129979868823618570979116421627798673067702875976808 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 15143476144727485569704778447341658749827531588188509245726011519740157315863574 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 9528089602 true .nil .nil)) .nil)) .nil)))) .nil))
def atlas34Trie_10 : WordTrie := (.node 67703388249882910177363975 false (.node 174514430442739640691441426646584060529143813965928899779829865955531148105387553978576583881326823764463430647092965571728147427341357572200825093458393642824712742356727108797607504487224896077054222972913299892811023726031672637053259710296645387306853389391951092993317270616355469287562398673719997324095995180312777555340129979868823618570979116421627798673067702875976808 false (.node 902621516271083686930225995024544260859595735719132838282753560306080788 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) (.node 75387110774629380 true (.node 17213426691 true .nil .nil) .nil)) (.node 6296018196763810161056178292760598318184057538693212388405826050600153945210883884978154789437897023330337703920153431795409234089037465238082924570177738885792241791596978027505241789882981430913895666152895138592088964434151610758581026517716151417200754350640718200743571213505786465133691237458 true (.node 4836884158379996202677255 true (.node 187117892657617687226727884251475811012670102963214 false (.node 21716759204797676763615609950461955371654086104890501852871566308714512299029 true .nil (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) (.node 165785389579266615565181450716169 false (.node 274104037196214972690998247183436105429491649549 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 6507279362 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092475652544044209163 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 109314812746075140 true .nil .nil))) .nil)) (.node 52017779327638532 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 13482028323841535617300907261702401913509729239894823888282293364932894432899390171451529660652718454401480656610602882844791594505114556215840304657833089045643145579349466527493855999638389098324918727556363322 true (.node 4836884158379996202677255 true (.node 187117892657617687226727884251475811012670102963214 false (.node 316020438983071315504139201227545787284239284125076692040187857938 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867787451415 false (.node 2896870078811131503881579295634833495784297496061946441062550355370712640905418385679341264279392469033202553679251543079398806874656857263269937869542374246235498115174619884742653046453073592442498635542149698062030380288419003819600277163263104701673358140638026671835499714769548008579294160733229290455120204108841051694315831236697488429429723462447683390185201240346661153814429246164077 true .nil (.node 9158878210 true .nil .nil)) (.node 25828916339715 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) (.node 165785389579266615565181450716169 false (.node 274104037196214972690998247183436105429491237901 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 4434684930 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713800500234 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475652544043797515 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 74542445259203588 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 35405806506464260 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) .nil)) .nil) .nil))) (.node 1871970515708308594324303779655569451422276652969197247164644517580814591659178618899565431258223426190266821842867232 true (.node 4836884158379996202677255 true (.node 187117892657617687226727884251475811012670102963214 false (.node 316020438983071315504139201227545787284239284125076692040187464722 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786863639 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839890144299 false (.node 13716689866724711620819962082079505694493663392330234719009972460992538461770873980468999619155956101625310534194215229895519654070676961588159577592989302424881351239389954716299662236324656677036899602593151176151230047740090910467165250 true .nil (.node 37411664067587 true .nil .nil)) (.node 6272324610 true (.node 1025 false (.node 33557506 true .nil (.node 8220329140708029698233809929527246732998384299341559470002408492720352161317456562312748669493013710540639262 true .nil .nil)) .nil) .nil)) (.node 17751969588227 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) (.node 165785389579266615565181450716169 false (.node 274104037196214972690998247183436105429490942989 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 3041764354 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713799588874 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560307579924 true .nil .nil)) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true .nil (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil .nil)) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475652544043502603 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 51173113812212740 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 24424982889714692 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) .nil)) .nil) .nil))) (.node 13513823281710084 true (.node 4836884158379996202677255 true (.node 187117892657617687226727884251475811012670102963214 false (.node 316020438983071315504139201227545787284239284125076692040187173906 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786470423 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839889556523 false (.node 817578427000326610852477674608201127916196786900176687181590346157106069431953071383774257848021751739103229891909076565237024669091520404109929656564551736407360508405563516396263971109667818369680619394370983609630468353038484544 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821498069246989 false (.node 648247786182744582702488391795013583721712441161982819909935536300933433154288618272541369482339428873798036051141928141049737571088136777107313348541063266698798704510463316159068138674798908373186963644889566951700549392142592419314175455786643635401257122228041421664795996260249202598160490067673647609511952743098877917932450605177344471916265067789837374459155057767 true .nil (.node 11046898690 true .nil .nil)) .nil)) (.node 25588339436547 true (.node 17213426691 true .nil .nil) .nil)) (.node 4300413954 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892820821003 true .nil .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 12081001663491 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481959619697747506118190507820822013851471820272033795512903228853781169228409615631489640875863532504124681316856710655507849044505931061365780464035705839409527000115 true .nil (.node 11265 true (.node 1018766710508675825337120656978354838785369826210463753139969024968584676056200220625601561 false (.node 4836884158379996219444231 true .nil (.node 693224177506246241757751553327049059445307294056976593236031422390903231658311340778702351828701627518025552566415932149643088339975076665574897803280649991101746591901645031801462459153144909988139805452747656655740305479394697007860801 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) (.node 15143476144727485569704778447341658749827531588188509245726011519740157314352150 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 2051613698 true (.node 1025 false (.node 33557506 true .nil (.node 19056809630868293225092481564892818822155 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560306459668 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil))))) .nil)
def atlas34Trie_11 : WordTrie := (.node 67703388249882910177363975 false (.node 13513823281710084 false (.node 165785389579266615565181450716169 false (.node 77153427486101395386752734674693795723691346500675429149456401 false (.node 997083295739271143503548713798980618 false (.node 902621516271083686930225995024544260859595735719132838282753560306459668 false (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) (.node 108329409750678532 true .nil .nil)) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true .nil .nil) .nil) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil (.node 282842121323643823093956618594462005833703417270923922872704021838521685239039280485569691337578753052835780689732293318712009189845819589698764486507740601515016354161612085086674615224839689950863170498871143959611 true .nil .nil)))) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 965542808472360414665608676518926476151245365734290053013031475541245445184054412382237032614166701422178753572057572864035851080128931578909093710889 true (.node 4836884158379996202677255 true .nil .nil) (.node 595754420491065494303040530837761737683449212150113109180431381927902416877785481331968553682342625458927227036475533104582153422608054257893933023591029968372185621847344838919434715418742096960591343668601568448482364 true .nil (.node 9676737125566567905847514795220177609631835133671063817687990530124115908857921048335828304897161609145097796100911590105365303649286910811979557435799741844976041102533068235286203721628586649804880301909092899672585737362459295585203653698 true .nil .nil)))))) (.node 23146310931733175494611060846292586592783201956310805565977968141819223792170335192478516586631621351563104049879114000390538139798565 true .nil .nil)) .nil) .nil)) (.node 19056809630868293225092475652544043305995 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 34561140991038468 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 17808258698204164 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687226727884251475811012670102963214 false (.node 21716759204797676763615609950461955371654086104890501852871569828217217092629 true .nil (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) .nil)) .nil) .nil)) (.node 412587961479312926363492789973037351814035058933937236176799139832035633572885 false (.node 338195575627465531478310002297854732387227986652702441566710781581213912185591668535607225226291325577470938914780072121378 false (.node 524837799632310434526220498584754328502653170906458920319827357378750468817617175976259058815750658903061467369948723327951978738717857423081930991693842656609712076695773377585 false (.node 42199177027335622734732839444470957317464543181507096610022987607983886741462787906408353401017099497635341566148551076161885256912766014343190118964976681747225699722811470854058733999247742162780318336057 false (.node 1122730136355696528142328820463354287839195038053390 false (.node 6971861764002157749721541415596529452543293825719416091805464674337307591093086644974267840715576271952091830102885018253035124820288590915760095550961905480885229552864914245896763467341911189265979663299623108971454721746046339880859871736417060617369185425828960543251956419128088686472018758322335662246658809038412711002 false (.node 33557506 true .nil (.node 1037720416986078872551991326369711307398872330512954042689547625965271913843236386335210789824721901905053249141270928321744797709501583535744150708182752058161240581529550624348014022296642690531749863020626788431647800949358009885814332079576817102308474999234965822389119074364872513537087603765307093801330241328008220440249338085273590081572101180060519227122800831081361045120305575685188623856909637842287938541816035919988547293667065753564074498768711301699855676770815458441781778548522886419365524014739054989521615001354029342621014435756649679711139187983258129829381417085050992371270027245223745656486889853046339389158181053270689678670150442054746377071930640687088496157508320544386196732916299597948652744 true .nil .nil)) (.node 1698817 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978780272820402322242572 false (.node 415648835142215582738473251356772001276048299602563627853656671818293497965518913040627094720258455777640876732666974914077426739411046151740213329171058147286689116593379637297357798765240183634095899694733210391054030261320526784264082772443849729079155261870215906702550843443256496695347546821256058201093424809048 false (.node 33557506 true .nil (.node 3686723520197002104310937391921183729688750682786327824265795619727981296318959843230838621596212696491979163018267685180776985410139387282989671276795823811512348912085130356259596098853979746275049959261803771954920501785983603029949475595115206013607438284277091737757395597742920519667027493982406722537879133007959627718273856121379169798799259685446406773005336549109967634782632219704713094382727792053218413925864643039300830394059688929929027687645658711431323664525625528811703151554694779471994253102618715592392281996089849598337074378023425162680436529350174020797884420723808556639452332817739528285619054259545718962458944489634454457206540815057467652207001045362931495499893875680857255054532 true .nil .nil)) (.node 28544225121283 true .nil .nil)) .nil)) (.node 3922824194 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902723664721908993079861438011238108002133975764467243438946875986674713 false (.node 33557506 true .nil (.node 2667649323338787602348444227790004048089966793993025477196565875814042030939385203904142182684182640413003457568996831820079426242064268799015 true .nil .nil)) (.node 11265 true (.node 12858643671374503870515695056255912645057406773613491612967953 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 10878075184131 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 6340566450856086820088794276410393804466540856905056375811118641215121076472149822729606130077351645405655432800832167998142583696235571999936656360501692373156842195625644357876229211834559966204570714643996590760127443568594350033802215280544306400003364797109248199755 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 6100645059587 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177063660101198939553342008797198874532340977908953334605010930247807507858934587956031073654258545160501711422421828646 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560307190804 true .nil (.node 117057952332796932 true .nil .nil))) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666179998317526611824879782823351148930556944 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true .nil .nil) .nil) (.node 641229347072320023790666069173935739735759991221471449125476966272256985773654780491200389330493287361061793308337935229726108407595026702858897527121361522835150502999532769332468786 true .nil (.node 15172802406717742296110142273855392030243419542172735742237787489091294067418930410680939180876245824640373458673709929315733565259481334583936245795111332956592317333231451666674661167206902082942842953544761 true .nil .nil))) .nil) (.node 5314343649207488074560594802681742673034350128233917525047810055760813037554504932811616675821650926009776613750913747350744974982980472338140512348349098367904921747233839 true .nil (.node 122650097597203183554539278470630788684450146836252625207685267104730466596184682479134979226417462318341305609994272370607791121555946182808283566906789746175950150887191014398304288970611475100726 true .nil .nil))) (.node 82133710445447034038816387657017442984888203432261147339067259376076028798328222659576906381383892450076835953053273121 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 4469027689304772649001790902469942214527384752728777386676322876097888622910134768420671250567603213956405344108317861562593542103913804948338980968057970878052101400202287 false (.node 2813048519565448579252828619859389936041792405509165375095038971730864579309263812206595466461937828706120911545144994816455798466677315382051637638354017639792278632381605376393325842468174630539470663474120219149372 false (.node 264704127775025841299725333521560007324062344584045971667815174068020610707455979293123487680698057765073663457232308267314754625154378297391255809499354844883404969474538661854756500592249597322704167284633829926843655258089237979547604445910653535573128667800649 false (.node 21454400415220173537493023426494459298812596784612399164259697678268800685802459455700342704690358932664414045056443461166311278680839773732160391219443428314309806661545435919394468951537213194975348736087996593996639679475046496920986232273199763794778399260368282525977543705440985597084753 false (.node 1122730136355696528142328820463354287839196246619150 false (.node 3580510617905550528705112977384307795019507837618515754839521843246615671290070844875920339612534016864471288992071413359055334469283265294205079679517481040094766789069553192732835193857828997507086504130248130091503417899021390126649427367806673583308431051989695306127839913698327740573122535533652301612127385764116841818354651543769979938371337902949064754008608036232539583279432582766764278877960492026994 true .nil (.node 2440193 true .nil .nil)) (.node 29972592967414005477402952561658287361315228363816073694171395833264483892892608519949454057462769214101392236037113471784961920419801560799700183826117753010481935338197058634656936145534793567429529102147993567394911228254988421474711418812612232120195313131568964604676041210857451576357911615809234032415442772733384353108655606480008306652127662720033778301740745835271847730722931980737363894739114976597516335063579301827811333431332528196732 true .nil .nil)) (.node 5609438210 true (.node 1025 false (.node 33557506 true .nil (.node 29204475782435784830091339033882451373127098062858319018243811439052913424673540545841343761434 true .nil .nil)) .nil) .nil)) (.node 15827270429699 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 8781510200323 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266568599109224768039231809521760653356442738704651802185954304862505661332675547691099212246987214096427368635035242126764420303914353643161211396888858419720700156728609620060418442106259049712560533557747579274304 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 45297857735822196241190186653327844017188643844388577247943440090269804579465631772518701639333974454506525 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786284055 false (.node 1865917114381707028338836011739714860989448812048772010095807452233027401647386738557475562543923244762375635223750001477630905085949160489530492768273978989958189 false (.node 1252647201450173545452261307724627831418321958791782163931666097317432851179832891809285663115402616466633833014715748495720195772055909796328227153394150693706733940256647767289693937427887946367709037546397811022589517577010529549835096515916834023840353177935132832946935079817122895 false (.node 179578955573908387334919766013757252858619846769417427772121267541835264687377109476879043708471833351307528022584993480801376046682490435569592376454381973598981582396395579237068903604559716884420407825021194870324702222696466020190940344816000668923752083630407776944952519245802631413922271901030118845971182295866245029461033327891625295704434713926274627681305603839263103074176107 true .nil (.node 8814834690 true .nil .nil)) (.node 1203201 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713800285194 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 3369032706 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177063660101198939553342008797198874532340977908953334605010930247807507858934587956031073654258545160501711422423024678 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9297099265027 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1761693694416488942096361010798326002512094420994548151230834669339424389172587313907782617625482375906495518 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 8567826255352120585807995789570534164538853554645723143126825084727740612545423091689667009569271085105918294838915390955101525402846140337077482493061147720837857716879918538222164657364178859495337557333624663801090564368729448798347071888599082697925548816136534914294743189351210381264351890482883294258204900770370624890882078403856299513383601920729325717811122601411524309539989988487054976984560380489309188703262816790062426261963972516775789361239520448238340781085791547500756443773100521949115317792377475090464703764347727468767413632760607906264219 false (.node 134579785235762206399056497113509569340785361859703398830546674042746321963740849293616082321101143662634071701787324991866377343724302959036316927420456123895192169890450823232646303898614906411888532580618462982387690279043941270241524415129513488855793399888511104457176688923339717064364557168352417458583149856988811843995244980109712188315569249 true .nil (.node 22735642045443 true (.node 17213426691 true .nil .nil) .nil)) .nil))))) .nil)
def atlas34Trie_12 : WordTrie := (.node 67703388249882910177363975 false (.node 214642078687885974248494381831120047686597344263997243577129751203389257837102899296922020391152842747722947787236168548266597857192553743041023399522011477988286516355700956938358296428887891771835655368745738356735976152486398947566566881467059255557754661553967266890 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680033355126850533147379012221888280316692816501665240841361567120341297868388004372440752460287724166572572138381003677880789477831946576420688985881915444665406942033725770782971787640244955725537221601729624540955173445659935312225634904169360840845750477746703946453806103029236504853797585185180760 true .nil (.node 11265 true (.node 766434888325602046876783191250143764002034917453216783 true .nil .nil) .nil)) .nil)) .nil) (.node 921452984096274452313280333220237559307236843939647406635594183844692270345137712345157835500305933523234217115735638376178275644661532944023962748620830766930566623605557673979418009870285370171643664997809600093862874505363379904034917908158057545344391212128424281519179 false (.node 524837799632310434526220498584754328502653170906458920319827357378750468817617175976259058815750658903061467369948723327951978738717857423081930991693842656609712076695773768753 false (.node 64670050622602097143962106328619817016761678704595644684701999896732155469237228973183186356087232072019579590720448519608999638235281754671010175671432321946597022423702556307310830739877589609473850969608147865818330312392936574884474295641064583474797530184 true .nil (.node 5861164034 true (.node 17213426691 true .nil .nil) .nil)) (.node 16480315235331 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 135316201055122773982790455579761195050017199728414450884833056152314833559569068174410276344185948720714399703289068777569995940039937304455578560436039151538456342603000073982947912170875232571896753817447452426876771926569662981363272999783090811534763248844066228020370082105213976643121562042523968211896938322156183121684941486558301 false (.node 2842979469936362271341170926251537586995571674360630186174232334301675433744404033464012234144959647860030503149500066202631105593752327242683879258683752453083213382252944650021720366450648704692072505032749349837613364281864661714560629731267552251211146189756150449683241812369405605315455866194371842902182543373636768679622441709192867472869898972179286555866745668257863156153597916083309 true .nil (.node 18542570810371 true (.node 17213426691 true .nil .nil) .nil)) (.node 92394935085226047798925946952152661790186320353760126361192329133478718501843526537916313628044700640300291212028112747469867711362173828865889233367293838970983979900388990145332839393811465511702659247640653771890785970008836738232236172251860643355644365635456379258409682830915054525410323695730747818603969750090249722034628496124675223927117676199993890803307446260301785410854617853218457184508376631856272816971408663666471810624555570498503633303331967 false (.node 4440998327773207945067212661163252899837375952552969420600815423416780478290901775092260067492410345905118107733293197979325378333214038041045335227225528093255379988347741630288210437840299420196029518634435245589920202494498892858273742071603351067474063464802342507595 true .nil (.node 23388686851075 true (.node 17213426691 true .nil .nil) .nil)) (.node 24211575504147558203803229750216263082106000784218649438299909743776390691412524192221773849924034285925542425916495522359799958845098218169925072108570626891034805452510934751216516109431329217115215957373619626013629172774486004025965245251759277290571602320123902711647861044175546044578220151633741491938366297442711374103029942493124598290072985721657380728227554107163431226885474439805014515450426956771409705303156 true .nil (.node 2290500015542361740869520826857290131420918187273751403745334526830844860773048362877103919086246213650732007988655543280119610166987204915672818976528101947381346566491494857958458448633323205133455783001277207863530797900752763641955199465046371393410400343870450413519264179278532519957372173317663896898956794481257041206973048145897000454735668119779870714109719980629512718902858176350303991043467461954927626113169118089417702480601120330170521966887252666733296154224766514509953469399084371407079676849239334846799524863322694641144495253341668608213997496661956016816518427765693174503022763090987035342479429538543652619198176122692786 true .nil (.node 901783582121767026625799193102318693793192051562814595427003639187180382081451265689930780558122532938212104759618942522054726391608657315638224402589047698592169260338966516220395743892562263797438434935202988877177254181635743973805022245899191712505940626171072754998090984251192796643517869977705107906392039886054826680263815595862572697978693099230777054627665570707070067207446338164409893246512666452572810885847581697854186817930155823453708864617068553178752591184028238981 false (.node 4598702638512932979270978848617899162989230765966156815 true .nil (.node 19056809630868293225092475652543760028683 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 15357762965092091172635973874169742681201867016735208810391672858398223453451854592950562850424617360218716664523271284285667104917780399612052835061977866055817869521261845505524450808584606697434449588191501474476513181180583323753627407452344759881205747595740764761742798621030125384373750868356969932039246966657676276569876371555784968457405379638825164230936927982329350125386972322745005664018638924025888499049298197733566877803326108371902376016994304138292045913729422559736915833143710768416928059417957041669990017638249426662087531527880837193279604011467404059080681306932150336676 true .nil .nil)))))))) (.node 4098597034107156998091978993308993786332892118151553457339257520888851 false (.node 2416535861596715797510 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786056727 false (.node 1865917114381707028338836011739714860989448812048772010095807452233027401647386738557475562543923244762375635223750001477630905085949160489530492768273978989616173 false (.node 13713535935413343411340159025557156975854356299111992151155826631966875490078778079375651830374350822847669309390183252436155169125441780833196742965411400120413141492377414171353901431787516263244770262743976526966432580964718961993188418 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821497472627725 false (.node 10703739856118463715012059570178821853317013190353955493695811482777313273392743437104168159274568161446304799472391216802679064672141697142695926216505883550583218478941653921429449534687979035640979279578995398898404969137696386587079783965110818679556374766254888590869457676756538833017484659017927577851485150806083978978457053178049641591574830646888889532167053451494163561 false (.node 33557506 true .nil (.node 33670468160340089643965690196582733950460297115570668214610954202555088008432199232809496623461580643155812209695 true .nil .nil)) (.node 5961847810 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 805889 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713799425034 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560307254292 true .nil .nil)) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true .nil (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil .nil)) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2211062786 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892819268619 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666179998317526611824879782823351148930556944 true (.node 4836884158379996202677255 true .nil .nil) (.node 1266143805530607354599239872355363889550320475438618806140290198513793745846278069621342832955849366064991663402783441095087448712602609896440735992873 true .nil (.node 641229347072320023790666069173935739735759991221471449125476966272256985773654780491200389330493287361061793308337935229726108407595026702858897527121361522835150502999532769332468786 true .nil .nil))) .nil) (.node 11631282517834818295698229566342705021543682184963045566001975675128385933192750474120120149892644780002659037598783965161974566806846704678 true .nil (.node 5314343649207488074560594802681742673034350128233917525047810055760813037554504932811616675821650926009776613750913747350744974982980472338140512348349098367904921747233839 true .nil .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 6238151132163 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525329732143994275284233945727385408117418914761793339700272005777628257311669275 false (.node 254430072718833557863207397564531121533681995590359262276184651921813919767123239898136 true .nil (.node 24454115640323 true (.node 17213426691 true .nil .nil) .nil)) (.node 11265 true (.node 1823522621099922658192756981684234478055638931304935802544374724936700486492744029638123719905918154195364812009488191078229325067475599060496948992819647258728836235380821945900720661106330708001235034737711012748287984574076026923491110987146151632489763816745625523161606030813577514222867311697974786755904967869945035303013883192544350 true .nil .nil) .nil)) .nil)) .nil) .nil)) (.node 4519602009091 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713798489098 true (.node 4836884158379996202677255 true (.node 1354173232781838759282088484694550238890089641262328064624041099771056096313545782915747985165192813379003913071606659900488739 true .nil .nil) (.node 15143476144727485569704778447341658749827531588188509245726011519740157315400726 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 7186963458 true (.node 17213426691 true .nil .nil) .nil)) (.node 68207402362260484 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true .nil .nil) .nil) .nil) (.node 82133710445447034038816387657017442984888301131836441324607148014094629878750473856126468015609800742413342629756406817 true .nil .nil)) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil .nil))) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 9288164971267595927711745889266713098835398354605913598939249961092995542597995074877988391099804849273329993252365800045945283158906064195602020826307934946426981096301347316244806229771981576623624425370001826798622434692544194151834784446899926082895772388424 true .nil .nil)))) (.node 780841572793253306726094438832124298464381810264159247 false (.node 901113101912293300961850508408834553062725574176420080724666039119381524 false (.node 33557506 true .nil (.node 206212958211 false (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil .nil)) .nil)) (.node 35521265900547 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 1855828642819 false (.node 19811877512724464394605431816 true .nil (.node 125953 true (.node 4836884158379996202677255 true .nil (.node 9502340931558404 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 304047235851005701203363804222186082497942425612813939193409040178127976873004566770943815196063640574673686085980583545057899218648372035898979627330965663496447525499107138284550068316827578898536568437835465322907153581629467110211641758218796276570021428150549676185276992825715686449570593154206436309946368041095895678317506315985518059938809834966649265066941258951300530864835497383896899152041628804404352148231737783069878071914605906543740 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 165785389579266615565181450716169 false (.node 274104037196214972690998247183436105429492665357 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 11592303618 true .nil .nil)) (.node 19056809630868293225092475652544045224971 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) .nil)) (.node 91013646257462276 true (.node 17213426691 true .nil .nil) .nil))) (.node 174514430442739640691441426646584060529143813965928899779829865955531148105387553978576583881326823764463430647092965571728147427341357572200825093458393642824712742356727108797607504487224896077054222972913299892811023726031672637053259710296645387306853389391951092993317270616355469287562398673719997324095995180312777555340129979868823618570979116421627798673067702875821160 true .nil .nil)))))
def atlas34Trie_13 : WordTrie := (.node 174514430442739640691441426646584060529143813965928899779829865955531148105387553978576583881326823764463430647092965571728147427341357572200825093458393642824712742356727108797607504487224896077054222972913299892811023726031672637053259710296645387306853389391951092993317270616355469287562398673719997324095995180312777555340129979868823618570979116421627798673067702875821160 false (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 165785389579266615565181450716169 false (.node 274104037196214972690998247183436105429491928077 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 7858252802 true (.node 17213426691 true .nil .nil) .nil)) (.node 19056809630868293225092475652544044487691 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 131980388023432196 true .nil .nil))) .nil)) (.node 62716921750510596 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 6296018196763810161056178292760598318184057538693212388405826050600153945210883884978154789437897023330337703920153431795409234089037465238082924570177738885792241791596978027505241789882981430913895666152895138592088964434151610758581026517716151417200754350640718200743571213505786465133691135058 true (.node 4836884158379996202677255 true (.node 187117892657617687226727884251475811012670102963214 false (.node 316020438983071315504139201227545787284239284125076692040188134418 false (.node 1046870816987674351922722968064944954890977826463667214180405910749823033550680122285270041 true .nil (.node 31053207663619 true .nil .nil)) (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) (.node 165785389579266615565181450716169 false (.node 274104037196214972690998247183436105429491422221 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 5366098946 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713801116682 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475652544043981835 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 90168980742036484 true (.node 17213426691 true .nil .nil) .nil))) .nil)) (.node 42445018024158212 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) (.node 764215883611026834954818567 false (.node 19811877512724464394605431816 true .nil (.node 177153 true (.node 4836884158379996202677255 true .nil (.node 13162409242123268 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) .nil)) (.node 13482028323841535617300907261702401913509729239894823888282293364932894432899390171451529660652718454401480656610602882844791594505114556215840304657833089045643145579349466527493855999638389098324918727556297786 true (.node 4836884158379996202677255 true (.node 187117892657617687226727884251475811012670102963214 false (.node 316020438983071315504139201227545787284239284125076692040187653138 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867787140119 false (.node 2896870078811131503881579295634833495784297496061946441062550355370712640905418385679341264279392469033202553679251543079398806874656857263269937869529891723217147027973542402190422851856818604863123255465887903438408102579224396581712156083231555069402593348007119645720795878073036557148853958203265976608830069119990816440872948685470572575137100952241303671275476160020505218277370467716205 true .nil (.node 7547786242 true (.node 17213426691 true .nil .nil) .nil)) (.node 21189076198403 true (.node 17213426691 true .nil .nil) .nil)) (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) (.node 165785389579266615565181450716169 false (.node 274104037196214972690998247183436105429491082253 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 3679482882 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713799996426 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475652544043641867 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 61872256235084804 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil))) .nil)) (.node 28930163484619780 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) .nil)) .nil) .nil))) (.node 1871970515708308594324303779655569451422276652969197247164644517580814591659178618899565431258223426190266821842828320 true (.node 4836884158379996202677255 true (.node 187117892657617687226727884251475811012670102963214 false (.node 316020438983071315504139201227545787284239284125076692040187315218 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786658839 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839889833003 false (.node 817578427000326610852477674608201127916196786900176687181590346157106069431953071383774257848021751739103229891909076565237024669091520404109929656564551736407360508405563516396263971109667818369680619394370983609630468353038484544 false (.node 33557506 true .nil (.node 378307309121522316082849692418611655059438376239615437186187632984469664273686025048226485295928167925813504408942834046015011743339500556985878475636567832039429716503657362664280804637724822216843092169515997054320784695860955658124688730731414612223087430389300763934491879038377669319965150202152494402410697957202524634973462284205812508009305878883818982099660361974312612685351824315814295153660880193398169930868 true .nil .nil)) (.node 30812630760451 true .nil .nil)) (.node 5139551234 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 430100999613400620627840764567137183495378162439922526890092357620573416327010189802175146323249928866845 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 14590034521091 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 12749387092043208481959619697747506118190507820822013851471820272033795512903228853781169228647948840720775747956940649668578561699732457566763585830359493940243076108016234032984493107 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) (.node 165785389579266615565181450716169 false (.node 274104037196214972690998247183436105429490840589 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 2471183362 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713799259146 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560306963476 true (.node 4836884158379996202677255 true .nil .nil) (.node 130994985028035588 true .nil .nil))) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true .nil .nil) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil (.node 282842121323643823093956618594462005833703417270923922872704021838521685239039280485569691337578753052835780689732293318712009189845819589698764486507740601515016354161612085086674615224839689950863170498871143959611 true .nil .nil)))) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 965542808472360414665608676518926476151245365734290053013031475541245445184054412382237032614166701422178753572057572864035851080128931578909093710889 true .nil .nil)))) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475652544043400203 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 41600352508732420 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 20483233318159364 true .nil .nil))) .nil)))))
def atlas34Trie_14 : WordTrie := (.node 2158235063550078416483249745933898245899578780998920441763480463424016300169742239271377169475697294564504175716256346782479917040796709 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) .nil)) (.node 13513823281687556 true (.node 4836884158379996202677255 true (.node 187117892657617687226727884251475811012670102963214 false (.node 316020438983071315504139201227545787284239284125076692040187079698 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786320919 false (.node 111217326783043565055062533124668291866150427582786799078929868473591053584062262687532637270922854230545499040123036225281121908519780663318680839889351723 false (.node 817578427000326610852477674608201127916196786900176687181590346157106069431953071383774257848021751739103229891909076565237024669091520404109929656564551736407360508405563516396263971109667818369680619394370983609630468353038484544 false (.node 33557506 true .nil (.node 319720211447957622988713183190224821498068853773 false (.node 648247786182744582702488391795013583721712441161982819909935536300933433154288618272541369482339428873798036051141928141049737571088136777107313348541063266698798704510463316159068138674798908373186963644889566951700549392142592419314175455786643635401257122228041421664795996260249202598160490067673647609511952743098877917932450605177344471916265067789837374459155057767 true .nil (.node 9083358210 true .nil .nil)) .nil)) (.node 20948499295235 true (.node 1025 false (.node 33557506 true .nil (.node 430533571248138029951258125827582195686795255568528686427134618911713434803003542541544642558332736916823763795558078175889702593317640892817543794362311432547809435141488008963296832952019779109614579904763539629227421438520122132473197971221669289179880623176 true .nil .nil)) .nil) .nil)) (.node 3528457218 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525260970864721368759595046188826711588507435179982985039175164091716715474322459 false (.node 33557506 true .nil (.node 19056809630868293225092481564892820214795 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 9709567159299 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 25636017299497164525329732143994275284233945727385408117418914761793339700272005777628257312306203 false (.node 254430072718833557863207397564531121533681995590359262276184651921813919767123239898136 true .nil (.node 37239815029763 true .nil .nil)) (.node 11265 true (.node 1018766710508675825337120656978354838785369826210463753139969024968584676056200220625601561 false (.node 288300762079953925 false (.node 33557506 true .nil (.node 430533571248138029951258125827582195686795255568528686427134618911713434803003542541544642558332736916823763795558078175889702593317640892817543794362311432547809435141488008963296832952019779109614579904763539629227421438520122132473197971221669289179880623176 true .nil .nil)) (.node 693224177506246241757751553327049059445307294056976593236031422390903231658311340778702351828701627518025552566415932149643088339975076665574897803280649991101746591901645031801462459153144909988139805452747656655740305479394697007860801 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) (.node 165785389579266615565181450716169 false (.node 274104037196214972690998247183436105429490680845 false (.node 296277874981422415197038292106606397309988274528182802514376041187343746328636611492335907069564182072349 true .nil (.node 1665635330 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713798753290 true (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 902621516271083686930225995024544260859595735719132838282753560306052116 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) (.node 89183577746639876 true (.node 17213426691 true .nil .nil) .nil))) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 52669004477949971370086283613505918003076193466308214543662353426 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 52975672273805997689365228280893554721937268658147147667124820635484079474294665012022296 true .nil (.node 1250803299572612150275624360986621266783673227441218841472742885505093188061307917490615056245121652255100019684383 true .nil (.node 282842121323643823093956618594462005833703417270923922872704021838521685239039280485569691337578753052835780689732293318712009189845819589698764486507740601515016354161612085086674615224839689950863170498871143959611 true .nil .nil)))) .nil) (.node 466870801799016461239191576590544207835961069891645648436182529213110715386901 true .nil (.node 10500427154558425043613706913306153042212477498103905688316903643559957442827018234460036313134340781084 true .nil (.node 965542808472360414665608676518926476151245365734290053013031475541245445184054412382237032614166701422178753572057572864035851080128931578909093710889 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 4810989767569533911100643282035888151556135267396735456721955463671501057461728876280266321477887618483885181983 true .nil (.node 439071838702763562790649120465057724146938812540304487642551175921098901957727814864841820000885587111633908800800886925164995682432015773679792680229667894608472813333690809924511007932804698185694258011260498136110858417471123038883631890044831501608453995689199544970032737950946024390989405014058197623156442012396221711565092843570795900576907714101369555129719444212839 true .nil .nil)) .nil) (.node 3607729706093064969355541064732873704807496106887129986219815527061412166582223775380830014402110394825034171944769494674225925488810802035370803460291134930142159494978042467301152468730110355892314621225025089813307792676383237160958427294086880453215128091649728536552499312129720738353525385493704025497758745310569028124354745146834439517567930674763693821028 true .nil .nil)) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil .nil)) (.node 595754420491065494303040530837761737683449212150113109180431381927902416877785481331968553682342625458927227036475533104582153422608054257893933023591029968372185621847344838919434715418742096960591343668601568448482364 true .nil (.node 9676737125566567905847514795220177609631835133671063817687990530124115908857921048335828304897161609145097796100911590105365303649286910811979557435799741844976041102533068235286203721628586649804880301909092899672585737362459295585203653698 true .nil .nil)))))) (.node 1379627640946696728146735480206762945221853372829906421832381656741293098256685101442557757142568113147823854802801977020384291 false (.node 33557506 true .nil (.node 102554495818614309074790488268730679628592369468047279391941738462323397674007925295297911662545947 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 19056809630868293225092475652544043240459 true (.node 4836884158379996202677255 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) (.node 17521817046946580399266948418082696117133754346643323541286743975472809897884991217369892517841947 true .nil (.node 28085497969193988 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 19705814087964809140050620693353842790691425770500120069430868657586532386806067034583413393763935708021797880335392 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 15696543302898692 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true (.node 187117892657617687226727884251475811012670102963214 false (.node 316020438983071315504139201227545787284239284125076692040188167186 false (.node 1046870816987674351922722968064944954890977826463667214180405910749823033550681119036533785 true .nil (.node 31878084731907 true .nil .nil)) (.node 368612307235798563907685728713692779361083867769938331890853350418 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 412587961479312926363492789973037351814035058933937236176799139832035633529877 false (.node 338195575627465531478310002297854732387227986652702441566710781581213912185591668535607225226291325577470938914780072025122 false (.node 524837799632310434526220498584754328502653170906458920319827357378750468817617175976259058815750658903061467369948723327951978738717857423081930991693842656609712076695773238321 false (.node 42199177027335622734732839444470957317464543181507096610022987607983886741462787906408353401017099497635341566148551076161885256912766014343190118964976681747225699722811470854058733999247742162780318336057 false (.node 1122730136355696528142328820463354287839195037791246 false (.node 6971861764002157749721541415596529452543293825719416091805464674337307591093086644974267840715576271952091830102885018253035124820288590915760095550961905480885229552864914245896763467341911189265979663299623108971454721746046339880859871736417060617369185425828960543251956419128088686472018758322335662246658809038412711002 false (.node 33557506 true .nil (.node 44755728909908680782721956073586100555679760335648490924429860156761358986148748473103836693603991941659288216381894750761145671219180479889511765033 false (.node 12909418834059555718918012802995930880188005153762221615021200507317850207839797018627830771189325708373175858913096364536513227939180304255606279420913415740888700043357317267179450470433843106333016010467971873179734604954029587012458184584052204090330679090090211808480092872966906476023324095190972346445794922449218767658909664805115296893097960656756442757771330923882994309704700251994007138436662159506120645234745167225689542866200294655720477704024225972628334597291200531699443596327673172639280739810236545503354142530760973111101070160728898062457591623359401119 true .nil (.node 10140632066 true .nil .nil)) .nil)) (.node 1399809 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713800682506 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 78056692248036529049978780272820402321980428 false (.node 415648835142215582738473251356772001276048299602563627853656671818293497965518913040627094720258455777640876732666974914077426739411046151740213329171058147286689116593379637297357798765240183634095899694733210391054030261320526784264082772443849729079155261870215906702550843443256496695347546821256058201093424809048 false (.node 33557506 true .nil (.node 44755728909908680782721956073586100555679760335648490924429860156761358986148748473103836693603991941659288216381894750761145671219180479890291907625 false (.node 46798626761829921116381964338875301702751247811501233891202289599443898278928972457357257413189617695679735019450071927941218594504952231266358950622528961046716610808681503623043840680502440528296060127588310921718128218376517068475662841954083435533144248305415104614891065130677573826888615343614456991273718830903792104680660242217971876529255478285244917526771864382814507406911333313690215470408946461000225051025230228927440795749371581083749508854988384050171304993509336488323820313901265991907617684591196383679854442344009839131310929828798223355035 true .nil (.node 10149024770 true .nil .nil)) .nil)) (.node 23526176154627 true (.node 17213426691 true .nil .nil) .nil)) .nil)) (.node 3192820738 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346902723664721908993079861438011238108002133975764467243438946875986674713 false (.node 33557506 true .nil (.node 2667649323338787602348444227790004048089966793993025477196565875814042030939385203904142182684182640413003457568996831820079426242064268252199 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 11265 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 8850280016899 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 213899221110820790035895160726516082798090475990574441439746456273856506326754806660450674037490161360799822398678083621415062965544167564804623479353337758292101561427846260180154298377296949 false (.node 15118169151212557765589973739284833604996808506681821801055158666170313312570390 true .nil (.node 34558882737155 true .nil .nil)) (.node 11265 true (.node 187117892657617687226727884251475811012670102963214 false (.node 14543559005082693064111089567933915296154580553559219861337414443132486522226428764454435673297148825133235337607507760426683679703976185529417189414121345792014166253876456904540219803113566623414102595449564224853628681034422916538838640739470242674335341999640810648932782841721431180022190970295270785795228056346135968395532521743457606172910290961464104597100324185967720 true .nil (.node 19056809630868293225092475652544042894347 false (.node 4836884158379996219444231 true .nil (.node 496558181495401762889386153229503102574725156412376350823570916058851900587220255625085265128247704561942467715190113035584549534929442813969906111478311168100039657086190781276486971421984929789219308181745290910173693895120756737604610334396208973396547117537695607709873983742321907431169507813654079322469176484722379865 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil) .nil)) (.node 5103902172163 true (.node 1025 false (.node 33557506 true .nil (.node 2667649323338787602348444227790004048089966793993025477196565875814042030939385203904142182684182640413003457568996831820079426242064266920999 true .nil .nil)) .nil) .nil)) .nil)))
def atlas34Trie_15 : WordTrie := (.node 475681533331401280707364894030266619494555266938238844846600069748745189357392009824446521030682 false (.node 139575754321584322177063660101198939553342008797198874532340977908953334605010930247807507858934587956031073654258545160501711422421566502 false (.node 4836884158379996202677255 true (.node 19705814087964809139988042948164369429142820317972388565390545348610195172983822133079699215346523619585053088025632 true .nil .nil) (.node 165785389579266615565181450716169 false (.node 157164307486702530388638134445436824929725098015980825479380467362320992926392273420046329460022734218537163982956280114986061906293624071456120897539114 true .nil (.node 19056809630868293225092475652544045380619 true (.node 4836884158379996202677255 true .nil .nil) .nil)) (.node 96504023764827140 true .nil .nil))) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 3139317302581666179998317526611824879782823351148930556944 true (.node 4836884158379996202677255 true (.node 766434888325602046876783191250143764002034917453216783 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil) (.node 641229347072320023790666069173935739735759991221471449125476966272256985773654780491200389330493287361061793308337935229726108407595026702858897527121361522835150502999532769332468786 true .nil (.node 15172802406717742296110142273855392030243419542172735742237787489091294067418930410680939180876245824640373458673709929315733565259481334583936245795111332956592317333231451666674661167206902082942842953544761 true .nil .nil))) .nil) (.node 5314343649207488074560594802681742673034350128233917525047810055760813037554504932811616675821650926009776613750913747350744974982980472338140512348349098367904921747233839 true .nil (.node 122650097597203183554539278470630788684450146836252625207685267104730466596184682479134979226417462318341305609994272370607791121555946182808283566906789746175950150887191014398304288970611475100726 true .nil (.node 11256676519032257246658383873977928178418551802899513746455710672494908338096603094690813440042935411995817196240002182011093041669389612986621386611710061045071922598871631726670625886248836848397220616478938212743998459113755186832359025134659 true .nil .nil)))) (.node 82133710445447034038816387657017442984887429072664372787010364245113783197944453916554454910111878577483783033998806049 true .nil .nil)) .nil) .nil)) (.node 4469027689304772649001790902469942214527384752728777386676322876097888622910134768420671250567603213956405344108317861562593542103913804948338980968057970878052101400132655 false (.node 2813048519565448579252828619859389936041792405509165375095038971730864579309263812206595466461937828706120911545144994816455798466677315382051637638354017639792278632381605376393325842468174630539470663474120219008060 false (.node 264704127775025841299725333521560007324062344584045971667815174068020610707455979293123487680698057765073663457232308267314754625154378297391255809499354844883404969474538661854756500592249597322704167284633829926843655258089237979547604445910653535573128667616329 false (.node 21454400415220173537493023426494459298812596784612399164259697678268800685802459455700342704690358932664414045056443461166311278680839773732160391219443428314309806661545435919394468951537213194975348736087996593996639679475046496920986232273199763794778399260368282525977543705440985597084753 false (.node 1122730136355696528142328820463354287839196246254606 false (.node 3580510617905550528705112977384307795019507837618515754839521843246615671290070844875920339612534016864471288992071413359055334469283265294205079679517481040094766789069553192732835193857828997507086504130248130091503417899021390126649427367806673583308431051989695306127839913698327740573122535533652301612127385764116841818354651543769979938371337902949064754008608036232539583279432582766764278877960492026994 true .nil (.node 2006017 true (.node 17213426691 true .nil .nil) .nil)) (.node 78056692248036529049978780272820403530443788 false (.node 213461558878601182879086038780142256918597321045418534734288928757940282029039887078223930695034885761373799809513428166851780770804850774118752584428439924217424354996801415486149224483222789665385435654464305161305448150881179225348269321260357585021037609283673755415703642140615802078435646794047556422765859763001430149974243462502874370921168549998255010862521976707002481483822193516289432188095600 true .nil (.node 33699696290819 true .nil .nil)) .nil)) (.node 4585741314 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1528025704592297346901644845606056293247171263456929124101957108503111266345525996158979097 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 12905937443843 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 187951983690921276983594866128301764258872586162043733358568436739007819168382285084670920002701306722624626165934717364436007816857703108146351486873661720930971930757895186840101874383325457870384629947945096760025426839709751320806536995139079063384154587416777613810672857794865676340664044206217584048590098321078480487996520135125767237226466401 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 7166140982275 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1164578131874164266568599109224768039231809521760653356442738704651802185954304862505661332675547691099212246987214096427368635035242126764420303914353643161211396888858419720700156728609620060418442106259049712560533557747578909760 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 12858643671374503870515695056255912645057406773613491612967953 true (.node 1025 false (.node 1180879921479503852550 true (.node 2049 false (.node 187117892657617697609677674989172192665356361415694 true (.node 4836884158379996202677255 true .nil .nil) (.node 467510822388793696772501462823659949470606731852082210680107962941734384887287699762769145185508267226280209766082274187000676027814781788466238126186140987008998595789981979339288188889303038952977251697858880101018245604827123197489886847278056292465532491171866508362 true .nil .nil)) .nil) (.node 3814100872252963276221784299329044515249704557828323298157006603074172058357375227512629733789066032678752430793945308585461715180431912251501684885988079114962300110114798309285712097745572306656427993795712152432097375438176640292080118338246503074984524871 true .nil .nil)) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 45297857735822196241190186653327844017188643844388577247943440090269804579465631772518701639333974454422557 false (.node 62398363172273299212618051055964526825605501321772766958499307081092776867786155031 false (.node 1865917114381707028338836011739714860989448812048772010095807452233027401647386738557475562543923244762375635223750001477630905085949160489530492768273978989771821 false (.node 1252647201450173545452261307724627831418321958791782163931666097317432851179832891809285663115402616466633833014715748495720195772055909796328227153394150693706733940256647767289693937427887946367709037546397811022589517577010529549835096515916834023840353177935132832946935079816817743 false (.node 10703739856118463715012059570178821853317013190353955493695811482777313273392743437104168159274568161446304799472391216802679064672141697142695926216505883550583218478941653921429449534687979035640979279578995398898404969137696386587079783965110818679556374766254888590869457676756538833017484659017927577851485150806083978978457053178049641591574830646888889532167053451494163561 false (.node 33557506 true .nil (.node 33670468160340089643965690196582733950460297115570668214610954202555088008432199232809496623461580643157800926239 true .nil .nil)) (.node 7254094850 true (.node 17213426691 true .nil .nil) .nil)) (.node 1002497 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 997083295739271143503548713799826442 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 3619386427930762640901125512744647614010107226418445295550079552298254791701 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 2764866562 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 139575754321584322177063660101198939553342008797198874532340977908953334605010930247807507858934587956031073654258545160501711422422565926 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 215732242341683068328706206979770551307100231573790888063372544347155 true (.node 4836884158379996202677255 true (.node 12858643671374503870515695056255912645057406773613491612967953 true .nil .nil) .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 7750382408707 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 1761693694416488942096361010798326002512094420994548151230834669339424389172587313907782617604506097350585374 true .nil (.node 11265 true .nil .nil)) .nil)) .nil) .nil)) (.node 3123453333506564002142031412675278955235223755356815579247337172322866650023248793105042137775349587139832842327249360798546663968482662211187175118859325855567098425755116578342251835112807628638047832191597821027040134540386482659473649713138864252799937607 false (.node 1397319507732366737233670169083949728229880058661570415470910760617307575999502017184164446901628324610882244569724976392873542188514859433421213588600865593379829697555882788134559019819344198101401451964152207285571684880549327245240337509714429409269967438964101779210780686142055622876349924830485588 false (.node 8021580292925966167393714017481182178305707088691198756131331565543789980634501534319882531231709937014226418840129672996185859663742957057733352626589305633019934290078331424751657479918891573660882269180921493911009447517629937543959880776972382596480453007728523281644385392864925686381134818098093119775244585096169224023535548455101701215 false (.node 656767011341963782173829853281014694474532160606686288560492223826534547835147529926552861042865632474416828991512343024097382059071936091687200226702762375061603306943384038970057150383804594569920450815369717475819571818547627808222748502239158213578199813075973559468974564530098698386058071863269046379828694371068693308940513676369000738054177745236245148586616030311 false (.node 1122730136355696528142328820463354287839197933106190 false (.node 6605494229151008105600047427698308669358056935434264237238521234749216323038464152713836712077936671564642089435032455965462860613731531100928204492199288517442431190798680014369522151485608222254076751992668958813297515175908629611131076104336378304237400830933811716677277712660317106840766147603178295925383921349954426154365475533074177671973506467829559265039874200981591633726874381441411977394256806334706765589215341100138505749026595995670224490256204218417783180062154034310 true .nil (.node 2909185 true .nil .nil)) (.node 52956987908272679933042933165905212174925988671640172919162259661153484153431287174802325644159729201557182229332549695959004744322037378782810120519904005023927764955501136868158848188078264163498809825777200144274077356973577500398617926094124089487468161833782682499227401959535367765081669042799407433396046887373513817361170031385906921363976509569193607861174368016885714060955237276538847410622703127860581773586710060936073301394241622699892318950656791818871045505766891537093057637596072024810341398338288487568 true .nil .nil)) (.node 6649945090 true (.node 17213426691 true .nil .nil) .nil)) (.node 18611340626947 true (.node 17213426691 true .nil .nil) .nil)) (.node 10465666016259 true (.node 1025 false (.node 33557506 true .nil (.node 14337 false (.node 579171765595722680033355126850533147379012221888280316692816501665240841361567120341297868388004372440752460287724166572572138381003677880789477831946576420688985881915444665406942033725770782971787640244955725537221601729624540955173445659935312225634904169360840845750477746703946453806103029236504853797585184654424 true (.node 4836884158379996202677255 true .nil .nil) (.node 11265 true (.node 766434888325602046876783191250143764002034917453216783 true (.node 4836884158379996202677255 true .nil .nil) .nil) .nil)) .nil)) .nil) .nil)) (.node 921452984096274452313280333220237559307236843939647406635594183844692270345137712345157835500305933523234217115735638376178275644661532944023962748620830766930566623605557673979418009870285370171643664997809600093862874505363379904034917908158057545344391212128424281377867 false (.node 524837799632310434526220498584754328502653170906458920319827357378750468817617175976259058815750658903061467369948723327951978738717857423081930991693842656609712076695773572145 false (.node 941073094474298663320399738275152296653856737315009299850527894111759894720121941255393705157435500179702351898892790189842338997336362876682108263360457523181641917089328581748280423051293322488692515902339769903022247488740490733245304664030037061 false (.node 437800617120975463970604020428621766667989530000467797326303848129644596575590410865163998409626841008287301802340809281180506414435942511543582433224823811624918499008827032444230285163669826400089334106790138243200973886052558279309892422556966832993434003104369294968746308433350012902848742408107498556800391425653101511584707810021405308780568110813882502977227241923715847530388025867442278039086285116984085244727109609589591445667415107096375737751470249331563003514425881219373338957816715263216947768127992418633232730706871870054806482821614909910305030714126928227513576370584930041691193324073698947945954571644119757379506286633119992354095186326280540272558202822768474673484371541390187149825788376691588563745525940731194350605900236200961283246194794299254203750696589224871283486979117836542993175144642453997927885533958997484520812452385053616655723007643300154146002255850897044044845406852939956939914465598868134876021355304525350784927255289610752979507139287041974934503032847260044727941812300287260 true .nil (.node 28819161768963 true .nil .nil)) (.node 4795517954 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 13387133215747 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 135316201055122773982790455579761195050017199728414450884833056152314833559569068174410276344185948720714399703289068777569995940039937304455578560436039151538456342603000073982947912170875232571896753817447452426876771926569662981363272999783090811534763248844066228020370082105213976643121562042523968211896938322156183121684941486398557 false (.node 41370796242501270482042614112310367447143241215390010419275965749717949565738731085206560006844806017179951641439402973666890547519903735413156089761232614591182404288744796213311497797995233918366611833811466201406632379539436976695442422806337013770988359316196153663378817325711215457929296334541458678754607439239578797127213936025405818841971616670769967544281763086588225807466 false (.node 245563813126212519375738767245215336120763565557719400821829136372933310987902275372005438849190924727760722683244489873302884321828927075811338113560192042362403396182354535903089947801895738790233762783233632228687488694569408071332055041644308457264442750262993453423136015979327995043615251694083245536445757369128850682181329388215079915673129134598199938667387393773479016405690400365257794691540255612605872208602229 true .nil (.node 27066320034819 true .nil .nil)) (.node 15414861261827 true (.node 1025 false (.node 33557506 true .nil (.node 58731522 true .nil .nil)) .nil) .nil)) (.node 92394935085226047798925946952152661790186320353760126361192329133478718501843526537916313628044700640300291212028112747469867711362173828865889233367293838970983979900388990145332839393811465511702659247640653771890785970008836738232236172251860643355644365635456379258409682830915054525410323695730747818603969750090249722034628496124675223927117676199993890803307446260301785410854617853218457184508376631856272816971408663666471810624555570498503633303145599 false (.node 4440998327773207945067212661163252899837375952552969420600815423416780478290901775092260067492410345905118107733293197979325378333214038041045335227225528093255379988347741630288210437840299420196029518634435245589920202494498892858273742071603351067474063459956134186059 true (.node 17213426691 true .nil .nil) (.node 19092536398851 true (.node 17213426691 true .nil .nil) .nil)) (.node 352324794281558689600252979292654535414563736183025313050892287629196517684795605487623453517503138368564285715059603133119525720323118994855395752653867048371973294015492643683923468189187831261591286709497502685024361894094705407419900369885134238437918281417280416814142678692231799426055224490610147650853705962693658862598094019531339265669128300529808340481068503972542111687441857645244665261276924005489 false (.node 5021901538964375903175091114653073537135931208735177333627844651719400040852098185982689870654677006167945777898376855554472014653548210347909281305771604256410278296936420442781727589690434327854546779291250754151431888066121993407623002623549590282340699463999338630319977075404847195027122662593917522926499060443621700675741035809522807186526874378088321639891293425932311610075005111604741650077415489376355251491391684748834588110954122399816211614122730921089 true .nil (.node 22323232877571 true (.node 17213426691 true .nil .nil) .nil)) (.node 33331162056745404564855865128007864862169927615814251530469257367525204037855268148663219749669169158016040571800193622477230531032360230393137593295659490793788377290060377824679867606512899585264033274161588747862417918815521459938539184295897887108882428494259517370945310966323195606781114086591171463063172915735879232044288774281405501165655268702246695671197375932090111293696946469576563555797728796532139329256738973918512092213511937445881223057036588823150612795503788431378102823496510557118449314282615303044433310618081226728747355130932826551928846990077814797645528273506980251157405481950074832165838299821824367973551 false (.node 134579785235762206399056497113509569340785361859703398830546674042746321963740849293616082321101143662634071701787324991866377343724302959036316927420456123895192169890450823232646303898614906411888532580618462982387690279043941270241524415129513488855793399888511104457176688923339717064364557168352417458583149856988811843995244980109718374872568929 true .nil (.node 27547515806723 true .nil .nil)) (.node 901783582121767026625799193102318693793192051562814595427003639187180382081451265689930780558122532938212104759618942522054726391608657315638224402589047698592169260338966516220395743892562263797438434935202988877177254181635743973805022245899191712505940626171072754998090984251192796643517869977705107906392039886054826680263815595862572697978693099230777054627665570707070067207446338164409893246512666452572810885847581697854186817930155823453708864617068553178752591184028238981 false (.node 4598702638512932979270978848617899162989223926288839695 true .nil (.node 19056809630868293225092475652543759621131 true (.node 4836884158379996202677255 true (.node 194548402498834978734724126518671008770321257583979879025249540737297230971269755426918062226705421599428906172061508809896635460210923727382535022083577435201863633219725833639638630768075830079958472802555563515557383031942225447581959654749214673945195262933276834217856627227383515440642060083070809723443159884464160900943728484338531285094962901760710052924490498410737357826126059312885839536420819697461223583246294457383375684346483802978048750768368629756268989513804414479529273214225754029852463522775104044270287955972460000051051726909113510904956213921243527909313697 true .nil .nil) .nil) .nil)) (.node 15357762965092091172635973874169742681201867016735208810391672858398223453451854592950562850424617360218716664523271284285667104917780399612052835061977866055817869521261845505524450808584606697434449588191501474476513181180583323753627407452344759881205747595740764761742798621030125384373750868356969932039246966657676276569876371555784968457405379638825164230936927982329350125386972322745005664018638924025888499049298197733566877803326108371902376016994304138292045913729422559736915833143710768416928059417957041669990017638249426662087531527880837193279604011467404059080681306932149724324 true (.node 4836884158379996202677255 true .nil .nil) .nil)))))))))))

def atlas34Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas34Trie_0
  | ⟨1, _⟩ => atlas34Trie_1
  | ⟨2, _⟩ => atlas34Trie_2
  | ⟨3, _⟩ => atlas34Trie_3
  | ⟨4, _⟩ => atlas34Trie_4
  | ⟨5, _⟩ => atlas34Trie_5
  | ⟨6, _⟩ => atlas34Trie_6
  | ⟨7, _⟩ => atlas34Trie_7
  | ⟨8, _⟩ => atlas34Trie_8
  | ⟨9, _⟩ => atlas34Trie_9
  | ⟨10, _⟩ => atlas34Trie_10
  | ⟨11, _⟩ => atlas34Trie_11
  | ⟨12, _⟩ => atlas34Trie_12
  | ⟨13, _⟩ => atlas34Trie_13
  | ⟨14, _⟩ => atlas34Trie_14
  | ⟨15, _⟩ => atlas34Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas34 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas34Trie c) ∧ w = decWord ns
def B_Atlas34 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas34Trie c) ∧ w = invWord (decWord ns)

theorem Atlas34_inv_iff (w : Word) : B_Atlas34 w ↔ W_Atlas34 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

def atlas34ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 48, .neg 54, .pos 1, .pos 48, .neg 53, .neg 71, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 73, .neg 48, .neg 54, .neg 59, .neg 66, .pos 1, .pos 59, .pos 54, .pos 48, .neg 65, .neg 77, .pos 1, .pos 65, .neg 48, .neg 54, .neg 59, .pos 1, .pos 54, .pos 48, .neg 64, .neg 72, .neg 93, .neg 99, .neg 109, .neg 121, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 48, .neg 54, .pos 1, .pos 48, .neg 53, .neg 71, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas34ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 13, .neg 18, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 950, .pos 785, .pos 650, .pos 538, .pos 71, .pos 53, .neg 48, .neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .pos 72, .pos 64, .neg 48, .neg 54, .neg 1, .pos 59, .pos 54, .pos 48, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .pos 65, .neg 48, .neg 54, .neg 59, .neg 1, .pos 66, .pos 59, .pos 54, .pos 48, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 82, .pos 73, .neg 48, .neg 54, .neg 59, .neg 66, .neg 1, .pos 74, .pos 66, .pos 59, .pos 54, .pos 48, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 95, .pos 78, .neg 48, .neg 54, .neg 59, .neg 66, .neg 74, .neg 1, .pos 79, .pos 74, .pos 66, .pos 59, .pos 54, .pos 48, .neg 88, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 96, .pos 88, .neg 89, .neg 448]
  | ⟨2, _⟩ => [.pos 107, .pos 98, .pos 92, .pos 86, .pos 71, .pos 53, .neg 48, .neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .pos 72, .pos 64, .neg 48, .neg 54, .neg 1, .pos 59, .pos 54, .pos 48, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas34ObsM1 : Word := [.pos 1]
def atlas34ObsM2 : Word := [.pos 53]
def atlas34ObsM3 : Word := [.neg 48]
def atlas34ObsPre : Word := [.pos 3, .neg 5]
def atlas34ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas34ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 7, .neg 2]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 48, .neg 54, .neg 59, .pos 1, .pos 54, .pos 48, .neg 64, .neg 72, .pos 1, .pos 64, .neg 48, .neg 54, .pos 1, .pos 48, .neg 53, .neg 71, .neg 86, .neg 92, .neg 98, .neg 107, .neg 1, .pos 7, .neg 2]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas34ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 54, .pos 48, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 71, .pos 53, .neg 48, .neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 71, .pos 53, .neg 48, .neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 121, .pos 109, .pos 99, .pos 93, .pos 72, .pos 64, .neg 48, .neg 54, .neg 1, .pos 59, .pos 54, .pos 48, .neg 65, .neg 1, .pos 77, .pos 65, .neg 48, .neg 54, .neg 59, .neg 1, .pos 66, .pos 59, .pos 54, .pos 48, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas34ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 71]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 48, .neg 54, .neg 59, .pos 1, .pos 54, .pos 48, .neg 64, .neg 72, .pos 1, .pos 64, .neg 48, .neg 54, .pos 1, .pos 48, .neg 53, .neg 71, .neg 86, .pos 1, .pos 71]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 71]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas34ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 48, .neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 72, .pos 64, .neg 48, .neg 54, .neg 1, .pos 59, .pos 54, .pos 48, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .pos 65, .neg 48, .neg 54, .neg 59, .neg 1, .pos 66, .pos 59, .pos 54, .pos 48, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 82, .pos 73, .neg 48, .neg 54, .neg 59, .neg 66, .neg 1, .pos 74, .pos 66, .pos 59, .pos 54, .pos 48, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 95, .pos 78, .neg 48, .neg 54, .neg 59, .neg 66, .neg 74, .neg 1, .pos 79, .pos 74, .pos 66, .pos 59, .pos 54, .pos 48, .neg 88, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 96, .pos 88, .neg 89, .neg 537]
  | ⟨1, _⟩ => [.neg 48, .neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 48, .neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 121, .pos 109, .pos 99, .pos 93, .pos 72, .pos 64, .neg 48, .neg 54, .neg 1, .pos 59, .pos 54, .pos 48, .neg 65, .neg 1, .pos 77, .pos 65, .neg 48, .neg 54, .neg 59, .neg 1, .pos 66, .pos 59, .pos 54, .pos 48, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas34ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 71, .pos 53]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 48, .neg 54, .neg 59, .pos 1, .pos 54, .pos 48, .neg 64, .neg 72, .pos 1, .pos 64, .neg 48, .neg 54, .pos 1, .pos 48, .neg 53, .neg 71, .neg 86, .pos 1, .pos 71, .pos 53]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 71, .pos 53]
  | ⟨_ + 3, h⟩ => False.elim (by omega)
def atlas34ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 72, .pos 64, .neg 48, .neg 54, .neg 1, .pos 59, .pos 54, .pos 48, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .pos 65, .neg 48, .neg 54, .neg 59, .neg 1, .pos 66, .pos 59, .pos 54, .pos 48, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 82, .pos 73, .neg 48, .neg 54, .neg 59, .neg 66, .neg 1, .pos 74, .pos 66, .pos 59, .pos 54, .pos 48, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 95, .pos 78, .neg 48, .neg 54, .neg 59, .neg 66, .neg 74, .neg 1, .pos 79, .pos 74, .pos 66, .pos 59, .pos 54, .pos 48, .neg 88, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 96, .pos 88, .neg 89, .neg 537]
  | ⟨1, _⟩ => [.neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 54, .pos 48, .neg 64, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 121, .pos 109, .pos 99, .pos 93, .pos 72, .pos 64, .neg 48, .neg 54, .neg 1, .pos 59, .pos 54, .pos 48, .neg 65, .neg 1, .pos 77, .pos 65, .neg 48, .neg 54, .neg 59, .neg 1, .pos 66, .pos 59, .pos 54, .pos 48, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => False.elim (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas34Trie_0_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_0 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_1_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_1 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_2_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_2 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_3_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_3 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_4_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_4 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_5_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_5 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_6_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_6 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_7_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_7 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_8_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_8 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_9_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_9 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_10_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_10 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_11_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_11 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_12_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_12 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_13_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_13 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_14_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_14 true [0] m4_1 false [] = true := Eq.refl true
private theorem atlas34Trie_15_ok : checkTrieNfa4 m4_3 atlas34Signed atlas34Trie_15 true [0] m4_1 false [] = true := Eq.refl true

private theorem atlas34Trie_all_ok : ∀ c : Fin 16, checkTrieNfa4 m4_3 atlas34Signed (atlas34Trie c) true [0] m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas34Trie_0_ok
    | 1, _ => exact atlas34Trie_1_ok
    | 2, _ => exact atlas34Trie_2_ok
    | 3, _ => exact atlas34Trie_3_ok
    | 4, _ => exact atlas34Trie_4_ok
    | 5, _ => exact atlas34Trie_5_ok
    | 6, _ => exact atlas34Trie_6_ok
    | 7, _ => exact atlas34Trie_7_ok
    | 8, _ => exact atlas34Trie_8_ok
    | 9, _ => exact atlas34Trie_9_ok
    | 10, _ => exact atlas34Trie_10_ok
    | 11, _ => exact atlas34Trie_11_ok
    | 12, _ => exact atlas34Trie_12_ok
    | 13, _ => exact atlas34Trie_13_ok
    | 14, _ => exact atlas34Trie_14_ok
    | 15, _ => exact atlas34Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem atlas34_obs_diag : ∀ i : Fin 3, W_Atlas34 (atlas34ObsU i ++ atlas34ObsV i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas34_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas34 (atlas34ObsU i ++ atlas34ObsV j) :=
  fin3_lt_cases
    ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
    ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩

private theorem atlas34_obs_ann : ∀ i : Fin 3, B_Atlas34 (atlas34ObsU i ++ ((List.replicate (4 + 1) atlas34ObsM1 ++ [atlas34ObsM2, atlas34ObsM3]).flatten ++ atlas34ObsTail))
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas34_obs_pre : W_Atlas34 (atlas34ObsPre ++ atlas34ObsTail) :=
  ⟨⟨8, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩

private theorem atlas34_obs_p1_diag : ∀ i : Fin 3, W_Atlas34 ((atlas34ObsP1 i ++ atlas34ObsM1) ++ atlas34ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨9, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas34_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas34 ((atlas34ObsP1 i ++ atlas34ObsM1) ++ atlas34ObsQ1 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))))), by rfl⟩

private theorem atlas34_obs_p2_diag : ∀ i : Fin 3, W_Atlas34 ((atlas34ObsP2 i ++ atlas34ObsM2) ++ atlas34ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas34_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas34 ((atlas34ObsP2 i ++ atlas34ObsM2) ++ atlas34ObsQ2 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩

private theorem atlas34_obs_p3_diag : ∀ i : Fin 3, W_Atlas34 ((atlas34ObsP3 i ++ atlas34ObsM3) ++ atlas34ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private theorem atlas34_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas34 ((atlas34ObsP3 i ++ atlas34ObsM3) ++ atlas34ObsQ3 j) :=
  fin3_lt_cases
    ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
    ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))))))))), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 4` (`1^5`, coupled-left-square active `e4`) instantiation on `Cpl_R2L7_zc6e4(8109)`! -/
def atlas34ObsE4Schema : EmThreeFactorObsSchema 4 W_Atlas34 B_Atlas34 where
  u := atlas34ObsU; v := atlas34ObsV; hdiag := atlas34_obs_diag; hupper := atlas34_obs_upper
  m1 := atlas34ObsM1; m2 := atlas34ObsM2; m3 := atlas34ObsM3; pre := atlas34ObsPre; tail := atlas34ObsTail
  hann := atlas34_obs_ann; hpre := atlas34_obs_pre
  p1 := atlas34ObsP1; q1 := atlas34ObsQ1; hdiag1 := atlas34_obs_p1_diag; hupper1 := atlas34_obs_p1_upper
  p2 := atlas34ObsP2; q2 := atlas34ObsQ2; hdiag2 := atlas34_obs_p2_diag; hupper2 := atlas34_obs_p2_upper
  p3 := atlas34ObsP3; q3 := atlas34ObsQ3; hdiag3 := atlas34_obs_p3_diag; hupper3 := atlas34_obs_p3_upper

theorem atlas34NFA4_certifies : NFAPromiseCertifies atlas34NFA4 W_Atlas34 B_Atlas34 := by
  constructor
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas34Signed rfl (atlas34Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_3 atlas34Nfa4OpNat ns hpd.1).mp hc.2.1
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas34Signed rfl (atlas34Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_3 (signedOpAt atlas34Signed) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 4` instantiation for `Cpl_R2L7_zc6e4(8109)`! -/
def atlas34SideBSchema : ActiveEmSideBSchema 4 W_Atlas34 B_Atlas34 where
  obs := atlas34ObsE4Schema
  A4 := atlas34NFA4Dec
  hA4 := atlas34NFA4_certifies

/-- `[机证]` 34TH ATLAS FAMILY `Cpl_R2L7_zc6e4(8109)` (`42`c / `50` AST, `3,436` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 4` (`1^5`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic), 100% constructively! -/
theorem theorem_Atlas34_CplR2L7Zc6E4_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCplR2L7Zc6E4.isClosed 0 = true ∧
    utCplR2L7Zc6E4.astSize = 50 ∧
    (∀ w, B_Atlas34 w ↔ W_Atlas34 (invWord w)) ∧
    (∀ w, W_Atlas34 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas34 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas34 B_Atlas34) := by
  refine ⟨utCplR2L7Zc6E4_isClosed, utCplR2L7Zc6E4_astSize, Atlas34_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 4 W_Atlas34 B_Atlas34 atlas34ObsE4Schema⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas34Signed rfl (atlas34Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrieNfa4_sound m4_3 atlas34Signed rfl (atlas34Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 34TH ATLAS FAMILY CROWN JEWEL (`Cpl_R2L7_zc6e4(8109)`, `42`c / `50` AST, `3,436` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 4` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]` (pushing cumulative Atlas
    to `34 / 34` and `55,726 > 55,000` unfiltered words!), 100% constructively! -/
theorem theorem_Atlas34_CplR2L7Zc6E4_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplR2L7Zc6E4.isClosed 0 = true ∧
    utCplR2L7Zc6E4.astSize = 50 ∧
    (∀ w, B_Atlas34 w ↔ W_Atlas34 (invWord w)) ∧
    (∀ w, W_Atlas34 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas34 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas34 B_Atlas34) ∧
    SignedPromiseCertifies (decNfaToNonNeg K atlas34NFA4Dec).rep W_Atlas34 B_Atlas34 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas34 B_Atlas34) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas34NFA4Dec) W_Atlas34 B_Atlas34 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas34 B_Atlas34) ∧
    NFAPromiseCertifies atlas34NFA4 W_Atlas34 B_Atlas34 := by
  have hbase := theorem_Atlas34_CplR2L7Zc6E4_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 4 W_Atlas34 B_Atlas34 atlas34SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track70E1Atlas34SideB
