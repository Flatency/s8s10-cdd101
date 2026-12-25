/-!
# Sprint 61E Pillar 2A (15th Atlas Family): `Cpl_H7jK1_IterMyc_n4e1(1830)` (`50`c / `57` AST, `1,188` Unfiltered Words)
# Exact Side-A Closure `r_K = 3 < 4 = r_+ = r_NFA` Over Every `[OrderedFieldK K]` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* Certifies the 15th Global Unfiltered Atlas family `utCplH7jK1IterMycN4E1` (`50` cells / `57` AST,
  iterated-Mycielski coupled pure-`e1`, `594` pos + `594` neg = `1,188` unfiltered words),
  proving exact Side-A separation `r_K = 3 < 4 = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`
  with an explicit exact order-4 `SL_3(Z)` relation `M[-1]^4 = I_3` (`rfl`).
-/

namespace Track61EIterMycE1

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
-- ============================================================================
-- SECTION 6: 15TH ATLAS FAMILY `Cpl_H7jK1_IterMyc_n4e1(1830)` (`50`c / `57` AST, `1,188` WORDS)
--   EXACT Side A `r_K = 3 < 4 = r_+ = r_NFA` OVER EVERY `[OrderedFieldK K]`
-- ============================================================================

/-- Left-associated 3/4/5-fold self-application chains on De Bruijn variable 0. -/
def utL3 : UTerm := .app (.app (.var 0) (.var 0)) (.var 0)
def utL4 : UTerm := .app utL3 (.var 0)
def utL5 : UTerm := .app utL4 (.var 0)

/-- Iterated-Mycielski coupled driver `\x. (x^5) (x ((x^4) (x (x^3))))`. -/
def utDrvIterMyc : UTerm :=
  .lam (.app utL5 (.app (.var 0) (.app utL4 (.app (.var 0) utL3))))

/-- `50`-cell / `57`-AST closed UTLC term `utCplH7jK1IterMycN4E1`. -/
def utCplH7jK1IterMycN4E1 : UTerm := .app utDrvIterMyc utB4End1

theorem utCplH7jK1IterMycN4E1_isClosed : utCplH7jK1IterMycN4E1.isClosed 0 = true := rfl
theorem utCplH7jK1IterMycN4E1_astSize : utCplH7jK1IterMycN4E1.astSize = 57 := rfl

/-- 7-vertex, 12-edge `H_7` conflict graph inside `Cpl_H7jK1_IterMyc_n4e1(1830)` (`chi = 4`, directed `K_3` on `(0, 2, 4)`). -/
def IterMycH7Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 2) ∨
  (i = 0 ∧ j = 4) ∨
  (i = 0 ∧ j = 5) ∨
  (i = 0 ∧ j = 6) ∨
  (i = 1 ∧ j = 2) ∨
  (i = 1 ∧ j = 3) ∨
  (i = 1 ∧ j = 6) ∨
  (i = 2 ∧ j = 4) ∨
  (i = 3 ∧ j = 2) ∨
  (i = 3 ∧ j = 6) ∨
  (i = 5 ∧ j = 4) ∨
  (i = 6 ∧ j = 5)

theorem iterMycH7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, IterMycH7Edge i j → c i ≠ c j) : False := by
  have n02 : (c 0).val ≠ (c 2).val := fun h => hc 0 2 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n04 : (c 0).val ≠ (c 4).val := fun h => hc 0 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => hc 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n13 : (c 1).val ≠ (c 3).val := fun h => hc 1 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n16 : (c 1).val ≠ (c 6).val := fun h => hc 1 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n24 : (c 2).val ≠ (c 4).val := fun h => hc 2 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n32 : (c 3).val ≠ (c 2).val := fun h => hc 3 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n36 : (c 3).val ≠ (c 6).val := fun h => hc 3 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n54 : (c 5).val ≠ (c 4).val := fun h => hc 5 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have n65 : (c 6).val ≠ (c 5).val := fun h => hc 6 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩)))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_IterMycH7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, IterMycH7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨4, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
    exact (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge 0 2 (Or.inl ⟨rfl, rfl⟩)
        · exact hedge 0 4 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact hedge 2 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v IterMycH7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact iterMycH7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def iterMycH7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 50, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 96, .neg 55, .neg 66, .neg 76, .pos 1, .pos 66, .pos 55, .neg 75, .neg 106, .pos 1, .pos 75, .neg 55, .neg 66, .pos 1, .pos 55, .neg 65, .neg 84, .neg 135, .pos 1, .pos 84, .pos 65, .neg 55, .neg 1, .pos 66, .pos 55, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .neg 40, .neg 51, .neg 62, .pos 1, .pos 51, .pos 40, .neg 61, .neg 89, .pos 1, .pos 61, .neg 40, .neg 51, .pos 1, .pos 40, .neg 50, .neg 71, .neg 113, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 50, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 65, .neg 1, .pos 84, .pos 65, .neg 55, .neg 1, .pos 66, .pos 55, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 96, .neg 55, .neg 66, .neg 76, .pos 1, .pos 66, .pos 55, .neg 75, .neg 106, .pos 1, .pos 75, .neg 55, .neg 66, .pos 1, .pos 55, .neg 65, .neg 84, .neg 135, .pos 1, .pos 84, .pos 65, .neg 55, .neg 1, .pos 66, .pos 55, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨6, _⟩ => [.pos 188, .pos 168, .neg 169, .neg 210, .neg 1]
  | ⟨_ + 7, h⟩ => by omega
def iterMycH7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4]
  | ⟨1, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 62, .pos 51, .pos 40, .neg 91, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 62, .pos 51, .pos 40, .neg 91, .neg 1, .pos 101, .pos 91, .neg 40, .neg 51, .neg 62, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 50, .neg 1, .pos 71, .pos 50, .neg 40, .neg 1, .pos 51, .pos 40, .neg 61, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 168, .pos 106, .pos 75, .neg 55, .neg 66, .neg 1, .pos 76, .pos 66, .pos 55, .neg 96, .neg 1, .pos 125, .pos 96, .neg 55, .neg 66, .neg 76, .neg 1, .pos 86, .pos 76, .pos 66, .pos 55, .neg 35, .neg 110, .pos 1, .pos 35, .neg 59, .neg 70, .neg 79, .neg 138, .pos 1, .pos 79, .pos 70, .pos 59, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 169, .pos 106, .pos 75, .neg 55, .neg 66, .neg 1, .pos 76, .pos 66, .pos 55, .neg 96, .neg 1, .pos 125, .pos 96, .neg 55, .neg 66, .neg 76, .neg 1, .pos 86, .pos 76, .pos 66, .pos 55, .neg 35, .neg 110, .pos 1, .pos 35, .neg 59, .neg 70, .neg 79, .neg 138, .neg 1, .pos 4, .neg 2]
  | ⟨6, _⟩ => [.pos 4, .neg 2]
  | ⟨_ + 7, h⟩ => by omega

private def iterMycPairOpNat_d8 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id)
private def iterMycPairOpNat_d64 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_d8 iterMycPairOpNat_d8 iterMycPairOpNat_d8 iterMycPairOpNat_d8 iterMycPairOpNat_d8 iterMycPairOpNat_d8 iterMycPairOpNat_d8 iterMycPairOpNat_d8
private def iterMycPairOpNat_lo_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) ((.mat 1 1 1 0 0 (-1) 0 1 0), (.mat m4_1 m4_3 m4_13 m4_8)) ((.mat 1 1 1 0 1 (-1) 0 1 0), .id) ((.mat 1 0 0 1 1 (-1) 0 0 1), .id) ((.mat 1 0 0 0 1 0 0 1 1), .id) (.zero, .zero) ((.mat 1 0 1 0 1 0 0 0 1), .full) ((.mat 1 1 (-2) (-1) (-1) 3 1 0 (-2)), .id)
private def iterMycPairOpNat_lo_8_0_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, (.mat m4_0 m4_2 m4_0 m4_0)) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 1 0 1 0 1 0 0 0 1), .id) (.id, .full) (.zero, .zero) ((.mat 3 3 4 0 0 3 1 0 0), (.mat m4_0 m4_8 m4_0 m4_6)) ((.mat 0 2 1 1 2 1 1 (-1) (-1)), (.mat m4_2 m4_2 m4_4 m4_9)) ((.mat 0 0 1 0 (-1) 0 1 3 (-2)), .id)
private def iterMycPairOpNat_lo_8_0_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (-3) 4 6 1 (-1) (-2) 1 (-1) (-3)), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_0_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 0 11 (-12) 1 0 0 0 29 0), (.mat m4_1 m4_2 m4_4 m4_0))
private def iterMycPairOpNat_lo_8_0_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .full) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_0_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_0_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_0_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_lo_8_0_0 iterMycPairOpNat_lo_8_0_1 iterMycPairOpNat_lo_8_0_2 iterMycPairOpNat_lo_8_0_3 iterMycPairOpNat_lo_8_0_4 iterMycPairOpNat_lo_8_0_5 iterMycPairOpNat_lo_8_0_6 iterMycPairOpNat_lo_8_0_7
private def iterMycPairOpNat_lo_8_1_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 0 0 1 1), .id) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) (.id, .full)
private def iterMycPairOpNat_lo_8_1_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 0 0 (-1) 1), .id)
private def iterMycPairOpNat_lo_8_1_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 1 0 (-1) 0 1), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_1_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_1_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 1 1 0 0 0 1), (.mat m4_7 m4_4 m4_9 m4_2)) ((.mat 1 0 0 0 1 1 0 0 1), (.mat m4_8 m4_5 m4_6 m4_4)) ((.mat 0 0 1 1 (-2) 2 1 (-1) (-1)), .id) ((.mat 1 1 0 0 1 0 0 0 1), .id) (.id, .full)
private def iterMycPairOpNat_lo_8_1_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 1 0 0 1), .id) ((.mat 5 (-5) (-11) 17 0 0 0 17 0), .id) (.id, .full)
private def iterMycPairOpNat_lo_8_1_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 1 0 0 1), .id) ((.mat 1 0 0 0 1 0 (-1) 0 1), .id) (.id, .full)
private def iterMycPairOpNat_lo_8_1_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 0 0 (-1) 1 0 0 0 1), (.mat m4_1 m4_14 m4_11 m4_1)) ((.mat 1 1 0 0 1 0 0 0 1), (.mat m4_10 m4_2 m4_1 m4_1)) ((.mat 1 0 0 0 1 0 (-1) 0 1), .id) ((.mat 1 0 (-1) 0 1 0 0 0 1), .id) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_64_1 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_lo_8_1_0 iterMycPairOpNat_lo_8_1_1 iterMycPairOpNat_lo_8_1_2 iterMycPairOpNat_lo_8_1_3 iterMycPairOpNat_lo_8_1_4 iterMycPairOpNat_lo_8_1_5 iterMycPairOpNat_lo_8_1_6 iterMycPairOpNat_lo_8_1_7
private def iterMycPairOpNat_lo_8_2_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 (-3) (-8) 0 (-6) 6 (-1) 6 6), (.mat m4_10 m4_3 m4_4 m4_2)) ((.mat 1 0 (-2) (-2) (-2) 1 0 0 1), (.mat m4_1 m4_8 m4_4 m4_0)) ((.mat 1 0 1 0 1 0 0 0 1), .id) ((.mat 1 0 1 0 1 0 0 0 1), .id) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_2_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-1) 1 0 0 (-1) 1 0 0 1), (.mat m4_11 m4_2 m4_4 m4_8)) ((.mat 2 (-2) 0 1 1 1 (-2) 1 2), (.mat m4_1 m4_2 m4_6 m4_8)) ((.mat 1 0 0 0 1 1 0 0 1), .id) ((.mat 1 0 (-1) 0 1 0 0 0 1), .id) ((.mat 2 3 (-2) (-3) 1 0 2 0 0), (.mat m4_9 m4_3 m4_1 m4_8)) ((.mat 1 0 0 1 1 0 0 0 1), (.mat m4_0 m4_9 m4_9 m4_5)) (.id, .full)
private def iterMycPairOpNat_lo_8_2_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 1 0 0 1 0 0 0 1), .id) ((.mat (-6) (-6) 1 17 0 0 0 0 (-17)), .id) (.id, .full) (.zero, .zero) ((.mat (-353) (-1223) (-1223) (-343) 8561 0 245 0 0), (.mat m4_1 m4_2 m4_4 m4_10)) ((.mat (-90) (-282) 575 (-23) 29 0 22 0 0), (.mat m4_1 m4_2 m4_12 m4_8)) ((.mat 1 0 0 (-1) 1 0 0 0 1), .id)
private def iterMycPairOpNat_lo_8_2_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 1 0 1 0 1), .id) (.id, .full) (.zero, .zero) ((.mat 0 (-2) 0 (-2) (-1) 0 2 0 (-1)), .id) ((.mat 1 0 0 (-1) 1 0 0 0 1), .id) ((.mat 1 0 0 0 1 0 0 (-1) 1), (.mat m4_11 m4_2 m4_6 m4_1)) ((.mat 1 0 1 0 0 1 0 (-1) 1), (.mat m4_1 m4_8 m4_7 m4_8)) (.id, .full)
private def iterMycPairOpNat_lo_8_2_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 0 (-1) 0 1 0 0 0 1), (.mat m4_3 m4_11 m4_15 m4_15)) ((.mat 1 0 0 (-1) 1 0 0 0 1), (.mat m4_1 m4_6 m4_2 m4_12)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 2869 17857 0 (-14338) 0 0 7169 0 0), (.mat m4_1 m4_2 m4_4 m4_0))
private def iterMycPairOpNat_lo_8_2_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 1 0 0 1 1), (.mat m4_5 m4_2 m4_10 m4_10)) (.id, .full) (.zero, .zero) ((.mat 1 (-1) 0 0 1 0 0 0 1), .id) ((.mat 1 0 0 0 1 0 1 0 1), (.mat m4_9 m4_2 m4_1 m4_8)) ((.mat 1 0 0 (-1) 1 0 0 0 1), (.mat m4_1 m4_0 m4_6 m4_0)) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 1 (-1) 0 0 1 0 0 0 1), .full)
private def iterMycPairOpNat_lo_8_2_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 0 (-23) (-46) (-3) 0 0 0 (-23) 0), (.mat m4_8 m4_8 m4_13 m4_2)) ((.mat 1 0 0 0 1 1 0 0 1), (.mat m4_15 m4_13 m4_10 m4_4)) ((.mat 1 (-1) 0 0 1 0 0 0 1), .full) (.zero, .zero) ((.mat 0 (-1) 0 547022 1126870 (-519960) 182337 375630 (-3)), (.mat m4_3 m4_2 m4_12 m4_10)) ((.mat 2 0 0 5 0 5 (-2) (-1) 5), (.mat m4_0 m4_0 m4_9 m4_8)) (.id, .full)
private def iterMycPairOpNat_lo_8_2_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 0 2 (-3) 1 (-41) 0 0 0 (-41)), (.mat m4_15 m4_1 m4_0 m4_10)) ((.mat 1 0 0 0 1 0 0 1 (-1)), .id) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 0 1 0 1), .id)
private def iterMycPairOpNat_lo_64_2 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_lo_8_2_0 iterMycPairOpNat_lo_8_2_1 iterMycPairOpNat_lo_8_2_2 iterMycPairOpNat_lo_8_2_3 iterMycPairOpNat_lo_8_2_4 iterMycPairOpNat_lo_8_2_5 iterMycPairOpNat_lo_8_2_6 iterMycPairOpNat_lo_8_2_7
private def iterMycPairOpNat_lo_8_3_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 (-1) 0 0 1 0 0 0 1), (.mat m4_11 m4_0 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_3_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-138844) 46281 (-51435) 1 3 0 0 729359 0), (.mat m4_10 m4_0 m4_0 m4_8)) ((.mat 20 9 0 0 0 1 (-20) 0 0), (.mat m4_0 m4_0 m4_12 m4_0)) (.id, .full) (.zero, .zero) ((.mat 27594 (-35011) 4650 0 135121 0 19303 57909 0), (.mat m4_6 m4_0 m4_14 m4_3)) ((.mat 1 0 0 0 1 0 0 1 1), (.mat m4_1 m4_0 m4_9 m4_13)) ((.mat 1 1 0 0 1 0 0 0 1), (.mat m4_9 m4_2 m4_5 m4_9))
private def iterMycPairOpNat_lo_8_3_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 1 0 (-1) 0 1), (.mat m4_5 m4_3 m4_2 m4_9)) (.id, .full) (.zero, .zero) ((.mat (-1455256) 1190937 (-288712) 50855212 63841441 0 2632272 0 0), (.mat m4_11 m4_2 m4_4 m4_8)) ((.mat 1 0 0 (-1) 1 0 0 0 1), (.mat m4_1 m4_0 m4_6 m4_8)) (.id, .full) (.zero, .zero) ((.mat (-12161684) (-4110443) (-8826468) (-18212676) (-6156136) 0 9510403 3214374 0), (.mat m4_3 m4_2 m4_4 m4_12))
private def iterMycPairOpNat_lo_8_3_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 0 (-1) (-2) 1 1 0 0 0 2), (.mat m4_0 m4_0 m4_8 m4_0)) (.id, .full) (.zero, .zero) ((.mat 1 0 1 0 1 0 0 0 1), (.mat m4_1 m4_6 m4_4 m4_10)) ((.mat 1 0 0 0 1 0 1 0 1), (.mat m4_5 m4_2 m4_4 m4_12)) ((.mat 1 0 0 0 1 0 0 1 1), (.mat m4_4 m4_0 m4_1 m4_14)) ((.mat 1 0 1 0 1 0 0 0 1), (.mat m4_2 m4_1 m4_0 m4_8)) (.id, .full)
private def iterMycPairOpNat_lo_8_3_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) ((.mat (-29) (-29) 807 91 52 0 39 0 0), (.mat m4_3 m4_0 m4_5 m4_0)) ((.mat 1 0 0 0 1 1 0 0 1), (.mat m4_0 m4_1 m4_0 m4_4)) (.id, .full) (.zero, .zero) ((.mat 16894891361 (-5243242137) 5825824616 54008329864 195780195757 0 6751041233 0 0), (.mat m4_6 m4_8 m4_0 m4_0)) ((.mat 1 0 (-1) 0 1 0 0 0 1), .id) (.id, .full)
private def iterMycPairOpNat_lo_8_3_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-114313102) 38104368 (-38104369) (-2461933) 820646 (-820645) (-69139) 0 0), (.mat m4_1 m4_0 m4_4 m4_0)) ((.mat 1 1 0 0 1 0 0 0 1), (.mat m4_2 m4_2 m4_4 m4_12)) (.id, .full) (.zero, .zero) ((.mat 1 0 0 1 1 0 0 0 1), (.mat m4_3 m4_2 m4_4 m4_8)) ((.mat 1 1 0 0 1 0 0 0 1), (.mat m4_0 m4_2 m4_4 m4_8)) (.id, .full)
private def iterMycPairOpNat_lo_8_3_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1741589632120 (-580529877373) (-2362170372905) 0 59934973517965 0 8562139073995 0 0), (.mat m4_1 m4_0 m4_4 m4_12)) ((.mat 3349 11113 0 0 (-2) 1 (-1) 0 (-1)), (.mat m4_1 m4_0 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_3_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-63060085716771294) (-232845224082333338) 2175507051733837396 (-181931971435742448) (-671771853386961390) 0 87704257146314163 323842208206463487 0), (.mat m4_0 m4_6 m4_2 m4_8)) ((.mat 1 0 0 0 1 (-1) 0 0 1), (.mat m4_8 m4_9 m4_12 m4_12)) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 1 0 0 1 1 0 0 0 1), (.mat m4_7 m4_11 m4_5 m4_13)) (.id, .full) ((.mat 0 0 1 0 1 0 3 0 0), (.mat m4_1 m4_2 m4_4 m4_0)) ((.mat 1 (-2) (-1) 0 (-1) 4 0 (-1) 0), (.mat m4_3 m4_0 m4_0 m4_12))
private def iterMycPairOpNat_lo_64_3 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_lo_8_3_0 iterMycPairOpNat_lo_8_3_1 iterMycPairOpNat_lo_8_3_2 iterMycPairOpNat_lo_8_3_3 iterMycPairOpNat_lo_8_3_4 iterMycPairOpNat_lo_8_3_5 iterMycPairOpNat_lo_8_3_6 iterMycPairOpNat_lo_8_3_7
private def iterMycPairOpNat_lo_8_4_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, (.mat m4_1 m4_0 m4_12 m4_0)) ((.mat 144419782589 (-223194209447) (-157548853726) 407303430568 0 560042217031 50912928821 0 0), (.mat m4_9 m4_10 m4_6 m4_2)) (.id, .id) ((.mat (-142997) (-20812) 3639980 536433 19746 0 42783 0 0), (.mat m4_3 m4_2 m4_7 m4_9)) (.id, (.mat m4_0 m4_0 m4_4 m4_0)) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 1 0 0 0 1 0 0 1 1), (.mat m4_4 m4_10 m4_4 m4_0)) (.id, .full)
private def iterMycPairOpNat_lo_8_4_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.id, .full) (.id, .full) (.zero, .zero) ((.mat 70041277287612208 167043352094056216 (-140082554575224416) 0 749404719230350161 0 1 0 0), (.mat m4_0 m4_2 m4_0 m4_6)) ((.mat 1 (-1) 0 0 1 0 0 0 1), (.mat m4_0 m4_0 m4_4 m4_9)) (.id, .full)
private def iterMycPairOpNat_lo_8_4_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-1898452926864583) (-265964996138807) (-1082208961503237) (-11125356854795007) 83663723693010571 0 1335411906268088 0 0), .id) (.id, .id) ((.mat 1 0 (-1) 0 1 0 0 0 1), (.mat m4_1 m4_1 m4_4 m4_2)) ((.mat 1 (-1) 0 0 1 0 0 0 1), (.mat m4_3 m4_3 m4_4 m4_12)) ((.mat 1 0 (-2) 2 0 0 0 (-1) (-1)), (.mat m4_0 m4_2 m4_2 m4_8)) ((.mat 1 0 (-2) 0 1 0 0 0 1), (.mat m4_0 m4_2 m4_4 m4_0)) (.id, .full)
private def iterMycPairOpNat_lo_8_4_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 0 5 (-6) 1 0 0 0 73 0), (.mat m4_3 m4_2 m4_4 m4_8)) ((.mat 1 0 0 0 1 1 0 0 1), (.mat m4_8 m4_2 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full) (.id, (.mat m4_1 m4_2 m4_4 m4_0)) (.id, .full)
private def iterMycPairOpNat_lo_8_4_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 909725 (-1250880) (-1023440) 0 1304773 0 1304773 0 0), (.mat m4_5 m4_2 m4_4 m4_8)) (.id, (.mat m4_0 m4_2 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 77 (-28) 20 0 89 0 89 89 0), (.mat m4_0 m4_0 m4_8 m4_2))
private def iterMycPairOpNat_lo_8_4_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 1 0 (-1) 0 1), (.mat m4_0 m4_6 m4_0 m4_0)) ((.mat (-700904444) 5 2267202328 (-678653514) 0 0 500646027 7 0), (.mat m4_3 m4_11 m4_5 m4_0)) ((.mat 101 (-87) (-87) 2 (-1) 0 (-2) 0 (-2)), (.mat m4_0 m4_8 m4_3 m4_0)) ((.mat 36750 18374 (-55124) 0 613513 0 (-73499) (-36750) 110248), (.mat m4_13 m4_6 m4_4 m4_0)) (.id, .id) ((.mat 43320010471060028880 33511642199780359653 (-67350343099440134115) (-312099299614351529376) 434668401737112511217 0 680844894446665640 0 0), (.mat m4_1 m4_2 m4_8 m4_2)) (.id, .id) ((.mat 35021499 (-120997303) 0 0 156306643 0 0 0 312613286), (.mat m4_1 m4_1 m4_4 m4_8))
private def iterMycPairOpNat_lo_8_4_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (-1348) 0 (-3179) (-2) (-1) (-2) 0 (-1) 2), (.mat m4_0 m4_2 m4_4 m4_8)) ((.mat 1 1 0 0 1 0 0 0 1), .full) (.zero, .zero) ((.mat 2 2 68 0 1 (-190) (-1) 1 287), (.mat m4_2 m4_0 m4_4 m4_8)) ((.mat 242966329907035280835935 (-987825556374562546025169) 0 (-2) (-1) 0 0 0 (-1)), (.mat m4_2 m4_2 m4_4 m4_8)) ((.mat 1 0 (-2) 1 (-2) 1 0 0 (-1)), (.mat m4_0 m4_2 m4_12 m4_8)) ((.mat 1 0 (-2) 0 1 0 0 0 1), (.mat m4_0 m4_2 m4_4 m4_0)) (.id, .full)
private def iterMycPairOpNat_lo_8_4_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 (-1) 0 0 1 0 0 0 1), (.mat m4_0 m4_0 m4_4 m4_8)) (.id, .full) (.zero, .zero) ((.mat 1 1 0 0 1 0 0 0 1), (.mat m4_9 m4_0 m4_3 m4_8)) ((.mat 1 (-1) 0 0 1 0 0 0 1), (.mat m4_0 m4_2 m4_4 m4_9)) (.id, .full) (.zero, .zero) ((.mat 40 (-13) 10 (-69) (-2) (-4) 69 0 0), (.mat m4_1 m4_0 m4_0 m4_0))
private def iterMycPairOpNat_lo_64_4 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_lo_8_4_0 iterMycPairOpNat_lo_8_4_1 iterMycPairOpNat_lo_8_4_2 iterMycPairOpNat_lo_8_4_3 iterMycPairOpNat_lo_8_4_4 iterMycPairOpNat_lo_8_4_5 iterMycPairOpNat_lo_8_4_6 iterMycPairOpNat_lo_8_4_7
private def iterMycPairOpNat_lo_8_5_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 10917477 22431142 0 (-1) (-2) (-1) 0 2 0), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.zero, .zero) (.id, .full) (.id, .full)
private def iterMycPairOpNat_lo_8_5_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 0 3 0 12 0 3 (-1) 0), (.mat m4_9 m4_6 m4_2 m4_2)) ((.mat (-1) (-1) 0 (-1) 0 0 1 0 1), (.mat m4_0 m4_0 m4_4 m4_10)) ((.mat 10237471923648273 (-19980848) (-11272306630731875) 0 21043218491270471 0 21043218491270471 0 0), (.mat m4_3 m4_2 m4_2 m4_2)) ((.mat (-204430891) 0 (-186211126) 2 0 (-2) 2 1 2), (.mat m4_1 m4_8 m4_4 m4_12)) (.id, .full) (.zero, .zero) (.id, (.mat m4_1 m4_2 m4_4 m4_0))
private def iterMycPairOpNat_lo_8_5_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 7225 0 0 0 36089), (.mat m4_8 m4_0 m4_7 m4_0)) ((.mat 1 0 0 0 1 0 (-1) 0 1), (.mat m4_1 m4_9 m4_4 m4_10)) ((.mat 1 0 0 0 1 (-1) 0 0 1), (.mat m4_3 m4_0 m4_6 m4_11)) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 1 0 1 0 1 0 0 0 1), (.mat m4_0 m4_2 m4_0 m4_0)) ((.mat 1 1 0 0 1 0 0 0 1), .full) (.zero, .zero) ((.mat 1 0 (-2) (-1) 2 0 0 2 0), (.mat m4_0 m4_2 m4_8 m4_8))
private def iterMycPairOpNat_lo_8_5_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 0 (-2) (-2) 0 0 2 1 0 1), (.mat m4_0 m4_2 m4_6 m4_8)) ((.mat 1000532 (-244372) 488744 633775 15334343 0 (-641807) 0 0), (.mat m4_11 m4_2 m4_0 m4_0)) ((.mat 1 0 (-1) 0 1 0 0 0 1), (.mat m4_0 m4_0 m4_5 m4_0)) ((.mat 0 (-7) (-6) 0 82 0 1 0 0), (.mat m4_1 m4_0 m4_6 m4_0)) ((.mat 59 0 (-23) 1 (-1) 0 0 0 1), .id) ((.mat 1419 (-711) 354 (-620) 0 (-4) 310 (-1) 0), .id) (.id, .id) (.id, .full)
private def iterMycPairOpNat_lo_8_5_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 1 1 0 0 1), (.mat m4_1 m4_0 m4_4 m4_8)) ((.mat (-81) 26 (-14) 138 2 4 (-138) 0 0), (.mat m4_1 m4_0 m4_0 m4_0)) ((.mat 10917477 22431142 0 1 (-1) (-1) 0 (-2) 2), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_5_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_5_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) ((.mat (-571872569) 0 (-236923959) 0 0 (-2) (-1) 2 0), (.mat m4_3 m4_2 m4_4 m4_8)) ((.mat 10237471923648273 (-19980848) (-11272306630731875) 0 21043218491270471 0 21043218491270471 0 0), (.mat m4_1 m4_2 m4_0 m4_0)) ((.mat (-204430891) 0 (-186211126) 0 2 (-1) 1 (-1) 1), (.mat m4_1 m4_0 m4_4 m4_12)) (.id, .full) (.zero, .zero) (.id, (.mat m4_0 m4_2 m4_5 m4_8))
private def iterMycPairOpNat_lo_8_5_7 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 36089 0 2 0 0 (-2) 0 2 2), (.mat m4_5 m4_2 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full) ((.mat (-153) 0 947 195 1894 0 194 0 0), (.mat m4_10 m4_2 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_64_5 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_lo_8_5_0 iterMycPairOpNat_lo_8_5_1 iterMycPairOpNat_lo_8_5_2 iterMycPairOpNat_lo_8_5_3 iterMycPairOpNat_lo_8_5_4 iterMycPairOpNat_lo_8_5_5 iterMycPairOpNat_lo_8_5_6 iterMycPairOpNat_lo_8_5_7
private def iterMycPairOpNat_lo_8_6_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.id, .full) ((.mat 1 0 (-2) (-2) (-1) 0 1 2 1), (.mat m4_0 m4_2 m4_4 m4_8)) ((.mat 1 2 0 0 2 0 0 0 (-2)), (.mat m4_0 m4_2 m4_5 m4_8)) (.id, .full) (.zero, .zero) (.id, (.mat m4_1 m4_2 m4_0 m4_0))
private def iterMycPairOpNat_lo_8_6_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (-22) (-61) 61 0 (-1) 0 1 (-1) 0), (.mat m4_0 m4_2 m4_4 m4_9)) (.id, .full) (.zero, .zero) ((.mat (-5201) 2606 (-1308) 2277 (-1) (-2) (-2) 2273 0), .id) (.id, .id) (.id, .full) (.id, .full) (.id, .full)
private def iterMycPairOpNat_lo_8_6_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def iterMycPairOpNat_lo_8_6_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (-1) 2 4931163212229299188 1 0 0 2 0 5044624897114488155), (.mat m4_0 m4_0 m4_4 m4_0))
private def iterMycPairOpNat_lo_8_6_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (-34982072102) 0 (-19796441365) 1 0 0 0 (-2) (-1)), (.mat m4_5 m4_2 m4_4 m4_8)) (.id, .full) (.zero, .zero) ((.mat 1 1 0 0 1 0 0 0 1), (.mat m4_3 m4_0 m4_0 m4_0)) (.id, (.mat m4_0 m4_2 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_6_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_6_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-1) 0 2 (-1) 2 (-1) (-2) 0 1), (.mat m4_0 m4_2 m4_4 m4_8)) ((.mat 2 3 0 (-1) 1 0 0 0 2), (.mat m4_0 m4_2 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_6_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.zero, .zero) (.id, .full) (.id, (.mat m4_1 m4_2 m4_0 m4_0)) ((.mat 1 0 (-1) 0 1 0 0 0 1), (.mat m4_2 m4_3 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_64_6 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_lo_8_6_0 iterMycPairOpNat_lo_8_6_1 iterMycPairOpNat_lo_8_6_2 iterMycPairOpNat_lo_8_6_3 iterMycPairOpNat_lo_8_6_4 iterMycPairOpNat_lo_8_6_5 iterMycPairOpNat_lo_8_6_6 iterMycPairOpNat_lo_8_6_7
private def iterMycPairOpNat_lo_8_7_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_7_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_7_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_7_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 0 0 0 1 0 (-1) 0 1), (.mat m4_0 m4_0 m4_4 m4_1)) (.id, (.mat m4_1 m4_10 m4_12 m4_13)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_7_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 1 0 1 0 0 0 1), .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_7_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_8_7_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def iterMycPairOpNat_lo_8_7_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_lo_64_7 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_lo_8_7_0 iterMycPairOpNat_lo_8_7_1 iterMycPairOpNat_lo_8_7_2 iterMycPairOpNat_lo_8_7_3 iterMycPairOpNat_lo_8_7_4 iterMycPairOpNat_lo_8_7_5 iterMycPairOpNat_lo_8_7_6 iterMycPairOpNat_lo_8_7_7
private def iterMycPairOpNat_lo_512 : T512 (Mat3Op × Nfa4Op) := T512.mk iterMycPairOpNat_lo_64_0 iterMycPairOpNat_lo_64_1 iterMycPairOpNat_lo_64_2 iterMycPairOpNat_lo_64_3 iterMycPairOpNat_lo_64_4 iterMycPairOpNat_lo_64_5 iterMycPairOpNat_lo_64_6 iterMycPairOpNat_lo_64_7
private def iterMycPairOpNat_hi_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_8_0_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_8_0_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_8_0_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_8_0_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_8_0_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 1 0 1 0 0 0 1), .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_8_0_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 0 1 0 1 0 0 0 1), .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .id)
private def iterMycPairOpNat_hi_8_0_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_hi_8_0_0 iterMycPairOpNat_hi_8_0_1 iterMycPairOpNat_hi_8_0_2 iterMycPairOpNat_hi_8_0_3 iterMycPairOpNat_hi_8_0_4 iterMycPairOpNat_hi_8_0_5 iterMycPairOpNat_hi_8_0_6 iterMycPairOpNat_hi_8_0_7
private def iterMycPairOpNat_hi_8_1_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .full)
private def iterMycPairOpNat_hi_8_1_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def iterMycPairOpNat_hi_8_1_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_8_1_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_8_1_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def iterMycPairOpNat_hi_8_1_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id)
private def iterMycPairOpNat_hi_8_1_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .id)
private def iterMycPairOpNat_hi_64_1 : T64 (Mat3Op × Nfa4Op) := T64.mk iterMycPairOpNat_hi_8_1_0 iterMycPairOpNat_hi_8_1_1 iterMycPairOpNat_hi_8_1_2 iterMycPairOpNat_hi_8_1_3 iterMycPairOpNat_hi_8_1_4 iterMycPairOpNat_hi_8_1_5 iterMycPairOpNat_hi_8_1_6 iterMycPairOpNat_d8
private def iterMycPairOpNat_hi_512 : T512 (Mat3Op × Nfa4Op) := T512.mk iterMycPairOpNat_hi_64_0 iterMycPairOpNat_hi_64_1 iterMycPairOpNat_d64 iterMycPairOpNat_d64 iterMycPairOpNat_d64 iterMycPairOpNat_d64 iterMycPairOpNat_d64 iterMycPairOpNat_d64
private def iterMycPairOpNat_tbl : T1024 (Mat3Op × Nfa4Op) := T1024.mk iterMycPairOpNat_lo_512 iterMycPairOpNat_hi_512
def iterMycPairOpNat (k : Nat) : Mat3Op × Nfa4Op := getT1024 iterMycPairOpNat_tbl (.id, .id) k

def iterMycMatOp (l : SignedLetter) : Mat3Op := (iterMycPairOpNat (encLetter l)).1
def iterMycRep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K iterMycMatOp
def iterMycNFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_15 (fun l => (iterMycPairOpNat (encLetter l)).2)

private def mulMat3Int (a b : Mat3Op) : Mat3Op :=
  match a, b with
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8, .mat b0 b1 b2 b3 b4 b5 b6 b7 b8 =>
    .mat (a0*b0 + a1*b3 + a2*b6) (a0*b1 + a1*b4 + a2*b7) (a0*b2 + a1*b5 + a2*b8)
         (a3*b0 + a4*b3 + a5*b6) (a3*b1 + a4*b4 + a5*b7) (a3*b2 + a4*b5 + a5*b8)
         (a6*b0 + a7*b3 + a8*b6) (a6*b1 + a7*b4 + a8*b7) (a6*b2 + a7*b5 + a8*b8)
  | _, _ => .zero

/-- `[机证]` Exact order-4 `SL_3(Z)` relation `M[-1]^4 = I_3` (pure definitional equality `rfl`). -/
theorem theorem_IterMycE1_Mneg1_order4 :
    let m := iterMycMatOp (.neg 1)
    let m2 := mulMat3Int m m
    mulMat3Int m2 m2 = .mat 1 0 0 0 1 0 0 0 1 := rfl

def iterMycChunk_0 : List Nat := [
  2100738,
  3828362861222841833881811820042,
  3860585605436598781426769337866,
  11694154673892876928440809263181858155573477901840,
  8882840047072792687799634105866,
  122849320020102884284478322103518399875852011023,
  5173328270594455336671303423555034585684322165238178890394438263719608513894812123375452457288082079839712680152101723688,
  10241217312253119563955978498440584895919194562064,
  4279277017043940771225673277745357012941588029507595633673935331077352799210654023789575290226208,
  135074255826478067489058308074301021332502473138743532927507,
  8717040891680573183740384860210471948260777767484018673602041346357512054415011758943213963732282494115864983707412277152191431181470614702935428499170401184226285810458934652551693338174,
  9140479870034848837304209996069415053875633692090483776870647720480988415446651331329601423337609757402913421292598050759496932261185894043723497509758508168855465036012871341104517244939935296,
  133230016851554149154046360251563815196777303580671514369489343874582,
  22509577779820756941353696263976740594547390952789589658353889814959997805110877877595483255576040940654201977508983089292103731000266946661962829524251162679388616510705535008140806292134921597234522042690445731264901368110031890005973412606346998841011876759025934358580094566606832862057142247041789855334,
  1069213066950987417152215683972228284362551754351255028118241905888064491055274071031826949860518951865940193066789209972846185545817834102806826982076215768488321747637116025622737596663810537060684371960274501,
  22717870505847807226390297406933371111365825142002374838645953534362202102270891102829886330401203510059789336462276613827676105350700,
  7742287603634222140311399789384635854519765290642513342380035770992697976914868037307941855141088722038283106975015774060780301068748765845331732013474354441938136119160377,
  21466806920861326291856715836643779179293398817333659842703925233754205458714960715928359590919216947110589601553103822116887349047295628568854915635114808526858623363093802375700347030939096599337953752238681312909386582100453626061679362804790197011088728425470576281316063977038797749268587128817252,
  22717870505847807354526231175688956687545359546051014197193763495481548489976089808997965787658276983130596954132827899993332903844396,
]
def iterMycChunk_1 : List Nat := [
  3633271289782085840012808,
  3400269276167685,
  3428888822231557,
  101618575785951630045703,
  3891979620501130724097615827327940328238470753962656645856166067143430252278595978780,
  163294755433861098007228536444373426726935649050734076235758440387359205470440005147,
  4279277120493009547098831836115498538773243834856977781382451697816877878317943405368554316014112,
  9766785919430846752124765871628015848392206,
  5173328270594455336671303423555074371543234948169553046410876707027762561312758267087604061580774019413671142103351035432,
  7383620837816450121797461182306676422822493956914381009497111754942714758371755799245031833681636069354372909247590906383236302204537682860347110674105221132136883767,
  8926249873080907063815355051269281694554362890993285158361867977753079488985895029059502827135425298797992581084784219919737521881807193222229978673137413122568888979646569408266421197830719,
  22717870505847807354526231175688956687545359546051014197193763495481548489976089808997965787658276983130596954132827899993332899644972,
  341193191676998244840513194871819806855358309803415112910909287827066578456,
  22509577779820757370147978012636644929992005894082460489823995650593781620745844532021183295181065788795813019632743021908432679885320670694049735566634117966755904493987288482359865351448645359441960828318867561744505334109384732969545839562338599264436338802424108782459873335290213125866747013820527412838,
  949651972127252201574002018677792133483130280736665998480676181515093939693693832843581281597983469447701481650971198054419440333811261203684163751571581507427596722370136484434810594613739141696,
  20177522324835990043103970321188508229118441354545843003839026094647659183919056060956164282772465687951592393700833831,
  8313218013458798634177394339977711200176194340870519601787796946118338240803394754974051293779411457806306466423556769387194760779335723555200276547696655715547425721792491079861820,
  7928102771697899006853486047126616400630512449232592224051619775926346296033708150021288797046025806489198064925268555308194722694743937933150433049681138866088643099554219578,
  12441376499874601228801588732834785684142538851703322461292579579120497444297030995902615090907230768806362464796517306183087165302378665414399471429478069261982859508812486921370753583593414932151366833898321455510565580469772697165,
]
def iterMycChunk_2 : List Nat := [
  3304449388036,
  3329176945156,
  2792358433480559990677793814613062443861518,
  3668740982994278042049032,
  3539734844253990311237717701271897581475521624084603526913948503110195736,
  111730805674690495304879548449949195,
  2792358543912022490786835103671229812962830,
  7560827737924045009748995311737497406622136848888498820303006211414000033301087042083093374871187401821825361709288713768586998517961902716125549288581803528442014080568,
  4279276847808217070403951531143585326103887851013391818747946989198021769223478771011026176443936,
  10791173943899315232183010624145447171094240709520073224574139991417065522882232549897339438613798659724230741976443596249783826605385891727266963599340839141592012683635096684639905522195989621178860974013613221447,
  4279276847808216981448461699228986397694413788531709945508313049642926239689336347320404167105056,
  927394504030519728099611346365031380354619414781900389141285333510833925482122883636309845310530731882520978174776560600018984700987559769222816163644122565847262424189586410580869721302479423,
  9359851386915685217563450948434356615931867865561281448284844021793317649296136259392127821839674271240693688583418330695219573227755682151807412337094522918291289249869325959950302631162463121985,
  11586934793623724399648701233427991251513827618142802674150700496424704799758896742942388285398920429392398656139126888963632410493860303063842823198746674036989048557370998569163688423452595348516870922317864298209395875402,
  15401678113018971005994280995386552022436032021479075448496087636237372812151579831256036060597917982394749158424781910086992202208319384815141663955734969025319374994419850761022645075172586208811026017700650787892756390796500278888910242101016375569326816854,
  6557972687396729375681408011506240891146873665754332096638058649661814593309737668139166072728658080226238018900825167768318173305606452411649009417778,
  3711681004048472094781221979845876404267206533574375128391800520584018754804250,
  21466806201763875360630014431606907785792528356190069506638881061293460290896960959700680905322420290092867082744058772523365406693810613515541903562423533186515581321199110790481130649291546089739382764722163931510177015516152928787918214697188429132868652178622601625043355866988527789347507516999268,
  1718159154702376550809896115081515441083552031495006107856601138110846050256442164575295130134229606455978391565107411130068093938509047183275699309113242502428641770847375778012972297826147748193817471452750303587505102983680291725801104731823572466227582231350733327961,
]
def iterMycChunk_3 : List Nat := [
  3637993656264955485226504,
  3639190412462521273288200,
  2539635200701522955252446870026,
  3891979620501130624714107637189244108932790947262848514171877095934706817243619001884,
  12262209931331897318116750014078467905213378395386158610,
  274676030249689516045983446688860465275952379860029837918661502969797010743230962662530589,
  193259223387136378508370575721680410938406327605624650258,
  7041569555107546084588097973450943303875526506903872514073017638206863928656664402434988122802188965433435196974773202954924710642397807773990659383602344288821,
  3891979620501130624714107637190112952035249125552573325740711472300925098672978396700,
  302009489130885935506320930735619887582095126208562486129876957017468169446588835330602638058171926049,
  10050063900555777570950452924476013111526804063216094619259960166548274057353882327463235721829290954670754916022549443028373105667267473406447932991849241671886981926324278955393765823963705920084960217668,
  17756925903532175836462385537170820431944406449711104570397999489049595506925673665590376252065537812785632183781335316694830679539822884264460889733024637384405624026762291805712932493125481674797111896051977364584317921201103514837466325615514180667558825470490497230831617628,
  29489481915028646508536489088124103777631679867089894996708594962205762104909810385433417903511415857105296313323873376218710899519583098418429598472872181675519112759,
  10050064237213930845366191002277045942155528428457325111704114993860758441570304296249125728164977554068210087898287364911019557251067871038504479470998993229040221337209859468312120848588648352805359191620,
  9584488743136301547542327015055359262013606529251232824785530293759503127770380789019155397818266152787517592007682169207194857509252774481695070205625448711308496383493984100028657462867274979099202,
  16299272730918188852105679073889973810159210924994097986412341545738048828565851585009975838,
  4487146999967348875172937512098343631989047627944037292182307891014675464463401163320972874116565348898,
  31373772412143084930118372086613184364358833146988731104547575158563799680686999833136660045845467574012544924092724571527902904366801629767125847010817551277183933465558694138666402840325233060548980709401917472212392072330509308986105874624423039003744036320180849373294317471731257694784582297302943552086752281105322083548230993907212693933131380,
  17756925903532175820974268246218987914425790827877806156283327878882291293476146604266577578283102504651999000946108595718111646202082821299127029898157587697210591709375256096427475846824061982821842787026840622455064092647449487532552270870999740004446803896999390734408752732,
]
def iterMycChunk_4 : List Nat := [
  3639174247885672896529928,
  3832081521766342916092853231114,
  3642737957569392661240328,
  4705114652637762753030350198564304175613325975033003917568734348097202264235188821973189979488471422343317028,
  10891030238841545701437452121921072799245,
  159860282782893881459259819957770,
  236170593629002880672357815588999564255562658916969653778,
  21157665649287223214773676521786448254757895642939036895701441443973731705896640018558097805509601703966592395801868196570665,
  17756925903532175721034204220671241216811289805051442674424356902550198970158098743251271649699432606972318812051254107633921290137456309951560610401845296589482010812915434754644930496707886369548518084924871468833704130757812236551493832223403212394184487331983210340409149020,
  7560827737924044859233823453357043487001202126164914195956505590559911167328982359359526252533177466823614222504508053138670882641720990717000569410360814486921100133944,
  59230905638844545778176699062096287642064188312609772490422179177060602949702936044691481479213064106410756404224707170438449673002358297891003166000662504887387682755518798191912162386263741280194988543856196385148737298458236607782003847687389815186320883610645352679002,
  3891979620501130727492315855012633015372508364795949589816746144534130050380588915228,
  4487147177423867238128731582261509114233249372806129268964312863926153956472000297901502079031564049954,
  17756925903532175820974268246218987921054731261483863476376237552396865565285795114049607904858232114609908401021527457360952065461636279221475360678568076868735169622555159283734541685649813171761986110995890490719272347588332826180203740337541510639920807056483747267491143260,
  5173328270594455381479174225651927156024780882901380042189184870724553458499114220113452048920693341654462992450985133608,
  28798322182645162474891526320840358999877191105810436219132860974305188574954267028141616857318067747919686690558076096407528534286504035639645659566333475938108982,
  349654519380901884689502341480246071122975141663982143581915285254161340331705633973478031783600471658058819804938200843819455002155,
  4933670467272928870366712494192488968410740782168885943077656711566769868092324731094596480797294280311677491611174,
  17756925903532175820974268246218987914425790827877806156283327878881229808265357932595871308117605684497522265997949448921950085978849895369475283113150216117920944214971965783715699108169379092072677860222004478098084392434567560072231881294054292053283060365428455545949143644,
]
def iterMycChunk_5 : List Nat := [
  3809770760347606313151311650314,
  3403572110216709,
  3660468762183828074661384,
  3539734844253990288227813980628113938950866445547384988636731159232496152,
  7210567224430127134472511638682664519992173511658932126718555688200621281562594685683345604434467955796888879985434358113098511820549622508124630454623524941202998,
  141984453335081477,
  11694154673892876991877875800179188706331739561488,
  96423216250727409237236446665226,
  3891979620501130702192659160158547687924662255229384536196119540031421408721175058972,
  206888751547908,
  24978562779489103191295600761272243005790159300313731052692200752192485001186685325210918296184425343880167349022537058497410573877802588392398384,
  4705114652637762834503824162558543731419578471716157866489083065126471447141532564534373459930144478706276900,
  19704611645347646526468721016785652567498477885298674808436506009184191303916888025081095068969988589291416652954150,
  16934324172527480901037760747454622898085610601010512104379805301250778350251538285686778700593948561661824664325804749536645122670648609022296453813723450341964624959099285988285233873110830552395759357778697436063697001367145025546283863311442105340178884838789289614938,
  8717040891680573236631195447436468499435953157172645961964243662391391985751241566399187094870809686741923130961812240045835974230491897570260034652576940441922235620368550404842401564222,
  21665449624870116560201652658648890469994907323650631993042042125582215835289640904771854626805813839700342032627507589499848234,
  5297488149088722264751414705720077211993499449309365313952429906825541475799246083171856404837413474437396951864833316927017,
  3219370194372841103425542984929055663367205288499296386161172,
  11050163182624092467468332515807636824710508548915100135335868247711805067686077730278668530247122190784170386986214327333005275893139919393849639024681902297308155197537102956987386770484235115965383130801868927671880,
]
def iterMycChunk_6 : List Nat := [
  3383756173362693,
  3333476110852,
  3375754207853307938967122574270444921843028521606803775993740789270,
  12262209931331897299488067926521459536873879854584438290,
  4279276847808216948127505168084593361908972357665477708441433665144787889531955956530849525670432,
  10143062322252938300853431462410,
  10386495817987008820073913817672203,
  3891979620501130727492315855012633015372508364795949589816746144534130050380584715804,
  4705114652637762805955451959629950676039044082530927474601436397230626861602587378253994703873727609163487780,
  6254170119663934185342087968484329830419861602539666800783150088518299615589598503241370963018989012121770607348870524303075537008008996637902384,
  22185420415866999369654522632508746765181015181690443551947034663556199697242275204099575965863189480735832991540356803115062362667,
  163294755433861097830392325443298812647171229113981459575812534500468639843026470427,
  5424627864666851678955741759974919932964003040742802166418148106712930267228086494748821107335892464436429624682599266006343210,
  15040701282245088866529557189947950222551052413609184647551413595013139668178626249860821940091025582885664015298669892872003404234469855735675428766139072626697115139559533848055069669689869862235340176840290237038019861663635823797488078767019197581760085,
  317227641644970291634178082122168290953366403901257077858854254919654699430085481351524146335947105024648359827281754434133512884213982124674414244827054466241245742647,
  26191921445065565853739395898483379823917122035536918901137015358749693927750556961026154252618192973411175538124175186016683067595688984080781349488178,
  5297488149088722264751414705720524489726781659549057231603107538820575103805257579300816338845792698668226888344307920320041,
  5173328443891178663173645920576010450339916627112438040225255530826340929058720367215038892235815838603825919176999750184,
  6404270202535868605790298079727953746349938281914779583703606582414661243115639924628161190369903387057994362026002367785043068377112901459835007537,
]
def iterMycChunk_7 : List Nat := [
  3308748556804,
  3678133771369347469542920,
  78657520597599439777529904236042,
  10891030238841545684891858704298659137037,
  141635622877505066095235368825074595145372930794376295015253621269,
  3624688480516085953165388218489320308034846992763724845124594667564027244057,
  121171994443606444432631506289511721840224075622856175122,
  4705114652637762834503824162558543731419578471716157866489083065126471447141532564534373459930144478702077476,
  354979331830710921843289001514094742293543485021702678644272796420636772201568628378913262285667732965980774989563913416038424106,
  6876532768659712800612236108787916620117214262216098948363295525726126155598067951830816826990295166127038950950655426482860972252579642671819351502434082356,
  8313218291935896149010400985351838918907540221966514623927151258161744493709841557116722921651333556065217350127078400650845589544363819462191148485502449867647505620546077874724412,
  197411246051650948793007060531344076845838100054615268675324527102753654788681650767085683141060293505844771,
  5824649817928610496795122081684982652071063992971221527489038585734897707749705147886623332745293454160865419465217569054613977382517293,
  14688185337968911833930476150211181001919853940823700541823436697089908028877284255812060311814075759011817662195079555293964023342766357398246007390728363214021186851721722176462308393657411552717279676234654935908226473261287155236966682032111148336724,
  317227641644970291634178082122168290953366403901257077858854254919844043053859671782308746999446227310884942424466182562196819907388411041894103519650195850038649816631,
  11152414964573742858770252037406143417424398,
  4381979940458827811991548962230109706460573382879122218100594891587065744046486408201268175352674849,
  490547490642802209040325961099322551398395455677590987777590564393475474576122892604878675769136633136776405318118601337803294099983131581623925064612883602312940801591,
  16934324172527480923139939820452518875069052171431641168973922242211909777570413270559669735017335713182098563939414326376753501453230747475109948857330930122762319162910327514972562782368561000690022900149676940686923870242783752207390244359205722916415568182965576926810,
]
def iterMycChunk_8 : List Nat := [
  3642716022747825130440200,
  3833321883199042387778335677962,
  3646283195704056389573128,
  7210567224430127090722258538714903309363523552245776105442395655915594537237302961506430788164772173217765989404337537851153172131317094621700659062775239839581750,
  138656692709892,
  9096028223935120960634350818980363,
  2792358543912022490786834091487644558034446,
  122849320020102884284478322103518399875856210447,
  315284981971607189382290849190310970489953033021726261825777012522419770769460559359943074651571255776244107252261,
  4487147177423867238128731582885115475202238610522504100610890056309761841683567196481293624215166645794,
  7383621085153798579101903407952390984287962735847190231132898271015236429901521792655148354401835991525275693205435346167715939408861042869417400145606267141260805687,
  197411246051650949006788921853363708978083924057823096184049787906729539417667484771689608455934719294158371,
  3219370213848833352040556962734387656886648464020265762817556,
  5964441613356416038709016712428951311826011619053171370398934751363029874963594653891194589768646951336493527837087881180082989330730059310,
  227599670824181891506770708206018615511044902984461466607154937346555385531284671760357794109413263596546861390480735708651049,
  6254170367002221590819163550632970344001641291108063744139624275058437836528046113737477439827801521914642295142187254577062648680127399538014768,
  509333785818073857686774224418047808835836887729835367576960683830561154469728641868439196737744195132636707,
  235170261790310350313114262231773746555705066679666383794913388379011815960,
  275151118595143896036856162809672642694681618004536141217373265357117438556378405320022862872626126605891466233725956506796570632027694222207944230449,
]
def iterMycChunk_9 : List Nat := [
  3309824398852,
  3404673772477957,
  3665195744859614309516808,
  4279276847808216922162911905279498274502697388498679606165238871863609221329704613030112071895584,
  2600586548365673507365243594616331,
  3985387131393157942596777836925895257018402080064073036190072995794957288749030577960477,
  3456772308841787366924082841580618549387163048213697158165090270884375,
  217055960487539187914629657941835990439457800850354639632372796388286912447139618281585209250398552132985558941304882727,
  12149781738158790430825900642994618429868482855359222799492099793885483195126218726458372508890125968778650815367023605378133475288455057180718457134791342945781607502032732265102398998268837543497154649092953763381487516237432396,
  4487147177423867238128731582190835231642114973405025344598083349211986148290307144723156323312164937250,
  15401678113018971005994280995386552028185721316993226738166695253051731410031707706188859514274118555675608875141855775917902661322659677735932987652368930724055386147354449677868271852869593341804956453628449526276824068153220604286173425355404359646181034582,
  188266035129214238173283502438892086961826252038786979850816524416665591638248197126854553689829416481,
  3375754341356754280949279057756172472959436804317394715791893019158,
  456857951956616909280722924600655726528163492379329155923417363682273286000008594808055717283055775926240166014170834177921800035967614112071623154554674087476,
  202149115956890571782951855977844437993557938235210850492466982816491048363691504406210159058877152557218416164,
  412477258895046376421179487842191659271697748883699983727197127832328268105751395245223089925819936,
  4933670302004294716521552489810182272235637525129265617624666493571117664942193073441336839447023396426370309424678,
  31664090100257871794186597280822074740197919529643810051786570869366353823237665364038750295101550936324735320163006940954011765288758947713429913951871223065700611578725926458,
  302531854290933887460434234860440441046925020790232961581735885243788584814319283980833436162616787816309587175931855803406207954361713507691746460893396504413749,
]
def iterMycChunk_10 : List Nat := [
  3646257797609977364350472,
  3336700486148,
  3668740982994278037849608,
  99444929529245907233391027500126977400333,
  2859375148965911030565719146618648723106444815,
  4081036422546593545940220129774259878793313387075415127611892272779414654105645716514807326,
  3711681150837063655778599589306132784783515853009376713156746089672724944258586,
  262404554934638877903801119622872011847192399982963696687100663524642991138373017373103412642681729365707930580548386946435700240811039693735471,
  9140479870034848837304209996069415057287918956004518458266793610663432939007466977883545351584732020930598506619858164745526084816954888929651329942480080176071836808520997447664675157190909504,
  16299272730918188901579120591555132250933003398908646265143598427995635136305272500921572894,
  14688184845942469596220270693308545139210012122665219382374427338880019207205689697129708925870142170786781264940107317257815824447724468491870535904432688112008901503476107273491278974306513537339199391445595934607441271155894359177234451920917185138260,
  167213829564273764359402021319038388968382104627951694065416642957325158781010718734876,
  3891979774420124859921699431553073638380118892060470365119100569408011908972225240604,
  16299272730918188864463226231223252795054697624349182163830679589064439081370676025542837790,
  302009489130885935506320930735619887582095126208562486129876957017468169446588835330602638058176125473,
  393368967909857155247859466402236613532731770404529556014248969871834350242702520351167880734,
  4081036750983178013914544760455592896712355968540348364400436598923941575724007831472440862,
  56486993445248170641113947927570619263891149708937218993619640129487754597115078255096366704966150117547062282363052799179575724772897162613303857455813186959640931650578540273490706831959762462296627798112522693672637508790617306518762624678198103609912110313245272,
  302531854290933887460434234860440441046925020790232961581735885243788584814319677493197941652835622441813282871926015085040011799809472397920977366363654810764853,
]
def iterMycChunk_11 : List Nat := [
  3814727364472167637789486095882,
  3681675546231499703453192,
  2928000036745311642349048029049048078284916530704,
  88324840356475948540481032,
  3539734844253990217761481869447482451537552265610950895043707962305165848,
  3624688480516085982987757434314222030374453519985613716524756953400489966105,
  3070230687950929023781355028362031312363584986248381970,
  111730805674690495304879548454148619,
  21665449624870116571928244758309323012872085138369573781198276038629101266838159379003492154163270977281086905801129690542052906,
  14476662296408261544637170984688563147575915656258734878342052379447966518809,
  4594838681884975051848881406888821132863630337797930411135458118810104083355818624696318507937057204834851,
  155730014261113260276247204074777424605970793524180410989801307453105561935385,
  3456772445549316383692061755142320612304124420486735371866072137072151,
  16071290740804043826745215682164304458711887931022021808143883020050817829533687560939745146490768465861155,
  4818037711316851727113979013606853287022918429715816620605116962681170187832900823557553943761420472682561596965,
  349381828277246202716685511548743482219886909238697075620771110734916176613913,
  4081036583942356845117257383103711140576923398501971026042796422201875995450288287260870174,
  68288584848362830513446491000012151979197810125262554092255999082790250019791015656012153963973113058277906939703892682732683276148985098891614757003015195437072109861645509304126232166449667099346048701705415219209267846739638050615321343085339457551038178229790471267830743892329217656416,
  179544482354368436978610517920391165696932079352175693369690441528955070150612065697907204949535,
]
def iterMycChunk_12 : List Nat := [
  3388158522189317,
  3633280525557713371929096,
  3651011334683444998314504,
  2539635285774504159216521565706,
  3375754207853307931672555798957331134355118199232737260509927054870,
  78657520597690618637437884176906,
  4933670302004294716521552489810865204728254164321352315901247930032195561220480077824444257159465605116322279065126,
  5824649817928610542176373273585298872012516113466913831580890917328730455212961991590564126278204764269917178913851072047655142524855853,
  7210567465970506424904202546828506820593713609225771710090720967788316826075704875639793314845542960473902044145932955241910097078965862177165429829693620255137334,
  168889110830289735115042246803669120250975754654883553945973110908809205519824732261824355713634848,
  3219370194372841103425542984929055663367205288499296381961748,
  9584487820201661492695100869525951255136068907183258252381682309096703121354387757805537128504137574167542246946366569726654244015453541123147677585381551252580326399412216000589940457677468286846530,
  700132774182637897412940059960468404783756125232373875836526838462059940361855743457492196303573449948412045507650929040461939689231889422556039806361015620906474347746122208706592536532804775649018054470711379526,
  21875107411021450305767166461745743504263589149856021343184040586083345463831722612547797643566152035414495323215733946950861293120998711020750384,
  222145105452129805403655,
  16299272730918188970486156117911147322453630264395242463483922712813168176591446203325781534,
  4933670497119800145307839074932194378541341136472297326063646740729817066168900978398133653572608225856496435463718,
  51374621257535337136790938464010304654849414609031754474580921059430470083602884419721128056122461309812081055827595991267640534066578636199409689219857904859610956053192109938218021903791328216477406342524471277968014391756392641941181853181411531431508,
  207000694739855945505993253963918674169969621933381903108836648468137724306186586924871075195893936313582739260965,
]
def iterMycChunk_13 : List Nat := [
  3313050872324,
  3642737957569392657040904,
  71538598238194589190,
  3678194947221050116545032,
  2998272037627199121765425181746894564542954064199185,
  3891979620501130702192659160158547687924662255229384536196119540031421408721170859548,
  5424627864666851599105448658658570055621682227951620667210168480019449896710392400892049597723425555801652242332836699253507626,
  5964441413558897037681460440151461889862005487864881521119168095625659989687746629640380922895603589101291393119352272648980832183218347566,
  6254170329166817304205345908251900050749271959460298222887433405845240414169826227798613258161248745644615037445302262096286470037285130381303344,
  16299272730918188852105679073888998458655801414836681879569470591724521897310991290040589854,
  7928102771697899006850471255682918106525455751810963422965449288833012389131142496704691736432119419074929763153494972431988316365192676888008859458890011500722370545589421626,
  14007744642202824809560546152921360581880893835806877255803350760572353710203110976102548427234827489128100542020140508654259803554785374850515518283271445310911309503047516948184043432702459822124015628903101417393297408712592544994405470800184914,
  3891979620501130592692582519388833312069578465571036716238199785610872249793158060572,
  44560380782431832245158354804957013274969829423117826587026729187801582235744783325634012276334675493372970228450957028896000275080431186834680604573414849847534766531156710363820605367113367645448736060385334022348285331005310054828622,
  6715364031894250781847886824988552489480399755241636757535866300514647490985871022814569510946449663556391682654574329392174979339462136989128298639114803,
  576998556039833306469084535411685097902111282261158828206374787850680092903699058633736095619918302625853826989989232339500198975522476815197318910746579437108,
  7210567509591757662432610990488263084544810593532010960557545112923905694121186504394377367976507543589298216435962972614646715674089252501338683437911376573284918,
  51374621257535337136790938464006833453060093662963386538391849491878677962892106628650901074136386175611197697098271079317155749104822900945181604387631162186117115525753601112445729294604873676612699436036743869959092158628981274465346469592045283444308,
  250248484549178007034414991230755537527380523020421878640288261259318693920338510242151266661765108436260144859359458116983335376941745709,
]
def iterMycChunk_14 : List Nat := [
  3650980164092847009564168,
  3838279692707648464893450919434,
  11694154673892876910675113607801197300297356019216,
  101107070403322743731147907295923412492,
  4933670302004294814737284832715598721657878742831661833535177674261894689817058067174815179567631630567078639961638,
  4705114652637762805955451959629950676039044082530927474601436397230626861602587378253994703873727609159288356,
  5424627864666851599105448658658570055621682465898702787436926557422567166220502047867839343095564396526473280556918264681203242,
  5964441413558897037681460440151148660288897443267161272882708888369336429692280740342075924338614110783162370255316488898128673504048620078,
  5554819119494795835305952199202916875319566222888577143101892202499350416440139202299709049769348419584793530252843984570431513131,
  11152414964573742858770252037406143413224974,
  235170261790310350313114262231773746555705066679666383794913388379007616536,
  5824649817928610388360801211085412001818364734243048360467937593384433583679440068008184495015237879981729876093117453758975578580172333,
  4705114652637762714318701700217007518492272488108166860663496652633497695488780650863950688757650990180336164,
  11260337517403179161899189256827263776533633152903995069564436,
  701697967845794015910546416579264679867787512519519971146845838478373467890567043759603815527384167452056367712756603502473179735705957768961408291376687194173471888362018634373013052,
  11865021228670693585028229451346737306028362550480751523251334419467903468736118600968780951647291626408020146338032167738474197921906978186090420859502124529681877650885886021612940525918687082738767374265947855387744824761931,
  7210567509591757662432610990488263084544810593532010960557545112923905694121186504394377367976507543589298244020882708199801544678656549922558967429250931689601590,
  20861728106519174867407957517380013924104728553441692431724855730292595605449711252053061642781657658547626908388363853641887920069453809198,
  1086971725387109015008269995781017433274530216051738367621622559472199435389266697224533610643819055773564843243442186117686527747282662279304614959152559314694772411394796551379264983658176571675185595486843248938555675710742679137782405633835925612252808695776855,
]
def iterMycChunk_15 : List Nat := [
  3815967725904867109474968542730,
  3409077191896581,
  94838075188871190168286979436840459,
  89801118011332498152967,
  5424627864666851610827365371989845680564568345794309650130695585778506156785896390915064185375134710022864862560957193210824234,
  5688134587820908725170129489002549860328959677735731716946533545546646625861707223863080143036856189645308051339197648559608350901804,
  3219370086530025417015605734784442076068037223241428288669204,
  4933670616388456168564714509933417765911468472028996219499639769785518272340890443322935238411694329095763863281190,
  2792358527019292004979439899675603406690830,
  3891979774420124859921700842381660291967424116599345091476570016543771067825341938204,
  29489481915028646396646832377484137881731539526622565511415312876334743409638912756032077870426281296019195877167402711654092897929958019138714218467354050898645642807,
  2365219799489604993543,
  9766785936323577237932160045427857521908238,
  27729993039638330765069454395965149507090376108182825369016359470655628443645737447704576222899981277377633251750007320881098345926573683088455887925741205105620286247027082810,
  623232992188066617620864221808631704273817597545388454657851652099485899940993366427836100320711103474785701650479377902123782938042813278799599433612043947559897288247,
  22717870505847807226390297406933371111365825142002374838645904060920748610814834352663546302234937672601647391980503606780243375824428,
  1852800168398152024775493104916030526437929491935457814690650856945454994780132212133337994546018889783093946263568336602325548647065202217152284398353090017708485481563552731755246729402287795161342621644420265242219845685591469582582464748662263417633173389055530615652762644917450224698976,
  6107588007484310606199936679101895073809719475251972387405180826431829482785293074856441448248744975660999477260828591949078550636292142322223,
  645088353508669359824950247876067179452905804506700281942872902410904450576677200299855003283388675062637142852470059578724957166694520102156074876429255947648863278358954915359464002110305715677761,
]
def iterMycChunk_16 : List Nat := [
  3389260184450565,
  2792358433480559967685772001141477309679118,
  3654557725739613333494280,
  10635771717618696974060011837813547532,
  11694154673892876910675113607903918902542956758544,
  5688134778362670935355458058765387657407568206031970152472481734842564739908382901765342788331258311734161155745621002229012060177964,
  7560827737924045009748995311737497406622136848888498820303006211414000033301087042083093374871187401821825361709288713770039935879601660062844684392040149792132094232120,
  222812714606648023059576069347781739350526249602602692781491555100243533336,
  425482124049791050404983502440765245378169689680756214934789914341897970065482514731637870225176006486863052485669808627964742515205977588958687292977,
  168889110830289735115042246803669120250975711743513359178644806218245413124108406938832544999225888,
  21875107411021450305767166461744265480482039847653676083288322322247288729580036425832791165141419460969236433090237016196396003656849491545300528,
  608625968933658806270375216609991898704899997602918412751808254003404199161126334402183691719444436987095411768046267482542756775432434842577733821886761667538961974,
  11807319693070614040951341149202633336413128649727405451410999608854,
  8717040891680573259219633569151412687204971182530834909612122127265217608155341961666015275729835140840485700372088766201692877347570991737718815685105636752065311123540318141832784518718,
  10538255804589175031428721312642038253021719441386440779249793521547575132596382057020391608877947856116829824938871720401876109926474168315843230090810641958142261719467960057948274608379923607900140427463643718,
  15544197779577435273165476409004350648206473960608687106992312229923529737348164093468,
  64500890692121929245938104315668928775003469636419029799050012584909604435198614020894604745578238666431384338251628194635972956029970022500550510740593044900028321841899146736160249703727030232366942605504519540171734659384450954585289059259283204260680162514830936,
  8313218013458798544146173695305445611458329604081831062442854893902218718117188014110511838893181396953563341515381122732321101186979485204262502424862864366841097243469698719286844,
  6715364031894250781847886824988199824333217052945409129261030786841920073826238234209782057607710123170936475537749439924668918215409807296928010431295027,
]
def iterMycChunk_17 : List Nat := [
  3316275247620,
  3646283195704056385373704,
  3678194947221050112345608,
  3891979620501130675257314618738869697933827702075729577227417247027266160336448783900,
  9140479870034848706713757795180055833619493308317322364690934106798174559970275370145639525234268444288223639358579295281631685619076184019078350912589196536468367070708996006586444324752328256,
  2928000134827781133413321172091905885615419982352,
  14007744642202825088416005535250526263111836380770509560877875424278508194909148490154632867931059654752614036039550010941916546100973230399165813597031137395754346849763684077433427590292927836925676200750815363353109724368834589031676903856014930,
  152454645903653263474951688,
  17091026203095270806743391908631153522827274616149568036620918680782833274187106248063629798678048,
  537371780760431016300883642781232574863462971766627233667648199806623247362393009135253816489054171951351526183997497278731501638444584622231609104945,
  19428998331091529566243251336161060188063167551012423291546158241380560775706275600989406595734560544181267645571719718763500377643,
  8717040891680573085687455164028810080080471426555979149795582235584243437884469657096611826020900517269782186596735751313049736296943824787206635958399518467488881621784155688588999132734,
  3985387131393157811463490169588602569196431726744866790019646077616034552464555814685213,
  7742287603634222089982971199219197344381068133261822791990278360487936034100313131093087615868095899465549170390311642899033086482392988381312562471508475383133173085642297,
  33202204940967998304036690533132561847209668892650507373766590753687657534490590197414303117574858807225397345143971675446873995164507301584283956784933548487477243475174680339174972,
  5964441649439069357699550199337415998362957974872308321017249272025363823801085157570021679231365393644427186725908745813746457533900391982,
  33202204940967998149288237291595451917864724622836249058593890899140493390966308115695543488540479075521445723142212447935282618649157675570009860662554185327070961566608471309157948,
  16934324172527480585780356399896197208077232450266360330784407982272083382430954500626829670050474588310668647184866271940422616442961461215555693457934771775983802017897771791907177999046897826824556963506650351142482185723521029132066585574473738856732348305461658389082,
  5554819287383954129135838712231545128116588568562795682583960694295041124365643498806561581486359216761069121026436174884116295211,
]
def iterMycChunk_18 : List Nat := [
  3654521938954999243474440,
  3843236293290434927379391454730,
  3375754207853307960911055867339219064071555896690292793200722576918,
  114412345010883067068158017567841708556,
  94838075188871295197986233088214539,
  2792358527019292004979439899675603402491406,
  11694154673892876910675113607903918902542960957968,
  272286156150642229768992568006333210657017985518597555078199079059064888856,
  15179880644118589222862595907620389754934886120584963042131326709933987894440699419,
  16299272730918188768994762591048145985293751639719214691901570788804294869992591471098732062,
  9766785919430846752124765871628015852591630,
  7928102506121443330983828128459167269619219889526224876968390098484031560165844653743548959506785263781759752337642973402629453249204612378535621623681880595694392890617759290,
  7210567224430127200029231411763127757720430652278022228162769014940315836029935662921463935767383055797110411315239755493384135019731489797431726021202610552309302,
  8313218013458798544146173695305445611458329604081831062442854893900740694335638663788650633771200796922457610676024898247587143111573309392050271280399951226138553427410672253148732,
  11050162118552898601655130694943235540788958361820086392808085698138832551181429808623433555684365854750930754971065795331236242179167883436025192253443110705983714054730190332905709664043039043389812964511063652435528,
  6557972687396729375681408011506240891146873665754332096638058649661814593309737668139166072728615168856107477718692245399173400457906356700975518530098,
  5173328270594455336671303423555917792913133838607426325998466949481439722865291979913761804466864103309994673408047056424,
  4279276847808216901783415856229252567300626945394001487949799363899203611027980341520633304188448,
]
def iterMycChunk_19 : List Nat := [
  3655702530575716654777864,
  3413479537572357,
  96423216250618917391371203511818,
  117158241291144260804667569176836401274381,
  4487146999967348929539302174730733640948817632723426287821324864342381024708485549561820545308644351522,
  213886107112839772810834130934175615544249982740135586750432788,
  94838075188871295197986233092413963,
  241838687876098949808494403163135553797696162730976925643283,
  11807319672648555992867604274166904941742530916705417595077515025942,
  14476662296408261426878605418842612438096174933583184245035343086275765427737,
  4487146999967348846004447064861444740009822199893460504228448817799971325637275514325168767962225581602,
  11586934793623724409755169329381310886786370095335137588767798697615504279267082115318940261564316204461050853886659912070362481896746386262573540745466842699969550208734363727678694038297727359064997483369144051506801018442,
  4594838527966565188506201365785797076912872359368088006192993887384774813038339154060282795827423566542371,
  7383620837816450105736064642152745573130027882131037719697679205933074703636654824191377096705935653739823019737564722795386223374312803528640954980133371799889781303,
  16149830029036980129188044664026254230502802876612629044956255548178936728502073577135600070900934193323663627485087305402439797371419535324140372067252320954079846462529111591848676908421092206323640697652982483181808165204607605950831407004687793360761451949590104,
  4818037594843554829402184849380946967468894765604523986404334755225202029367939596316046661211525456916475847205,
  5173328270594455336671303423555917792913134065784104618600811588044052185018896274315783513573050490110142444089768937000,
  10538255804589174821489337136742806936941283477097178496003870518532895152902563190288374449136482648779043422584333822638883489448072381196034593430301975165437993297378817928797097297354305784616647813033363014,
]
def iterMycChunk_20 : List Nat := [
  3633280525557713367729672,
  3345298816516,
  3655740626585437725530632,
  104057421604814469166919176,
  3985387131393157859750522020486170796392870869982717507992231333295745998331658865623581,
  6557972687396729409699428034236001582217339592955229425188216743810784599162915510936385453797509323596083356905796843551957434162067147039835252477490,
  7210567224430127025195876154738217346028386478020267384008337997804981491921417664904023267267297457938313947281235003981621251121308930765592916624463224228546102,
  3891979774420124859921700842354075372231838961770340524179148796259779728270225503772,
  10487006527747194433490921982403158933421255231745553,
  4705114652637762822289439201806533705361309944481889236416381159654994416365816982697496950856137485176234532,
  3985387131393157785556666419123534641508596898423509195400215092952552820581924488321565,
  222812714606648998411079478857939155457369120556616219712746415395173026328,
  330335576602658407112700874259329106152690473942944467952726265004334845159337362971,
  14007744642202825088416005535250526263111836380770509560877875424278508194909148490154632867931059654752614036039550010939224727658809685831440785859830445412246596794380679667160074849065409325917563376758295302773980133001325882052235614063699538,
  256885570169833753721591337207623800090996124436589636907576034933243390664617991776392715806,
  3891979774420124859921699431553073638387255821976440404455556578106645779073233591836,
  7210567224430127153157229720818993956205498551262377567580229007162094406670915431751232811657656440261722119864586540287743800132595745328803018513465766813113910,
  16149830029036980450686500462935547345124441385497850819251067971481642389479110300500243874648215393765275450324456057961023366145620707602724418926777536931778912066213872581365622152577842644501503423982764225424432734409402925125722506242615785627715461288304216,
]
def iterMycChunk_21 : List Nat := [
  3819687596554779427032595963402,
  3846953744908116394961258159626,
  3681741338276118935897608,
  3681741338276118940097032,
  4279276991155906628678206978227173551459530413379089905444534233034336940021351290640369524416032,
  3891979620501130649957682049925326798348239158616708198633022551710785400950560398876,
  10538255804589175017674501508113166945806718189648114858685783797573734032469873760530556323831211992965544533826119277616196245999634162217812632934999946771571548084133473972845540549606954639338953252846700102,
  14137365523836192914684737289734924948804605133065170779630910526804654616,
  18973631182706571842034425132969785339905437061535569620650545157598203882525659766591217378647031781427019185128632537854980650,
  2792358543912022490786834091487644562233870,
  7560827737924045009748995311737497406622136848888498820303006211414000033301087042083093374871187401821825361709288713768586998517961902716125549288582495491340989341240,
  393675990798059899905946595143996173321677891873739984813952619589256936940696209244354133831793468553004800264645665719550594685854994401937327664,
  450342241011444409593134888612149888138560813946635518381731961837721051362172374322203332126,
  4487146999967348867373897513990355182684940416842391466714320129674210759968987139815226859268975106594,
  228160219757208574372945386350529695188345979449975008985852329364657179220505,
  4705114838714409013088071141973579909617796270196747235982478585699273057372522839513057145696869592606521892,
  7210567224430127153157229720818993956205498551262377567580229007162094406670915431751232811657656440261722119864587993225105439889942464463906476859729456893265462,
  14343930513615692890537989668096538893426520453909001790338944434461192391586968053918344056761405086466676772904499211201766121122621118291395364720466376102140515117445815979171916645442979149739584897800494390040555656193357703221489268801228559955,
]
def iterMycChunk_22 : List Nat := [
  3392564093293061,
  3416781297879557,
  3375754207853307966762771411522365083746744730715156742057182103062,
  2928000036745311642349048029049701723186478578192,
  10241217312253119563955978498439892933020219350544,
  4178981296687711838049718657499510033694040418455741802895739795336696095735754016614730338847,
  4279276847808216981448461699228986397694413788531709945508313049642926239689336347320404162905632,
  3219370213848833352040558129722891350367913077571292783189524,
  3891979620501130649957682049925326798348239158616708198633022551711477363849535632924,
  3375754341356754280949279057756172472953246504381577511587961071126,
  7210567224430127056382875627102290598759792853643591523142264849544018265270170726749391696001890286855295917712465549604869358763977347195938432597786495898329654,
  296168898071991201741738038807734079697056583051581956238395446334381590162134622375173649194675221535595169316,
  5964441649439069357699550200112314552308694162237777993317531441177160194725262843641846011219751576838879081787284950714681762592204004910,
  16149830029036980450686500462935547345124441385497850819251067971481642389479110300500243874648215393765275450324456057961023366145620707602724418926777536931778912066214214972688529555403513000225212042327599674159979262267526561722531375677750784072197042637637208,
  222812714606648023059576069347781739350526249602602692782145200001944149528,
  4487146999967348779982282352654464262478134620769659863151070263513086028565959363166566985477874779682,
  13358826296046090210357671294451261771308742886324414788129687713888653466683075881114196502241095094584030513124210747393242581299953975275468554977759025350030414130693051837462893938313037421295557202303625769413608724844996620385104430672,
  6107588007484310722545913422998778922976994154987671864006193157384523285725305635055203848983148393999304194630727680510359893671782810180143,
]
def iterMycChunk_23 : List Nat := [
  3320575464964,
  3348524240388,
  3660468762183828078860808,
  78657520597690618637437879977482,
  9096028208202539712306825324546571,
  3891979620501130724097615827327940326785533392322899299137030931809110229218410634780,
  7928102506121443464763747299072472200516455625305989369256889918536636968628130255914654972909475117315890812295077998159329176526274378842974091516144329828409978580149865018,
  14137365523836192871773367070704385868112723362678592973666501397583575576,
  7210567224430127090722258538714903309363523552245776105442393429295566666859809095759971666924463055236762427698495450655680268541511416287368666296555699437569590,
  4178981296687711756659934625639081245733550396533366165264575056278226923724598589508390971935,
  14007744642202825088416005535250526263111836380770509560877875424278508194909148490154632867931059654752614036039550010939224727658809685831440785859830786753477635240448184895614342722548234228428726397240093011736303143791415298612582078243407442,
  358046227846043529922050397675771976829926545063917715027529220954805891539748368415950111961599738661781759695717114225260812126127660,
  881733730511596153119920783881264674352579544539135557645697962190044070634187624131699791694677080301121505224136741052075189222004596355433687786589939739528182932126128860716181363930444424038147208913413450697089031009750847863797765477773608530,
  8313218013458798702508111087872216607025287605293200410297365779552365150035816026024780673656173149041824103013966686730110779278869476727350244246422688861459504322390145361780284,
  184306357753132089835440239978314997584657999542800,
  12149781738158790025872564311259408848778512122753712998672633205735980221878624930257685967956721083197127721725647038861791432399135560600434759782013686508825688751797034842217824589405219652778655677293055809378766156630512204,
  15401678113018970999326266562506701027892277671535805079092647521293455020214913279855164663037217672669994390941816543676779006174834909990907403318561127075819612085665833812930710661907461716895034212902036759598903979919017801639632790853281396969607005782,
  8313218013458798702508111087872216607025287605293200410297365779553843173817365378533892603561165673445432060970944276568014168247488088965333081800838601201535610178720914028365372,
]
def iterMycChunk_24 : List Nat := [
  3660424897058586299991560,
  3638007511616696885451272,
  82478388318244038015384881432914566668,
  4081036422546593627182369771522409300413290648939407119426382242807987588651305819250368030,
  3375754207853307953567866374626939630864754618621352033816017522198,
  300679189654929341680804108801184626092865975400663625551011097452564020889384656901879992721606482238019107,
  307895490206647645881143407412413057119094758810279552564235363791425557392051327499944408839425054468988385828,
  139701798150135243503353316247143779083775957879406213631294777311830744600,
  4487146999967348867373897513990355182684940416842391466714320129674210759968987139815226859268970907170,
  10487006545885625677662159515437631305416715972341265,
  8313218013458798583736786709032508800755288856014269517519034056223935976858562501826741122925905413209023885752748813554308023817924697523617683990278190716070038610049365459338812,
  152454645903653263479151112,
  4279276847808217070403951531143585326103887851013391818747946989198021769223478771011026180643360,
  7383620837816450246389719936132870798517735626814229386292046246211708959737599423456072032984008356707960365929081347085115164999952842996711272368790702868199647799,
  458801265501547853938950182273079809889914394632498564290779697019788225025236127047366639324642480849314733612528310250877111975629257728558,
  48525076884220924202350884928861544655090785125346509525412357527550560186954387306945913312070451041511625745218986424757959017589708620341998414036134957684603781980282837236713339417656339118515067017915871359943907270476170828,
  9584487820201661650275583731957492041880612477733043177691600974479782992120702838774883570141548255347101561552444106943036100346611568066757654647975665768868654418659206311774587774910953957623362,
  16934324172527480908369320150584209360528746440770918041499450568088900421048669956941132155323754504563514084848533930158179165622316269634165430570903932975979597531036862494279351012230141913396112899321962204295882961560506417323827331732054394956510595650260671531610,
]
def iterMycChunk_25 : List Nat := [
  3823405048172460894614462668298,
  3651011334683444994115080,
  73255524595911259425287,
  3624688480516086055145281516163188673485687240240522228364012707054076165657,
  3375754207853308017874008190140015384429703585169885246498384007702,
  4933670302004294846808409827515522404986945584264096646774910389739968621757696675586967981361669319714607932114470,
  11586935181764149010950600959680115854677283281861929016094236350797400779816591176302615446779651172543276750921835457351179377094576002017951645270371543385401655347469199894764727618817305545467053489705417755938703541834,
  124080122310252999099014662440460003164389453437804723502611,
  3891979620501130724097615827327940326785533392322899299137030931809802192117385869852,
  3711681004048472094781221979845876404267206533574375128391800520584018750604826,
  4487146999967348931481971066956461756403527391737391853279784659230505215865714129031019101974865911330,
  754959573287533622837556312834710550954442889257572466515542255927342480402802858422219386997479903872716399521190397983701682864979190279987731237693218219804080563583134770651770425381707587761497318979,
  453877515638490464621259883941881540396903913238453785325914398410791193757204898550185552190235180566916206680770790423782538475895039948169541260192460862484645430,
  322851821538925761927465829570878433781711905814247692109595660822957845266541983739438812414004468448474201061333542,
  12739969535871591514988309566362077550257612379761555763073693706767111243792088294960693408242902923237216366051271060001354407866081021250529200674819864767250166452579506437730015675747226612019876814353755708416561941313895657006670,
  4705114652637762714318701700217007518492272488108166860663496652633497695488780657054250624574855194112244260,
  29920360958235821657293674551594910015448411128033381561801505240024375611006736596233310915110009868420293411673176168183531095572958194328344934989330604712679271977078275595448292919599813956806058711451388598844544094347611710215367949654335276141257518938366169950717148068498446306855000504920634679646354767574536725977480993300648298098,
  4279276847808216983301135127026044613269355193841354230193886431913857665887560014056824384783904,
]
def iterMycChunk_26 : List Nat := [
  3395865853600261,
  3639190412462521277487624,
  10635771717618696957902205765916659212,
  4933670302004294772017543994020935160078316687883949807607675771662501792031794662740060750608950228675669360909862,
  96423216250727409237236442465802,
  5424627864666851646089906592837195171580939611063896403770973694624945393075823826833510354176110272868930350207335984080619050,
  3375754320934696232865542160964969471270930652389372223145616875030,
  14137365523836192799686138104338488709078295833577328364292327232691176984,
  7928102506121443464763747299072472197556769948285293970391622333100091072976719444102907249667117700365800242559185484014396480855587456115459402650619003184735256011352967738,
  3800761654026040820325300805694975794025097013023075055703927389275228209536529947,
  3985387131393157861475958607183810894628386193738648882316319674173237444728203130938909,
  259672313833849172371857231146176539093988404768559985442111201740310,
  3891979620501130624714107637190112952035249125552573325740711472300925098672982596124,
  1325591813032108619385358865072918511260198210031913588909332749666060005428180168693463547579735818459792543439083584198866413600249616481786404864404065619597349926400790180495312837322626248427462637790793728009068155303840945845298781794717344472659,
  810631669268018028646925771045856717493868448815255866008577266228499526380389795914687606722835955387635170656595740894085377886783702208646102119168441929739346450081792203984786623113948872407020598535699564102,
  5424627864666851554473956626131405461622168165733789490455554018950234021100219515930500307368407133991500060751793736982208042,
  10538255804589175017674501508113166945806718189648114858685783797573734032469873760530556323831211992965544533826119277616196245999634163011072530296503776534289612052721569118860854169829188832004117326251171398,
  10538255804589175022236942125735359920498233036771338846246132781721561185699386493238671024459273171722021422850613722250414694018707567108899634443174566826409905781569180789711915288028693066057886744402986566,
]
def iterMycChunk_27 : List Nat := [
  3323800888836,
  3654557725739613329294856,
  3891979620501130649957682049925326799801176520256465545352157655169131664640640550428,
  4381979492155614128294821791006206233090762125822647916713204604788335842641617523742834761621176865,
  4081036422546593653710982589985726676727243331124277637091684405251019779923694261637226014,
  11694154673892876928440809263304203091484694545936,
  2998272138063647880615240880222111626870190062093841,
  2998272156202079124786478432579327055147521629948433,
  322851821538925761927465829570878433781711905814247692109595660822957845266541983739438812414004468448474201057134118,
  3070230687950929023781355028362031312363584986252581394,
  7210567224430127193739960875129756639177476198060770885050826412316122030993749436968820344710945660847617544852618503012807778320266448238975851922647170769726006,
  194715887770170176351286295166829794423164095853128345721890462116789765809284910266368004796292596455605425099775526,
  6254170119663934144687107118831636030404414742427091050327507728396210512591016562673085925747100792764754835389116299326550500851762877150416432,
  1177362041666282105887616595894334735614881823934675243589727200147319057624333432604280911330839226333993024765941356867374890527111134447745404031952234919697763905333678540628128705700762289534344729161213763299070360893808514153852494,
  468199662618009980577722134772028105738652763303282248771220770029196248696998526079956186557871726280440787950659110,
  4818037404301069019462350541022215698936087027822762865319420572296701640180511386484685505287834613944664499749,
  9359851386915685205347249738239738322149035622786174978214454076640413078242873865991097236466355718112403868703558698186558691744737859440193022117163736103763948695119240567362387901288291288641,
  2287224613232458932205293466838623290910279671346150430447838813162461062454660437481058688195991579270793856873201454109080938629180392475416010902345666401073506203536442720050281435107999463532685203185498999150866996267917703248362431300180280114644910801583849939591621175621114208882618933317410944144334056217800298,
]
def iterMycChunk_28 : List Nat := [
  3665147263541455945205256,
  3856866944893097699215727926794,
  86254726910621043496455,
  3891979620501130722412619160631026168352412958967497566398663411421626951495760610844,
  3624688480516086078707422926102423123430934143062634011559883267184840562201,
  9140479870034848762173792397491142393264554017735464412212618762535716242851093876728594007190933742108494927152196300265199897566355430998026472009499281231919412941272571593713497082567853632,
  5424628046381636557915968944534098511054263889539626116310441604003271891054823439745809618915379316000774931887542953682061866,
  3891979620501130592692582519388833312069578465571036716238199785610872249793153861148,
  7560827737924045058897851356820933451679458291643079435918003682610056618080925817683536967911219455115510846655288841857683700106376412248430626168763906677400492049976,
  5173328475187891557166312665836100652673365323517567012955666248452298197212497306679770621446391353665388586958377842216,
  9140479870034848837304209996069415053875633692090483776870647720480500182746614543475352935984231809220969050367659023516620929827750654685810280428839247248894488640406314445650233033774205504,
  172942449490216688757803260726957179136999172766600759240676465570620626452300525836108140250762303009,
  16934324172527480813059047909423104492961206250239794420647007849264334650190447562457343721103127104732817470599416835435792245995956716491280184175343796338541038861008598353368768990914072349011803327884770807185886662998256637042854114706976882567844718048379978909274,
  21466806201763875360630014431606907777778631109316311349700923586459138339285858314439223999585080516223903887205618870578695213423434899192030253334199299205412634835290087321156570661768048749450375375352809205777095689462466606409588038114128111430779287038220223627384373039751198701729043220017764,
  12441376991902911739587157405970008127949520991402309754606921832570644811613822995647216188221601117383206438524576372813245897925245330763327092264927671844818201223354728810888301148083263438564460101710752125233563362101549475405,
  11260337536879171410514203213884958396117645688231625719023124,
  6876532768659712815471531061876504274395357587833659538276992579636672922827086479770991384774999180282157219289211740987558423435703452950045073228433458740,
  24749542505241201061564552254669174964602847963269992379137587741530027791523316702575460167876426624660791036375543478383745537636964113114249980595114473212023101999029300032587212040467699791985905148140867278747291850677776200624451206523590624214785034802512009370280266081408961361829238634223164513042229106843242,
]
def iterMycChunk_29 : List Nat := [
  3324876730884,
  3425585988183557,
  2792358527019292004980501608507021184730638,
  3711681128382773368795498838124102089028608792378631773965549777780732181744154,
  4933670302004294801952681925078987551717015915558241951011656764098054924157879650389195185119538239800267654569510,
  171226961473816334518601463044032495770320211602492306986037802651768777024728045344261661,
  246593892427036465889924100633944388068394995998697858054134894761083414993968666,
  9766785936323577237932160045427857517708814,
  14007744642202825179472785136599466503032864243268030051920184799146046768812648064518857108929337294009073951955970560545194067329752067805709660425790707239031742580985958176345646101076438434781019162770670520389843983926215323532147306946102866,
  5964441413558897037681460440151148660288897443267201058741621671300710585708719183650229971756560254495313974548008428472087135455297930798,
  1149767618814728619030875581928061265248908031186206292568092968893866267211263117777618077471522681966790063247989606315795791530381967234126371124953354413767347563802420449832156939160900673373383524571497815721748399310359877103181,
  19704611645347646526468721016785652567498477885298674808436548920554354671795953184527504182394986023390226946973222,
  15401678113018970999326266562506701027892277671535805079092647521293455020214913279855164663037217672669994390941816543676779006174834909990907403318561127078046232113536211306796457121143547085223610197886656939234389156351394060614882355123952019594029303382,
  14007744642202825161190291112240357531747829554238526508744111880066576384901274331202515198807691949575245201556169827781472737519531961644314434672807706759233414396505091012856274365392932073215784758915659832913280550031398038758911737132484178,
  45192499537226673506991732878835569963861718970103955115680285832316264610296187788737628032606828985842288741865122042141014049998881474580844116523410175986477023370605913165005536130718074264836736786762416093965985353,
  11807319693070614040951341149202633336419318949663222655614931515926,
  10050063900555777566599370487321059175307005109451403483091148183416112930745958100243053783793275854899776048812612590370475436397934027878742353523906113324456907665923307021018328260526407253902472775236,
  7560827737924045049029682606703919437623894100483312665924227628032410164075612705226414188395958370937169658985492260927143048587840433852846110365511896847298280299064,
]
def iterMycChunk_30 : List Nat := [
  3668689038403608179115528,
  2792358433480559985837368169671676099823118,
  3665195744859614313716232,
  2928000134827781133413321172091213922716444794384,
  4381979492155614154882565292118623602594787694249449173444028073108262798880722899487589914286643745,
  316679902074907850709475976267033359241282979059269617456121860081548703245626334595621800420642369885445667,
  219019373683547927358294150076595830317311982325898840832443338261,
  6715364031894250959185167599248818827532632883897071916761592975762035544989570661374799847386202826907029758501089881633766121249395878796867771093922355,
  11694154673892876928440809263304203091484698745360,
  3219370086530025417015605734784442076068037223241428292868628,
  12149781738158790430825900642994618429868482855359222799492099793885483195126218726458372508890125968778650815367023605378133473061835029310340963269044834877577017333560645440601240329413761325494192062805411890542611704047470156,
  5173328475187891557166312665836100652673365324547757142748498075902613695735676877158140075455641228915557253853812366888,
  9140479870034848833346923572499744455223667600377124002162552809219153396721556509756930894986675505969144403030819041197811222406970565859563498161292711038831981147577383366564831934851846720,
  13358827439597565741005479850963399063872582848916951818708231813995743985858930542325166610856971310474203221892523313101315055572850849535588216776465453755981789415956279242695691387477227302978168739577538179082970328529409164546331653712,
  15544197779577435399607773391299373866017344855221411004203413417811999682970603488796,
  13612912785909026968702288113770249966515945099628307290844607813673259323635923951132,
  43728656529993276511779571081766315673235417816831108064953701890438658557007580871304107306246875851605349976366862373346562685684970057396929934184666364685333292735684419775106274852356007853111100611296124205983922474347361359622872836761298774474285350983826304912050595503089143792297709512348417474412609542918459691250671442609334199877756247585654046527659276020262891362861931562626,
  24749542505241201061564552254669174964602847963269992379137587741528712970769735012591583751673654386934936719250833965604413067266016088064058252912638490167406413112017260583767400914292733596384058748592269196145139843439095366728419992691874247039077215300884730328038025119315449397888483665883282231023669653288554,
]
def iterMycChunk_31 : List Nat := [
  3638007511616696881251848,
  3655740626585437721331208,
  87696404307941892614,
  2600586532633092259037718083407371,
  148515714894402752025045925114044450900095306702508265227245137040508439,
  281268254975682064431087049409393116442575236976670554028709379041072139001068505766431463966,
  14824102191522059787951753816035536870053599727133752970831373740169910053164570,
  307648979688676453300473163145900802829014578781038958535274737518592593432,
  163294755433861098007228536444373426726935649050734076235758440388012850372080779803,
  5173328270594455347850194332113118818797559101125527783156378576930061652686078315049926935777575103295825196641301825064,
  7560827737924045049029682606703919437623894100483312665924227628032410164075612705226414188395958370937169658985492260927143048587840433852846110365511896847298276099640,
  194715887770170176351286295166829794423164046379686856029334144300090498371796628167198753231663100216526108096470566,
  338534671622000619738854409708113424581092343351080588001511379643093845559662464503205549512546284643154883590255166883368,
  10538255804589175022236942125735359920498233036771338846246132781721561185699386493239160588308897937394349516220729800040345810409700185239170493552405261163675281471382118133108093482685207300071120617772949062,
  6404270455810274908998823475848161632257680682094657273998975257659840344604719220467176870136710949201395165324922836127582581441318752687758276145,
  12090695365704308777934173336783496536487043737320863182244863599749655,
  23821413783539870444579697381279223447599562931359988262836647751038060189425168347559850975212502807502906178495919283387575943118184252974,
  15401679431444058683484517728904792544658239691130244613095347046493412108405744647377745508243869458651491140066001055710765827813929006111904554150303296480419502230340985880874571735411542074619253640076457135676120053456547519185938646360418432978700475990,
]
def iterMycChunk : Fin 32 → List Nat
  | ⟨0, _⟩ => iterMycChunk_0
  | ⟨1, _⟩ => iterMycChunk_1
  | ⟨2, _⟩ => iterMycChunk_2
  | ⟨3, _⟩ => iterMycChunk_3
  | ⟨4, _⟩ => iterMycChunk_4
  | ⟨5, _⟩ => iterMycChunk_5
  | ⟨6, _⟩ => iterMycChunk_6
  | ⟨7, _⟩ => iterMycChunk_7
  | ⟨8, _⟩ => iterMycChunk_8
  | ⟨9, _⟩ => iterMycChunk_9
  | ⟨10, _⟩ => iterMycChunk_10
  | ⟨11, _⟩ => iterMycChunk_11
  | ⟨12, _⟩ => iterMycChunk_12
  | ⟨13, _⟩ => iterMycChunk_13
  | ⟨14, _⟩ => iterMycChunk_14
  | ⟨15, _⟩ => iterMycChunk_15
  | ⟨16, _⟩ => iterMycChunk_16
  | ⟨17, _⟩ => iterMycChunk_17
  | ⟨18, _⟩ => iterMycChunk_18
  | ⟨19, _⟩ => iterMycChunk_19
  | ⟨20, _⟩ => iterMycChunk_20
  | ⟨21, _⟩ => iterMycChunk_21
  | ⟨22, _⟩ => iterMycChunk_22
  | ⟨23, _⟩ => iterMycChunk_23
  | ⟨24, _⟩ => iterMycChunk_24
  | ⟨25, _⟩ => iterMycChunk_25
  | ⟨26, _⟩ => iterMycChunk_26
  | ⟨27, _⟩ => iterMycChunk_27
  | ⟨28, _⟩ => iterMycChunk_28
  | ⟨29, _⟩ => iterMycChunk_29
  | ⟨30, _⟩ => iterMycChunk_30
  | ⟨_, _⟩ => iterMycChunk_31

def W_IterMycE1 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ iterMycChunk c ∧ w = decWord (unpack55Word v)

def B_IterMycE1 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ iterMycChunk c ∧ w = invWord (decWord (unpack55Word v))

theorem IterMycE1_inv_iff (w : Word) : B_IterMycE1 w ↔ W_IterMycE1 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; exact ⟨c, v, hm, invWord_invWord _⟩
  · rintro ⟨c, v, hm, heq⟩; exact ⟨c, v, hm, by rw [← invWord_invWord w, heq]⟩

def checkIterMycPacked (v : Nat) : Bool := checkJointPair m4_15 iterMycPairOpNat v

section
set_option maxRecDepth 8192

private theorem iterMycChunk_0_ok : iterMycChunk_0.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_1_ok : iterMycChunk_1.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_2_ok : iterMycChunk_2.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_3_ok : iterMycChunk_3.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_4_ok : iterMycChunk_4.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_5_ok : iterMycChunk_5.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_6_ok : iterMycChunk_6.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_7_ok : iterMycChunk_7.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_8_ok : iterMycChunk_8.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_9_ok : iterMycChunk_9.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_10_ok : iterMycChunk_10.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_11_ok : iterMycChunk_11.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_12_ok : iterMycChunk_12.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_13_ok : iterMycChunk_13.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_14_ok : iterMycChunk_14.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_15_ok : iterMycChunk_15.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_16_ok : iterMycChunk_16.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_17_ok : iterMycChunk_17.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_18_ok : iterMycChunk_18.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_19_ok : iterMycChunk_19.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_20_ok : iterMycChunk_20.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_21_ok : iterMycChunk_21.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_22_ok : iterMycChunk_22.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_23_ok : iterMycChunk_23.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_24_ok : iterMycChunk_24.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_25_ok : iterMycChunk_25.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_26_ok : iterMycChunk_26.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_27_ok : iterMycChunk_27.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_28_ok : iterMycChunk_28.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_29_ok : iterMycChunk_29.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_30_ok : iterMycChunk_30.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_31_ok : iterMycChunk_31.all checkIterMycPacked = true := Eq.refl true
private theorem iterMycChunk_all_ok (c : Fin 32) : (iterMycChunk c).all checkIterMycPacked = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact iterMycChunk_0_ok
  | 1, _ => exact iterMycChunk_1_ok
  | 2, _ => exact iterMycChunk_2_ok
  | 3, _ => exact iterMycChunk_3_ok
  | 4, _ => exact iterMycChunk_4_ok
  | 5, _ => exact iterMycChunk_5_ok
  | 6, _ => exact iterMycChunk_6_ok
  | 7, _ => exact iterMycChunk_7_ok
  | 8, _ => exact iterMycChunk_8_ok
  | 9, _ => exact iterMycChunk_9_ok
  | 10, _ => exact iterMycChunk_10_ok
  | 11, _ => exact iterMycChunk_11_ok
  | 12, _ => exact iterMycChunk_12_ok
  | 13, _ => exact iterMycChunk_13_ok
  | 14, _ => exact iterMycChunk_14_ok
  | 15, _ => exact iterMycChunk_15_ok
  | 16, _ => exact iterMycChunk_16_ok
  | 17, _ => exact iterMycChunk_17_ok
  | 18, _ => exact iterMycChunk_18_ok
  | 19, _ => exact iterMycChunk_19_ok
  | 20, _ => exact iterMycChunk_20_ok
  | 21, _ => exact iterMycChunk_21_ok
  | 22, _ => exact iterMycChunk_22_ok
  | 23, _ => exact iterMycChunk_23_ok
  | 24, _ => exact iterMycChunk_24_ok
  | 25, _ => exact iterMycChunk_25_ok
  | 26, _ => exact iterMycChunk_26_ok
  | 27, _ => exact iterMycChunk_27_ok
  | 28, _ => exact iterMycChunk_28_ok
  | 29, _ => exact iterMycChunk_29_ok
  | 30, _ => exact iterMycChunk_30_ok
  | 31, _ => exact iterMycChunk_31_ok
  | _ + 32, h => omega

private theorem h7_W_in_IterMycE1 : ∀ i : Fin 7, W_IterMycE1 (iterMycH7U i ++ iterMycH7V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, iterMycChunk_0[0]'(by decide), List.getElem_mem (l := iterMycChunk_0) (n := 0) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨27, by decide⟩, iterMycChunk_27[2]'(by decide), List.getElem_mem (l := iterMycChunk_27) (n := 2) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨25, by decide⟩, iterMycChunk_25[5]'(by decide), List.getElem_mem (l := iterMycChunk_25) (n := 5) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨17, by decide⟩, iterMycChunk_17[6]'(by decide), List.getElem_mem (l := iterMycChunk_17) (n := 6) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨12, by decide⟩, iterMycChunk_12[11]'(by decide), List.getElem_mem (l := iterMycChunk_12) (n := 11) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨19, by decide⟩, iterMycChunk_19[11]'(by decide), List.getElem_mem (l := iterMycChunk_19) (n := 11) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨12, by decide⟩, iterMycChunk_12[14]'(by decide), List.getElem_mem (l := iterMycChunk_12) (n := 14) (by decide), by rfl⟩
  | ⟨_ + 7, h⟩ => by omega

private theorem h7_B_in_IterMycE1 : ∀ i j : Fin 7, IterMycH7Edge i j → B_IterMycE1 (iterMycH7U i ++ iterMycH7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨0, by decide⟩, iterMycChunk_0[0]'(by decide), List.getElem_mem (l := iterMycChunk_0) (n := 0) (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, iterMycChunk_13[7]'(by decide), List.getElem_mem (l := iterMycChunk_13) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨15, by decide⟩, iterMycChunk_15[7]'(by decide), List.getElem_mem (l := iterMycChunk_15) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, iterMycChunk_0[0]'(by decide), List.getElem_mem (l := iterMycChunk_0) (n := 0) (by decide), by rfl⟩
  · exact ⟨⟨16, by decide⟩, iterMycChunk_16[1]'(by decide), List.getElem_mem (l := iterMycChunk_16) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨8, by decide⟩, iterMycChunk_8[3]'(by decide), List.getElem_mem (l := iterMycChunk_8) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨16, by decide⟩, iterMycChunk_16[1]'(by decide), List.getElem_mem (l := iterMycChunk_16) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, iterMycChunk_13[11]'(by decide), List.getElem_mem (l := iterMycChunk_13) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨15, by decide⟩, iterMycChunk_15[4]'(by decide), List.getElem_mem (l := iterMycChunk_15) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨15, by decide⟩, iterMycChunk_15[4]'(by decide), List.getElem_mem (l := iterMycChunk_15) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, iterMycChunk_13[11]'(by decide), List.getElem_mem (l := iterMycChunk_13) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, iterMycChunk_17[18]'(by decide), List.getElem_mem (l := iterMycChunk_17) (n := 18) (by decide), by rfl⟩
end

/-- `[机证]` 15TH ATLAS FAMILY CROWN JEWEL (`Cpl_H7jK1_IterMyc_n4e1(1830)`, `50`c / `57` AST, `1,188` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, `(W_IterMycE1, B_IterMycE1)` is `P_d`-sound and satisfies
    EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`! -/
theorem theorem_CplH7jK1IterMycN4E1_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplH7jK1IterMycN4E1.isClosed 0 = true ∧
    utCplH7jK1IterMycN4E1.astSize = 57 ∧
    (∀ w, B_IterMycE1 w ↔ W_IterMycE1 (invWord w)) ∧
    (∀ w, W_IterMycE1 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_IterMycE1 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_IterMycE1 B_IterMycE1) ∧
    SignedPromiseCertifies (iterMycRep3 K) W_IterMycE1 B_IterMycE1 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_IterMycE1 B_IterMycE1) ∧
    NonNegPromiseCertifies (nfaToNonNeg K iterMycNFA4) W_IterMycE1 B_IterMycE1 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_IterMycE1 B_IterMycE1) ∧
    NFAPromiseCertifies iterMycNFA4 W_IterMycE1 B_IterMycE1 := by
  have hlb := theorem_IterMycH7_universal_lower_bounds K W_IterMycE1 B_IterMycE1 iterMycH7U iterMycH7V h7_W_in_IterMycE1 h7_B_in_IterMycE1
  have hnfa : NFAPromiseCertifies iterMycNFA4 W_IterMycE1 B_IterMycE1 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_15 iterMycPairOpNat (List.all_eq_true.mp (iterMycChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 (fun k => (iterMycPairOpNat k).2) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_15 iterMycPairOpNat (List.all_eq_true.mp (iterMycChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 (fun k => (iterMycPairOpNat k).2) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utCplH7jK1IterMycN4E1_isClosed, utCplH7jK1IterMycN4E1_astSize, IterMycE1_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K iterMycNFA4 W_IterMycE1 B_IterMycE1 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_15 iterMycPairOpNat (List.all_eq_true.mp (iterMycChunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_15 iterMycPairOpNat (List.all_eq_true.mp (iterMycChunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_15 iterMycPairOpNat (List.all_eq_true.mp (iterMycChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold iterMycRep3 iterMycMatOp
      rw [intMat3Rep_eval_decWord K (fun k => (iterMycPairOpNat k).1) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_15 iterMycPairOpNat (List.all_eq_true.mp (iterMycChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold iterMycRep3 iterMycMatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (iterMycPairOpNat k).1) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

end Track61EIterMycE1
