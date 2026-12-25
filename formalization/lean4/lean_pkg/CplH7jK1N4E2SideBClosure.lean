/-!
# Sprint 58E Bonus Closure: 10th Family `Cpl_H7jK1_n4e2(2079)` (`1,188` Unfiltered Words)
# Exact Side-B Twin `4 = r_K = r_+ = r_NFA` (`4 <= r_K` Over Every `[FieldK K]`) — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* Machine-proves `theorem_CplH7jK1N4E2_rK_ge_4_every_field` (`4 <= r_K` over EVERY `[FieldK K]`)
  and `theorem_CplH7jK1N4E2_exact_rK_rplus_rNFA_4` (`4 = r_K = r_+ = r_NFA` over EVERY
  `[OrderedFieldK K]`), completing the Side-A vs Side-B twin pair on `utDrvH7jK1` (`40` cells / `47` AST).
-/

namespace Track58ESideB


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
-- SECTION 7 (PILLAR 3 — BONUS CROWN JEWEL #3): 10TH FAMILY `Cpl_H7jK1_n4e2(2079)`
--   (`594` pos + `594` neg = `1,188` UNFILTERED WORDS — SIDE-B TWIN OF `Cpl_H7jK1_n4e1`!)
--   EXACT `4 = r_K = r_+ = r_NFA` (`4 <= r_K` OVER EVERY `[FieldK K]`!)
-- ============================================================================

def utCplH7jK1N4E2 : UTerm := .app utDrvH7jK1 utB4End2
theorem utCplH7jK1N4E2_isClosed : utCplH7jK1N4E2.isClosed 0 = true := rfl
theorem utCplH7jK1N4E2_astSize : utCplH7jK1N4E2.astSize = 47 := rfl

private def cplH7E2Nfa4OpNat_d8 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.id) (.id) (.id)
private def cplH7E2Nfa4OpNat_d64 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_d8 cplH7E2Nfa4OpNat_d8 cplH7E2Nfa4OpNat_d8 cplH7E2Nfa4OpNat_d8 cplH7E2Nfa4OpNat_d8 cplH7E2Nfa4OpNat_d8 cplH7E2Nfa4OpNat_d8 cplH7E2Nfa4OpNat_d8
private def cplH7E2Nfa4OpNat_lo_8_0_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_6 m4_8 m4_2 m4_5) (.mat m4_8 m4_1 m4_4 m4_2) (.zero) (.full) (.id)
private def cplH7E2Nfa4OpNat_lo_8_0_1 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_2 m4_2) (.id) (.id) (.full) (.zero) (.id) (.mat m4_1 m4_6 m4_0 m4_10) (.id)
private def cplH7E2Nfa4OpNat_lo_8_0_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_0_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_lo_8_0_4 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_lo_64_0 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_lo_8_0_0 cplH7E2Nfa4OpNat_lo_8_0_1 cplH7E2Nfa4OpNat_lo_8_0_2 cplH7E2Nfa4OpNat_lo_8_0_3 cplH7E2Nfa4OpNat_lo_8_0_4 cplH7E2Nfa4OpNat_lo_8_0_5 cplH7E2Nfa4OpNat_lo_8_0_6 cplH7E2Nfa4OpNat_lo_8_0_7
private def cplH7E2Nfa4OpNat_lo_8_1_0 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_lo_8_1_1 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.mat m4_2 m4_1 m4_9 m4_1) (.id)
private def cplH7E2Nfa4OpNat_lo_8_1_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.mat m4_8 m4_1 m4_2 m4_1) (.id)
private def cplH7E2Nfa4OpNat_lo_8_1_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_lo_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_lo_8_1_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_lo_8_1_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.mat m4_0 m4_12 m4_2 m4_2)
private def cplH7E2Nfa4OpNat_lo_8_1_7 : T8 (Nfa4Op) := T8.mk (.mat m4_2 m4_14 m4_8 m4_15) (.full) (.zero) (.id) (.mat m4_0 m4_3 m4_2 m4_0) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_64_1 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_lo_8_1_0 cplH7E2Nfa4OpNat_lo_8_1_1 cplH7E2Nfa4OpNat_lo_8_1_2 cplH7E2Nfa4OpNat_lo_8_1_3 cplH7E2Nfa4OpNat_lo_8_1_4 cplH7E2Nfa4OpNat_lo_8_1_5 cplH7E2Nfa4OpNat_lo_8_1_6 cplH7E2Nfa4OpNat_lo_8_1_7
private def cplH7E2Nfa4OpNat_lo_8_2_0 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_2 m4_2 m4_0 m4_8) (.mat m4_8 m4_1 m4_0 m4_5) (.full) (.zero) (.id) (.mat m4_0 m4_9 m4_1 m4_4) (.mat m4_9 m4_14 m4_2 m4_2)
private def cplH7E2Nfa4OpNat_lo_8_2_1 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_8 m4_1 m4_0) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_1 m4_4 m4_10 m4_4)
private def cplH7E2Nfa4OpNat_lo_8_2_3 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.mat m4_12 m4_2 m4_1 m4_1) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_2_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_1 m4_1 m4_9 m4_3) (.mat m4_1 m4_3 m4_0 m4_4) (.mat m4_11 m4_2 m4_2 m4_6) (.id) (.full)
private def cplH7E2Nfa4OpNat_lo_8_2_5 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_0 m4_10 m4_10 m4_0) (.full) (.zero) (.mat m4_8 m4_1 m4_0 m4_0) (.mat m4_0 m4_1 m4_0 m4_5) (.full)
private def cplH7E2Nfa4OpNat_lo_8_2_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_2 m4_8 m4_0 m4_4) (.full) (.mat m4_0 m4_2 m4_0 m4_1) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_lo_8_2_7 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_3 m4_0 m4_0) (.mat m4_4 m4_6 m4_2 m4_0) (.mat m4_0 m4_4 m4_1 m4_0) (.id) (.id) (.id) (.id) (.mat m4_8 m4_4 m4_2 m4_1)
private def cplH7E2Nfa4OpNat_lo_64_2 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_lo_8_2_0 cplH7E2Nfa4OpNat_lo_8_2_1 cplH7E2Nfa4OpNat_lo_8_2_2 cplH7E2Nfa4OpNat_lo_8_2_3 cplH7E2Nfa4OpNat_lo_8_2_4 cplH7E2Nfa4OpNat_lo_8_2_5 cplH7E2Nfa4OpNat_lo_8_2_6 cplH7E2Nfa4OpNat_lo_8_2_7
private def cplH7E2Nfa4OpNat_lo_8_3_0 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_9 m4_0 m4_5) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_3_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.mat m4_2 m4_0 m4_14 m4_0) (.mat m4_5 m4_10 m4_6 m4_8) (.mat m4_0 m4_2 m4_7 m4_1) (.mat m4_5 m4_6 m4_4 m4_4)
private def cplH7E2Nfa4OpNat_lo_8_3_2 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_8 m4_8 m4_2 m4_4) (.mat m4_0 m4_8 m4_0 m4_1) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_lo_8_3_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_lo_8_3_4 : T8 (Nfa4Op) := T8.mk (.mat m4_5 m4_2 m4_4 m4_8) (.full) (.zero) (.mat m4_4 m4_5 m4_4 m4_13) (.mat m4_0 m4_0 m4_6 m4_0) (.full) (.zero) (.mat m4_0 m4_14 m4_12 m4_0)
private def cplH7E2Nfa4OpNat_lo_8_3_5 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_1 m4_0) (.mat m4_0 m4_4 m4_4 m4_0) (.mat m4_0 m4_1 m4_0 m4_0) (.id) (.mat m4_0 m4_8 m4_5 m4_0) (.mat m4_0 m4_5 m4_0 m4_0) (.id) (.mat m4_4 m4_10 m4_2 m4_8)
private def cplH7E2Nfa4OpNat_lo_8_3_6 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_12 m4_12 m4_0) (.id) (.id) (.id) (.id) (.mat m4_8 m4_10 m4_10 m4_0) (.mat m4_0 m4_8 m4_0 m4_2) (.full)
private def cplH7E2Nfa4OpNat_lo_8_3_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.mat m4_4 m4_4 m4_1 m4_0) (.mat m4_0 m4_4 m4_8 m4_0) (.full)
private def cplH7E2Nfa4OpNat_lo_64_3 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_lo_8_3_0 cplH7E2Nfa4OpNat_lo_8_3_1 cplH7E2Nfa4OpNat_lo_8_3_2 cplH7E2Nfa4OpNat_lo_8_3_3 cplH7E2Nfa4OpNat_lo_8_3_4 cplH7E2Nfa4OpNat_lo_8_3_5 cplH7E2Nfa4OpNat_lo_8_3_6 cplH7E2Nfa4OpNat_lo_8_3_7
private def cplH7E2Nfa4OpNat_lo_8_4_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.mat m4_10 m4_0 m4_0 m4_0) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_4_1 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_1 m4_6 m4_4 m4_10) (.mat m4_0 m4_8 m4_0 m4_0) (.full) (.zero) (.mat m4_6 m4_6 m4_8 m4_8) (.mat m4_0 m4_11 m4_11 m4_0) (.mat m4_4 m4_0 m4_4 m4_4)
private def cplH7E2Nfa4OpNat_lo_8_4_2 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_2 m4_8 m4_8 m4_4) (.mat m4_0 m4_8 m4_0 m4_4) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_lo_8_4_3 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_1 m4_2 m4_0) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_4_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_4_5 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_6 m4_6 m4_4 m4_6) (.mat m4_0 m4_1 m4_4 m4_0) (.full) (.zero) (.id) (.id) (.id)
private def cplH7E2Nfa4OpNat_lo_8_4_6 : T8 (Nfa4Op) := T8.mk (.mat m4_2 m4_2 m4_8 m4_2) (.full) (.mat m4_1 m4_0 m4_0 m4_9) (.full) (.zero) (.mat m4_0 m4_0 m4_0 m4_1) (.full) (.full)
private def cplH7E2Nfa4OpNat_lo_8_4_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_7 m4_7 m4_5 m4_0) (.mat m4_0 m4_12 m4_12 m4_0) (.id) (.mat m4_0 m4_10 m4_4 m4_0) (.mat m4_0 m4_4 m4_4 m4_1)
private def cplH7E2Nfa4OpNat_lo_64_4 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_lo_8_4_0 cplH7E2Nfa4OpNat_lo_8_4_1 cplH7E2Nfa4OpNat_lo_8_4_2 cplH7E2Nfa4OpNat_lo_8_4_3 cplH7E2Nfa4OpNat_lo_8_4_4 cplH7E2Nfa4OpNat_lo_8_4_5 cplH7E2Nfa4OpNat_lo_8_4_6 cplH7E2Nfa4OpNat_lo_8_4_7
private def cplH7E2Nfa4OpNat_lo_8_5_0 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_2 m4_8 m4_0 m4_0) (.mat m4_0 m4_2 m4_2 m4_0) (.full) (.zero) (.id) (.id) (.mat m4_0 m4_8 m4_8 m4_0)
private def cplH7E2Nfa4OpNat_lo_8_5_1 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_1 m4_0 m4_6) (.full) (.zero) (.mat m4_0 m4_0 m4_4 m4_4) (.mat m4_9 m4_2 m4_3 m4_0) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_lo_8_5_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_5_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.full) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_5_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_lo_8_5_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_4 m4_11 m4_4 m4_9) (.mat m4_0 m4_12 m4_3 m4_0) (.full)
private def cplH7E2Nfa4OpNat_lo_8_5_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_1 m4_5 m4_0 m4_0) (.id) (.full) (.zero) (.mat m4_8 m4_8 m4_0 m4_0)
private def cplH7E2Nfa4OpNat_lo_8_5_7 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_12 m4_0 m4_12) (.full) (.zero) (.mat m4_0 m4_0 m4_0 m4_4) (.mat m4_8 m4_2 m4_11 m4_0) (.mat m4_1 m4_4 m4_0 m4_0) (.mat m4_8 m4_5 m4_14 m4_0) (.zero)
private def cplH7E2Nfa4OpNat_lo_64_5 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_lo_8_5_0 cplH7E2Nfa4OpNat_lo_8_5_1 cplH7E2Nfa4OpNat_lo_8_5_2 cplH7E2Nfa4OpNat_lo_8_5_3 cplH7E2Nfa4OpNat_lo_8_5_4 cplH7E2Nfa4OpNat_lo_8_5_5 cplH7E2Nfa4OpNat_lo_8_5_6 cplH7E2Nfa4OpNat_lo_8_5_7
private def cplH7E2Nfa4OpNat_lo_8_6_0 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_6_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_6_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_0 m4_0 m4_10 m4_0) (.mat m4_1 m4_0 m4_4 m4_0) (.full)
private def cplH7E2Nfa4OpNat_lo_8_6_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_6_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_6_5 : T8 (Nfa4Op) := T8.mk (.mat m4_2 m4_0 m4_0 m4_0) (.full) (.mat m4_1 m4_2 m4_0 m4_0) (.full) (.zero) (.zero) (.full) (.full)
private def cplH7E2Nfa4OpNat_lo_8_6_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_1 m4_0 m4_4 m4_0) (.mat m4_0 m4_7 m4_7 m4_0) (.full) (.mat m4_12 m4_12 m4_8 m4_12) (.mat m4_1 m4_0 m4_0 m4_4)
private def cplH7E2Nfa4OpNat_lo_8_6_7 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.id) (.id) (.mat m4_2 m4_0 m4_0 m4_0)
private def cplH7E2Nfa4OpNat_lo_64_6 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_lo_8_6_0 cplH7E2Nfa4OpNat_lo_8_6_1 cplH7E2Nfa4OpNat_lo_8_6_2 cplH7E2Nfa4OpNat_lo_8_6_3 cplH7E2Nfa4OpNat_lo_8_6_4 cplH7E2Nfa4OpNat_lo_8_6_5 cplH7E2Nfa4OpNat_lo_8_6_6 cplH7E2Nfa4OpNat_lo_8_6_7
private def cplH7E2Nfa4OpNat_lo_8_7_0 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_8 m4_0 m4_1) (.full) (.zero) (.full) (.zero) (.full) (.mat m4_12 m4_0 m4_0 m4_0) (.full)
private def cplH7E2Nfa4OpNat_lo_8_7_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_7_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_7_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_7_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_8 m4_4 m4_0 m4_13) (.mat m4_0 m4_8 m4_0 m4_10) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_7_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.full) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_7_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_0 m4_0 m4_8 m4_0) (.id) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_8_7_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_lo_64_7 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_lo_8_7_0 cplH7E2Nfa4OpNat_lo_8_7_1 cplH7E2Nfa4OpNat_lo_8_7_2 cplH7E2Nfa4OpNat_lo_8_7_3 cplH7E2Nfa4OpNat_lo_8_7_4 cplH7E2Nfa4OpNat_lo_8_7_5 cplH7E2Nfa4OpNat_lo_8_7_6 cplH7E2Nfa4OpNat_lo_8_7_7
private def cplH7E2Nfa4OpNat_lo_512 : T512 (Nfa4Op) := T512.mk cplH7E2Nfa4OpNat_lo_64_0 cplH7E2Nfa4OpNat_lo_64_1 cplH7E2Nfa4OpNat_lo_64_2 cplH7E2Nfa4OpNat_lo_64_3 cplH7E2Nfa4OpNat_lo_64_4 cplH7E2Nfa4OpNat_lo_64_5 cplH7E2Nfa4OpNat_lo_64_6 cplH7E2Nfa4OpNat_lo_64_7
private def cplH7E2Nfa4OpNat_hi_8_0_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_0_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_0_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_0 m4_0 m4_0 m4_1) (.full) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_hi_8_0_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_0_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_hi_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_hi_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_64_0 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_hi_8_0_0 cplH7E2Nfa4OpNat_hi_8_0_1 cplH7E2Nfa4OpNat_hi_8_0_2 cplH7E2Nfa4OpNat_hi_8_0_3 cplH7E2Nfa4OpNat_hi_8_0_4 cplH7E2Nfa4OpNat_hi_8_0_5 cplH7E2Nfa4OpNat_hi_8_0_6 cplH7E2Nfa4OpNat_hi_8_0_7
private def cplH7E2Nfa4OpNat_hi_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.zero) (.full) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_1_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_1_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.full) (.full)
private def cplH7E2Nfa4OpNat_hi_8_1_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_hi_8_1_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_1_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_64_1 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_hi_8_1_0 cplH7E2Nfa4OpNat_hi_8_1_1 cplH7E2Nfa4OpNat_hi_8_1_2 cplH7E2Nfa4OpNat_hi_8_1_3 cplH7E2Nfa4OpNat_hi_8_1_4 cplH7E2Nfa4OpNat_hi_8_1_5 cplH7E2Nfa4OpNat_hi_8_1_6 cplH7E2Nfa4OpNat_hi_8_1_7
private def cplH7E2Nfa4OpNat_hi_8_2_0 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_hi_8_2_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def cplH7E2Nfa4OpNat_hi_8_2_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.id) (.id) (.id)
private def cplH7E2Nfa4OpNat_hi_8_2_4 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_2_5 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def cplH7E2Nfa4OpNat_hi_8_2_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_hi_8_2_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_hi_64_2 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_hi_8_2_0 cplH7E2Nfa4OpNat_hi_8_2_1 cplH7E2Nfa4OpNat_hi_8_2_2 cplH7E2Nfa4OpNat_hi_8_2_3 cplH7E2Nfa4OpNat_hi_8_2_4 cplH7E2Nfa4OpNat_hi_8_2_5 cplH7E2Nfa4OpNat_hi_8_2_6 cplH7E2Nfa4OpNat_hi_8_2_7
private def cplH7E2Nfa4OpNat_hi_8_3_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_hi_8_3_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def cplH7E2Nfa4OpNat_hi_8_3_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_hi_8_3_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def cplH7E2Nfa4OpNat_hi_8_3_4 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.id) (.id) (.id)
private def cplH7E2Nfa4OpNat_hi_8_3_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def cplH7E2Nfa4OpNat_hi_8_3_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.id)
private def cplH7E2Nfa4OpNat_hi_64_3 : T64 (Nfa4Op) := T64.mk cplH7E2Nfa4OpNat_hi_8_3_0 cplH7E2Nfa4OpNat_hi_8_3_1 cplH7E2Nfa4OpNat_hi_8_3_2 cplH7E2Nfa4OpNat_hi_8_3_3 cplH7E2Nfa4OpNat_hi_8_3_4 cplH7E2Nfa4OpNat_hi_8_3_5 cplH7E2Nfa4OpNat_hi_8_3_6 cplH7E2Nfa4OpNat_d8
private def cplH7E2Nfa4OpNat_hi_512 : T512 (Nfa4Op) := T512.mk cplH7E2Nfa4OpNat_hi_64_0 cplH7E2Nfa4OpNat_hi_64_1 cplH7E2Nfa4OpNat_hi_64_2 cplH7E2Nfa4OpNat_hi_64_3 cplH7E2Nfa4OpNat_d64 cplH7E2Nfa4OpNat_d64 cplH7E2Nfa4OpNat_d64 cplH7E2Nfa4OpNat_d64
private def cplH7E2Nfa4OpNat_t1024 : T1024 (Nfa4Op) := T1024.mk cplH7E2Nfa4OpNat_lo_512 cplH7E2Nfa4OpNat_hi_512
def cplH7E2Nfa4OpNat (k : Nat) : Nfa4Op := getT1024 cplH7E2Nfa4OpNat_t1024 (.id) k

def cplH7E2Nfa4Op (l : SignedLetter) : Nfa4Op := cplH7E2Nfa4OpNat (encLetter l)
def cplH7E2NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_15 cplH7E2Nfa4Op

def cplH7E2Chunk_0 : List Nat := [
  204297624275447153272994909575003999246176876916225144647350701480432742386190647265767819420219564754585067038840835744096360990734165470792943800050065456558309748874825507251615906079267974237078518372768751803540538143210746738668315526475114158447878781800280820593853921617073134709361237033073117684188230682777694704904784806963623903580047180841654849094562172970835403391333029970643133303218423096567955854937721127832320205326336788432423889723058242756052957331938167438737965534835010906495887501233380498890765870773571293692547472868196920745969285935175721517778792516291,
  16537425949733867945676331020368380206244536856576202944464506263620850859514125262053576231504006768364930477142751172559895817005484479326533292671151792813728713447671148469964640824571547053384937596458708901204015209305762382391553611195076985219490068278149934681,
  1559724401713942550321629388455313005574788677375728677617966151820540889005710259586568725201708933465651366265504968241200977510265823581137381545356386944576714220861751143933886294025758507319024288852146933745666668950710818694825579693449472594,
  12149781738158790341383007736752913912263846802726171708169894333264388149561812915752968207320434664871618117007546562691149584355109558647065120596059910657467517746891846023667254158762334925425837664681381171608151541407555148,
  10791173943899315049890597612737258250992198204459691610890289876358538201240098980299015343573438355004911312903419628136234841970127928125613781999590925496329927784675569628493990926561680996830734844071821135431,
  10050063900555777492613943544621192314800373231849106102629422647654117310488245614124246253627002940771212888424450056273572491106026791454892159370210222005481433140213195758424993805013542201096639874628,
  876220422248013750563746870826290395660660446662869227355000301943154637479885739399048320116381986126176183075017113933070151672062910961456285395331128197554946368460888000451372953850928140864,
  8313218013458798637709669273777907832458837139168926079703225783035418205743425476194817355375477652722269469748943080034295903749377430411087900612973854836736676917226949849384508,
  615439931554172915427380847042937901312357297806896673793033407434363484991670682954957504776533959560232510943895413511279574056192460402880564133368633740422758673376824,
  7210567224430127078223049308152327369028914685195943715922353470415210806190103318632128357572743741514391329449221981318958595582317372354045072947049058688566838,
  27464220221181070408430617203187493899003627357694196386615923954006559700310317696160296709850153062441196562005008982880457115673309823429569274670391232052,
  6557972687396729335868760305505019271348130770003644060421757941894257524081160583557608241322604096377586084143443651163879324280192949026634271301170,
  6107588169455472521195283159564358343226113591286607638356257468182362680510465214883335448084434905782942882060010977033654872534065955306031,
  232973667286479339770829905960944986452876465298569164364942788196782001617770943046815742983626726006133851682077990426904605068284460,
  5173328270594455294057033406247764239242915399301836680654927355823680225783704899437896562090872750179913790135413507624,
  18791782040927549705399402571886145456026035236220103886097818591809003742420542794837445714945930095323258404,
  17501210831969557055642247470424195214449937221570755594070620146328438922317609639183458566689909281,
  3891979620501130592654694088542869043100252422889481337060470085281382152129388480028,
  3456772400514216239884673033893142448704216636900322657167827743099415,
  2998272117140356393570733192627692098165005370387985,
  10891030238841545612863078664869633406477,
  54512940378509338395984004617,
  3659283550982598752737800,
]
def cplH7E2Chunk_1 : List Nat := [
  71955705513878499534198943009878141788645136195798338920050282950349744163339292394090307634740060830078931273363633347157671316290662906735826266575042579147334375843717744826227803258424061992679684770561599823653726610353799097817795190979499620980948443925803635207523723001910989147697699359968613163517149549307526680740344989490808889995918115416657408608011645589762296180967626604403283358850882455283155976014431570297670508826018948310316725911,
  16934324172527480483160003934020792478665475156443002151875232187464630659609124140948066070502162477746227300002561563519885694125830827250417650597637455147833758942075861877405072890555137351142869075041637511386009934817523753318679761011772655824537114473300513267290,
  1559724401713942550321629388455313005574788677375728677617966151820540889005710259586568725201708933465651366265504968241200977510265823581137381545356386944576714220861751143933886294025758507319024288852146933745665378483082886163389981848462222930,
  12149781738158790341383007736752913912263846802726171708169894333264388148924558793449259239082218675298738893081003853741883692398567239238811874832713880507643478352054002759737997959706398478039809010855978818378396749472466508,
  11050162118552898701985220883901014451352099788642746874267998131136407568463837577662071902115865859967307116540662396532431449417091543723156087543137852176459500992013236850285684933061918022806928642279646563409480,
  10050063900555777401241212167747520627631382369758841802686864152861680038121684713894747266687849727226834984628452510549212113379626651950742389532574331247889379556112164033594109574819127322331207173700,
  296750381473049291991778105254565109576772400947635907591139064197384365791229424097616307697995988379679651991527206446953590285435910589385058099807584958022688092696550079965432638307847302720,
  8512735471536660420225156062981749576361542014019468269425689343132324583411199371149336591369956737059003270708210810318550056389405503621947780936170092658856567700920816951796267581,
  7560827737924044993369233701539913301948069728649831084175492032570448974339865144940880028209888933220004324856082595565642407640536121271519662496258559278570975266360,
  7210567224430127071979552066612998792778232700901618954326041171779610715169412391962675898486963779334670336892053723398015193693556011533434162264899399136052790,
  6876532768659712922607681049648739010033814091593587540690061192897142062963465768564482350029842918487774421694406872800659177756613699208809736082833802804,
  6557972687396729395492249536179293642076315013497911708183980308068308515929376509526394047012353517249009416770493726329434360755865238422791963811378,
  6107588007484310619410835491032357580351483472782655714123607828372139267868415866851551742411292062314647990524738092088951244223104593627695,
  5688134587820908683295861807560715070888469729099283258587343565435963141799872564014306180756242928707571651009964067926284137668140,
  21157665649287222916600929813098989977086477607805860256679675713230174925039663269006938221771351875311547958280805541285417,
  204580859983654485161417731307361881290900349557646022176753522633539712995877324520278661541576709279793765012936230,
  190530773237220015860987380024859897494624340859569259153806470905989384408445456477423640217203605652899363,
  16690455276460225158352026550444465030432570561398456630984038355166813032344690621433664717343,
  3891979620501130661746145873805677670765212969599675709257284760764232680947987777052,
  3456772400514216239883328687957583880404163433587505189524220758626839,
  10487006506823902946446414288764110306642924662307345,
  10891030238841545612867694857791594905101,
  49556340972850099315569334793,
  70176777887838358670497288,
]
def cplH7E2Chunk_2 : List Nat := [
  274070988936858692865491559181470365347953417544317245999170099411287415536378765147307789581269999678249053075940180422159649740524614397171034097485681673007540039612489152988608819446775597421071966493797355945947399795733295072881095492106047258724487968229618074766373718487407004768517324346268999689487144136247144203253746948936765539224440921095722564176561412910974216332959398312655005438206875285767633516288132812980787572469430819345045,
  16934324621620012549030066713684240365613741978787312306180003393096062877219032217356951051149121224489122401414888474407387366071842562358013721212723216517771420234589159920399166127422098627766773988940781555447781600455948775876729594027793613843641700411928335097434,
  14343930513615692611102630153235484296083857953168936163451538765941276394013984772207895786849993252533687780654214217047622327892844480733081080375611426278031905829557986612477440530289851082046627823558250802206491126217778285826976936948948278867,
  12149781738158790230920153566538566231499940581716131918343452832863974730032854038957343939723076770559434997561846155062615789849578470731079175473877990641768910207510168772867459422898426144639785410733110527410773623696268876,
  11050162118552898414922570879927909271796256932481867283139285845865146723267163708161378916772620650573300532809386230055954262369592073638392594684910567543155605136401079619966454022582790566979114664958990749795912,
  10050063900555777409943377238453606377348488386604281819848365968572337278676601413369683643666896084718075711547320350373745186022597675169466677024782334391737153933385236727991007191771739201138092678724,
  9140479870034848607793002356269452404844739299764752594468422915831347343793746696280661961861114087924696315318560023537040070187879837359971899080333351165540178169572460343486180185100781120,
  8512735245781809734990007906853389985333566821991451542460107695928100340915387428383674170067652313891453302869333392749755903876704582739369425058725498784262948888670139478859966013,
  7560827737924044931174812151345134823306863244944021877866997712594100086311593777438002624670197341502194402668547388284961265703396680145715846503825483900414561617464,
  7210567224430127062602100176853323435471979966386983305530570205134555336344103480653458815840140432500370571160421642276415752412778266228512422292011811344483894,
  28123361506489416098229919528354420339079295743819295938368011631341295104499822276903063755105639309153333759540828774905836903700120522317624774368608153027125,
  6557972687396729301798078672268887325512676255181807873712215257946564285685597323742111461534274121157075283846956737348072605552783602804687433106994,
  6107588007484310677583760864063172313794176911406750842631055839997156836626246442216164085759829667259685667094602474820901381883357843624495,
  5688134587820908683295861807560715070888469729099284311893770806188976875821299115160880128671431104591147782314227429100196145923628,
  21157665649287222916574050691105235604375031634751384673837171777540024696602443944509080306567624334632123786303090562213417,
  19704611645347646359886759241032832304593551227853078797101921741811057857943992513380303421598386298632058219529766,
  4487146999967348855710282641554649947145790712047565010940656753347375135388336221506917445719516251682,
  4279276847808216875851415621253423990678727716923288670304224539456038083893431294332021839496736,
  159407051853840024901831932416159776075205722622204909263279875591197082072005019834908,
  12090695320669208634125440284923716481238467390958171820200125350478359,
  11694154673892876833334799947803350708136244676112,
  2792358433480559958001378936396552387692046,
  54512940378509338395988204041,
  46152939063357281798,
  3395865852547589,
]
def cplH7E2Chunk_3 : List Nat := [
  63909503116865853137407471047934699788638967884505618788861932605161944752100491790398297294884839761889895929214551591345554052924920277948060358236907031238526451755928284735714144525856657755084336032639998561303547888699485725928162998201172008596440359593365694691766759225364760944366395162403135945205124296332698427054364278244857025824589713374009883091051753953779557478329710978632154794270931798978217211945710496643983513493138,
  16934324172527480637072934305018547132993846096898651857006787852323339732437092991317831966968180513344231740762369907898009977014725761719954584781148251995262406750141782159596086179449230516915632023276622236188570570473446147812729209486372275431590520700248283678298,
  14343930894011863636752930725971078350058805339940323665867808493943676547971388246844953450367944495093719001364310315358918206042649174785735630244769653231285520210094298072016446360305042550484484139276387147952570236814974552914963818673412309587,
  12149781738158790341383007736752913912263846802726172173462342633630717394298640218806901493552168210248319921850932645704646880923721329594652025318679056465300486731449172597905158109899115469007501447604089487778686693667767884,
  11050162118552898544110855289280768200021392863038805703935953398076568003878389154960928218345948497633787272474217894014792496350327355823380389169970105225008253216309142804020961582151825211752492865327614071408200,
  10050063900555777492613943544621192314800373231849104747594398258675046690455726461702520213892876710546295793508444125339491634207538297841242206951849136254226683941496774988663597705755061492451511371332,
  9359851386915685136442951433939107055589904293277398335262151217570339795171942262986071018387676223137322664005714590457990660726602574644113743206537378889192771642188099962342893126494915954241,
  8512735245781809583869679913225528456661373815578964185449420002391922184798761106319470213216048240337211790089840525893183555685986922421770951080588227797310481713728303178868034109,
  7928102716372032109857681727427171130444406630885642730774096250804785930673011338917058924995942979247562704788506867601442977628291396022978537337883841210029664087023027770,
  7210567224430127071979552066612998792778232700901618954326043398399669898877748808924767027370248042683054754288198837570872539110771725908300634461305480113292854,
  7041569741847581651457305285204637342992480346773238950297737516932031773724530957917263932505139595842366935716693056331252776820238070228080622229211086130741,
  6557972687396729335868760305505019271346828425171503102047105231096979768263057444863726305127078897186451795263966996121870479219185789304530081416754,
  329294654853517294223541616702624679654177141484191718540290761385693387684085719725750162282543619376514070317746244693213623550147201704396335,
  5688134738668308147413338204973281911949765076090182576380244605258196163076865286193563192770347614710603732419045044358456589420076,
  322794336603915747309744763823264609836241089206259210875127813862579018858409825494289086516418553297336441978517567783836201,
  17256416999635873749013616350727564136411494639644756707321016930754917920869177988258036855064926785500723944621606,
  4487146999967348855710282641554649947145790712047565010940656753347375135388336221506917445719520451106,
  4279276847808216949945764032441681521912432884335753632992797905181701870752975454194947464365600,
  3891979620501130592654694088542869043100252422889481337060470085281382152129392679452,
  3375754207853307903865447144513685584412767909153979517916502040086,
  12262209931331897218390871190140381821312675097092300306,
  79012027686432723766723755370139032231437,
  102840992038069354006134654473,
  50769131983173394950,
  3400268198224389,
]
def cplH7E2Chunk_4 : List Nat := [
  62411624137564309704499483445248730262342742074712518348497981059728461671973136514060837202035976329970601493373585538423392629809492458933652693590729522693873488042898715562220844263531892338949546906874998595022995985058091529226721677930832039644961288665396186222428475806020274356459417167888170576476189498809801655453635569430428399796448599030906216299091785202286553537110497591569860818068728005583522249198277011642400807569,
  16934324172527480336450331884623105074312162223992336860188806319955516853444206376833060346009827603626131706337746284839271558588382047469774177476095399403751482219932067305368480602248242409144637045973540837069014690082662255853098265609267773113732605779422539155034,
  58663218344119676086626508318679635359523612187010401145747960368486269996822606257472036793474733616398697959033789338179404552376841158586047256549048788976352420043976123159883870993297391380154514020722467057996597938753303340956125436401874601248340,
  12149781738158790341383007736752913912263846802726172173462342633630717394298640218806901493552168210248319921850932645704646883150341388778360361735641185652069581706126016874744199726994105451693115011563368483874050066163435084,
  11050162118552898706769286616964823121804798180596365049278433479676894188669403792457259307406046109181498326692595284412492025903192205098820578186547669690762200224287609320361054413912994719037100269212465262233160,
  10050063900555777492613943544621192314800373231849104241598053365122816631808948622775747718125959857126112828552717379900855961252486092527633061121120583162839940091571874467730197245644205981407838733892,
  9140479870034848671067222169253360076612771333227973591255704721636855523456145441774949216187934454404189117780774105006520143698862460704764477804553055676352111945369337557714102804612646464,
  8717041122853540270307168884091469843367550421803855325428037955549393085696123298854078723299399402489480789704516452435988144017851065429143657473552741438951664673636466257419934113342,
  31664090100257871340989157039180529791763130789730223691422669343162781330898193388349854945966972394617025675818134936539036474961682634712010412225553179510795982106947225146,
  7210567415651923611092280612049548639224299875095796685104883217338400536293919700907278266885262946142583508590366443309954449095584395220202373916417941775058486,
  6876532768659712743968155381845702538911393541326853481302610068241950052552705619358813528241518813369736742452138243125794514753132667044012030574444152372,
  228112884910059474797185461201443559164873203053930766739810350687755087696599335061077251876858983178098445076336665378272281468322281900692507166863530547,
  250153570456153456823846645220253542517566865896358359135369471054058377347436323201288053263154562916974397093259889551239089320019353927681583,
  22717870505847807034336821020135794996692017222556418846022602256755930300134295031567847097098152142584832940096917349756688352151084,
  18528936664893630415099598621490507172296516677654829740363740680595301586267374525315939723144440426666435616170369587422761,
  4933670432843557374274980985026013295829333034283862079681463223373572958210259769483468738207652629533490449226278,
  186065208239284195252525273923836934740759915929387085263287270608189607280850900070549187170215905706530,
  4279276847808216949945764032441681521912432884335753632992797905181701870752975454194947468565024,
  3891979620501130661746145873805677670765212969599675709257284760764232680947991976476,
  3375754207853307963792728845121222303366306940376945106080575266326,
  12262209931331897218396068561321182308813025550805245458,
  2726912605012654597496202160646091524621,
  102840992038069354006138853897,
  66925790679777487366,
  3403571032273413,
]
def cplH7E2Chunk_5 : List Nat := [
  3541779558626067552683664708575776298892701978931182033124387392173793185831678220019116906349172496554885843124437543361568066491828111059847717118300073381015238459863476081803756340566931245493497371019626427747952801196361487348267419716669956120405356076487455835864566796730048832080365527691558120937274292047015209189700298419431618389369608530193762913142278609160318382956758033058587415759406470289723604597833967905422,
  69257304021383621800382707324747917879818775084807727601834122130200462331103808738456604349875216074708660114215847301538557596482536209810514140321794315733422592357065534762041801069738455230111102642866607422193011576016571611808754048778143684568196169681330256315410011,
  697049970651015320759156720501090462802165669429536697250095148167721519582208632174856918616418825433420922359907244116890220301870774738183557785650424534376986264277780288633999291073727320674720614863570854231886432435214343724258710417184873545149012,
  12441376499874601196462237252135491821054960895122616225736614952643316993173276530065228053336275680411159469477284340048761206274246179597452369617007790811364798625262062641277342841234465924890055915441533300417475971822754892365,
  11050162411599449114074355424972089134947978512385791226017307425131791930749681081185560824569238104171768778828828619978998401654057819983727767349973040480442530536751480799568814527061591266845724250327456751296072,
  10291265434169116067782018292176492930404852107882784583524726751817531072987705778250422466158406010142424533577894241195667647725878916432071503282052490185612725950893894254734841936002166400225687466755653,
  9140479870034848682954554685918556631471236148542418555668736746341715850472581721682165687507118265231992019588775617674074530657771195623372088350937495872259523864936779503206511731565135424,
  8717040891680573089402200811768493368783369284976771907204149549592402802904769314776801575315201960962657997551443654119163127068111643751194408091744837349092717817203576700533253080638,
  7742287808957062607282892016701918734257417693008332907464161822548337015671026600714502287376964064522201816453351752134368907693059077978710011533230290347466254173558329,
  25825568460219040390172583324738302393988580143038706105547373375699722469044631696463713914599625412919510910350193083444158572194784469247970375071316428826524351031,
  6876532768659712803542653723129657025909067012631385168141660180961184196421016415920445474504495507691273542322846738646787426554194943890764109172915045940,
  6557972687396729225128322011800482310210603439577557997799166104779900798349347867144546508746678154977524882391318097880682756316327881370028325471794,
  24978562779489102839346748515330095171117947651744483548122102401117761441978938183880691234378138062961169155832296452529126738233226304876976688,
  306679545765293104782273635922581590389997830134063696991923042932239722166290245694806950429960730836274167818712298472610882995787308,
  5173328270594455294057033406247764239242915398306166537579775265604420966054367787599392260382022965833635505168218857000,
  5173328407789366017289774379665830588398331574542095810329247310896718116403573619545510358723190759274446844951651157544,
  4381979492155614111205742191226973138219891249574671906560746106796288495893949592816023109509955105,
  17091026203095270562152475187655132191162952254872019588742026211061586892524794565625271245866528,
  15544197779577435141776903009928766742830305258310367114172945617581929648892338505244,
  3375754207853307927259409736016399980439638155102892820078536951318,
  12262209931331897218446744187748914606948682406266150418,
  10891030238841545612912703855589524626957,
  3633271289782085840012808,
  3633280525557713367729672,
  44014872611332,
]
def cplH7E2Chunk_6 : List Nat := [
  54133454782636777298954446282053887837210378870388577343413291867904991373748894047512912957132565358919254379863732153813943850416319207343636329263511441483679068091288823542078828078154873903798198232491070860785371114206203654549005922373375344594654830798586576097477792405780293893533367826487149532393679230355047415092067303665831917162330206509174709274858026471313297432692384331525839296331020311428534480523,
  1081991116514635373667332194325075521760381435614295290887097042572406797716959011998971157525689306849813021549917583463224122453371006591754315165583815738081301048546020202778836106466164639390351316667601247487613993990627760705706821748146669984358519952248126949196500415068,
  14688184845942469367267280062389889158826419569161808939346756710397785139764590546514659656037306434773324456326270745156106244132444253520862439162442756346986368436523030999971277463620938457977272907695960441775600399592143125735864627200713388197460,
  509571822627708210874894962838109362978137376392943932662820678468225392820011082129003875750846445818039307588135957889127233828299630486644630632808545007141955930760989466435822414028158733987138668593677696288335686141263965324877,
  39577568505612418811493742770449905787131921741993700245863801416796406729056884859854006111823593670843392140796816406000891780494488827141360097570293893863582866405898566633014400698814274225152905674730304846475107913,
  10291265434169116152436678189692100930355582189413483633603333872790317324205857596995610736578707273038323124381476847626591268227193942961823865931714984341055232911128389943241973804724614348713498234170949,
  9359851635135768414700712623538561733000890109983445738010043923085051504944533363410435172694403398990597835438276988728739752491427656655236972172241508309768010112696352668407219738473685314113,
  8717040891680573089402200811768493365529160700425195550605075830492676344415479866904125393524810825202589507657469523421631884209363901312285111376831791829793419422294808391737157879358,
  7560827737924044796952998049401263237828762291656821798087285176970112944890714099574151319848882098282327221154978414125541558071887018467308944653756790154949036082744,
  7383621033627569777755623841248591737480864524358788412160199614962637925915274827515568390279001560223855179776743078761511386927469461433756980127769277294520662583,
  587129116059698071559921601614315809372527584032409979077493415243355036123892025316949377883178243745817212910276712021298778292652134162503096520843556963747381,
  546806600000428102500663699223022730436667412549639101212372458766545202698458009694655777777711156518959638579074956496524418045442676323003225513588274,
  6107588007484310674939536988902179190960074787491850283168237943265874419072965809852277880619681981657569947166831594651404373872258972275247,
  23263099397988154403160904724619054076612625635897772898327144710918072627337518112323987619549265391075975434218281555602482096192073261,
  5173328270594455385895325388642795087683568549250864579757632674678290035599936448157809001026206533413066424758701137448,
  214518579838221835232790996903870579096318870540762015063688178239129000738589730356056762158885629082998320384524384028200,
  4381979492155614116904572892143212839009561242233950205996736463844179457634754704761254379839407649,
  4279276847808216888807464856072506417646703415391699648759889643261609989313484198429955738043936,
  15544197779577435141776903009928766742830305258310367114172945617581929648892342704668,
  3375754207853307933111125282921804935482334696834753628389142169110,
  145702423324482758998408081314310698635518031121358639634,
  51963589791878711875459048775097867,
  75351741491730426656025964959504907,
  95778137480904677894,
  3407973377949189,
]
def cplH7E2Chunk_7 : List Nat := [
  52864703338122687850042447224911979733154525125586635979062086393677289367004510601473725057671096344735660204583841458185190043841900689237986016586881405047524045662458610087513597213158288068005254446873532956954272356618310840627526988465059722178332662603887872172415046325043181592317505396838048911747569932132112039925051504928149944993729252934969320661835584988987320658279815890994997379870908565927501450,
  2012993753279166954317906556915377784791456194426722658247547518922958730731788425381637035912518681927132684426462292681799765388300176635357144852326574726535396077292677511572584699895074995820687853684558473067236159296449964135673963580841127746187471526625640977446298520156,
  14688184845942469106518737148438847705318873443300630899231020283505098631344237549274268265104364066682844304769890559097930759486893627829773646897961847761871795316289006745212961518568111491714303042044948072981574533783515053585095137282025995634260,
  521801546370773207935892441946223987689612673426374587046728374751462802247691346127364806973669607796477927629660479624865086323489628125505303481841437127939472658794235922939462773600335174393708152242413840026871518639057041916512846,
  11050162411599449114074355424972089134947978512385791225869686816248343299438710286402114544825076167477487139305210077752672481038274625292190672077942135464232177330455019859654987708726268723125248301598574339163720,
  10291265707089983964404145249670415709799092556568443650659182915084169199133883003436225806765917053357300543301434666229598649644228175587238856424436650435706713452439596040705428025305125723787790799142469,
  9359851386915685051345463998380601990624687047450655887543097280768379604557235458767737510323384522671657600094054369767394022438327457709929337289719219550387356016889367283875224715861610437185,
  8717041122853540270310558959411980335601503131895741203809197920453782663628955710130217645964029616667514796040049438524533459448472080136095740114045668786604548956878278456732026930750,
  31664090100257871341036090913716693907113982288308697874834716509905478244921937524715923699238613511827777636689664426627908234353552663409494990602253084139646709332478795322,
  7383620837816450128100402491547983225885608639069289324815610173432773230820756137026393522007060492716108636789518903827405171650408680177873644226223231068819774007,
  6876532951023028956501274692582653655266094088645741162461377314172860471527743123161934291722535970793655752393379394924130445779810874377280306376467291700,
  6557972687396729395492249536179293642076315013497911708183980308068308515690346697760422022091431581284933698478497388741827576563177291891139219031602,
  6107588007484310587680040553462586668797467141581520320579610073889199910392609726397424434809269496386009532815736473862149385318889844049455,
  5824649817928610438738666049034459667542168022084009546920809034537442915607706147402929489696003259149380401410173081412472950370415149,
  20661782860632053629464618457925243166621487572297269952749944692341271804451479893710265040605949350729482347745699175976,
  5173328407789366017289774379665830588398331574542095810329247310896718116403573619545510358723190759274446844951655356968,
  179476384832295817437300329078033874984289387186596727671078130642882431022501445321976411446690455073,
  4279276847808216951798437460238739756781621892254714020576011111276633929119852127393929628747296,
  3891979723715109803360717764617606626098925298377194226266208614509131499855960612380,
  139979904748704714218499397526805194911859214373344346776473566841366,
  2998272037627199097067751360613461728033229285964305,
  2792358433480559962841804581337938731730446,
  3637993656264955485226504,
  3659244305437868888688136,
  48417217238532,
]
def cplH7E2Chunk_8 : List Nat := [
  44778145474214309720813428021614099543283856553126542897251912859883543180255836821608981928650944727556616552689463106950453149560569794171404346887655239943756957831505757035889702605005221423456434860245197396259354397029482829668129844638657255984818253046384509559142234627415574241013447595862071595969739613234084655294774832217074228793397024373476287325046647476139509459333008916576899,
  72621546821526352613165665541037661079002644893711947588068384214774592903909747191308586239780180581950485946387817840934053010140333189909336636304568597408846498309544292675845728353229253247619406543621434132279144553545497383260675986519586002453157482800134809783496462875229,
  15040701282245088632081694783887246498638253638821692353891078871447331983118940719631011487782201787349115586497387781350705308454196588917138902902134948126565343732004570011515909264812564756009815101015733074909099866852086506733520415139487385682460245,
  50882231018948839088127850970745971757250742851576776783887820406026103942018854787051743247487627786932155853475967485498802703899923889822593993743445521177974632269664481289850781964894865697269626333662076359232333623617468590202446,
  45192499537226672757242208229962773697652827255290454630099202054461663584222867828412034227880791614257699121171867316258998940181545025238735385769435667294024689750444140381314268108865364667953935592292392761796914761,
  10291265434169116152436678189692100930355582189413482743396406645885764231441158282917735778727440425038032110840289841209061564293131390281084387186025876365434317986673786331842981769925614119290371426594373,
  9359851635135768414700712623538561733000890109983445738138060573917786601793783047128716503815655115147854167933442266273682893048328517533624118918564609618975398234320195468358082214142883204673,
  8717040891680573161081843076628262168380008839170855098408447977391925669167119714433828056074223234335487365886873393691384809193580197627158728980360664675266284547421261845690847331902,
  7928102506121443337751559826408876092483817433930422684606264993481071092104265756770831040166176847563004997972574746218291544146204877280474139463595159321155312805809757754,
  29489481915028645974573825522494064450043375408025666783957434206421283381896273594675450535460349539869488846341273688281920249538200567208240192593590523592006398519,
  7041570098637555401220062138827687867098385565630863221423816536522390617356355912309469446532839329204975132877414615828047089153598095820066619131249035021877,
  6715364031894250726531401740083693885655657922127419389746346091294618417509732215956015624957462362792197253877553753182124319762504176663958035433870899,
  24978562779489102839243621204502682211572052763307689371336822618110599887868663878325874678414923483312930006419712166923215186940095948314910256,
  23263099397988154403256949517252012315316076997429582800829878450480998905355984516330707105228805973158375505201794628546691255861172781,
  219667025754339159278377980829563472994630523433740303425216694516868096748832270461033703826384677791088279101878884691353129,
  4933670302004294675881417661903156508677401923467480354933669429610900969566605413207564250198695721145626552960550,
  4705114652637762793725265331150808622978344641675987528912111548735359302624072242482930762336754361228597796,
  171162018616004769742298440053972125038422953783604362174108629839785033247472369334660775287327,
  3891979723715109803359204165653996975295734011526487144723070309679050296069311170076,
  139979904748704714218499397526805196202326842305875782374318576111126,
  2998272037627199174957279796490382156851425745389073,
  2792358507532958307836110915027062526838286,
  3639174247885672896529928,
  3638007511615597369624072,
  91341149788676,
]
def cplH7E2Chunk_9 : List Nat := [
  139106303831545366766733782032590471013613215801959252043054626280186582391392347774576538509530871947159842701096710615457307797513526252401606491821551820591979245139339463501044727593151887930151198429237744965641033635901076000617206505200976043911682224440424631966598081083517094256901050260904966599094722108610511948825754285753975482071360269672532890724583129470398891646,
  18183092607426382109298433957373609546094912017420479138417724768556532798781231822583943281479592482372149987116440743083560754671716136546582868328680988360088845156916981291600863813927069971495429980324467521783356435586466431197309682878027490061136321379816919741491185437277,
  938477695308147381234146507740751243370811436965337688504478835260439251971103211818143981855993874781525691070508055970986292077772478575591465184388434290524002891890238857437932870242098004773611084105963327693170955752880606750127625795208662897646264645206,
  13045728804732510016214536078241383117816594893325132841833527828179049229082092887642836717233795184347836065575862724104374463234097609618024223720683272677134430025458723439218125201241626556057831531426323105692765079088786313007899215,
  11315366309477835892812140810970208119882184941884256447395843129983573842219852372584291960444246962348879556726397112215169933437773676592959765386066362258418423212832746886983592277428424478007027534265964375661150793,
  10291265434169116058871001259773461122695219437451792928464965906893514034316814015598880378877996470292231880430511495657956953850948837168187395379571124644767808873608613530369978791532987122850242264468037,
  311165328003484134399570718495410864339573697096068269438286235379836508743904184602582117460733841511210970766667632027320807887141245382175026682063838204943598189487377696649833494146289293462345282,
  34815035248180459155543126384858887028274293703939491541459389128066700737095244973930779925503846395418929601974631895593526229051602334318975949355148237151416851476597717511102711989822,
  660823594669412781022393650246549148473862518686888434298064689391508608653953103923381781021244286136146294164998222968835574421039170928036751786712216056829475429063391652611643,
  7383621033627569777758495756316933127079632534287545045711654121135891229408506899534560188985795465052640804428434655115349655688025654958427506716530808228850241079,
  28123361506489416098188233873838486146968245895410219940144952970906527883430741877246332679233884372586716505376123131067199945009422843178024475663748286811701,
  228112884910059474797185461201443559164873203053930766739810350687755087696599335061077251876858983178098445076336665378272281468322281900692507166859331123,
  24978562779489102839243621204502680829376676391718034549387554910613124017441858961559795345568246278873991185316729651658166544892620149830452784,
  5824649972396347542951258099779745817781147044052333410580031724178006072670240699923983946153414768385107477654712026060768867359737389,
  232973667286479339770829905960944986452876465298569164364942788196782001617770943046815742983626726007424319310010521862502450077554220,
  4705114652637762793725265331150808622978344641675987528912111548735359302624072242482930762336754361224398372,
  4705114777415807127261143670283681426121810717548402781610715293620062937284452282104821113585761239538081316,
  4081036530774294977168767990751671487091821873449298821683679247683289372828841562790174238,
  3985387131393157773471870325573260353549107364743668258897857408282915120305013096360477,
  156446785781650261503503106326768286855615441921136391059983566357,
  11260337494936965996516347196677238506391973243600454956353044,
  2600586514485029790396825374130699,
  3832080264436266852049815084554,
  3383756173362693,
  3389260184449541,
]
def cplH7E2Chunk_10 : List Nat := [
  38838849052418990158466465861712677206029294294144531751390113482307173059435769269037342696608778871699032276846821501930421698908008778783991129749608853227539615601517597492370934948382679580715337647190207690054693723419238087639271332994211306786222566201058204858132140204395951193778727475108573067484793850182267544140916419352997672097182932124258854370996303063512701,
  18619486336222154495360383489743654044068641675597544270621855597136488529077650295681573111249839574043979158674294036227158292437255732491919997676813524403809280813365142152738673569210916773751918367542775272036126632006828816485927975217322435638043702494829581587989121791428190,
  15401678113018970759251655458700540414605571727282053975389367285771490299242513253021002704191369445991080295386740926522575139261456279370099008228501781095660930634893164741171271344894367139658414811103438274464909491129480024515443263553462625158823937622,
  12739969535871591636208635721352445574853385111856569998717756775637607409097505157814518431505312071402178946986362941232720458029998944094614075373845062613356168392917669542470413651917565822968458376962383354939667354304802910641742,
  11315366009398168270832866185114638798184550183570172365913069186047081042942180105903427339235524344536232662462632966918762486799217052048828336254427098210568985298326241560036314613844998280615022629973082791069034057,
  10538255804589174853408786731188728760734568558471971413529320193861151818739410716928432605346207753083497890242805328331652873993544192323302525478856629540064094801043144501906981000376184325281562752475727430,
  38279536076805712788354936353729937784283602836419138200498365823503387093936284380934158016508291908984068519852076272494899881812386918713175664721363112435153231044597791131715202841973431105232450,
  8717041122853540270310559534340752211218189444838745195777386362495332226890023326479627963528983126579627251638666060310346149987251825388980245630074658045956480840402593750157784784446,
  336638737443795009182611327959658978451915014556796660451345808920632292923154248762655189252989186622177002956792955707223963988866012346534169419229556618739627844046576605464123,
  7383621033627569777758495628300282294344535685037861327430322999884175072119581828747930866662359777137229875464464414493593366470459286144914605969454945260686487095,
  28123361506489416098268680497520210129444048090835591218994913799250417504457761019354406993399225828079763731865990959797906926977032125862635136942849221409333,
  6715364209983426715330664447693537812180717713595327597459911574260340978667246564203590883650917578049465619217497304367347100423125976219862411267083827,
  24978562779489102839275354470700749702277974587292767000508065854847233003514051257311623307197283871844528731744232975720398202597308350257438256,
  241526449055865963313348707222909457015838024128326713899116156073772811352971634895117967132263625224311305458842451298730031195856307757,
  5554818933418856136031115046446010811414521219823518807214202700621057755841861799417989176010061262487891023629246090723432430123,
  19704611645347646359886759241032832304593551227853078797101921741811057857943992513380303421598386298632058223729190,
  212944330251811891521869870749362513047644680751764635038176049263549642503342711293594455845662358048290,
  17091026203095270562152475187655132191162952254872019588742026211061586892524794565625271250065952,
  157603361716406018619337896250135439226138050378251819794068016905092170034171610651,
  14476662296408261304513460965760766289038867930239408383306996540708401844761,
  11694154673892876833339756547280567725258841266704,
  10386495817987008679259375252599307,
  3809770747361098485259787312650,
  3639190412461421761660424,
  318022184958468,
]
def cplH7E2Chunk_11 : List Nat := [
  38838849052418990158466465861712677220528449265996838882573446467610533407265126436539749786159426071905433834602846238431678488533936229645123653762636572903359549477637001304538343193921874280705801543472823251562020757861689497768766860084027512413488978147070582756613419994181926367898616950200766267332392828331739348917108335774630487993619820123495865041114075319078525,
  74364463945242985075669092060932989684478824349007204124488516041520209909042695528177533299481348680451796979634172211259488839976214414067988147406915375528437072080284006582930169444866120121721835074402811642197462329685148256690151511502428971202335607623445048162495767349560926,
  61512842838403633472119300608714786030955333383705476685910089993736115865578750792929581071286960356115997850347629601649398041176039769526614707377482536785551281189909481251299823513938000235608134349634230868249575723627617906956012397689034417711601419862,
  12739969873731261561958067277653771770782911824823976438970012180782133649696026488695943570860731191258187425891397543129193122581047101228069888191156817654681008834444864477457802012894405512887802506188371493134548576079277627278926,
  11315366009398168074910821396220487459716325899031104074857983943027647823319813482611512951046347892512164146670516218874445704181853241528076537615859143038246325808678593603018450727526679451423869851734879432908438089,
  10538255804589174853408786731188728760734568558471971413529320193861151818739410716928432605346207754385842722383763702984363671271300010426441219360821749950059947760291779296224163936116210944906512644169539142,
  325573588664382558085983180767363340860525939648733685127761369608690681735049367435412460276417211470861969717167263493548392183813341603921777106170776434150672766515399726715081656040912028658687554,
  8717040891680573149745199364903793408024569829204534140830712052952628634887834016585301605610570305480871433849006033626949343564818229689810733936113526677832430201665297291764268271166,
  7928102506121443197009786882648979000869532248736343573751173141726613151301725427675065294361861395088489548249802645570103864796787002276376943949257529890054596124733349434,
  7383620837816450188837142286660071583933661844384600385374307214756777822500511266840932261046750586716908655080960664751887027361405424943832113897370105176128029239,
  7041569555107546032750265394840308746274625629791832607402924478585318638328337245565727379368514691684399102680462035877297082008947791439247611064861705527861,
  275046759446223590148036959779917742576920369796627680763554487053823840968208956823556662743233261959047841357270604639927805611561141693010716199881809459,
  262305030294631567142521819858472578598900193974139862788729178479980317085465390037113821738465558966682282788534741058280759440957440116114176607793,
  241526449055865963313348707222909459242458083312035050316078285260541906327648479171957008749358615206996919022801730294825394568351974957,
  5554818933418856085528055237802943866293113729557046458168801340615694919212061068919114579864505061292057420168088036930535268907,
  17256416999635873749013616350727564136411494639644756707321016930754917920869177988258036855064926785500723948821030,
  17921239891936826424979593822370667892480883823604682813737696258362773649616759104573876648571572323874,
  4279276847808216888807464856072506417646703415391699648759889643261609989313484198429955742243360,
  157603361716406018619337896250135439226138050378251819794068016905092170034175810075,
  150302278248220461482370277643332898877335232072441775887859247948011166238233,
  11694154673892876833388084590672528768228311172624,
  57160960970261347736580244138630667,
  3814727343221518464876082634250,
  3633280525557713371929096,
  3227001347,
]
def cplH7E2Chunk_12 : List Nat := [
  2944305087307455899066480297799597897488546766337558833105112028531819757790341874413703526518515865492693652743110139428641560543537458370066456685698390768515619251860739685677294043431751743391879531712585331607369087399932605888130008842766135053772270180113468098803117669950041128455271633543836357541241924139005311180179654160783193097466271998329420346215490170,
  18619486336222154495360383489743654044068641675597544270621855597136488529077650295681573111249839574043979158674294036227158292437255732491919997676813524403809280813365142152738671342590857590043581950580646085267031657329984539646886358122332452952430138535550585492625749295760990,
  15401678113018970885943929683760162635002785228729437643464439302654036492409011208810118381137643289641203581040547742212557811336253000724219452715778190212515810412321181201902232165575256700289236195385236432857459743675030588354113652426337376985554093654,
  443147805430640469133856071651791657500440079978864394526339469640080528034095205249224894745940698672391647609759052881450003699342636380998688057755381403640783639833440636234890771211622983870619283199495654285655493366876205310290167375,
  11315366009398168270832866185114638798184550183570172365913069186047081042942180105903427339235524344536232662462632966918762486799217052048828336254427098210568985298326241560036314613843707812987090098537484946081784393,
  10791174230077587025463237719699305795847635266001749243920691263080761313349454938501176607914062930540588962670101047881149183984151684088669188623747446307482358939836742510256884389776111138590928412474088464967,
  38279536076805712788302177656402399930244180347470186397422047534624202125295583590984381960825297436317608480673411115497011827124028242091967337682909035416281507511215111542406213423069884726642242,
  8717041122853540270310559386720143327769558133867950412331106618333395532608383802861085737203062510796432560101570788279441133776898581678077390045133133696302219583081341829402272466494,
  32424028262664060253265645450536536528264981624672187590054961230201362921735577026432368545613339428999219461317550547133689459379867880544006187165190367444970945952345221798459,
  306171148116661358827388742492770853381144858511536232622480442316548292753949567202565849374695217343217314829838981154155567626083915745337550657994737698395637417527,
  7041569555107545974827196589992507196317299497587685059506254736057342969733110677578829009532261289452961645177644053918867420574260817544737283846997371643445,
  26820527559747139070730132606844349230841918700999542177551280623761458496570417668250144724946631726411184081593350195793613195721334018931399658622901811,
  212446679277400928360582758860144353625246512753824486154886289208899333790502823014815572534556484947072756547794365676373505469711759966511751728,
  250153570456153456823846645220253542517566865896358359135369471054058377347436323201288053263154562916974397093259889551239089320019353931881007,
  251400291974570278469771699371548062222204542935703605369772854856059418895184211262549299035956716971507828552697623397539369,
  4933670302004294763465237988131327712710922765971986935151538666987122713252652108880163149374223403716083806373414,
  18791782040927549705449018257514698079800517591903680085380164384219066555719617814055650751214310206340072996,
  4081036530774294977167180867204805532367699586870397784265138173041797632620267068706528798,
  3985387131393157832136785108818430227024128560214037094801674700599754163175683587225117,
  3296635056032387008557007821934835860646962226315926320342190613,
  3219370171906627938042700931269401466394079919370172893239828,
  75351741491730426656025964955305483,
  3837036860296686831666110406154,
  3388158522188293,
  3392564092240389,
]
def cplH7E2Chunk_13 : List Nat := [
  32126742950034518912750879682139370164298187598341245954963137848210096004579953344905060944635162817748150330347626740919040618943581215395795115614809211628548423176942505543799987438706540361977265649694175381448348766246718846145782589877627259494044985570793881681874720960316893104927350641667757316098624956023252356870419113829306770893717743221,
  19066354513924726046639714892854815286194358717371686717645314414481702913533003685739168856541863162104750870334117772243951851708587548286448973065731309362396192650356087809610408548430237014214396719173496726122655556452765357970641038790355913457638071051142397235441534176508816991,
  535732823890661246766878782532267329046382483873236157363628194591548679717084079481525591800621932927964396025491749197931380783797971072154301492258181077573804077662452449558991666653521359022964799589387863770393110820401628959220277862552258325140127845713495,
  13358826650317631323591741478043681336621572580132934884695976426061812474896266051445840134215533187254624484056684755885569420649555016908436359844169911170814308571238902131968332030432407468650085256585452847543509972825310782826141976144,
  46277119526120112903499369220879527278583930085980359026998856260581149566525225602304004586606967190068144901954211258862875766136521453690973205913543349168523599562834068988418938940081524493915636331774646363074760541770,
  10791173943899315138657442269434584425148534949846432494402341924937898016077966384435617091910025253874323355996740621613702587321378460667144616741345558766073731444821142845560649958375121438937074661168849176135,
  9584487820201661500876786459401708962772835146526605434273115128108794868912273811409643354041880004918764725737496817902549877538644243325782122591461508874645109345241785404776216896281241372853826,
  8717040891680573240335054168420943483328357612041195832950889678672146680505618112126456803230196855180906431510466761497286034435310721974169781775579885029996887022474690551303498636862,
  385269826423411456980298924823857804081135129450854707811350799176561615354535834035315890585985740378650829247095547400731109788763826910492195142571134723106993857995643337842235,
  309675120837868752834272045525634662252680250044643294568197608075487815585906673647996609202772641161404198859932541176439702778836744659922332671485564900302837313809976,
  239193696407450523844933542164764881494866083765478507664963378282763478836549344361004140464029285144957755144364795235687235812927505066110259007630788186349109,
  26820527559747139070730132606844349230841918700999542177551280623761458496570417668250144724946631726411184081593350195794903663349266550366997503632171571,
  24978562779489102839346748515330095171117947651744483548122102401117761441978938183880691234378138062961169155832296452529126738233226304872777264,
  5964441413558897081511547635853331489771808554767989378339216748919452630766723926367921106070189505472637360831201428616099809064101348910,
  5554818933418856136031115046446010811414521219823519835833760552918922730294237417312622716190032782796886798670517937669094834731,
  4818037404301069144579093428455369648075284575424874842371032301735713078830127378475463375798154984594793369125,
  16457001685748933552754989958702320482603048435585658090969558089894213307798056440398375656093700454562668068,
  14274173584229281994783895443341878858131023200624001154163837349518205564233132761382133278,
  3985387237084272438639825065629692902710139844037076371962355839378494136604348604040733,
  156446785781650261503503106326768286855615441921136391059987765781,
  11260337494936965996516347196677238506391973243600454960552468,
  9096028190054477243665932610023947,
  49556340915138646024323597833,
  3642737956439094703687176,
  3231199747,
]
def cplH7E2Chunk_14 : List Nat := [
  106136509585163592950837885132800474038251898495008464622470476452867909025556878853363583488725487526196844895754662957546211272723045900076464628180328246193263053079387691523035711909772503306259539208450831443747698626900999676865912978821014830100756103111527510088368404075431141493463256144802943866560993150175334972101229,
  19523947022258919471759067837733877763487762906704585045038596266919869374479184834148127652168443050798960173967983583866457909136025005665760950006389755955884565400841605708617387391541648714169130994737877868668420871988750975548569802786314806700386385231014816189290353931244726650464,
  15771318387731426043817601322971721291763895479865818796840845258727384872020730690913413288672068947589091863694254122478358830433144589917225665469398048178632926158443606475040726677477800083783288539270758058464558134281992303495370776034240236497533993274967,
  13358826296046090181417137571703998076384418647260946209246758956325445637396725142808009591624697411975302803411494971051867567177617942985652463693555606452628638092737514567415922371957672564900383615855644666026558138772787581735739072080,
  11865021228670693692756843492922767492445162893287277058759662434828504052303184534932111873091348787716861968237965548082032701182301301073338631521932743058164921504136247521701552286568131221781813451418568844503349000313419,
  43098926102854416615730873575805351373042335240900427919979242608084038734352438891068352127906739041414765800464201627939844073421520859436953516069515002783350523629095493036795177535277477646435006758894122622535,
  745161682634142953350454427194930954843879226667029391532288034892245043681740125262868857774325256342963207834749940311141191797520768422957813986659517984827876953598740341699885446437351853063428638275,
  35650596094136790175578082093946579013323129677997743287022312369886207568510083936423509523907886264269147065968136189744466731788438677655723980168246195499790953675179280118516202723872319,
  8313218013458798637709669273777907832458837139168926398069238119577253161171574780562273171102983780344895116348271271585082564607496878524794524215391743568959033411933312905125436,
  7560827737924044796952998049401263237828762291656821798087285176970112944890714099574151319848882098282327221154978414125541558071887018467308944653756790154949040282168,
  7210567224430127078223049308152327369028914686591102856265244309992942608223394665064837423835020012418074840614766007456332435598964427416298065033749697883276854,
  326336236563574923691853608258716734622977982729864679202673343207785754653732789924241890544817082776579028461813440199068879011668890228750668673788114698804,
  22400109944194085747984169468218550164477307614362399262829412205106258880672596714836193871646049917515783776536070679240809814238611235292081360433,
  5964441413558897089268394034211286699561995578889312220823835769894667253777749869972218499901464786676807540447494636389960528010418325038,
  5554819080730769675206177598133657354855555682960015163685430857986650519662151812656917148862670959346984399162958964597017289259,
  199785996077787583165447003229845587198144872614888693531985861948269063354609108839035310529822773269688028759589,
  18791782040927549705449018257514698079800517591903680085380164384219066555719617814055650751214310206344272420,
  3985387131393157830411348522120790110819444883927473456592110828665738804967119781482013,
  15917258526287293585159327078289475470001764832876640920287022563686209630709881489747485,
  3624688576641594807951901262303811474978676076537451841610549306198070101529,
  11694154673892876833388084590672528768228315372048,
  10386495817987008679263777597228555,
  3815967701112443074409331170826,
  3646283194573758432019976,
  3232250371,
]
def cplH7E2Chunk_15 : List Nat := [
  25343531525366989689498701317488186141154344257239577336010627427686542352983786774643931134490308025320484300566509871016692619627274240877910013203128822586872553938600462148763327574584680729189720692603561283363698696228412067992669526973551704296355165928744568078803802583546686585759015784857776202733175318284951147,
  19523946504490482032728546943817708847014735420052502218009662982637315506301020324878695405533872078318753490768536400967510307649227671120518453848819453546405814336985322441757398720550476138215661707673964591030161332289892634269236988690136925427303180816897748624261651139755962795616,
  16149830029036979996157009014723877977668916915886246547879034347491757253116804482300815912256076434732562738740679058875342901790983245343946626163573645974448478410893733848598982282224498624604866642303144167569581371989391793459969884549296649178817620638434904,
  14007744642202824942843704283132447394205493516122635783526188574216637744679060503496799140965753969930004555059691186100107425816005948563444556391184841755931049497745933198931087522288291396681762124322340883942074600913345379658748137440282194,
  11586934793623724214020181281150549307179412709826074204754838115729951286173222941046804800412530377254533002075152527352402519709356915058937443403779127596277401965305825381138140190525789402043171450734032812883738363466,
  43098926102854416615730873575805351373042335240900427919979242608084038734352438891068352127906739041414765800464201627939844073421520859436953516069515002783350523629095493036795178825745105578966442356739131892295,
  749955094433125800634417353957293273570567839817248892743467395502562500636511979578726555338436484873971058995953128646310441038015758964689947344535235971045720799919901932774854026003987102494000940611,
  8926249873080906924676882530936700257261130163936508292586649887365097989246504205660562360698245471439548256295781620755075802293546542401432144430266100118558628257140562175180843474765375,
  8313218013458798569326179596536513657552311350054066012099160307234803268597796038300175208243003398366113100895913072464047116680276331232110394382749767761126114009661770286767676,
  7560827737924044796952998049401263237828762479598129911912683063897703423411112805465770291011859838230429551659608325069020826222251717646118064709272034288622916083256,
  28798322182645162084666578681432290264616893813153330178025454186081319546412739301880372295594127826128001927331013600672878433364107014008401328054028272521971254,
  419011004975336363700514183822105111889653496991579792147248507830493412560456437086400431745150288580860001295719147555197546385092909022490266113782143582772,
  303924304026714455049348630252030430941821991214402405997952101901086249487510898450610197023294242339485035773281181266723947133804468573250282068529,
  5964441413558896988550552134075116837457793078853337835313198652988300930106884957712809578030881344374583608078676042221418040266267297326,
  5554819080730769675208337878970857444388116406916497934658688810745350376444884603161859692208737447788850384816448881442035418667,
  4818037532073786498317284863130963024122949293388143005156188561484886441755642760121738872233024574140502926885,
  195103511794715664321111941629961237682727069605572992317036713065253025644125513392376184486196313542393422372,
  165259102615142157379790853898382018321986932313425780192384664894097817374127779427130909,
  15917258526287293585159327078289475470001764832876640921577490191618741066307726499017245,
  150302278248220461482370277643332898877335232072441775887859247948011170437657,
  2859375035884093377177955017674886444123486735,
  2792358507532958307835024961028567888561678,
  3642716022747825130440200,
  3638007511615597373823496,
  3235401219,
]
def cplH7E2Chunk_16 : List Nat := [
  1202715522117778674017169982543670123249655466873241048313705595510150492491998392750299537392855289575640243984723181629019415326948545936357338870314815677093332676189785816654399524427199298151727564453302412349989201163750997181265847461176766177719333573874424292267257689796010643403738460732536281844414090249945220715,
  19523946504490482032728546943817708847014735420052502218009662982637315506301020324878695405533872078318753490768536400967510307649227671120518453848819453546405814336985322441757398720552702758274845416010381553121353822068488004489519383545277843351218387452899645773226225369083474347616,
  16149830029036980282853063874262377865785451981447841507918155529330577595173924437825996367424183381408912411463136585138330437674260865898089012890957118981184208138447059707798011208063160517046046286715379886701993471960775831276153187624395728440006271689557592,
  13358826296046089834379688134903378982306888652717635774589798561413014220463439113812757193155835735198898373351460342838929773803014595358533619827621926287415694465549522374151736102940718119829467482246510202420173601620795681630419158608,
  12149781738158790341383007736752913912263846802726173958018767771684157819459057946802598254293361793726410076744967833197650644053746852432956471129995243300600576156576033030620051251910164805836844520426654327263062685598615116,
  10791173943899315138657442269434584425148534949846434079406847469759041242073623176269768334981712252875319598864834976873272564590359293733968668780540513282966586257855500826770932734549207775191778116776680323655,
  333387354792327739480046777105780061041178562200303293570827642479299258096690552253862359323051224546162656990379277817393553596224861802415899756718875068570287527282704690926591019617263194409604744771,
  35650596094136790175276161418095498344217714957636886617260091126549560301184329736673262616296892210544741475430685020302667692527771732433989083720170424931127838848080791819561725759083071,
  33202204940967997699249046331515763206927816630972159037457216929176256596827904030382337499822264045657942315046676659216356710769421330375781030009821650758492564050716290612993596,
  7560827737924044931174812151345134823306863244944021877866997712594100086311593777438002624670197341502194402668547388284961265703396680145715846503825483900414565816888,
  7210567224430127078223049308152327369028914685195943715922353470415210806190103318632128357572743741514391329449221981318958595582317372354045072947049058692766262,
  6715364031894250726531401740083693885655657755202005352834580144767529348196001581405091336173358217005293387873424405865511451160798211705679378850103859,
  6557972687396729398331463302959006691439659877432571055680206856684399336573135861138694627727051932852727969852815241869108723107557206258022107579954,
  5964441413558897094432893906940927095889856672191881875913880004371591364280397538864974500644895435291497950916292914686641302541288080942,
  19428998292327503406143476723893076956710135995243404475787547436099985575751164274015490665146049876850316560687955976935425516075,
  4705114652637762787606192459681806935431230143399947437152093091512345606011385946354333950031370905708398116,
  4705114652637762787606192459681806935431230143399947437152093091512345606011385946354333950031370905712597540,
  4279276847808216951798437460238739756781621892254714020576011111276633929119852127393929632946720,
  152022411207046532537300045410308624339299891111569318068771243659207422325138970,
  3624688480516085953130101867525716352369871384361275785658946340234374769177,
  11694154673892876833339756547205545549904773907984,
  9766785899944513054980350927348182265366030,
  3646257797609977364350472,
  3651010177250644178503176,
  3238550019,
]
def cplH7E2Chunk_17 : List Nat := [
  24749542505241200868651075505359556778471039313710524742197878347350139016585729272113213998525691430977035449771982295914738886354760000857333997268680490807492728457479717583539102574486160365944479511027134295082133461895265529063647150511618813201308343073916421503014167634686149888912080920575093601798199699310186,
  679122035766961045619486265499443682824286027106145534821238836294673067831645328290084650583534909138692392201907979015680792671961704217041758925865146085790935016886396872881522718966927098178452983502202566748876194495459997974717135028754733427066916942737849838299752548421013160362772065,
  16149830457324993657140795434650650373090497950351059251643594993726487421477061295807577795204338835759711904006183487012960511003331857572084097567253047466591983859974712113545532523485772612820967812251604363604331180201362967786308628415770139920959952425846360,
  13358826296046090071529106410152861971097463148911445660757744596624808927764486673090206527912468692847492364973887532659264375225909918758085152591819109446444815281704741153331326509642005091624770050805362220281411553463480021519456798288,
  11865021228670693692756843492922767492445162893287277058759662434828504051684139446727792225666229175096424700274417825919808293357975819569152221516322148933245584328177737070056638632527132917094177969246655260728003629181515,
  10791173943899315049890597612737258250992198204459691610890289876358538201240098980299015343573438355004911312903419628136234841970127928125613781999590925496329927784675569628493992217029308929362170441916830405191,
  10050064167080062465242331586498120609528976740317185636535930692293458910053088272457175522962643700223964278673947373294824463061454076421039885652459839301041460195257027272322835296757537845108453410372,
  8926249873080906998103095468463046126928238194730186185869611612679112964564117062086222786968341994185306828958039644850800132764475395442381111201353340493488980231061965543703649133886015,
  8313218233922519941622895129932358278226365425222525210031432912058722352454744200853743738184429348372761822625918181820266323019724565233372734812370568314439519462378948855334460,
  7560827737924044993369233701539913301948069728649831084175492032570448974339865144940880028209888933220004324856082595565642407640536121271519662496258559278570979465784,
  28798322182645162084587437597034926427217198841670959040888843910493486187007818011548737285228174652573013769769808665502191360324294185200651600322731864496277046,
  6715364031894250845744320478432185360257434365522064004021094618751863768501303455449760293190128860542915136971717682965420395738395491621122920470399539,
  6557972687396729395492249536179293642076315013497912922563611214539663374865976112904054975545951117005127362582645060755410638802886702280693635882546,
  202604941632653168068487891063827851891752732042145239024053849419497808256628821387115070852810368487427479312700620342610841245376358000174,
  5424627864666851554421147860989655634928379256694286883309250428906421318901424757249820338822340114087519260301494514010293802,
  4933670302004294752776950864603310389126737578845743283859193165525649306168995030084442075871088235212503273971238,
  4594838527966565270022481373267526290965351653504252438463672844614887820753829334039915505952426956519971,
  4178981296687711821752302352168057573528186082434341341553445917888916488546323387924216374815,
  214874788260368842004446741722952439445583783454359471283311925364207891210842025737848349,
  3219370086530025440673357035194400802316487875139987730079252,
  3219370086530025390496680397523580154812591546121512741247508,
  75351741491730341249669173012858379,
  3819687565859397288379902074378,
  3639190412461421765859848,
  3242748419,
]
def cplH7E2Chunk_18 : List Nat := [
  24169476800555332181795208092253944628965316524625118832452335550610668015665463059792271002436839857552365188150899409198722581178803235508560564409276976574021990668268524930243715613699374998583654349557027013237378968031464485585632642126029859315779451745024453013485320606449128119275063107617033234950153668201,
  19992521220598253523613833291884361422974298995429364060596440931017933580376552650458763031890137650839610911740501203990677429952843469292966605840064659128426195947214505099478059542412320456595944892166268284362232868638670518273600281121124665953736390865323976530646672957538594443819617,
  1007682752343486411187175842304784359187242980687222714430742936741939557452647957949872275372677768440742997032907832624980912334584171002756501705917733759611388780919499878581082006883305633232377872514554472754375094373921315946108749154136800160319825506838402565721,
  13358826296046090071529106410152861971097463148911445660757744596624808927764486673090206527912468692847492364973890224477744394264631339060922720202164818207609246122374079862305914838228240125537774553535143075857794012564593251790153057872,
  11865021543327031249141382465633826136849624593001926062703245967804932166759402696949487893345000815043280577457542819899406961322720511778705376508630040068754730690676470183530226739174885574573538583077979459724282612733515,
  350341013811777327936575853658639430692781861793804684472026574682418300290829257860877373052887344991724722401902467864095633801365555209608301365793017003892565540448003217663156190236827963668372103850913324604999,
  9814515527886501376897829334427349977879383190043243964695669891183405945766168382883474794538885125036815079155196741532211074599571705165600893533655097279757349566596694758075271733455531602056289859,
  9140479870034848528604911088324293785886918431361884299141992842006234583728468873008263164301220145964013881546138539880990887885828821246804668017920969940435079548213337587064939862168700480,
  8313218233922519941622895129932358278226365425570066692149687086317467964190656600387135149323849162919245978055394045550776959879631572279646900413465459581362928487367402053436988,
  30197229480989333478049976239480577901252528302997525399601982189529913123998004447877700267530840700830275926942836056740915255154553280930343425387504706752980698793528,
  7210567415651923611089476407469327868633656762069129308750194936486951099526635573745672465642200801785474379012383495982938719119606955715057043790587639323696694,
  6715364031894250845744320478432185360257434365522064004021094618751863768501303455449760293190128860542915136971717682964129928110462960185525075483181619,
  6557972687396729395492249536179293642076315013497911708183980308068308515690346697760422022091431581284933698478497388741827576563177291891139223231026,
  283051565314377150544290086489199130741713560386004304511427974236278095736644136207746525316773208174374919173569587307725052473884512272942,
  5424627864666851601417140691751106458132514027211583554787667381033547096516212363760527464644397101755754145196648951747446314,
  4933670302004294759193263819876790302648140710990040299116546279326728116108339175733781606929835099999922133409318,
  4594838649820124147717747753360558762428115371166541049419286801584265998073996264162123191484501790901795,
  4178981296687711827187130825179303015718041650995207029339539016575030763277773575555090312735,
  13939622640848908198031147893888553572400885560593329662879054253873179691939950240548381,
  3219370086530025444860196594706686356639039817408937208061460,
  3219370171906627938043953075171393850368099181758751138913812,
  107836596067200698328742911417523723,
  3823405012754712273092123565578,
  3654556568306812513682952,
  3245898243,
]
def cplH7E2Chunk_19 : List Nat := [
  24169475743740890007295467169587206777767205911026623455678032005899454124985832078804535062127612045152365487199229467356297691513329442000332604540570047704826679355617716517354608414810624484863485341980164744707155584864759962290309420443864811774258875739719615717242793708615043106405472883887660200762439226985,
  19992521220598253610169609668596069096103655142870057572293775891049972123523303221394859016516406207686671111563048206815911352816192147897669481440578328436837109325376973049128585148710896263249759456506366049237723469696572920473387075426771592506222343900360220964724975096745610107000417,
  16149830029036980415699542012078496295160680524000198187953619398067237167494262951224195538578131609731377419084717941953023258794418436842317668624171672669656946726241355927699844555245651419321228121541707911332047555775040649213363774112785702722486843595556440,
  419781697988642120114741485429764284667915720221031527795798940419061091162797052951882703115358909203240418620172958254107947766272891258529952717606564157463130250324504278545745049631980420242117378621604276019834827266852916573861014157628611154,
  11586934793623724008325849682991287392583031621214889839345540473617318550180654667811055919526403029055436232195243121120948208263967770287234867065738645573606512763271186463126839402789013770630693044463019447078700975690,
  43098926102854416615717132787668966004994227652826742773150636724912322601530902698909792163735190977342318650409571949252127590352578187216506372231898944181465806723064556485475795849671711605028091041843788873287,
  401981289273214765812595392302234210860996822638779964185814051039034122210748431452086287563568360952185327483457963231183547202964023723635076860945018274039776229500480030631122369466958444223480727107,
  693985896775632121926596786077070007886625106136341943901300462793787050695847836567898148460616596362519271517870892129038639178053260243458500119540391475733254992960710396710676556860424441408,
  29077005123518426112929123578477179438876881033597718520682528129272955928181293004915690221050921608163131728872446570947303616958088435574193076947693683993051563190053204463191612,
  7560827938434631452421758813438557939180405272943399334052044405721741236137241423375942031645697597669227703909190994062072924735668924428138390464451810975078487694904,
  342188345590887139185109089133492158724023761218950585859622392327638365254337168539780736319132028791979064805324692777982340342614110993306471135762989209400208950,
  26820527559747139070803838485323162995853362430961178781488401988596953029197397922985602445522442298129202730330651254088504643518577342860774442603838003,
  6557972861311940151692652409155515339564300716146336801906585402639597219559518993596657836900422269418110971423397506335007076338945899703150028267058,
  244290596148587360179537739472903850114811392476912460093134249076228884128355784376257864514799377849960963044813592972495369092521667588654,
  5424627864666851695342885787544932433021993378733905294680483165454617519700975996624030310020575511431984820647498589937868330,
  4933670302004294675881417661903156508677402045155361067533582530080001249635910825171801190138694336090795780611622,
  4594838649820124147715960615338770016868908921521028577984742096973185388567168050895881595283423205403171,
  4178981296687711827187130825179303015718041650995207029339537726107402830746337977710103099935,
  214874788260368842004446741722952439445583783454359471283311925364207891210842025742047773,
  3219370086530025390496680397523580154812591546121512737048084,
  3219370171906627938042700931269401466394079919370172889040404,
  10386495817987008679306701522435595,
  3828361608615132252708418887178,
  3642737956439094707886600,
  3250096643,
]
def cplH7E2Chunk_20 : List Nat := [
  23603003030053330102028312816065373090420714066925507829929340947614115765593298600044387152252528486526283389187004912633915966596320891229909775634782110398071474238638835632479259545589520681403415286406465395419804292725480279238778685898635810310554537166892597038003924536748533527210068578256204429126534760,
  1720020971137077407861443114738222299723240981588797621854912124657964033913656924878017153875148360976612881366456758898592163939143799368183528799273919301562808668565585786415041244671254420331752942836702325858247070852568630372063847502495344471673838842819255531890791800839361024083785672405182539663974,
  535732823890661246766878782532267329046382483873236157363628194591548679717084079481525591800621932927964396025491749197931380783797971072154301492258181077573801851042393265850655249691392172253869824912543586931351493725411646273606713903273262229776755350046295,
  13358826650317631323591742682302210342638065305927817962693776457412232017410392631111456055044147355617601610799564592227521825145808211849640802305976267304555918025001702455558050480479255856468659295434921608961361475492211316692508221008,
  46277119526120112903499369220879527278583930085980359026998856260581149566525225602304004586606967190068144901954211258860649146077337745354556243784356580073548922718557229946801843950098838880351677052778550999702264874570,
  10791174230077587025463237719699305795847635266001749244425253891100359336257029562009448578216904562810831859041412024106476810767799425860638973788504774988474638620186889728141970745994437413409242747203064789575,
  9584487820201661330730423249350734680830161142839807152687748092371176667201330948299252869985258746129476007397327983680689231358582269413049894800227333690296428781545703725407979065493182119675458,
  698450109393453039819763371681136333915002494880230066127579096241446678188174943978643562028591041335809099484191395944273510051905884374575640395782176378225647658035067778802340874452131895872,
  340491396194174569411457470335903745028932444745432445479962411097509290800114748620260599281869871982340766964184544490644288056792019717338800086137405871701569043124665249535120956,
  7560828321534948651407081346338182792120890104695754786066124644966914318320699655276353775992441377239486469050437538003466551865675035568765107427500634262573722633784,
  7041569555107545849823391111009999399845266986318697964853872709879756853813970554223425052919315265754542519482763869804834535412385145637494460357126584420917,
  27464220221181070408430617203187493899003627357694196388842544013190268036727279825347065804824829906718035603622103972863142729237269102425664638042886899252,
  6404270202535868383914376964648908506065042421462458982225748149199121873388035026508346199948751795570561651113084557706951446306709458030660662833,
  329294654853517294223541616702624679654177141484191718540290761385693387684085719725750162282543619376514070317746244693213623550147201708595759,
  5424628008526142260945642728034251365347452711911444455862416836972358828970755886467799203716514578657156552230982865075052074,
  300625652637254211408779736443669171851352871587741385097734456753897498229900212487475095797719949201994055862089254,
  18351349649343310259177125283547520921187057372045776617808194590556489171408109845016434250025438422925859,
  4178981296687711756619252232794037708531599754487415286392501698821455597850403241097884659231,
  3891979620501130631409554679800692292630363894470010575846445317749572852814008288796,
  12678012936566036112736717672204170933031107182941355974538166639503412574745,
  2859375035884093427938337057479188017496788495,
  2792358507532958307835024961028567892761102,
  3650980164092847009564168,
  3659283550982598748538376,
  2100738,
]
def cplH7E2Chunk_21 : List Nat := [
  2498926701060930387721390637798560053865288942775567410230731217754963448956347880091927096298837840988519404495990247975496240519635441329694897468696741501227613924512625353380209579336915828617939056852413225417322823057050762787276551750210456811853034279053659399135507137317946040459906803997179788047070116456,
  20963677931410034368461177692324452220894538964804580710162354992174917363154501603669926637373835093773837924708468842530941897916484709182486454416953425191639754691526132100365921686567876286789399847568646868113243852361692708985375392316611426332181980751978158224747062056745610791283279560291,
  15771318387731426187206583996170406538242852074218944429434416495488576042303432515328471969617650981790405213396306034996737421304864201146620691826791704729214710705765417678328394202526022643895885456131617238687011838528033108249437066627159478072068372450903,
  14007744642202824694174515865744445519751428073216086291533489497666453009933698224329250588516582552607387833375826415155344733702558162526868483446085096220556136340123730602595129413406223632747971337297781165911372822715348062979297582017152594,
  11586934793623724214020181281150549307179412709198587124161362475454982918752432377733000092800521488053451534857695300023909709334250150112039119101337127122884683521841646273612482315374786069009751985727972105732782818890,
  43098926102854416616296602828443930463566196418398468059234524770627555921294763936655562435423847292643750662827957946998624121436068094702622933618525944553537034018588099725008054125436049525514031357386869714503,
  401981289273214765812595392302234210860996822638779964185814051039034122210748431452086287563568360954411947542641671567600509332150792818609753705221857315656871219483165644195081648463053807595976394307,
  310491169609434660039885693328250256405378284119352040412675256355944329962777488170063457752625667067396135060469878667400734123051969150468613725825096544409438527452484416707037966341956699712,
  8313218233922519941626128158008556686021330959220639423259792329974215715373324686203709389300313570222522666894735121250353164035232886528618320950751728569738009534764072088634940,
  26445382103264297359536725324532021651430441374737884461292957559581315449072718656724906049627476227089268764501406566469220827262650531246966033895794736788896221234744,
  7041569555107545974827196589992507196317299497261663785080423310952354302920022772101687849192132560072647782665255841133148656881783791022110587455169748422197,
  326336236563574923691853608258716734622977982729864679202673332526815762762391251125126587218410519401530327611279194620115604727377043717676612029803265771060,
  303924304026714455049348630252030430941821991214402405997952101901086249487510898450610197023294242339485035773281181266723947133804468573250277869105,
  21362409538454137561782998531549978413083369840967559111432468609911211853668781962238496813001157600874873456230841301475129013071087168748079,
  21665449624870116266571827907691977238605282922849807976665161033343896994780051850372499972405806521585269100129636643908879914,
  4933670432843557374274980985026013295829333034283862079681463223373572958210259769483468738207652629533490445026854,
  16071290708739192922612294881350886203731870874431688997262173267784451992129141453893889538072912754026019,
  171162018616004769742298440053972125038422953783604362174108629839785033247472369334660771087903,
  3891979620501130638156123364817637065465737542955147646280618968610628375746657125916,
  3539734844253990280559339718032410103293945343885227500096998332692438552,
  11694154673892876833334799947872604896068529817104,
  9766785899944513054980350927348182269565454,
  3654521938954999243474440,
  3646283194573758436219400,
]
def cplH7E2Chunk_22 : List Nat := [
  2510454413549052491999407045381043335808923571262233076645994989233327753574198381237402491577433352577738670431730248470322881667301836358037395650715127828286745590950326043485119137311292973070684899652280698234162086400150507660878663521044610551232927264567727312221955925818768151590279989848893669840818914920,
  20963677931410034368461177692324452220894538964804580710162354992174917363154501603669926637373835093773837924708468842530941901758376423972923439607448380809180181731601752019511462321100588731837525614460656016371671484134002184179129506402435144255023975363107689039209991335508971973503863262819,
  748451706905967657963882001772699067518201517043451772780252948567159562360252414659975954734213105968818971734489188768882974354692556279670335783573687865916295935028569849789116867212210891779907423694012080176183856923839811261448500771235887065577556843431511,
  14007744642202824694174515865744445519751428421409953819437630411037442061540342637890100270044116405832573948125780233453684347418880246574950429220922953335805787302242386428504741376177792024278393798756776344235927331538627174382706685969958482,
  11586934793623724108708680808195641609447660842098639497512544036752654454463226297226825399508711341423273517155520974831024263228157199124014464948038603409938070404936725812033441568402793752151602221474180478354992399946,
  43098926102854416616118832515589369752822212919253313997488866818844916760067342730953854476132136497223345904740167002208257037845242376713826291998368917966656389019039147905678755415010229303864999277988118565447,
  940834514410632464907398593355313436590359233044443917253628719728993604761711277133922807105899886063863108960326804745710558576317479858503665576647406674820480453893369954264370018772163405996061886019,
  310491169609434660039885693328250256405378284119352040412675256355944329962777488170063457752625667067396135060469878667400734123051969150468613725825096544409439817920112349238473564186965969472,
  29077005123518426112929123578477179438876881033999205064369596877439659166283893240983140951928853309938699858760651673912459914770075082529000622417104785144050229939371486962779708,
  7560827737924044924628030787800791822136228132580615996651382947739977085269481768314654842930781555659526884548581004115698426682529014490090046863568606518945077272120,
  7041569555107546032750265394840308746274625629791832607402924478585318638328337245565727379368514691684399102680462035877297080718480163506716175467016696258101,
  370752821223349144586950005760390688008350574173321516056467388100114577460454752992695227912142602288374267464480902726182516854601781797250862056915689342516,
  6404270372374941554384865234323356614106665285096945890997051030956789130078941573161508188267132500787067582794318100959266625850863679385872436785,
  253258837845203708347257934024969506799839371988384312353479622471211312694186415854770546799432863587151400863820692374372518117117902867930671,
  322794336603915747309744763823264609836241089206259210875127813862579018858409825494289086516418553297336441978517567779636777,
  5173328270594455294057033406247764239242915526900827886750093835061167390338224829415346604751537101237576500708426909224,
  4381979492155614042908789029254240884261230635237480967587906935057516293800853933602886245111361057,
  17501210831969557055690342800239751189761345825999677260760370999778682883567752143419953762753224225,
  200117741022602507848708649839230291029050744561813279318913747895702618370616858,
  3624688480516086017476530628097874737126019755005534467526976727660962083353,
  11694154673892876833339756547280567725258837067280,
  2726912532695859357589527492070721777165,
  54512940317333487792852829705,
  3651010177250644182702600,
]
def cplH7E2Chunk_23 : List Nat := [
  23049808257809534079833476228320318963782506857897399383039917164436975273830451095981536151771587636160785174014580586801712445598742134793794537709990362583885873450795242060751627582858137404976173582360072890578658981780504780233655275530849010061406198440485570546371364138912081450060177724420758969294439,
  1709027287810239768741325538537276176653826243423261059492943348452553739745327208056846923697654777689164698368047487186454330203042272127103723251542151335235969539653899184676197748373055861392778555040177534272381129258178827421029746524875845588573961531460830539940805568552160873653956151744621571766886,
  15771318387731426043817601322971721291763895479865818796840845258727384872020730690913413288672068947589091863694254122478358830433144589917225665469398048178632926158443606475040726677477800083783288539270758058464558134281992304785838403966771672095379002544727,
  13358826296046089950113213180114204417681189389352823646641461526294662376782940159330871758891682819143338885825769479315192180955743055860504016560434957713961424966171622962692270322129556243933253995909476883241311631216232361216220077648,
  11586934793623724214020181281150549307179412709198587124161362475454982918752432377733000092800521488053451534857695300021683089275066441775622157010199409603297443215776333640994594865450231433810999024465167668645342479946,
  366563273147647107271784691768198885053630882290330738474954696729950891653721376707204588282343861339781389841957064924621714600194296448894951230853612719467301979706224989073208304642356150200390217869834737163847,
  39198244942649049895221429920156057528570040675809470870960176675455182976302677597168007127885104574789231084209572982268940110975004919902174553787297364458393021288553380722983000734675195183754989123,
  9140479870034848528604911088322940648419488471085596620515134493110386889571886823239725873452268543651668162565370490141666140249077169321298838323485574708011658929617274095702761134534690368,
  332511129095873602940876435874906001004816840571711372539025792087411416796987059199473241486201046857754655238461469229144812555462409692595744618230761101701690286790070337799739,
  313519255671459258704084277115444632667968994525071848604218856357626889760749646241455515150902035294265489053719635780177976925732579404985689948526729474533002678348344,
  7210567224430126950219152497674239385441553395378108351166834189187412517922173068836038565065717153138338888776476150247642568706807373199148646174716559852832310,
  6876532768659712803542653902082021448324649479791532015380348779949273286195673360600251904049836839900031868362718635427673455598512056338746069950266345012,
  6404270202535868492059336235844745382175908955081683652755622990131110863360508382380476798166605570176952644249867456521568089700781716618898654769,
  24393127714344826991448848832522150597238332776667665401696115837998632702996742068677611990646881930406736745160182005121297281439390790927919,
  219667025754337777083001609239908651045362815936264432998411777790962215008629822910643935031931227658003483588817490934761001,
  5173328270594455338875904608328420893097182399888646437220156386537058384328712575416509457954675787915302284329968731688,
  4381979492155614120698848157903284772550487571345261551451734336319538559790523252248954603139826209,
  4279276847808216868433484904487855221356211489804219573447305177370735726048690888075945627878944,
  3891979620501130695446079207830498270031187929156679712592940567931215538615683647004,
  146779568601777794416377224261067285413051070997726004378933475264433929752,
  11694154673892876833334799947872604896068534016528,
  2726912532695859361135918543845309612557,
  49556340972850099315565135369,
  3654556568306812517882376,
]
def cplH7E2Chunk : Fin 24 → List Nat
  | ⟨0, _⟩ => cplH7E2Chunk_0
  | ⟨1, _⟩ => cplH7E2Chunk_1
  | ⟨2, _⟩ => cplH7E2Chunk_2
  | ⟨3, _⟩ => cplH7E2Chunk_3
  | ⟨4, _⟩ => cplH7E2Chunk_4
  | ⟨5, _⟩ => cplH7E2Chunk_5
  | ⟨6, _⟩ => cplH7E2Chunk_6
  | ⟨7, _⟩ => cplH7E2Chunk_7
  | ⟨8, _⟩ => cplH7E2Chunk_8
  | ⟨9, _⟩ => cplH7E2Chunk_9
  | ⟨10, _⟩ => cplH7E2Chunk_10
  | ⟨11, _⟩ => cplH7E2Chunk_11
  | ⟨12, _⟩ => cplH7E2Chunk_12
  | ⟨13, _⟩ => cplH7E2Chunk_13
  | ⟨14, _⟩ => cplH7E2Chunk_14
  | ⟨15, _⟩ => cplH7E2Chunk_15
  | ⟨16, _⟩ => cplH7E2Chunk_16
  | ⟨17, _⟩ => cplH7E2Chunk_17
  | ⟨18, _⟩ => cplH7E2Chunk_18
  | ⟨19, _⟩ => cplH7E2Chunk_19
  | ⟨20, _⟩ => cplH7E2Chunk_20
  | ⟨21, _⟩ => cplH7E2Chunk_21
  | ⟨22, _⟩ => cplH7E2Chunk_22
  | ⟨_, _⟩ => cplH7E2Chunk_23

def W_CplH7jK1N4E2 (w : Word) : Prop :=
  ∃ (c : Fin 24) (v : Nat), v ∈ cplH7E2Chunk c ∧ w = decWord (unpack55Word v)

def B_CplH7jK1N4E2 (w : Word) : Prop :=
  ∃ (c : Fin 24) (v : Nat), v ∈ cplH7E2Chunk c ∧ w = invWord (decWord (unpack55Word v))

theorem CplH7jK1N4E2_inv_iff (w : Word) : B_CplH7jK1N4E2 w ↔ W_CplH7jK1N4E2 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; exact ⟨c, v, hm, invWord_invWord _⟩
  · rintro ⟨c, v, hm, heq⟩; exact ⟨c, v, hm, by rw [← invWord_invWord w, heq]⟩

def checkCplH7E2Packed (v : Nat) : Bool := checkJointNfa4Only m4_15 cplH7E2Nfa4OpNat v

def h7e2ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
  | ⟨_, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .neg 36, .neg 44, .neg 50, .neg 58, .pos 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 82, .pos 1, .pos 57, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 55, .neg 68, .neg 102, .neg 116, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
def h7e2ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 58, .pos 50, .pos 44, .pos 36, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 103, .pos 94, .pos 87, .pos 77, .neg 76, .neg 83]
  | ⟨1, _⟩ => [.pos 218, .pos 186, .pos 65, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 83, .pos 76, .neg 77, .neg 163]
  | ⟨_, _⟩ => [.pos 93, .pos 85, .pos 65, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def h7e2ObsM1 : Word := [.pos 1]
def h7e2ObsM2 : Word := [.pos 43]
def h7e2ObsM3 : Word := [.neg 36]
def h7e2ObsPre : Word := [.pos 3, .neg 24]
def h7e2ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def h7e2ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 67, .neg 36, .neg 44, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 44, .pos 36, .neg 67, .neg 92, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 67, .neg 36, .neg 44, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1]
  | ⟨_, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1]
def h7e2ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 65, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 83, .pos 76, .neg 77, .neg 319]
  | ⟨1, _⟩ => [.pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_, _⟩ => [.pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 93, .pos 85, .pos 65, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def h7e2ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 65]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 55, .neg 68, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .neg 85, .neg 93, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 65]
  | ⟨_, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 36, .neg 43, .neg 1, .pos 65]
def h7e2ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 83, .pos 76, .neg 77, .neg 188, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
  | ⟨1, _⟩ => [.neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_, _⟩ => [.neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 116, .pos 102, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def h7e2ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 65, .pos 43]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 55, .neg 68, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .neg 85, .pos 1, .pos 65, .pos 43]
  | ⟨_, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 65, .pos 43]
def h7e2ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 83, .pos 76, .neg 77, .neg 224, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
  | ⟨1, _⟩ => [.neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_, _⟩ => [.neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 116, .pos 102, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

section
set_option maxRecDepth 8192

private theorem cplH7E2Chunk_0_ok : cplH7E2Chunk_0.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_1_ok : cplH7E2Chunk_1.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_2_ok : cplH7E2Chunk_2.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_3_ok : cplH7E2Chunk_3.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_4_ok : cplH7E2Chunk_4.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_5_ok : cplH7E2Chunk_5.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_6_ok : cplH7E2Chunk_6.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_7_ok : cplH7E2Chunk_7.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_8_ok : cplH7E2Chunk_8.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_9_ok : cplH7E2Chunk_9.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_10_ok : cplH7E2Chunk_10.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_11_ok : cplH7E2Chunk_11.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_12_ok : cplH7E2Chunk_12.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_13_ok : cplH7E2Chunk_13.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_14_ok : cplH7E2Chunk_14.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_15_ok : cplH7E2Chunk_15.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_16_ok : cplH7E2Chunk_16.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_17_ok : cplH7E2Chunk_17.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_18_ok : cplH7E2Chunk_18.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_19_ok : cplH7E2Chunk_19.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_20_ok : cplH7E2Chunk_20.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_21_ok : cplH7E2Chunk_21.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_22_ok : cplH7E2Chunk_22.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_23_ok : cplH7E2Chunk_23.all checkCplH7E2Packed = true := Eq.refl true
private theorem cplH7E2Chunk_all_ok (c : Fin 24) : (cplH7E2Chunk c).all checkCplH7E2Packed = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact cplH7E2Chunk_0_ok
  | 1, _ => exact cplH7E2Chunk_1_ok
  | 2, _ => exact cplH7E2Chunk_2_ok
  | 3, _ => exact cplH7E2Chunk_3_ok
  | 4, _ => exact cplH7E2Chunk_4_ok
  | 5, _ => exact cplH7E2Chunk_5_ok
  | 6, _ => exact cplH7E2Chunk_6_ok
  | 7, _ => exact cplH7E2Chunk_7_ok
  | 8, _ => exact cplH7E2Chunk_8_ok
  | 9, _ => exact cplH7E2Chunk_9_ok
  | 10, _ => exact cplH7E2Chunk_10_ok
  | 11, _ => exact cplH7E2Chunk_11_ok
  | 12, _ => exact cplH7E2Chunk_12_ok
  | 13, _ => exact cplH7E2Chunk_13_ok
  | 14, _ => exact cplH7E2Chunk_14_ok
  | 15, _ => exact cplH7E2Chunk_15_ok
  | 16, _ => exact cplH7E2Chunk_16_ok
  | 17, _ => exact cplH7E2Chunk_17_ok
  | 18, _ => exact cplH7E2Chunk_18_ok
  | 19, _ => exact cplH7E2Chunk_19_ok
  | 20, _ => exact cplH7E2Chunk_20_ok
  | 21, _ => exact cplH7E2Chunk_21_ok
  | 22, _ => exact cplH7E2Chunk_22_ok
  | 23, _ => exact cplH7E2Chunk_23_ok
  | _ + 24, h => omega

private theorem h7e2_obs_diag : ∀ i : Fin 3, W_CplH7jK1N4E2 (h7e2ObsU i ++ h7e2ObsV i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, cplH7E2Chunk_12[19]'(by decide), List.getElem_mem (l := cplH7E2Chunk_12) (n := 19) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨5, by decide⟩, cplH7E2Chunk_5[3]'(by decide), List.getElem_mem (l := cplH7E2Chunk_5) (n := 3) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨16, by decide⟩, cplH7E2Chunk_16[4]'(by decide), List.getElem_mem (l := cplH7E2Chunk_16) (n := 4) (by decide), by rfl⟩
private theorem h7e2_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_CplH7jK1N4E2 (h7e2ObsU i ++ h7e2ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨9, by decide⟩, cplH7E2Chunk_9[8]'(by decide), List.getElem_mem (l := cplH7E2Chunk_9) (n := 8) (by decide), by rfl⟩
  · exact ⟨⟨1, by decide⟩, cplH7E2Chunk_1[18]'(by decide), List.getElem_mem (l := cplH7E2Chunk_1) (n := 18) (by decide), by rfl⟩
  · exact ⟨⟨16, by decide⟩, cplH7E2Chunk_16[13]'(by decide), List.getElem_mem (l := cplH7E2Chunk_16) (n := 13) (by decide), by rfl⟩
private theorem h7e2_obs_ann :
    ∀ i : Fin 3, B_CplH7jK1N4E2 (h7e2ObsU i ++ (h7e2ObsM1 ++ (h7e2ObsM1 ++ (h7e2ObsM1 ++ (h7e2ObsM2 ++ (h7e2ObsM3 ++ h7e2ObsTail))))))
  | ⟨0, _⟩ => ⟨⟨7, by decide⟩, cplH7E2Chunk_7[21]'(by decide), List.getElem_mem (l := cplH7E2Chunk_7) (n := 21) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, cplH7E2Chunk_2[17]'(by decide), List.getElem_mem (l := cplH7E2Chunk_2) (n := 17) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨5, by decide⟩, cplH7E2Chunk_5[7]'(by decide), List.getElem_mem (l := cplH7E2Chunk_5) (n := 7) (by decide), by rfl⟩
private theorem h7e2_obs_pre : W_CplH7jK1N4E2 (h7e2ObsPre ++ h7e2ObsTail) :=
  ⟨⟨21, by decide⟩, cplH7E2Chunk_21[22]'(by decide), List.getElem_mem (l := cplH7E2Chunk_21) (n := 22) (by decide), by rfl⟩
private theorem h7e2_obs_p1_diag : ∀ i : Fin 3, W_CplH7jK1N4E2 ((h7e2ObsP1 i ++ h7e2ObsM1) ++ h7e2ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨18, by decide⟩, cplH7E2Chunk_18[1]'(by decide), List.getElem_mem (l := cplH7E2Chunk_18) (n := 1) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨5, by decide⟩, cplH7E2Chunk_5[6]'(by decide), List.getElem_mem (l := cplH7E2Chunk_5) (n := 6) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨23, by decide⟩, cplH7E2Chunk_23[15]'(by decide), List.getElem_mem (l := cplH7E2Chunk_23) (n := 15) (by decide), by rfl⟩
private theorem h7e2_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_CplH7jK1N4E2 ((h7e2ObsP1 i ++ h7e2ObsM1) ++ h7e2ObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨21, by decide⟩, cplH7E2Chunk_21[18]'(by decide), List.getElem_mem (l := cplH7E2Chunk_21) (n := 18) (by decide), by rfl⟩
  · exact ⟨⟨14, by decide⟩, cplH7E2Chunk_14[10]'(by decide), List.getElem_mem (l := cplH7E2Chunk_14) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨3, by decide⟩, cplH7E2Chunk_3[1]'(by decide), List.getElem_mem (l := cplH7E2Chunk_3) (n := 1) (by decide), by rfl⟩
private theorem h7e2_obs_p2_diag : ∀ i : Fin 3, W_CplH7jK1N4E2 ((h7e2ObsP2 i ++ h7e2ObsM2) ++ h7e2ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨18, by decide⟩, cplH7E2Chunk_18[5]'(by decide), List.getElem_mem (l := cplH7E2Chunk_18) (n := 5) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨16, by decide⟩, cplH7E2Chunk_16[13]'(by decide), List.getElem_mem (l := cplH7E2Chunk_16) (n := 13) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨23, by decide⟩, cplH7E2Chunk_23[11]'(by decide), List.getElem_mem (l := cplH7E2Chunk_23) (n := 11) (by decide), by rfl⟩
private theorem h7e2_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_CplH7jK1N4E2 ((h7e2ObsP2 i ++ h7e2ObsM2) ++ h7e2ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨23, by decide⟩, cplH7E2Chunk_23[21]'(by decide), List.getElem_mem (l := cplH7E2Chunk_23) (n := 21) (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, cplH7E2Chunk_13[14]'(by decide), List.getElem_mem (l := cplH7E2Chunk_13) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨16, by decide⟩, cplH7E2Chunk_16[4]'(by decide), List.getElem_mem (l := cplH7E2Chunk_16) (n := 4) (by decide), by rfl⟩
private theorem h7e2_obs_p3_diag : ∀ i : Fin 3, W_CplH7jK1N4E2 ((h7e2ObsP3 i ++ h7e2ObsM3) ++ h7e2ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨8, by decide⟩, cplH7E2Chunk_8[3]'(by decide), List.getElem_mem (l := cplH7E2Chunk_8) (n := 3) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨12, by decide⟩, cplH7E2Chunk_12[15]'(by decide), List.getElem_mem (l := cplH7E2Chunk_12) (n := 15) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨5, by decide⟩, cplH7E2Chunk_5[7]'(by decide), List.getElem_mem (l := cplH7E2Chunk_5) (n := 7) (by decide), by rfl⟩
private theorem h7e2_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_CplH7jK1N4E2 ((h7e2ObsP3 i ++ h7e2ObsM3) ++ h7e2ObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨18, by decide⟩, cplH7E2Chunk_18[19]'(by decide), List.getElem_mem (l := cplH7E2Chunk_18) (n := 19) (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, cplH7E2Chunk_17[12]'(by decide), List.getElem_mem (l := cplH7E2Chunk_17) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, cplH7E2Chunk_0[5]'(by decide), List.getElem_mem (l := cplH7E2Chunk_0) (n := 5) (by decide), by rfl⟩
end

/-- `[机证]` `Cpl_H7jK1_n4e2(2079)` (`1,188` UNFILTERED WORDS) HAS `4 <= r_K` OVER EVERY `[FieldK K]`! -/
theorem theorem_CplH7jK1N4E2_rK_ge_4_every_field (K : Type) [FieldK K] :
    utCplH7jK1N4E2.isClosed 0 = true ∧
    utCplH7jK1N4E2.astSize = 47 ∧
    (∀ w, B_CplH7jK1N4E2 w ↔ W_CplH7jK1N4E2 (invWord w)) ∧
    (∀ w, W_CplH7jK1N4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_CplH7jK1N4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplH7jK1N4E2 B_CplH7jK1N4E2) := by
  have htri3 := (theorem_triangular_Km_rank_ge_m K 3 W_CplH7jK1N4E2 B_CplH7jK1N4E2 h7e2ObsU h7e2ObsV
    h7e2_obs_diag h7e2_obs_upper).1
  have hno3 : ∀ rep : LinearRep K 3, ¬ SignedPromiseCertifies rep W_CplH7jK1N4E2 B_CplH7jK1N4E2 :=
    theorem_semigroup_invertibility_rank_gt_3factors K W_CplH7jK1N4E2 B_CplH7jK1N4E2
      h7e2ObsU h7e2ObsV h7e2_obs_diag h7e2_obs_upper
      h7e2ObsM1 h7e2ObsM2 h7e2ObsM3 h7e2ObsPre h7e2ObsTail h7e2_obs_ann h7e2_obs_pre
      h7e2ObsP1 h7e2ObsQ1 h7e2_obs_p1_diag h7e2_obs_p1_upper
      h7e2ObsP2 h7e2ObsQ2 h7e2_obs_p2_diag h7e2_obs_p2_upper
      h7e2ObsP3 h7e2ObsQ3 h7e2_obs_p3_diag h7e2_obs_p3_upper
  refine ⟨utCplH7jK1N4E2_isClosed, utCplH7jK1N4E2_astSize, CplH7jK1N4E2_inv_iff, ?_, ?_, ?_⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_15 cplH7E2Nfa4OpNat (List.all_eq_true.mp (cplH7E2Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_15 cplH7E2Nfa4OpNat (List.all_eq_true.mp (cplH7E2Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · intro r hr rep hcert
    by_cases hr3 : r < 3
    · exact htri3 r hr3 rep hcert
    · have heq : r = 3 := by omega
      subst heq
      exact hno3 rep hcert

/-- `[机证]` PILLAR 3 BONUS CROWN JEWEL (`Cpl_H7jK1_n4e2(2079)`, `1,188` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, EXACT Side-B `4 = r_K = r_+ = r_NFA` holds! -/
theorem theorem_CplH7jK1N4E2_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplH7jK1N4E2.isClosed 0 = true ∧
    utCplH7jK1N4E2.astSize = 47 ∧
    (∀ w, B_CplH7jK1N4E2 w ↔ W_CplH7jK1N4E2 (invWord w)) ∧
    (∀ w, W_CplH7jK1N4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_CplH7jK1N4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_CplH7jK1N4E2 B_CplH7jK1N4E2) ∧
    SignedPromiseCertifies (nfaToNonNeg K cplH7E2NFA4).rep W_CplH7jK1N4E2 B_CplH7jK1N4E2 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_CplH7jK1N4E2 B_CplH7jK1N4E2) ∧
    NonNegPromiseCertifies (nfaToNonNeg K cplH7E2NFA4) W_CplH7jK1N4E2 B_CplH7jK1N4E2 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_CplH7jK1N4E2 B_CplH7jK1N4E2) ∧
    NFAPromiseCertifies cplH7E2NFA4 W_CplH7jK1N4E2 B_CplH7jK1N4E2 := by
  have hbase := theorem_CplH7jK1N4E2_rK_ge_4_every_field K
  have h4 := hbase.2.2.2.2.2
  have hnfa : NFAPromiseCertifies cplH7E2NFA4 W_CplH7jK1N4E2 B_CplH7jK1N4E2 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_15 cplH7E2Nfa4OpNat (List.all_eq_true.mp (cplH7E2Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 cplH7E2Nfa4OpNat (unpack55Word v) hpd.1).mp hc.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_15 cplH7E2Nfa4OpNat (List.all_eq_true.mp (cplH7E2Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 cplH7E2Nfa4OpNat (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2] at ht; cases ht
  have hnn := theorem_nfa_compiles_to_nonneg K cplH7E2NFA4 W_CplH7jK1N4E2 B_CplH7jK1N4E2 hnfa
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    h4, hnn,
    fun r hr nn hcert => h4 r hr nn.rep hcert, hnn,
    fun r hr A hA => h4 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W_CplH7jK1N4E2 B_CplH7jK1N4E2 hA),
    hnfa⟩


end Track58ESideB
