/-!
# Sprint 59E Pillar 1 (11th Atlas Family): `DblH7_n4e1_n4e2(2693)` (`1,620` Unfiltered Words)
# Exact Side-B Closure `4 = r_K = r_+ = r_NFA` (`4 <= r_K` Over Every `[FieldK K]`) — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* Machine-proves `theorem_DblH7N4E1N4E2_rK_ge_4_every_field` (`4 <= r_K` over EVERY `[FieldK K]`)
  and `theorem_DblH7N4E1N4E2_exact_rK_rplus_rNFA_4` (`4 = r_K = r_+ = r_NFA` over EVERY
  `[OrderedFieldK K]`), certifying the 11th family of the 12-family global unfiltered atlas.
-/

namespace Track59EDblH7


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
-- SECTION 7: 11TH ATLAS FAMILY `DblH7_n4e1_n4e2(2693)` (`810` pos + `810` neg = `1,620` WORDS)
--   EXACT Side B `4 = r_K = r_+ = r_NFA` (`4 <= r_K` OVER EVERY `[FieldK K]`!)
-- ============================================================================

def utDblH7N4E1N4E2 : UTerm :=
  .app
    (.lam (.app
      (.lam (.app
        (.app (.app (.app (.app (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1))
        (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0))))
      utB4End2))
    utB4End1
theorem utDblH7N4E1N4E2_isClosed : utDblH7N4E1N4E2.isClosed 0 = true := rfl
theorem utDblH7N4E1N4E2_astSize : utDblH7N4E1N4E2.astSize = 79 := rfl

private def dblH7Nfa4OpNat_d8 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.id) (.id) (.id)
private def dblH7Nfa4OpNat_d64 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8
private def dblH7Nfa4OpNat_lo_8_0_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_4 m4_12 m4_2 m4_5) (.mat m4_8 m4_1 m4_4 m4_6) (.id) (.id) (.mat m4_1 m4_3 m4_8 m4_12)
private def dblH7Nfa4OpNat_lo_8_0_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.mat m4_0 m4_0 m4_1 m4_1) (.id) (.id) (.full)
private def dblH7Nfa4OpNat_lo_8_0_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_0 m4_4 m4_0 m4_0) (.id) (.id) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_0_3 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_10 m4_0 m4_6) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_0_4 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_64_0 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_lo_8_0_0 dblH7Nfa4OpNat_lo_8_0_1 dblH7Nfa4OpNat_lo_8_0_2 dblH7Nfa4OpNat_lo_8_0_3 dblH7Nfa4OpNat_lo_8_0_4 dblH7Nfa4OpNat_lo_8_0_5 dblH7Nfa4OpNat_lo_8_0_6 dblH7Nfa4OpNat_lo_8_0_7
private def dblH7Nfa4OpNat_lo_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_1_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_10 m4_9 m4_5 m4_2) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_1_3 : T8 (Nfa4Op) := T8.mk (.mat m4_4 m4_3 m4_3 m4_1) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_1_4 : T8 (Nfa4Op) := T8.mk (.mat m4_4 m4_12 m4_4 m4_1) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_1_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dblH7Nfa4OpNat_lo_8_1_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.id) (.id) (.id)
private def dblH7Nfa4OpNat_lo_8_1_7 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_8 m4_0 m4_4 m4_4) (.id) (.full) (.zero) (.id) (.id) (.full)
private def dblH7Nfa4OpNat_lo_64_1 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_lo_8_1_0 dblH7Nfa4OpNat_lo_8_1_1 dblH7Nfa4OpNat_lo_8_1_2 dblH7Nfa4OpNat_lo_8_1_3 dblH7Nfa4OpNat_lo_8_1_4 dblH7Nfa4OpNat_lo_8_1_5 dblH7Nfa4OpNat_lo_8_1_6 dblH7Nfa4OpNat_lo_8_1_7
private def dblH7Nfa4OpNat_lo_8_2_0 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_2 m4_2 m4_8 m4_8) (.mat m4_8 m4_1 m4_8 m4_3) (.full) (.zero) (.id) (.mat m4_1 m4_8 m4_1 m4_4) (.mat m4_5 m4_3 m4_12 m4_1)
private def dblH7Nfa4OpNat_lo_8_2_1 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_10 m4_1 m4_6) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dblH7Nfa4OpNat_lo_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_2_3 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_8 m4_1 m4_2 m4_1) (.id) (.id) (.mat m4_4 m4_1 m4_1 m4_2) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_2_4 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.mat m4_0 m4_4 m4_0 m4_8) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_2_5 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.mat m4_5 m4_8 m4_4 m4_3) (.full) (.zero) (.full) (.zero) (.mat m4_15 m4_0 m4_1 m4_5)
private def dblH7Nfa4OpNat_lo_8_2_6 : T8 (Nfa4Op) := T8.mk (.mat m4_2 m4_8 m4_12 m4_1) (.mat m4_13 m4_10 m4_9 m4_3) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_2_7 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_8 m4_4) (.full) (.zero) (.id) (.id) (.id) (.id) (.id)
private def dblH7Nfa4OpNat_lo_64_2 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_lo_8_2_0 dblH7Nfa4OpNat_lo_8_2_1 dblH7Nfa4OpNat_lo_8_2_2 dblH7Nfa4OpNat_lo_8_2_3 dblH7Nfa4OpNat_lo_8_2_4 dblH7Nfa4OpNat_lo_8_2_5 dblH7Nfa4OpNat_lo_8_2_6 dblH7Nfa4OpNat_lo_8_2_7
private def dblH7Nfa4OpNat_lo_8_3_0 : T8 (Nfa4Op) := T8.mk (.mat m4_11 m4_13 m4_0 m4_0) (.full) (.zero) (.mat m4_8 m4_9 m4_0 m4_1) (.mat m4_0 m4_0 m4_0 m4_4) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_3_1 : T8 (Nfa4Op) := T8.mk (.mat m4_2 m4_2 m4_4 m4_4) (.mat m4_2 m4_0 m4_0 m4_7) (.mat m4_0 m4_0 m4_0 m4_4) (.full) (.zero) (.mat m4_0 m4_3 m4_13 m4_15) (.mat m4_0 m4_0 m4_4 m4_0) (.full)
private def dblH7Nfa4OpNat_lo_8_3_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.id) (.mat m4_0 m4_13 m4_0 m4_0) (.id)
private def dblH7Nfa4OpNat_lo_8_3_3 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_6 m4_0 m4_3) (.mat m4_10 m4_6 m4_4 m4_0) (.mat m4_0 m4_1 m4_8 m4_0) (.id) (.id) (.id) (.id) (.mat m4_0 m4_0 m4_2 m4_0)
private def dblH7Nfa4OpNat_lo_8_3_4 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_0 m4_12) (.full) (.zero) (.full) (.zero) (.mat m4_2 m4_8 m4_8 m4_0) (.mat m4_0 m4_0 m4_14 m4_8) (.mat m4_6 m4_4 m4_10 m4_4)
private def dblH7Nfa4OpNat_lo_8_3_5 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_0 m4_4) (.mat m4_5 m4_8 m4_0 m4_0) (.mat m4_0 m4_0 m4_4 m4_0) (.id) (.mat m4_4 m4_4 m4_0 m4_4) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_lo_8_3_6 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.id) (.mat m4_0 m4_2 m4_0 m4_0) (.mat m4_1 m4_3 m4_12 m4_12)
private def dblH7Nfa4OpNat_lo_8_3_7 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_9 m4_0 m4_0) (.mat m4_2 m4_1 m4_0 m4_2) (.id) (.id) (.id) (.mat m4_1 m4_1 m4_8 m4_0) (.mat m4_0 m4_0 m4_0 m4_2) (.full)
private def dblH7Nfa4OpNat_lo_64_3 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_lo_8_3_0 dblH7Nfa4OpNat_lo_8_3_1 dblH7Nfa4OpNat_lo_8_3_2 dblH7Nfa4OpNat_lo_8_3_3 dblH7Nfa4OpNat_lo_8_3_4 dblH7Nfa4OpNat_lo_8_3_5 dblH7Nfa4OpNat_lo_8_3_6 dblH7Nfa4OpNat_lo_8_3_7
private def dblH7Nfa4OpNat_lo_8_4_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.mat m4_12 m4_6 m4_2 m4_4)
private def dblH7Nfa4OpNat_lo_8_4_1 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_2 m4_0 m4_4) (.full) (.zero) (.full) (.zero) (.id) (.mat m4_0 m4_8 m4_12 m4_0) (.id)
private def dblH7Nfa4OpNat_lo_8_4_2 : T8 (Nfa4Op) := T8.mk (.mat m4_6 m4_0 m4_8 m4_0) (.mat m4_9 m4_7 m4_5 m4_2) (.mat m4_0 m4_3 m4_0 m4_0) (.full) (.zero) (.mat m4_0 m4_12 m4_14 m4_0) (.mat m4_4 m4_2 m4_0 m4_1) (.mat m4_5 m4_4 m4_4 m4_6)
private def dblH7Nfa4OpNat_lo_8_4_3 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_4 m4_8 m4_0) (.id) (.mat m4_0 m4_4 m4_8 m4_8) (.mat m4_2 m4_0 m4_0 m4_0) (.id) (.mat m4_1 m4_10 m4_4 m4_9) (.mat m4_0 m4_5 m4_9 m4_0) (.id)
private def dblH7Nfa4OpNat_lo_8_4_4 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_1 m4_0 m4_2 m4_0) (.mat m4_0 m4_2 m4_0 m4_2) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_4_5 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_5 m4_0 m4_4 m4_4) (.mat m4_0 m4_0 m4_2 m4_0) (.mat m4_12 m4_4 m4_8 m4_8) (.id) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_4_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.mat m4_0 m4_6 m4_2 m4_0) (.mat m4_0 m4_4 m4_1 m4_0) (.mat m4_2 m4_1 m4_0 m4_0)
private def dblH7Nfa4OpNat_lo_8_4_7 : T8 (Nfa4Op) := T8.mk (.mat m4_10 m4_0 m4_0 m4_1) (.full) (.zero) (.id) (.mat m4_0 m4_0 m4_9 m4_0) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_64_4 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_lo_8_4_0 dblH7Nfa4OpNat_lo_8_4_1 dblH7Nfa4OpNat_lo_8_4_2 dblH7Nfa4OpNat_lo_8_4_3 dblH7Nfa4OpNat_lo_8_4_4 dblH7Nfa4OpNat_lo_8_4_5 dblH7Nfa4OpNat_lo_8_4_6 dblH7Nfa4OpNat_lo_8_4_7
private def dblH7Nfa4OpNat_lo_8_5_0 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_4 m4_4 m4_0 m4_4) (.mat m4_0 m4_0 m4_4 m4_0) (.full) (.zero) (.mat m4_9 m4_2 m4_5 m4_4) (.mat m4_0 m4_6 m4_14 m4_0) (.mat m4_4 m4_0 m4_0 m4_1)
private def dblH7Nfa4OpNat_lo_8_5_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_1 m4_8 m4_2 m4_0) (.mat m4_0 m4_0 m4_0 m4_1) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_5_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_10 m4_3 m4_0 m4_8)
private def dblH7Nfa4OpNat_lo_8_5_3 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_4 m4_0) (.full) (.mat m4_8 m4_4 m4_11 m4_0) (.mat m4_8 m4_8 m4_8 m4_8) (.id) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_5_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_5_5 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.mat m4_12 m4_0 m4_0 m4_0) (.mat m4_3 m4_0 m4_2 m4_3) (.mat m4_0 m4_0 m4_0 m4_1) (.full)
private def dblH7Nfa4OpNat_lo_8_5_6 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_0 m4_4 m4_0 m4_8) (.mat m4_0 m4_12 m4_2 m4_2) (.full) (.zero) (.id) (.id) (.id)
private def dblH7Nfa4OpNat_lo_8_5_7 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_2 m4_0 m4_1) (.full) (.mat m4_8 m4_0 m4_8 m4_1) (.full) (.zero) (.mat m4_0 m4_2 m4_0 m4_0) (.full) (.full)
private def dblH7Nfa4OpNat_lo_64_5 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_lo_8_5_0 dblH7Nfa4OpNat_lo_8_5_1 dblH7Nfa4OpNat_lo_8_5_2 dblH7Nfa4OpNat_lo_8_5_3 dblH7Nfa4OpNat_lo_8_5_4 dblH7Nfa4OpNat_lo_8_5_5 dblH7Nfa4OpNat_lo_8_5_6 dblH7Nfa4OpNat_lo_8_5_7
private def dblH7Nfa4OpNat_lo_8_6_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_5 m4_9 m4_4 m4_0) (.mat m4_0 m4_0 m4_15 m4_0) (.id) (.mat m4_4 m4_0 m4_0 m4_12) (.mat m4_1 m4_4 m4_4 m4_4)
private def dblH7Nfa4OpNat_lo_8_6_1 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_4 m4_8 m4_4 m4_4) (.mat m4_0 m4_7 m4_3 m4_0) (.full) (.zero) (.id) (.id) (.mat m4_0 m4_8 m4_8 m4_0)
private def dblH7Nfa4OpNat_lo_8_6_2 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_0 m4_2) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_6_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.full) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_6_4 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_0 m4_8 m4_0 m4_8) (.mat m4_0 m4_0 m4_7 m4_0) (.id) (.id) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_6_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_6_6 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_6_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_64_6 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_lo_8_6_0 dblH7Nfa4OpNat_lo_8_6_1 dblH7Nfa4OpNat_lo_8_6_2 dblH7Nfa4OpNat_lo_8_6_3 dblH7Nfa4OpNat_lo_8_6_4 dblH7Nfa4OpNat_lo_8_6_5 dblH7Nfa4OpNat_lo_8_6_6 dblH7Nfa4OpNat_lo_8_6_7
private def dblH7Nfa4OpNat_lo_8_7_0 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_7_1 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_4 m4_9 m4_4 m4_7) (.mat m4_0 m4_4 m4_2 m4_0) (.full) (.zero) (.full) (.zero) (.mat m4_5 m4_1 m4_5 m4_5)
private def dblH7Nfa4OpNat_lo_8_7_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.mat m4_0 m4_8 m4_8 m4_0) (.mat m4_0 m4_0 m4_0 m4_4) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_7_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_7_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_7_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_8 m4_0 m4_0 m4_2)
private def dblH7Nfa4OpNat_lo_8_7_6 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_0 m4_1) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_8_7_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_lo_64_7 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_lo_8_7_0 dblH7Nfa4OpNat_lo_8_7_1 dblH7Nfa4OpNat_lo_8_7_2 dblH7Nfa4OpNat_lo_8_7_3 dblH7Nfa4OpNat_lo_8_7_4 dblH7Nfa4OpNat_lo_8_7_5 dblH7Nfa4OpNat_lo_8_7_6 dblH7Nfa4OpNat_lo_8_7_7
private def dblH7Nfa4OpNat_lo_512 : T512 (Nfa4Op) := T512.mk dblH7Nfa4OpNat_lo_64_0 dblH7Nfa4OpNat_lo_64_1 dblH7Nfa4OpNat_lo_64_2 dblH7Nfa4OpNat_lo_64_3 dblH7Nfa4OpNat_lo_64_4 dblH7Nfa4OpNat_lo_64_5 dblH7Nfa4OpNat_lo_64_6 dblH7Nfa4OpNat_lo_64_7
private def dblH7Nfa4OpNat_hi_8_0_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_0_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_1 m4_0 m4_1 m4_0)
private def dblH7Nfa4OpNat_hi_8_0_2 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_1 m4_2 m4_0) (.full) (.zero) (.full) (.zero) (.mat m4_9 m4_2 m4_0 m4_0) (.mat m4_2 m4_9 m4_0 m4_0) (.full)
private def dblH7Nfa4OpNat_hi_8_0_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_0_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_0_5 : T8 (Nfa4Op) := T8.mk (.mat m4_4 m4_0 m4_0 m4_0) (.full) (.mat m4_1 m4_0 m4_0 m4_0) (.full) (.zero) (.zero) (.full) (.full)
private def dblH7Nfa4OpNat_hi_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_4 m4_4 m4_0 m4_9) (.mat m4_0 m4_2 m4_2 m4_0) (.full) (.mat m4_8 m4_0 m4_4 m4_12) (.mat m4_0 m4_0 m4_0 m4_4)
private def dblH7Nfa4OpNat_hi_8_0_7 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.id) (.id) (.mat m4_0 m4_8 m4_0 m4_8)
private def dblH7Nfa4OpNat_hi_64_0 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_hi_8_0_0 dblH7Nfa4OpNat_hi_8_0_1 dblH7Nfa4OpNat_hi_8_0_2 dblH7Nfa4OpNat_hi_8_0_3 dblH7Nfa4OpNat_hi_8_0_4 dblH7Nfa4OpNat_hi_8_0_5 dblH7Nfa4OpNat_hi_8_0_6 dblH7Nfa4OpNat_hi_8_0_7
private def dblH7Nfa4OpNat_hi_8_1_0 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_0 m4_4) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dblH7Nfa4OpNat_hi_8_1_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_1_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_1 m4_0 m4_0 m4_8) (.mat m4_1 m4_0 m4_4 m4_0) (.zero) (.full) (.full)
private def dblH7Nfa4OpNat_hi_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_1_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_1_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_1_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.mat m4_0 m4_0 m4_0 m4_8) (.mat m4_8 m4_1 m4_0 m4_4) (.mat m4_0 m4_14 m4_10 m4_0) (.full)
private def dblH7Nfa4OpNat_hi_64_1 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_hi_8_1_0 dblH7Nfa4OpNat_hi_8_1_1 dblH7Nfa4OpNat_hi_8_1_2 dblH7Nfa4OpNat_hi_8_1_3 dblH7Nfa4OpNat_hi_8_1_4 dblH7Nfa4OpNat_hi_8_1_5 dblH7Nfa4OpNat_hi_8_1_6 dblH7Nfa4OpNat_hi_8_1_7
private def dblH7Nfa4OpNat_hi_8_2_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_0 m4_2 m4_8 m4_0) (.mat m4_0 m4_0 m4_0 m4_2) (.full)
private def dblH7Nfa4OpNat_hi_8_2_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.full) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_5 m4_2 m4_0 m4_0) (.mat m4_0 m4_1 m4_0 m4_0) (.full)
private def dblH7Nfa4OpNat_hi_8_2_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_2_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_2_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_2_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_2_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_64_2 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_hi_8_2_0 dblH7Nfa4OpNat_hi_8_2_1 dblH7Nfa4OpNat_hi_8_2_2 dblH7Nfa4OpNat_hi_8_2_3 dblH7Nfa4OpNat_hi_8_2_4 dblH7Nfa4OpNat_hi_8_2_5 dblH7Nfa4OpNat_hi_8_2_6 dblH7Nfa4OpNat_hi_8_2_7
private def dblH7Nfa4OpNat_hi_8_3_0 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_3_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_3_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_3_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_3_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_3_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.zero) (.full) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_3_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_3_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.zero) (.full) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_64_3 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_hi_8_3_0 dblH7Nfa4OpNat_hi_8_3_1 dblH7Nfa4OpNat_hi_8_3_2 dblH7Nfa4OpNat_hi_8_3_3 dblH7Nfa4OpNat_hi_8_3_4 dblH7Nfa4OpNat_hi_8_3_5 dblH7Nfa4OpNat_hi_8_3_6 dblH7Nfa4OpNat_hi_8_3_7
private def dblH7Nfa4OpNat_hi_8_4_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_4_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_4_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_4_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_8_4_4 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_8_4_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_4_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dblH7Nfa4OpNat_hi_8_4_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_64_4 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_hi_8_4_0 dblH7Nfa4OpNat_hi_8_4_1 dblH7Nfa4OpNat_hi_8_4_2 dblH7Nfa4OpNat_hi_8_4_3 dblH7Nfa4OpNat_hi_8_4_4 dblH7Nfa4OpNat_hi_8_4_5 dblH7Nfa4OpNat_hi_8_4_6 dblH7Nfa4OpNat_hi_8_4_7
private def dblH7Nfa4OpNat_hi_8_5_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dblH7Nfa4OpNat_hi_8_5_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.id) (.id) (.id)
private def dblH7Nfa4OpNat_hi_8_5_2 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_8_5_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dblH7Nfa4OpNat_hi_8_5_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_8_5_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def dblH7Nfa4OpNat_hi_8_5_6 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_8_5_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dblH7Nfa4OpNat_hi_64_5 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_hi_8_5_0 dblH7Nfa4OpNat_hi_8_5_1 dblH7Nfa4OpNat_hi_8_5_2 dblH7Nfa4OpNat_hi_8_5_3 dblH7Nfa4OpNat_hi_8_5_4 dblH7Nfa4OpNat_hi_8_5_5 dblH7Nfa4OpNat_hi_8_5_6 dblH7Nfa4OpNat_hi_8_5_7
private def dblH7Nfa4OpNat_hi_8_6_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_6_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def dblH7Nfa4OpNat_hi_8_6_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_6_3 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_8_6_4 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_8_6_5 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_8_6_6 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblH7Nfa4OpNat_hi_8_6_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_64_6 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_hi_8_6_0 dblH7Nfa4OpNat_hi_8_6_1 dblH7Nfa4OpNat_hi_8_6_2 dblH7Nfa4OpNat_hi_8_6_3 dblH7Nfa4OpNat_hi_8_6_4 dblH7Nfa4OpNat_hi_8_6_5 dblH7Nfa4OpNat_hi_8_6_6 dblH7Nfa4OpNat_hi_8_6_7
private def dblH7Nfa4OpNat_hi_8_7_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblH7Nfa4OpNat_hi_8_7_1 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def dblH7Nfa4OpNat_hi_64_7 : T64 (Nfa4Op) := T64.mk dblH7Nfa4OpNat_hi_8_7_0 dblH7Nfa4OpNat_hi_8_7_1 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8 dblH7Nfa4OpNat_d8
private def dblH7Nfa4OpNat_hi_512 : T512 (Nfa4Op) := T512.mk dblH7Nfa4OpNat_hi_64_0 dblH7Nfa4OpNat_hi_64_1 dblH7Nfa4OpNat_hi_64_2 dblH7Nfa4OpNat_hi_64_3 dblH7Nfa4OpNat_hi_64_4 dblH7Nfa4OpNat_hi_64_5 dblH7Nfa4OpNat_hi_64_6 dblH7Nfa4OpNat_hi_64_7
private def dblH7Nfa4OpNat_t1024 : T1024 (Nfa4Op) := T1024.mk dblH7Nfa4OpNat_lo_512 dblH7Nfa4OpNat_hi_512
def dblH7Nfa4OpNat (k : Nat) : Nfa4Op := getT1024 dblH7Nfa4OpNat_t1024 (.id) k

def dblH7Nfa4Op (l : SignedLetter) : Nfa4Op := dblH7Nfa4OpNat (encLetter l)
def dblH7NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_15 dblH7Nfa4Op

def dblH7Chunk_0 : List Nat := [
  204496793202505335671006820707990247329209054711770350640445615039958445897446837997753667647851524017049386417418320935069749992433042880224305025498076489763512719530375790502547118231907787583036052069734684884311344018225392238974680239053287149938728065451685147303767139558242841951561149776673677456656479497264083794336726633977373202396960414146780985375957798154029177660870182539583487314656004997387709117651942810265897993205356417716102089352679052154467103648446441612611639577181772395585381104228203552235745933977708212880874603692445935698770364493296664433986585172675,
  54444703518000510248711077209983189875507213244876241247894647160090173670677175707490173115712698370789811387829198706877804362357570330579629293445723864306644133598965664367052211287788836733941438383240087424646204144618295424915051597014064686363411909903964719925152554402140892624234927455387952659934602654295929586688386670,
  40959642507266510510329797629445898518707975377550738141208258313665697086346433991728092191344025027363007895394669835686426529288716579662076575641316442964816240788554699188000505603814194309952037211103491519647949794068099696084665834945837375804088607445623838781322335823849051515622788706,
  112535192028139588408626603751722800197576978700559985066297639716725063064019672556140882352711699379510372029022561883785036113946962392551368921660800883399223823672340944713852203747162958712317724987055722043576056387878722354534123836711918311283880985337132179130231387,
  30814610162555020518119436819433613232685206753619875206301602371387830293090547287995997629464653254806892417916584699943097991345065646838806419342698521584844005300493296305036995350645940386578389295318550857218676362605247253118024661892668516090019307094,
  13371849761735308652585433924020138111964421245424824023773984121628327610364330679236283245717711991583360262235751995299490106601569485587449154240300476859003002827322115779143633963123780872069920144599674548898643759017333213823015858768,
  11598230849458556983717832636988236140528025113062029360042791136792994816016600112856592179985435755760890019821605797790940877497759878941340654434912920105471718971235297195574299698732835702669547153493114346606205863498,
  10801694511923399348067506392081883077305762145734093925206418444949357319337025770199808045839764260954357633536868163216587547071301181866774853094843921156459070339123078392192380501603866077950846663844098430535,
  62199864751035784487529274967132459668014622579970000727577406688200996761891775897971104386116262303942602252975634230855372632694797224015406030429602055559836419991911955598088136847522526551606850,
  8934952037955216914116340859796753779532745007633648882255939302784080437215763144877752759453059005046650070399935342809011472168521627544342297285392290966464544968080239536558507428526655,
  16632510457709461260186657250088425543644108069626624193630421260484761799344298781208888697230537766316508881361805603898626964501486521958320465177781874213333334640868437835910716,
  15127180138469576656439458668991235800390516313559703392142709902538358329873914882760862169062714553200610205690305304305205331572763962423767147931449781632425046064696,
  14426403177709175695310002103956639691841833871728040418507007080776949742184017646550738000372231329996672160224607506978942780932150759422080628212071875117846070,
  228119434891067537111990553832874617799489269760315003739294894741504939547362962069751189024339639690691086948697041716156177521949668577647122081220920883,
  40587305536883773790680409522605602269870039582936615118271884328192233962236767837911016531725270965517648295465061256794106560609833383401369136,
  5830328245462169872617004464719253195855250114144848995646728455374568674832688722287738777485055945588346235400788109595801036809735725,
  317552390682775989972026890097851279884858249962821153375101421810456269190715072209495858590959732080015800977329916620047913,
  29581568478624429439830919150148626076077742650473241476442727498394112261682612830422209490338204865061344895829542,
  8977572737946872322857753490272527464966554540473211105528128340121167917423074678784838931507513934370,
  183681643717795930038678771534395174028929865460635052478019644930000152534982623979658659507743,
  3895774002517276390371274083195314247198897644510664010766087128165306660182382621212,
  3222508725770401063597072383306736679063468836334761909694996,
  5586757230635306630853568913744352219500046,
  77950426461347263193778109285412363,
  3635647482422666581782024,
  49517804707332,
]
def dblH7Chunk_1 : List Nat := [
  300298052172976244675109931704209872391024546298998805829374156311858856046716278975016687796792937329315947465215317396046862429676031057120692474076772046183075259639348710672370885395734392945823915998152088007570211760459343809763961170633460410544688977602699250633745293358303278646289973565034157242514985772403575229039045215625159243868176813727538410244011035387822510168667427382286540820959910184642342197199885162019882880658133677009872808032847457473169376530982944244458786675129745728388081708261184111527774983663217465384439300790,
  53168655779297373439324980159061935029214619154303044267047552902263131414811284317006836702743603227198606844344818699583603785859580164872610768886017009812880815822635047740325982976601699125930792551873548699408223486517069197038269252136392306200510368748622904698759070396881824184576906585642566245318835462683081251189357,
  40959642507266510634416158076686212299920154672050534466859711722786375619474242475327229916241364846219581202421585997558068580574821683728068904550300799163304470456872397914377214832143476652349078553248268925117375547775800989372716405454515948152760755139838336942967718158192054512260235874,
  135379609462045445626979281541526612998181210149031033984036926889014215978340969972881770920071617331753571464104239918609017988520639849770190247806048705023967084812852920484693463039043603186582204181706654157386749136890284904069250323692049669451827571201728186420826,
  15416693146676580293078404536422024516773175513112700390037186230503180649615933802794517725768098155198710328337385266026807033835042459549107911598452677775585237240743009075030205682531148081493798700905455172610422990253589359492040441250698297298070275670,
  13371849761735308421281504006000068015819829278031596970687771603061729069827797301573109920459788930036620087321725738019940566471722858312206178631450562153837252317586174743875236881057758451398655372777138119925098652880215707809740763728,
  11598230849458557094045794413465878380508189278695272609050232988684318421734414838883173338730252128110349228682357228597423740531948697758938031832587708354435375063820111105161429404025628571464535857219066579642176505418,
  21084211865017701158614787637651717521356172442332453543316402105442890263288334614592976016313681926583065902469036241003425975755978604938260402327879857320809709944312218520173044277267547237769276748597300806,
  19175979963091156186672222329102918296459715055922822347072832278403330840785397833529349196885857232695775259496550163351872886550707051868068768697076883738259632671332020682682803321909038820424258,
  8725539099565641517691739120895267362824946296517233616709465312683539829723244118316674342637338037893449136171072077265844785338464078420503396436872668460311990255834561596088276496958,
  356832615323451666871727298359303514105295511492268833958165791955565661368966323259293450970135640244564150932380475080373720682803198394563662090445621835642460030579681286686267,
  7568198758285024510678389951789653215583559503031084375563059627587603518568969929505481296129391902027730860780970363485040058961403155225593667858399489926412459060792,
  46793977367521851580819187630150903214685198437964756309921823667624250249359414940419376824005631957515156733715694368786477304895666357777327690022951729259087414,
  6721910997448816244881636703735053569530840440180445090875898922847372754094354721222272755167069206835674078864042842106439730586118994604782165439352371,
  6113542270313740289233725701233936192097556434923387273202018808564097581983272384502814752223104202598382663551370593221923596789156570391087,
  5693679927209150315480051283942476093859929996471281417833658688295723481088199079504995376079440305566771573899934796572032990458412,
  383614070519000854214809706861409540191693735901951443589015062384190414278554466541525046056050070234946962481388212369491497,
  290816023852775579997858370052005844769328739910129141109200705878677171331030387224107794695364924160900156519104038,
  8977572737946872394736591528758157159826530112532080369736895896937536446617584281278781702985121546786,
  8165054839943761514895620200595087952324842262626568350446801877014175841055120890120913438,
  3895774002517276390369770143146519851297449664639482263329544870921604962362744374812,
  3222508725770401063595828208281086464472690622583935760074260,
  2795080769067010785161833881570379730781710,
  81848457013649659467056585857056267,
  3652191922919865617221128,
  97939294356996,
]
def dblH7Chunk_2 : List Nat := [
  9336437890416689958857240584858855529176289632672307219208217944064350561535955511694587315534310735779932838836546965585511415783671301558756807431413260597396696034666624265558330074236557949704965693201589242439066431231197752297826002861067562177888997944152099033901517311099097520402508122917081405879673207978688673630406260310240720800356997551229122787034521236743176558297522654981039752729490915585123169651827583470803359744696548989075959380690360225928676476886310310168264482091480057510,
  172459679973610442684915727723311723904519577756552304158656952442605678358855865167533143817988251363610718069068270873264178967016187583830200160299113769624512677522714171464675416130501097513729197006599720343967942739159855374648646931417495148628864350776314179849251566948070848796144493344666914963426440227460923861714541,
  20012011848621053521783001023760331453322196833581357631725907141781586816556515195726998109904213009565427312923856537767850178818101585928591267131600552431312581840108896775371675380237728126795581897750457628245621426591297292266481460648724958470447461511597983787417755790012276874833505,
  33881022179113742470396749235495812403552577225063610057537413544194364029535462329152555028149034316116781922434882514448113606830269314465296454924210116979162149620918555939653295887754554852923223007007246006570115177636013541012458945491896694900246341761239627075162,
  30814610162555020511451422386553762139831887032340631011476125567212677961953527202415896862531225362301821340391344463895382174307870226466511835720723122319345475228698544393327274670188853523321495319053009842410675000189747968206280438617723924279750299222,
  26727413826028844864134861486779589989667879351823695242716995460439367464633144469021408304305924620449700911720728903499438424892662644772157797257531444947004231662667237024190909836470783632588136584053144021531807840132573926413787205200,
  23182336108079665396978522830932117860214221050661519972398090277292385004559765568542914918231267401214010470661687443889840262504032264029647281970516749435206643383076221404070766287729973988853829555670422805935571354186,
  21084211865017701163177228255273910559406776205368394540857002918313448437951905390394944307397353741812042037936737484414313993115489034191987849811694205870621966028425040040439480184551852797485560333217055302,
  311170004505121552489509954324277966106051167939144668300386875787281068836912636612047826661701327989465228282636472807808844183794827763310726522535471918708240404690925795111781465641128480105912898,
  8725539338851049580522592548313134365441954804541435856615790972175237977806567143139255048721522131767423705289231232724174626201565718178656719236298763069298907734660428032865306936894,
  450109968360781842798437109688994525999660651574881344446702061172737236736359206414501037489253685465975337551554751587672405343086560456651598771832269502687991923173891397136955,
  7568198758285024569599420894094241182522552529203895360520955409534641143137460396975085134994526002094611332232594743867305078552215981084744040815778636817151458029112,
  7217596975166351301420039258690150812747106170112354750690989742711578220084031913596716193282678054899797801944311644586119660129199515040801393020355314951664182,
  228119434891067537111990553832874617799489269760315003739294894741504939547362962069751189024339639690691086948697041716156177521949668577647122081228271155,
  6113542270313740201974226739135886517818901130848752540972852728355318032594791271700099279252034264201641668683658098777171575004860183720495,
  5693679927209150315480051283942476093859929996471282474847240272640990348820190099717942088160440605281068894958303040216964723115564,
  317552390682775989972026890097851279884858249962821153375101421810456269190715072209495858590959732080015800977329916627398185,
  4938480252644557095579007260801687295503478150090095849379744915855444920978844376282161812173207970890762941378086,
  4491521501416914883446264420725603889821734119188381579813776796894745360702715302194607964877701000738,
  4085015120463555608309949093060609833586863557883920757214745888943169065488919052649771550,
  168988041758905660685654957948798865876891522246784974131904752388788116112357197339,
  19302874096397230510352161782654439125428503311970125289096724,
  5586757311184420491721289131867606671691278,
  3812252672068767321154482352650,
  6057045511582193363729928,
  411559133121028,
]
def dblH7Chunk_3 : List Nat := [
  95738780134654951829402278901755626867229999371384250629331553149059965443091460800869964722119716992468353730206197619673902644665162723909994348657128186117836455716370020041370755686489429871401860053858826711339758779430105818063554396025214021429016089129041888907860570871452819942423203359859743207777392858838169680633046587531439331211867394565836265641442446554259402421938040922720065952118663283214097797223030270434353108231546807809632312832958799476317316405913518880953386659,
  51922515409470090844859330702744460290840127736910685992091626813552676996753221162687953644776872808276963057161625152679660077920951250102142691195880327591973565020554123484202866755824378278627276738534192428562427226292424882062615195543545772163722677565845438030816192753958050762277709695326458915442212969282744094316,
  20012011848621053616994355014736792576086309046634185344672535498319869869065681607524705609559271289363170773278204989276853203723934811240386106558478793978616027233982295494188827206905247615746372502533364359972939716491378123362645473679454865561584286589253761583320378728325771709860449,
  33881022179113742565707021476590253705303279037918593158731100158967782841131604891195498981544503415314953780151166503625145347736237923241180078252936249094745162120459125387041668548289867057301343863706397887913888616421976253688323936780778951289664372879373797179994,
  30814610162555020518119436819433613226975053572684600057085709186311643567740796522037805952243648746048846480806988851800401943384973715849535667864332304918767381595984665240450685580980211095376248199476360905186517843496476882655134021493445290625304688214,
  13371850128439129503148326155519767886515887139507437715858939577152913141589978058093309604362120049076048756229282209920486177993422267559633047952324075126101154160633418052490754706973544416636000817639453116422220687625977462540061389392,
  98340640895807227653009519724345591331186774046098409617109637140127839794747746650475003882176424724046601369029360974060675921571006401473631933454352092779637399585511435338736687861814427276300450320468785484654701292106,
  21084211865017701158614787637651717521356172442332453543316402105442890263288334614592976016313681926583065902469036241003425975755978605749207753507969036417109264029523822224688992227822624828671425036951765574,
  19175978982291509199617201045522704154205869092340848095151524926625725368729340165912595708790542563822842478174640055843543428414685518645644836858963605132518045870638323018115925275995370467364418,
  17440451285703155986204122902799271397385906976547797202517742593739185531777004170487746728052707942880589370749142686430475124272555545843634054281346467571101110741974992544807571689022,
  52685334758888708533200016413474741495329455564180548914003569621661864664227697600246418520451119402128950798214122586045871966391072478119518808308916347524813078094156106960443,
  49067041612126593043282643345626761666805907678027217196303950270322956422912652327823758033021152978905272562598116961793333719991506944817742749243152150207185494738488,
  399777960389952584917272124521931543128215348636872534312926729047832129936387707415780068388902966228548885353748289250994578963271095923072450137276474094192108086,
  13120737255766631001561110773724649054058167049996009535340824259744249056864527688718809186190306452850699151721157695187790818132136147346421027838514,
  6113542270313740236349248073597455639095899651164902530667239933113085850959460920121768593122752131072039488489671314897498338416206448145967,
  11380425469850941609723385518019113229827550278939757628205690432406412306191255353999742075976232632647817503129715775947925483425324,
  235534953803999106195709586085662350723778823504472961322963360322474948015543052556165349474712955104597110589126890708010537,
  9870945756895372052548172690927734315287329493869267870648044603489855395465126163537183126097886916670695744212518,
  8977572737946872334513855772927700323087965253220112941190854996128041326872804659798924752453054250530,
  4085015120463555608308372097620005199594074579549009753753040842571216253382040789037625886,
  168988041758905660685654957948798865876891522246784974131904752388788116112364547611,
  6441092645084044874620648722707616223478684989422849743654420,
  2795080769067010785160754857503403894900238,
  3820926714824502285482999165450,
  6073589953205292304961032,
  420363824475652,
]
def dblH7Chunk_4 : List Nat := [
  811762855837989161237469072602252282842554344668502784341761738063350684278513146384775593128384364903247389051723658267153111145297223530417189920177125161243259446288861475444782586506874845662178202489577931340069133376054905070842758802700571858447146529809140804164529994629723690146194463182607774689946936128311673171564740186854764998267709734051633443148789536020554210405457755771990006922401168415588509472382579279105569414510953679582435541328005508000446692591245953996928583331,
  51922515409470091260576383029473389980297867339304425361379616498796162964925194137691280108314255980889138760780575575439217185613910087541499364833023884796090871177200825288867710614514697140265787533999954899702843501797138919943134315973217657242556485471764465315888135347307560227126748258970989642428871943994280513132,
  679141535921185933288731686097698603496295575556906997056160926413024067366868167912009620295163216275812303342038589383911818311184818194773546571576813349857206211121837780909031682404127951490180675795162271310028540425835914260983568279023402921412622392206876761893314762213164473395447393,
  33881022179113742301770546982641770137491236699342520572136584906533035090102519464374328896454676715027741204282519489424518686522474780053647050787868798424380510719669796378360181895344839309877481245485755012643445514605385803317294487929042162206422308579434598880858,
  1115302246551502244757972718546637174230927532470367007546046767548326960904188902896459555522579036210329877602195668468975008983377122724263643977339605804164978076248138364618753937624487646754123196369731168539887072562747174050504783591032649969131034851926,
  26727413826028844864134861486779589989667879351823695242716995460439367464633144469021408304305924620449700911720726230190525539380687623280355748896855700494037152836592820993131703071571895845412567512704544000902814890819830226284811652688,
  11598230849458557094045794413465878380508189279465222000895905932322647805253956770920088229436583422497099763837876240596170964466772540765790505295560370340631476382785832279794082867780983874804245929035732373473150895690,
  21084211865017700994366716321586821169677940272011513266088485115885681813936671480600680892880680252945247645354359773975879362448378641477738620567858579029063916899631063199910035355844184573543465246656564806,
  62199864751035784487622552320169789843941332391299691739471771828283656464626502432502912281972690200117500642525090283410844275013908412143778491366870719893384940183123777386743647747825752942326338,
  522533906056751979497219537897341107005441923641443471956537795913864196901319868092812680024692722105754657871551945036858598084283917644699483872708484330142306991448965403091233181264446,
  806708962561490056958834914851255179424393951069041827302395789722553129781566072416671491233203389966735253856122139536443644543440280941870117295233571237836035287866315231987259,
  7568198965832031982237819085720283578627109599431732495060555260453535843702833847831590016777694324405357545384570705788466966905700046981587256638078468073808912724536,
  14088284353231616929582747322499040328329909884892127841843953265378585392491812708564905607199961834773989585871161245093872148145701701216182809259230067611189,
  582999444213107990403517620882853880808587394549862653572700737627304990444187274666048333956872546402234860664069719525574303040174710338219083315277362,
  6113542270313740291877949576394929321821111198518147140995758307433621075285359808798362009369200996417382977994561349779831044598157464550959,
  11380425633932384300297578113403246078028905501259654085507628665944086095496778568248485604375019089003566323710654586088485150527020,
  235534953804000490741919803699161298478720577782094198567418022342921858271857222966978477168408999564491332023652793484063273,
  32017738586307918345716621920651144569581523962947083908162832589790054280614627596714446361677472108730683568959014,
  199505866102008014677373549158151925334037071272102995847254130367762574321299226274848136802332621735458,
  24469299934427890496973179709370177162157805765163907128040494503891743353022493442095198750,
  7426074223682392817057648873079049850194588076402030440718342809317494757119514,
  3222508725770401063595828208281086464472690622583935767424532,
  5586757311184420491720217033217554894556686,
  6351272554319378634370684305930,
  3643919702108316149755400,
  3229103619,
]
def dblH7Chunk_5 : List Nat := [
  4972907222779722567209374802020561314514075469374597429845247547022802148794337192957475385718948299187776698385609922077208445176001586782404898317050352573121046728089826260002699096206400980093012482538905632913167288766643262581524297494510540590326324980183920104115525408277071885689350468319159722316872816441915043491845178039939241624087558992755444276039524956085497745002160548286627456915763427515905516774398235067075406261675172212115340721183317491062426044061,
  25368238831678917266198532367684805511374702427772049077008957728421648581676989201840307667633380726898232753769463489267676638922927910347872449269032005920173268366852939581438984701243317856663303681985102450104113620766100092657773155296118668977516374469821409998519818383700897363407487406717663009446882172442972779,
  156082063034068772702710441705005633465222973687817399476596918147252615740182872056919063022485773384995451578911974298500383351106399181694315598925639815257889258859230638626935614062240979578253208518470332951440260542115690946557796695199300797074124100658819016236614350177680042757728,
  33881022179113742573038580879719840269560545306247248939013850630190762396926137887490003654719071720956140172893029838835022356111683331019566745926980483764175300005304118799437693249206386010460673510121207505958127937788131302801934533892057250764635820594549596214874,
  15416693146676580173054144744230133439468297961049516628474241264892992428486271595058933039186190278112694874882627904006372715398141166145910165770442859101845820447714140155924380061930182149912702950853985480578505668903575801325758431920703851231489033814,
  26727413826028844765813991212433402213808754283249386765241274945629004358161496073809474032358051066069079625495711770335104664140440459837771439037513795885174444965543334219556292856416135944962846377769421311292566097245286021625822580304,
  75195022474065018398658715580556384605772019819995999659785716873432663374615120098004421795208869537767019993806890115901267527753822240723255277537088258283115857759173317008939760414687203462962494595840126729798069257802,
  21084211865017701163177228255273910559406776205368394540857002918313448437951905390394462709811298429821836253103505564277986965520394243457193028341514842181006066500178607072023685032540012852506048855452683846,
  325582937109663582881994312359212844379614760415501818986029158580737868448875398434486822149318962064087520881291046262651804209212694024946643420665378559807614548616254101063042045181988468985664066,
  56570447442059762113361465361126217752428630994467611041809435114812646478410558765182114987904328064214272218107708086405916573961136156435849422792328829931663074802273228416741929911870,
  360956266422681756661742100193995795461320030683307016003198838070174494911324261626142348432437659878193455008979107670121983676422314739891192480746623500496398583024411534689851,
  45333621785310874009990953693397819614794950504893326528221497149799878310745358932377652942800219327094647583542418678170498218118624009056395838494462808123477636154936,
  7048434352767676590642323672575553148597068621805947623740005891386050282576093384535500124217376021694141310435692186919078285769934910559648338573425533181493,
  55658830272410756925040263408932108814038290906373996966189967865764416839868116926198985558995041163720000291876393173780512251815280601252896929741362,
  51836325109387521562204010234151136888226765120750290310187235349569857902702053008786389193492979895062744889293232163209945198171523865642543,
  5693680083350164551404084542960507124464148563746495134851629416037477082381754790817227296231238646081979505458109650831278564443692,
  293710458763528426955016859808619523149072747178865629018570597304485466525982251516456597424664456996050050045134172504207913,
  29581568478624429439830919150148626076077742650473241476442727498394112261682612830422209490338204865061344903179814,
  248782435525884128853460000027667499314434173633398128046331645420662083068967121519034611384326476598818,
  7973686367132579626820929729309409787946249841869605024546332574951659757848721500016157,
  163142072045193424790702227097933962011326749906312596463581994159497547989252634,
  25736903379662701542651865429119096006082929266517829764517396,
  16742574424422436525597553283822810134742542,
  3829600757580237249811515978250,
  3660465296652919698884104,
  3236450819,
]
def dblH7Chunk_6 : List Nat := [
  72025854905064340015034209653849372025326560949436805125848865228004971148022100649344913938224473598999946893743541289280321593282068745257479359565900660479983431282995914636754753900243827647963353775922620305896508004617639849331867236329702820721955309879333036853548210239850774978881581104057048246231443864808205206312155084731304842594177052076957190550290115987631817475886142724251680399477817781663083077840952903697918515267350163353630632599,
  1405130141213047847891772573876743122371931970024846959849403278629369801172708591823427838485018855540135968966539553107807068814089655040681867274102026657502694266384308933935729533748160348871211842641759599042630050451628763821646802856982809761748482883810905534168844365987571963695190033299827039545589100237731923563,
  19542980320918997664393337320908259098447784381497916839047924396740489907440407061267350361695705388512334468947247352362748982275460727380635818209748887441931575713636025624769786052510143239926005246285029619148649771397509103662281998366796258207093562670416878894644544029836101813856,
  16950833376625470190691730461111989201979477856778796261851369383395127411634293023057454948263465037918143218206659329284368062290215647798697086901436891527317081743832418833427769865305178168393484832566387612808801041226988312980328750304515910706904981115356904949338,
  30814610162555020511451422386553762139831887032340631011476125567212677961953527202415896862531225362301821340391344463895382174307870226466511835720723122317134165924594438099589580429093812169183647200070533671734110771233442940995920277301142282298381569622,
  13371850128439129503148324606527707158855717013047932366813865322365970495885200851870995121670806219316908202688622784936219387328809373374171545770787617596253142204204477222507046577512453810045941261503797349730532749729593929864826586704,
  75195022474065018398658715580556384605772019819995999659785716873432663374615120098004421795208869537767019993806890115903483211559377957936862084371944203137972074114118585443987152212378007171432057312512210156232682505802,
  10548529507521886529544457892794415220585678324546527263965102055121240866114398921930090490359591173433565177845737626895816219632337356667159288945348338409862546234101899407547272706577504900604329625393301062,
  9368976525081680040904762850411081791685149107567777003974241242618750749163062661993039462079497041243823247982193440115744030247679234283896333678206006103347974839197266790257769633218506067521,
  8725539338851049580522592741625836474719924378431762358747823970482536029842047471687346059386418176245417076046929129405468026630238718996218252347843292105746929932262347873139055145534,
  68902294534006485539399501586662002210483690653681523892167416280297204920390485637419426574691455173384457440878631818009577108307484889869730914272573937079119595105308624553531,
  7568198758285024504131608582151122205646960473735702424391339906476529686189957213823110545133794096132164179800933580419412041889843452599994280121283772717012248179256,
  7048434352767676645516809908760936169440441326428107321747537152408287993760276955529195382254688071175116423734086327131190410398147982624121048316153359429173,
  6564366028427776550424108196758605697602444632377575150986321995989920958592708427624881645186143961440052940611626978466070279605029519313260226020914,
  366112980057487389261051344859988247619741113669799565410826736740762136320563916025867977216414815383576399956884984457373407577271188880098863,
  48276339759479762578573087448394984834107351601822572117845747014107050283534501687424619862337577990314685636473104509720527751531052,
  34378785030017445670224383980563363023504113122004757037447621945093463990778731118016925855454985908475163107537384311950889,
  39441689665029314703560323420923737102612594119245042317728577596100976595340326934277893344323810657027809256410662,
  29119963606997697157311217409941999930341726766957917672619947268932219219617551563677116317104986916386,
  3989272469177609290280310678020346974064919682987270176988007055604798090731342730504733,
  3628222174645642789275782085834248141600684690252654711351075775670579212825,
  19302874096397230510352161782654439125428503311970125296446996,
  22323205245823857878702833742046633883864590,
  6361183337633312330084215964170,
  6066497171092955643002376,
  3243798019,
]
def dblH7Chunk_7 : List Nat := [
  137294754904135450377097141230377798699293907613570058999982349892433854712202579181355539451242803033463430636839920807089417116522325037685217851053298094958618334970057573737757785254620097701355106770979038300482323386171292042934496936525668648513841919983798749456786214178022751056577980576516382069906933780571093231008909022880486511578662834964225494734883479617970772825440134931506249010231866919658066048509935662527356481857338119991957,
  24773670734061442642772004265317192882201857839621141676766560281661766193043934767422175456673223366111555423602991688737965467698171787449094188739289068281419207391323304157421338537530230930359143470936509943273195155659689184453600098177441889340222273768850167447644186756559745426913227188354862765323101988193898,
  19542980320918997664393337320908259098447784381497916839047924396740489907440407061267350361695705388512334468947247352362748982275460727380635818209748887441931575713636025624769786052512358923731560963498636425925609671579787328971140494708165665904110112698791870746506690490106929743456,
  16950833841477788929860951988527774555566067395415917552794204137602072531247447484563782533975368291946552534275727713784705376047358949266681613060521694273421085393769337898587730976488909731863306981217626377710714281870180642605665950805607188711257870477739274809946,
  99951329016203150608809121336375922159690258602564914250439850302446776741932382805129819378734578482691227466197842562429800017308520705673817163038830794049820432336707816566786185709653943376640210873410524643106097533590426540957570491327508622639645066838,
  443160529874989501115152926176901528154029243264126819113973134473126539077774528967543744655781936233078387493574073149897091168472066187164189613209424684714464388436004410476017517248539029501184325805218802391922409047984330461937665615,
  11326397313924372250333995698992891579403147833062289350222734900916543300874673206227949120600796623064958047821805494766911950901221856736507150986524439962282416416228207701475147325009459502780901114779385024229417545,
  10548529507521886529544457892794415220585678324546527263965102055121240866114398921930090490359591174738260841588596330072890614730521245072794073923967250534068050079054738320666796786826646020244329121420685894,
  9368976268150929449891230088027473744483858269965455400125581427953353515598174954583486812662993390383760471523716108160921310609287664468265079839953636325407127108999732699364086772350967385665,
  17440451285703156050361484312668720902852164263216807090460212603634069588509247438804891674587208368853099616782836672913606667929110731248967840094257806535120214704025860784046525661758,
  7935831581167477861309103422087787410183746489450322330190410812057298947086976212801139555570173243060629915074266779861689364865512274893832105868288919165801522154663064122,
  332326270009811657361432256511695230477764747563999922907134324270827380352622200286510301309490610825886577907020389084892834921997871347599335084353862531375310143709752,
  7048434352767676645516809908760936169440441326428107321747537152408287993760276955529195382254688071175116423734086327131190411682277357553148999617670138229301,
  6564366028427776550424108196758605697602444632377575150986321995989920958882437926267288928630304301838118251542468982760310762914188009122649341964850,
  268451023041190309710134704566701368851327643717991376940132903611761683308389680466962266999966423238298374561943717322855015751981809606329903,
  36913939345034826865714722231064185759599044678426809777094235940125327262496624281707541283467273123970370065313237638444548970513964,
  34378785030017445670175107411168689857084757863667985900856261688048976625618922535823734883671326102734477702909978520459817,
  4822734489466616813122836258573874262953619276149222621852248529113187503966799646991280923126967798181480959525,
  4386251466227455944659767867656888176813751435702746182536620273339031118647173346394627028230406689,
  177196804875386262059121333186119719585727404831444801035336157640607223396272270452208157,
  7252025504506109068088566438876696864501562933670591660059658313931919313433,
  6441092645084044874620648722707616223478684989422849752055316,
  2795080769067010785160754857503403902250510,
  3838276009261791828769207497226,
  6083043918557964286299656,
  3251146243,
]
def dblH7Chunk_8 : List Nat := [
  445333987586762836400390083893915863445664246689789437391244754388780777947718855018431363690917862924688605334620818750460563121097941239530668915491838045998438056836937031479535478943963294810111282496863440597470828253249411560777721212827635806717109750990868338910419503159161848868094314848383000865097731112829167423010700083743965954087684645443508571259731537803765797510395126219133060429129246014675420639852205980123794022665899406755477,
  197857520889997615988490732651081008745011483274600421519470720580730504723216110098805270318051443137142093704225204271943764683725206929000290774205321349425350030527183886949903433116093035791876704676905234360460301712906234907036113233077091561199138621574370466251526283188506443109660645905715019857381231514345066,
  39062159068361769319107863060192523378695679496664867501173458319402031409365561271653390684177563179259588054151125980534534776405447051073761048933913937017694183899063905547451987568907918775011793513686862988823692930548027880660685028779910703767913620012841755639847816323094948089440,
  16950833376625470029447233681408642463047073060549100347605993291798889193094719388285885735759270943695593701827114711022620589415932575572960914367600316787088470143763636407378147044284238248707402640421442594167797730576990558363008744511095908922391236679090149798490,
  30814610162555020424767234758742972556822294086544943691057972995799322757106869506738854140795243598248836466295079671665676580728193930610512360296881841523389489613505914799167884372260363766409456533487419493025685928354075467181767031508917568445879422550,
  13058447032944637485945104648433918054260620619187133469923039302643328283469667785893199510918213363680633238074676636711955379985027397968484885319236460884483603581295210540156721940608130116165310680970884743534253718936544743896520271,
  11326397313924372250333995698992891579403147833062289350222734900916543300874673206227949120600796623064958047821805494766911950901221856736507150986524439962282416416228207701475147325010743632155830142730686540974663241,
  10301298347189342305097242620234035425807402331650127226956510004728487517181718753748258787997217891668463272881548736559495649593899439380311782992523394587854010845888157878060908439773346998396418933856837,
  9368976525081680040904762850411081791685149107567777003810499014809437985076336222710180518871498721445547146036544711872869661496329064575147978524698988727961528664954669086053888582680529677889,
  8725539099565641442212490446891145542716347047911226624703751007625253847642269766251830466818202345971355225762452501642870717154023106717812122992268168637412904760658118746121095349822,
  15861998040875874815535060643361457290566558536436464926020233993855512605984056772147575057595839251090196726520147175881039132786808540647083337301113070989822900186128176698,
  7390819099887719306249434466888907404807180204300678724915957626595482969775971468761484393695193110081152599833266710975988995366027014563665681406715254620343042615,
  7048434352767676590642323672575553148597068622199306311101370584118227433386940424473603986481736094445049603986618054018949995850534095325655470587700364067381,
  393110818997002134202159283187616805617784481799601919078628409655993751402978947902198313039543686610584583333263936834507323330324437544769862634353202,
  6113542437968877716122403129729405773963359327751546815952398617099290347539155776273618193997720389923518786969300191478834869266655955499567,
  340969283187284496855969861950714371744302207296527517410765156839752696753073405498515793323903172634147480090041630396035879456690732,
  383614070519000854214809706861409540191693735901951443589015062384190414278554466541525046056050070234946962481388212376841769,
  214217792567068596504859293496030978279831127569625970248092344558303578364202807492306352116122690526656057050661,
  8767160876901242514173687278249707346765591067597766544131695676005077811042087902272687687594528289,
  25863723258188373283871201921916949056116520792654538559650975071702694007807469486276125,
  23522919271443582405398295570599481949380959783236459184982560019568123347481,
  25736903379662701542651865429119096006082929266517829772918292,
  5586757311184420491720217033217554902957582,
  6368620658720314494506298786314,
  3652191922919865624571400,
  2102786,
]
def dblH7Chunk_9 : List Nat := [
  121942238443871043080341230481635742572714888525028755281941335600760785759465361344860473866509730317541333436627114995530786845242302134536057185072978596066197554207966294268166219746128935002701862128785672596457083553228619309835652248318228741978229459220469992104372159906745717779211095778743160051608919954635386418196430953181013961478373645399327833567487813680614987471804702424111051226492369191086028952772829138983587472,
  24193039928713064136624435546863235946859478423122485660453329103000927881812285147992467174264910057228696670825506632735701228180177990317394539303148457784685771459519475086588298403933825948177128002139214484819363213879425630561500422737012845490780805868307578145601490644111575194104490637098277017492042758761,
  39062159068361769014809825766002747402420766101449635846674881761282642651262587243586327157227887368966500476536372116586073380359929298393175734791334910576046206559260074631343839114622040528928251769209155868643161350266696389962821516976381262649812307390690052320377436169729858355808,
  33881022179113742470396749235495812403552577225063610057537413544194364574904974363746055717690816175829021566154134198554383697339498026903949428517582571764124870978102051430134572270605571665250366000670954856153394058669474676039615403272684475106720833057163400187482,
  30092392736870137218214279674368908339679577180020147472144653874231130822220241408611495420850182305474399573476033345920251125470413032340015816015587057114850788260137837492750695165968248418854130811178746796409456557716645134171361718938423514027044437,
  1407043359153887746965725600991401912012483325495042827501182106153813149855493187071804046683277301116028550809798256892272914451306891911642224046014296353045086141551876217691232951229427457230445875777254592181946440073318479391788893775,
  11326397313924372054411946229030215394731211817527561002457642393942216676618145022798532989184554081546560739429260400985744445955182233884169165569005769195334760061557405318613933797049538770239026665395046544435870281,
  1135926877945980057420263322454293167174343608895784445298536876768372117471458015569475540845624031804504675686692403627718839852351866525838291893367722550291220191756105456504725450611480467176453432001184325,
  18726541974894051952751172896018265775591669035489109467921411061157934930399746255774019246865764222483244607592421929534710379311216326802387535995081645638568502957998005186980521077642181319233,
  8725539338851049580522592040161678373520401406630665998729410595083085806180104820719156897507141084825198651150049738148085720671837037134686104671223733666803820022409635355854876182078,
  15861998040875874815535060643361457287627224302081626673237212832283566690899215314756724043947083095169330820098352578346407198627763841164307200297437576988029253012504041018,
  328287811883168504639466283563023980135745891221760351734871835139546922348325573382435753157124275952688115831931948242972864131965398240145030631382716625826053359159,
  239200564560336033794742606975860335233717260528192065360934883548468283490815665315251422782385962028306097188316949214560180001255895678242066963337367808651829,
  6564366028427776456729934619869338973499875401913202221468825623027615704418422632974544181085164626554368629126794725973372376506671382532969484781106,
  51836325109387521562204010234151136888226765120750290310187235349569857902702053008786389193492979895062744889293232163209945198171523872992815,
  250014497936880504442504331997317605513453151768065408747767008479462641578530595141427840106157980149889713676593934486485101051611692,
  31762967295019099877683349380142890645945402758577861575728423244905583627262863727186449937210586998205116168524960137904681,
  4822734621723200288653236065941101906261944432667005296895800703099850867232019261172404327411529750103623136805,
  4386251466227455940865492598364847548654037225769903886536892749724768211891658476238644458481656353,
  25863723258188373283871201921916949056116520792654538560935104446631721959108986265076253,
  161159555205255184827475507687376846724596384659114281339604554216960340002329,
  19924687638515836895601022803530414179513008304095769106,
  16742574424422436525597553283822810142092814,
  6378533859885887419478179856906,
  6073589953205292313361928,
  4203010,
]
def dblH7Chunk_10 : List Nat := [
  4209108770804419968258204872842659494421154435362003091869012018813116938406424652535122778197464765944385984353863909065056498658694613277600789325001073532979566315296486678755248046017849292349599937228776710465027580819772056680725419439735313762395147649038929068540116263948024959444008222874354707387258827675742229410244732318946764061244324295804388484153046214100531595111192519490727526042858845664478463725607712595598,
  24193038489691276761975622127044674413826530758797604714740603611498010515888022676332749177376619615486560827095706720134787205155485826787367222517123630724500794983570477865029235355103184494592464733881589575680599241428874849397667983798919379984262027681795177123721698532435035203420863103301388131505355590249,
  39062159068361769014809825766002747402420766101449635846674881761279233655048040482543857824168702259085198183676912098237114403182752778083200725924608035720226517222564352918336707800955529588121698638387053493054822521653763200951364501522719351591700095213071038128449805957900515937888,
  33881024557418895062463900797121810249791622224729922362858533368157251283354410043764868147690417515840938672936542846557258531229585382695343428760814191631548126794986601412387424049841352401321928835655995133691985402083411311154003314021685291439343010251630904788570,
  15055364401051347825248188226787239686980759726156471607192714057611643498366905359486961858120248056273333309073344116984226821488965583014011343541667303890446595192475051746372102518033096273213522555827336085126080657119987314776830797416964352784561749,
  101848298329063630382126392131330022634130616567907087131302226496361445599918061831885114844191090919159636141428642384819751220106430623242402859640070949107106069157927959114546938227431573737966499281592472275261604325745751710357070,
  11326397624534590394799234648259169749732589615021943117769687628649257621507735865938585896951727144732015713716297708054963498096688874249432850318992352816993345868734946719425610942323286972999064758689338670374781513,
  10301298629687690113128029310811432527942117180638657197785950112648507873595564659656699223461081820497594750567528059313000475344533798686490250435858164321405320394643128932147201826564225824516383591789125,
  561066509391221517980955109550328164986202389016832235571505741709492289669118343173416088340041928473358127239496143174624298337101919465685407745340591784922418888566364514828075954460142845560385,
  8725539338851049580519223598344840491781708326101990265566606125025635163726900744162777264041769133099021792190011239769797614649315139279563701835839281343238084788611041451898476442174,
  15861998269572027640212119809641692386806096712329702983220690700863579073154337727667855213733101753763216737796494233574984811639844402919744660419361580016086735818832481850,
  7390819302570343732656973875039270382751684613474545772275083003148870687207289586661235099266267503034376548691803309509059465664793796769804941719650865285108928055,
  45697243522970558184334189477065012983453190720722426567064813437622580411268080167809098143869924407406316031378190310069785832557129917355194114223774067531317,
  6564366028427776493639832727573018259681917002362766168060858142826482799877803718428266111285537729117178755770926682818518238927986782792762102122034,
  12219638801893806956949703419683317485224491477836973070753406700899103221171489641170209402274180684384300925487263721028185301726643240159791,
  250014497936880504442504331997317605513453151768065408747767008479462641578530595141427840106157980151173843051522962437786617830411820,
  10598847301613897364861698793268637231239941869699023261482667990020904438905210327085688988374575431798216684745064519218729,
  284000023293726152341658564503911957782547597568485489364453814334645675129303211310995536121793996577562640989733,
  192604163243031585136237631540449954002559162605250860787191927202119839944521770910720630957642101281,
  3989272469177609233340830832751245260698443726545161823043165867710587673694735382030877,
  3628222274144437527628401427666209499628701866268629453451880133637790533145,
  26057662961617176761262097186932397302634167286871638546,
  22323205245823857878702833742046633892265486,
  69781491713043166613958250466826,
  3660465296652919706234376,
]
def dblH7Chunk_11 : List Nat := [
  52916240971280549258346739750988839246873882598035303238739165420370010557462755319926711564525510461590616708052786241515424025598096001721273265611762477470272919842791510610510131600828577893068223993749506824841186291317580012769058767826309443624367829755142254159351707152791542410485169099361653377601178451512675869346221921833284824080427405196990488488088631379568374943106323429375906405112585833922179722,
  23626013502179567766094641658038513990856824323828092952465865216655815473014555548621488339274327574957025630560258819008277618613119558117757141770760807630735153968365039028170796219964454603947083720401004457800190904274656786945759554948580348306963063071373774457258740816655734672524524265382964315690108520,
  39062159068361769327560575558363163280410914108324560610637389872350645266617686333865496270946545814103838249556001485458803911856706217669578893841351290115988991648534683569617833608333057585427409010005515431176691042844587042986685345406553117266197735550202575508379355674189529891424,
  1825364115667733946248675747083600714781293209799534722248399349235711051547111724532626940545892299393756370850644362470162853949399028602856364697534198407005748958330137062660300705269213968690016921303376052982718975263891827483182732230986832046540375161903614925401,
  14702504297901706860593933815221913756817148170074679303899134821886370603873931015123986189570554744272907407064267654464712341321703921160053784520519487008810056896193566317729747164533564281457922811998037862593044310844036940340239775735382364128852,
  12752389680609997318726523733036915111986205904763118812986265261982249380785131854259082950365355598233803299976448486260731349813648932162533636052927130779305106189378950915547318644079283723542246920009431861400078997375012244042318,
  73432639134829119529830048342992669515016562940735776584346046552928240092834417776472379642153433108531320387809640706230842601782336639995856560677214340280772112205653382643062120245379275559422102593118163774914585161,
  10301298347189342314008259660932046113853201488814968031215919975704336783314842697197353994491788256580332853113863603586807240947774653391400462816374268099690445876959907793108527073497458903320653080387141,
  9368976268150929530936456233402240891127327629124459699623263665169063419906974676448970460738284355578537422627633486091469368178877594705463657906165906537884566644057033981595059196540816849473,
  73983275410729353591977765206474925580907823054517975090792411051938863053783737451836433021179413078212232156718894286081710463190124384825485116245132617767867483082599503165104119701054,
  63380351652592236246586166708491466505159347832421361176333089809009925918080729584961544667470131680661269285567746747203165352133388968632271297219679173236042236569326718522,
  14772637066964085810086842683677312390084390706622845722137139559240191351504495127051011701513270307237205037841529057975324611947016365109746643057177768891970738743,
  45697243522970558184462267296041140022506851403068022053971840320455801135779034651651753143427104669534855114853118510724356137208181381987168220098272105871925,
  6564366028427776493639832727573018259683221698026509026764035217221580983766209353213244696451963005182227922228635863178183764985146055172086334239282,
  12219638801893807054786107976734020638274609653312282288652567007762583344434708323600632881033486572527146256564244444332100060441150356312623,
  48276339759479762573645401235187338335214403808309455445603361198187213929134588977870036526507682598202197390750197784390881382501932,
  5178371727387593883716175981014892494972394525493399346864382706056006534501976060922819304564562755249812370379295961640,
  9413667311265379605035200830953436293982286253360533147422143411366605282090258804954609423060090942563290660,
  28437464459958688630184850439387340310287942879827379901203372538445228095418062605327987989836088865,
  3989272469177609292005747264717987094765180968450555295691417181015749515433086909363741,
  161159555205255184827475507687376846724596384659114281339604554216960347352601,
  19924687638515836895658188799812717786012782071864373778,
  2729570988687429195244063446806281388557,
  5081126174613400955168087451146,
  6083043918557964294700552,
]
def dblH7Chunk_12 : List Nat := [
  91739143947132660866988696763528240545311506987286024473750030079761932271000691224260324979327270315857417699652115820014953798657050762144127126754496265452435418078192599848337510572737751838959037289505512930188437846662336905409737562623510453797986625040360573034112749716437186998011057090723407024692701574499796088295816312718759758648709152773453973081961108099165628862157922343465258628,
  3253164023839223401307759941920117714577630225832419551106432571073205979145536516503233235439822664559879464918292899470774181559574695630171990983860603028494542500580059751462474534202197427579653192956415544791718225157343463258325601309122107223523743444240602257425451699008679889123383533499979266580893625960,
  39062159068361769327560575558363163280410914108324560610637389872347236270403139567686175471531527201057506774196415817158341220985023975193313940571565670829431857305849726652747387221684277288416188017963625381918572213307126484626112188664573038683922124607231705179465629020770819640928,
  16553548219360810861972460661947659038412748069721766077122495724922063178893478809617590579572490768503718735544461215220812683356233302961687542231553319203612391694076569844913928240982834481368461402185943049128555393908636130474350237929324478675345447332338328153,
  29387102282099743377162382494500887050468337089863425265766263549053838693574454500597163496924006157689843333472688814375245239717200226894546695327721735463721472910290856926514350748015867596537237120291744918368609919645161263839220428650804212916820,
  12752390030326013091228795696384451258662528213112434148498090280110497352120595167978268835344454226548472358778160819746193968745329301722502706965050790379858022014256862759588162517848125827553824300111260135855806099569089934526030,
  67845286364540654244868139104602500542117295252350194643844629067367515793086051027621295321326052121292626431249712812572099576036516894542836915973124326528579105085221848770902255274771721164298007202014783370855086665,
  10059861667177092181843174944149491860126442184741693044557505635478648925522077740792084996267348132742801562351579904259626035964793684353582006272283728060240759598762138482546016819563690013427251545668,
  18287638647357472491389974376925648804785324793840582999427244457972660208168603925073359513114350651647293885949910766994718610026983967283335521493984847530431299630961720182132393612112039488,
  8725539099565641366758882158075364021905948794572044152632921453484015033082661035585498942027011401754913113509549339374441337290800837608177530518265769748470646433060851949112114808382,
  51450522225477254426875983810761183450095153721940201766841311480095981782404744222411523067853961466199055256479510496224052539662673868310635984936870984952826694225608323642,
  7390819302570343732656973711297042573438920526748106489416139795150550888888409885509482648580261392227609898561367319735057429014988673090765230220739743917230796343,
  625990886620368818324847506262896016304891223887377184596631806626087892643844214497511728975013465309460296965824071906558566793885938757231015430553828595861045,
  6564366028427776553263321963538318754363282940003701408273170701286929052301743561595444472152390967315818264098432165792497784238650943026112134907442,
  36620208044551492991474143826125919675344491414925123838468178628050497273062386919481784353291147073179074537159865465390048774544290219670063,
  48276339759479762573645401235187338335214403808309455445603361198187213929134588977870036526507682598202197390750197784390881390902828,
  33573032255876411787278152547068694568193516070971201456085750345671695957349763746852447308142316800041387960188140532264,
  277343772747779445646150941898351521272019138250474110707474428061177417118460167295894078243939449782776016420,
  4283448697487749905210576077214678597517880405261390512921555421969996303954653169128356439918112,
  3989272578577691023738644626582036327743204178223844739481812284363785106347528737611293,
  21733104146928541752868450939724256054359768488705301983579416095342017212953,
  170223850026078732426328548103549381910886199224913505810,
  17696677579795616082592799859023903544845,
  69781491713122806115825391504906,
  72596991864356457436250632,
]
def dblH7Chunk_13 : List Nat := [
  44821799547522524023293806169350310334418826369241038390275555714321605404860794287614311466459666834702314984621197034558084146096731808610663270541887738186973869726673739048283980701524774389217861097917020610933891363030831673708676524604145714371297722816283461441411935834416327104014402859719080693506308482072034107824600669171929386075822647138990742306303193052567976912646464050150019,
  3264588133024856246171658515439002974209481248947596526546863010398937583575816563482830729390053759886796074467701390466163613859456159151279213250398981500085198866428556879902921140304792951896050284840294255820850652955506874786465873238040468620962657098639749797899454354386602398885583272626226378013861182056,
  19542980856857232252989099731212312335457315990106274653602941981681936543520276158541498088201720475707672079497034548681722379982405159304025842506747891012123160174058853714435343688017187908343149487373554272506292547513277757421696813362354372399838295357373659467780055019167837849184,
  1197546668523507730226520065354504828524921925926551096631914020176644599149640481836603366289043287524641650418278323466776513556227737433822694141115243003605090356510687164230117917592099592891239920390745323297669762047544505115834474453760667621408301056822794520153,
  814362087859956569757895245075465277288456848955044115154124721296938907764017988687237879251288496080535649043855686091544340199939367152166079532419872509940100851348722879294202164486928618608479902776423419664591323911765476278946979279177837737421396,
  82677801561112131123044667640054417020612068960838810758526757894021532675882307628079489695179126398062595842333853327496789990094585771915930370995827560648050391004511916461582148632660799296343909412896586616087122825097875164246606,
  11060935180209560932421126545491848271161100437231712179530874885295693711663683788951801008844494598466031077432232936030434845683483445791710973835835430929274173299980866504640124069208020947511984227858849705494088,
  20107471337335301554848888640664969027818509634630075842349770131195136651860796262374533638204287354192593423875748390031524295875988190860747801627108024258555668458594096731621599783526251792786494445124,
  9149390886866142040909404382839329828599336322110562369225360416571658178545340662417279383309415513266293310897707258063370640611219770559635327569955339729600840528963584424458214778825868864,
  8725539099565641366758882158075364018667723666333252693423199361647417790782755076232753278163379433235983413326001835764903551549231765534588124399486588856311313774660322254144088835646,
  15861998269572027640215164061572732433147013191257863245758129408481119115873461741918865045428202419897916937993952433659426795824081543230789320694090993862315119914026798650,
  47917032824342376018696407065102923054137412913172239159986553815168534877325838430040592895306549855420485238918417282571735749159425060220640023516308116635906765367,
  59763213938404743017913363706147220410151951283652628728647282426687272091936307787782172141064995106087795738679890788956236200918486703861102234624436738197045,
  6564366028427776550424108196758605697602444632377576369640010866085464466408858722391013197194441518290106216701091361966965389720462094466613195584050,
  366112980057487389261051344859988247619741113669799565410826736740762136320563916025867977216414815383576399956884984457373407577271188887449135,
  11113696908137094043257220673592365360147398319700316343606045412904242996215278618334394810262009097779231622579148379364416769579,
  5178371727387593834457008318363826507868877567357251839935314160311060471107137763924452644882489002706794451645216327208,
  4709701649869742940824550161226770824373714675762076403434812264381848117813767862661542760137585928121091620,
  8561680543848869642747741482665729830825772526950943890753609058598708799845788967063171569916448,
  7973686367132579564705133537103633991597599486732060741125963279182158698275517386982941,
  3543185717427385563987050678864984631091168128402619285204136131014177304,
  3001195040901860982093030271750001969528726868286993,
  81736946377133667749037515994662722089485,
  20302836897666436815327718924810,
  76227315714256520818040328,
]
def dblH7Chunk_14 : List Nat := [
  87489265391476307495993116967907177630797634650864071256116194338617669640124122519653476897137096533630978637656437746744733765997071646791009542716424631862376276517579866885537121665159069475953895854305622394487931430079176037040494538352299819733065043871326640601052371951937180939345154097987213543421058942750923503174830645608269256569643656634115737512664830449176866057880853286530,
  23072279443446423303580877425236391462160616644666294779280874162279462901325707170759547311538422595850250990552777029194724247955824294240228820839927804959407903948359100593323758135572051473374691493680876196229571850974991806679304558932493826476473824546628740079427944124666551048149597669023177155416679,
  1733342122334935826798360566851288791134584965129348539230707395631639513955939807508460809633617777938260655383193136424184170336107324973818869190554572059518138752044692352896696009520559356794939412357600682711367431954685392940165211628597857761746861478074878332485175198238268725855,
  16165574432969541857394981115183260779699949286837662184689937231369202323138162900017178300363760516116912827680137905489074886090071584923522990460501288284777726263746650239173758047834799298211388088072210008914606322665046077635915116175385501421602694802441816,
  29387102705799028761216029842166240390697722395930513994182598557573276985535827047588855850218752448522814206693003437229470707121109423373945153095313495367575478542955292639795560042790691315719687179687064655718619793410572670977328897692234614312532,
  559968657222351588140989038765124713508803095479223621444332776908941934328004024940843773764495070023971689230489367431710678184877407079395192088374317373280147165888897143007945642185633914066319989819808228339348160337697128699569742,
  11060935180209560932421126545491848271161100437231712179724187587404971681237574115453933041842801896518066557760781027041099741727961439162468671732516724329702846248418209355812108009824404565158002723230501113442888,
  20107471627242116952941502630597853074010284272961255691086037847796365017219315549248326895740662823647367504986400659239001704746056891441628735842821910177302799345424562498369292790904876495491627486788,
  9149390886866141961790561855658128235466798850643116543992523634704986841641140499462275604492918157257263697315295774932282550642970932431237118910362582888340036004974657371292913801829025344,
  8521034276919571728281655736237182741934932130735985856206581972648201042815485262775103374653611327700340452689142889572836415118060961094618659950558256124237973392754586589721150013,
  7935831798796288767810067319088135898609960478981552650491922638683938866039862562926583068382920877687253275641737521826311760575304461183817975852997015262980300235792713274,
  14772636853974195838473873804679366105477885288324155828080375701913659387744448202260933299824731455583958632054576343486095153820027433193845092190753083921272725047,
  45697243522970558184393737920069241420591014099574957333908030925414306884140053652753297679692999958510895247769232782019390750305619757929985511545886274893365,
  6564366028427776550424108196758605697602444632377575150986321995989920958592708427624881645186143961440052940611626978466070279605029519313260233371186,
  271553313327212441461169650437471837090029088250326010658058883064088231597222233563604902239528873094136387289199228512858564659090652944937519,
  5560234303915185854960987581975074310410087887178985759603182312788792462213396996541999774781883744981049619320906645296211671595,
  10350436668751118762745332209679426728084387724265384573488507531099827778347260922216470463705094669699506656459243916840,
  9413667311265379605035200830953436293982286253360533147422143411366605282090258804954609423060090942571691556,
  8561680667290027431154109058929758700475148388249734630097003765315784870455981710335616179257888,
  7973686367132579628546366316007049910143083082420716651605459809937258738636942007341597,
  7082056156744247136805240662965524281739807552412687168027010072199139864,
  3001195123205334938686181053781031132184612213246481,
  23143853910327629074272423880860214334989,
  69781491713122806115825399905802,
  64989078522774210307591,
]
def dblH7Chunk_15 : List Nat := [
  238461011500129199999988717476543116478789002076681672242083630378725022622599662856181915396895315819122161726427601274187771078277742869195716077043198308037603401203649275101913377670663369359880854518052949595595393414593138951211200364074102587069962080754440339604168469219255416312869339907957062558392519226198816914496011444584179744724835330712122266386818063640360388222,
  45035603206287642655321459396765681584516693763366427728868738809092074681535260860550680810160068666243421033833074790500356354168689594956020628886065932403547950417196121096053477063120720522443628476490649551913257139616561029718078754600346358827636611754893573207794197196781064529407270790596752576102,
  19084942243024640872059667967643729676755459814106112887795218661892869776180026965846191540311585570558167847235426413381773874135724015794495436982451578456989149642374518624012171666902810993037305338851990325442539134869714408978473277634388458011070015901192676319501166854117663327,
  32311460665811293096920727954383671191742493844092950875794805092043270139251196221497111347340616527668744966921694292492753767644573310467527202251602609459331105450327222766055670887470857107898963222136248255191422867691762169701018034570553831153248058364399192,
  117423093351191059503599371743121900730383731279452476080929922925332959480055732389280763431838020528528344806701752740670814296667696740218050148877962857228747710055710383890300409765606235470781844981840388328231639319510709522871440898647027288654420,
  546844391818702722793934608169067103035940522928929317816731227450138607742191432536068513420278156282229012087850282420237097024839003895927814636238674917199584363904465098873008759677683810521962323084227946657511397829536246662733,
  22108399671357805732275503066917449156759235318667634035820455418662885631472136840529155044449071604427102265453912441344183718641252631642827499469674684447012004977986084558306403004087079951141100694277644368233032,
  893444048583879528004992458419611040040879048541855442694654250984466805894554139224619638153938485151239477760623279298578644121868413123443549936561294029602397035225959228932902517635849751299937295709764,
  18287638647357472614065853704837508328472276511665837317513951467113330527738722403502571285615929708964027656151239926049021805098118090468176355926393407305016068007825499859003001793190838848,
  8521034510596728105979094896429037030376173622199167071970354708244622550455907161829176626030454779195512318864497128614482501073018232558719884170748298505591334919529259517274077757,
  51450522225477254426808938224330099347881156488030713701808190108973221506587461998201082609447895880906128107401337160181698954148447530952619861297803570902643274080589973050,
  14772636853974195956750829371960328228424512131215656803210464149977282293910900546337880245064031570863133859472527524525848987249836432890919476410799005343378368055,
  7048434546060889942795728094194875005092194740034366216041364141419919656413912559910470069651203815410306888884822935945619305052088928623306255511916697423413,
  6564366208446109614144757477748091334920727966993758768122910296283376509590229240580309649977846411373190959743705679263745773428038095013752504070706,
  39636040563363060342316728912036209630682612157309678746725133625148263172926589906012921570237111236853763471080079073682546485782253081812527,
  47144863046366955638325587143737635092982816219052202583597032420104701102670497048701207546761507574759601254006177850499619608107,
  5178371869397019101055852196946183037399577236918515452106558584886916324309690192694389800980349152506528495882416948776,
  30534494959171217294424767106847342518958006486389665481485133827467870700429693748434029972616494539322962468,
  8561680543848869698327944408924511926072859519168781269215943911539211860219884539495333854449184,
  23895800717214736813450370809931813634934347914175892956559403750455791645365048885992989,
  157382378130132016433081550475953953225995900339246703434646830324817557016,
  17977202400935097141519339552758670528818390622707217,
  85824327661544705325209579026111933727245,
  55752091643621724131751364105,
  74440738002203633611271,
]
def dblH7Chunk_16 : List Nat := [
  38876712889168826799817509815825607991418971776143033418120306584259570613378930762879783798086625005535009662610088459422771015427626358679117849465681647890056654344659821431920273519643141650431883703339343646464105030945114685650714940449047008627113780109796275888574218006418349488541752396131336282639833418345749932589681546637476813622945791420464115349518640279923325,
  45035603206287643015898524414293386721861121978295974603387713963354957127683484709350318772202340425964412471220212103348193535322518554737504051825283301424074930475950622683635781819159488641084191544098585025729371542947354688470420573817898187703900582075371344385387476744585294131315636236840896302694,
  2104501542690990479272756966389503970943347511463533396211028051716898301983176739145334820931858403045474414399494344679669391716739686099666636208034522997891255185559870920786249816352168891923192981491033409364203783313963753031931127849861745717084819851649077151634858241990468846175,
  129108056509061284663180619756250899604059299680179359117776964667419061984699528926537937894824197974887904244171640229647236224999783253474349397192008236365913417022823639651809751601488098620488711873758418774258472786262338658120957772404766634957549171822417496,
  117423093351191059503599371743118491734169184713610362469392410935722766122201047069088945575052061450537387685151258154183111788328192063957074656419883446669635374511802990877719507277866239441502192606526175912899277006071772343057672654657779045240404,
  24891843857270520893683648866073603009626726768570084362884730046564094093427341483068500753239983581624486431689966996200053821148982517436111581611821061570259028362096313914410954144199710849427888215494528321444662010065643598413,
  11060934876879269617842422508817162825782052834928281514597420938902123415867885851396198713317738424034794697070331892549449578302724726277540124990742542679609091585101988023058159825660919520803870209775690632398408,
  85296909202280831037787073578134386413815645249979693592088239423278276198636457454779174351398317805498987109289455876041150973365074081205004979495751714506267733562405743255161713034775386518604743493188,
  296754841332551529397497133564260450464297454775948208141695857798844403111374508487747027074529006947961071283947441871460766013903453601179815790687057417591324238482404513465672937050941924928,
  8321322536054269330684413071532504427742906853215440384587731659587421254847759359661745398175561941045235763713909712101442108987164237796185324701088541239730791837578208934364732,
  15861998040875874688536146635382242297259600941147944982103253024778052921511447058569175445296146033428894726722825670602010329100276823847597374862347372263252448134906777146,
  7390819302570343732654120200898714432253036718195051264707573496536656097366048679523037125759467113677106978127822412834452500198153023706455559494875074497164720695,
  6883236672624684105072479505240748213136283703126858113480859989306727511379259156174003549684441567342267675085560689614971947823826766231661778954258220596,
  355074157090087347758775248715618338416013831559389936244409935593461846711574031538204786889142713603301327289385146373607857716366168533961954821681,
  268451023041190309710134704566701368851327643717991376940132903611761683308389680466962266999966423238298374561943717322855015751981809613680175,
  44407394719572191224288647277719158775484803547223123021171983923827932877369760568493923998016250693104226203664789605791171346987,
  304942703027448006571834338235652080684843652780003574267721239367439793607049465962125778211272972037441867610533894557224,
  4709701649869742940824550161226770824373714675762076403434812264381848117813767862661542760137585928128441892,
  4283448697487749979304926258704244069045347554824253248619905522009965325093589437421261856704032,
  3895773895681259016934405110108637951346625095310729150277539197251335985748907132444,
  3460142397064626243238260346397895837928525497635357282806710886031895,
  5998734985556495259162642734784275501480964002593297,
  2729571063542002719884603507256752431629,
  55752091707103418843607860745,
  51923181588857824774,
]
def dblH7Chunk_17 : List Nat := [
  38876712889168826799817509815825608005846912786048973873949138423436275897392591066097780683367531927203454312006421626874620406364687356221632953496356802279762221521897819377834498152521221966612713173171063774941974627286730328156293896783142200433695053464741079290592199108827179623568398786236708103183674667782372139662419069782840569097689382633446543327944192755188349,
  2113727752418003206646938119950181861004465217650551910017736101981417383211287673863135391296769748916272843088314290780563126914635562719499165955600384673233893505841357631981904624794557011842944569379859234738218803209996289654423407904025096258957917196923377503304344396207852450669202205097320640278118,
  2008199387889629522156041607901331561187186317059543501065690974355729198988633913203800725858625422499528931278228136584643270218457439951754219063510038759444283405442034228904246381313301673115071147100133508096379677808014443477235667858657743966164046400227897527576298228598816350,
  32311460665811293096920727954383671191742493844092950875794805092043270139251196221497111347340616527668744966921694292492753767644573310467527202251602609459331105450326901260480532478641781581666464648033357567729316470928554373991152962289594055675949555833127512,
  95321015373423719986857765876289959606963613941272259167593799046471953307320982393466424351128338299537946086554776129134972596472006940516663356068824687363884009114995958900790061413513195249237947687493137689022293838388222963994380557217917644572244,
  12453505547470700495796112253518092461814587158438326194040849209972001406312500893999271344542182969480701790896183278410301187256070110548264920182579106076785800333280771819057023630327850080879413455156765142122302315200725588557,
  11060934876879269780500858407861554365928336742210915065790763053653211831079514373527232780935300467139100480865919998359903418306958992807616864147349143285605541141489488977027002263020688218254687259665963560207944,
  10059861667177092181843174944149491860126442184741692420699918831520619112107327103291919741501911132410780822808424363760590022024315859482901517000105667392520492414640615841073920635673968443772345779780,
  18287638647357472614065853704837508325083454863651042637867109619179008630662692887198777462250749363331793511426815895417827035314529356673910870848859056389854424107158717074342316651927164480,
  8321322536054269330684413071532504427742906853215440765246370049696145993951090492800811003294011985412603691461116183073682401781370918732705169202891684289086830104854167770116668,
  15861998040875874815535060643361457287627224302081626673237212832283216648826794446107432054628620255692166604626191382074589826718192115153949471638456297294784835179009543738,
  44271115024717650400381790716208808217600272011532454536558158259465814096391447624803178264570761580375724511391227685795778918263811223708866771165647480282332903991,
  6883236861387587834761453216987182622160346425814810757929448444722794563492635678683854688196161744049108663057354203979656785756196352388361684048446239284,
  6410513875435653920060764984159141388839403470456405954084102332323505475461217807261885275881922655117062055935891187282869307554513968227437579825,
  5970256123353261949559812571872515272554589503090725127604726497180747901327598554806414643167238771606508120440142173019803431765968684590,
  5560234303915185806862835373610737987380266298432206149718025641798561739762009355819453027234130807484003291512287244411278759467,
  10350436817982321645372752727801403546132755732127952403791667959004789491118369460044618152709546320115445981196352069160,
  4709701779026562781886107693689467298144552804710428145471041977121194393301819243060056734452641307234939428,
  8561680543848869698327944408924511926072859519168781269215943911539211860219884539495333862850080,
  7786803092902909731157356969827767571362477396981501348291824806999994885434399264284,
  3460142397064626243236924579302033900860502115505818799449806340825623,
  23969359118177277541395151455997578805389748203119121,
  17696677579795616082643573463262556731917,
  55752091707103418843615211017,
  69233886589390237190,
]
def dblH7Chunk_18 : List Nat := [
  75884841285279575549341224258351945083545250140936147594977037084037205018377579651503898800718184740012825951478066108397369263784586415165287697755712480137350947206460798332082229920421656798425172068415488329929609687376115570339567770207933469234319200591079611566809659767534559479188308108626486647947881299541556469955567341724147139484230312802573497846501576863356,
  2124622631936161971356314048370139269558400290659257979430378046223638838241996031654652166380532008711382219565945374264630502383730281195896892268751151495658454401616673039201263647032905240299103452228732390402886056731288545698545811644710131314980902293397120438243254528028420138246388286726789183438438,
  18637638398093221199268829682719486314497790937275289091458703081901749583797523273326996749060540897750935486226771308437725290717307167046240943617557053667769004976603007475920689699198531475935235532807049118848150696681550770398242467921817775504180200878337385540207581434218078,
  16165574432969541731540422879325856401423910004404827367640847571749808704027455351884322117103066480558531969267520264896743833818641326712319456960141078495865737736611598350029020833879016614939176825614683572964422675203225014304715760110881905105368422157387352,
  14357914747164865185682695805557142591287595338417918699377414034695960530241024330201642042553410734625002881416991667238411418496170550342024155479810372437770008685105388866991408128839726507907733765575846498334323714282580414490017074178671837779,
  24308441266865743218042015654419105419696238970938492432803109943010111042953716429092545809258127227418488963984068399895051404843008095369351540261164132039395013796511315185564134425523269394215082424177141798461310847960485452,
  11060934876879269775716792674797745683010886555724892449559008537175567264572472779964647615034974097434247929883728892077827379816107564027605087141562899781055057603039587312492711332971593205115263242878563173544520,
  20107471337335301550497806203510015031200573389370397132221605401461496604240736594150233145289501760559978778818553308283061783646404126603062028520859360549291994881140900491369495015062248622050644069956,
  18287638647357472614065853704837508325083454863651042637867109619179483595740133400824358020246706839503679971811334841041385647259558148689313526763004242677408259773888969951336885655468786240,
  8321322536054269265900054429919123771420832159477111998473918105599013384841840426069584012585889738713205155334709980070029111503334564923981522092221996991098629195320048547279420,
  7749835741012000749814518521107301273005775327567571152463871233247509506429002148584557867410204706267886006120950140631675072158599356590010853480416770832702178875692601,
  7390819099887719248709365187294583218343319828612482212235541085066994236191089856474290479597242385403139931789675333545323212963597269283463675334823530616130047543,
  6883236672624684224137509676524351727969180982839949519371644033916431988329135443689879054244902869857517243188647230348165655355278728875971346726731646516,
  6410513699636500482070149148020525644221896189479012721449253141817950179459188821497309273878870136863991088316304042493281513530019871914268909105,
  5970256123353261954724312449409622338064606457510433789954861609623048656485242929414498925068902011476247793832089383214618440333489341998,
  5560234303915185854960987581975074310410087887178986791843008078750967137519716894451955237024459717536437966054589249520188064299,
  230014603324219229240156058299962205545625564240326365788494162444259627233226290936704820942132750034678714226671192989224,
  28211182097076825561362189436336658806294535382043044268307479152749061652082752074084733835462855718858666532,
  4283448697487749979304926258704244069045347554824253248619905522009965325093589437421261864054304,
  3895773895681259074224362563201159273677423183108964963410597158179839959778677753372,
  20726303240707914116733981075023895315513390053468038543300071807233559,
  19001662863269650359726927569820245743977480848912,
  73171197454579459443101090059424645644,
  110269842392893045041046488585,
  63465896994896689670,
]
def dblH7Chunk_19 : List Nat := [
  3594298571670317436768916931413871709098272601563170538807548593352577942916867196094369324218406109341828531818369800222708940764416829967348813199958081668069044831755572779497938563215257065300868008771703887259036075491116925523474062571438526498699314684844992701113704289829123884628230813733505478386007930921834691721123822004414665731078439483885051078883907194,
  43980083107073516293665045865050899301649805103776781170343466328851261118438730615211913229474259787394512479447652120504973091353805479127075207820564188357796165125560263387000568934896728194186650446101848859742857622235209681610483081353992010010413584044230942311381939150617174584959619909657036389,
  18637638398093221199268829682719486314497790937275289091458703081901749583797523273326996749060540897750935486226771308437725290717307167046240943617557053667769004976603007475920691914882337031652449139613883974793005552897905715666677515313615466307888670441054057623634016047466078,
  16165574876287259034977867115524076991621081729331891586603943245009002650538952475164050224220058940578899156013958344843514826234188262426882266626670258695982709449856452797979347227989348013872427909174092807869010870112782136574907940474722823283432547183232600,
  14357914353419635469469362155578984375121395158311499863816056349349840136022835297895570366040658905539627504914982581900862526051284320660070307811980662058413165640930929545134223902549455028105944163899017543071191432892980429986986886400233529939,
  24308441266865743218042015654419105419696238970938492432803109943010111042953716429092545809258127227418488963984068399895051402631698791265245246523469847539988625872953754933841868497900150090494634111645021455643006256678964812,
  10801694215702411806253524882221481185879734605052715168237598549875102755850140723325394307669795511753391254542280212599943358885843810407249727561660455857060362010063447318779381800238959374655267157625157733959,
  10059861667177092103523691075128951283059767078920867217984296851274429820704912056516376525846904302242060420701667311507745201435214539552279359859645300650432522315427230463181545261954534050926455435844,
  18287638647357472610108567281267837671476239292469833464767002989412045830468502202904315670767347873518793562101974540561240604796109694142956578120196919568914553669919926940410665114884942400,
  53949782793102037537845609207515158253803831545593293650587224751706704714491454552225698398284436871217024186346464514074685162545162518216174323680205677162535849077741412881019452,
  15490232461792846452618629904546239919629048620934248150913437139694357103988806513332658165349194562357392982916725430543187041302664691543505028987100230728586516008589881,
  14426403177709175642240276593154849203422413127489009859426610324586237402434240848558362125503608539532192520496072364667997716036763396488099954596934168672734774,
  44626214377900935726949968262173342074557446847593729900268936500672387738218239427904593185355116769800887722349054761442035263949412715142334470164148389428,
  38399071270523626315027991836623812349494025429896526654045608873086678228598665426482531314529186832938439682247713359939594339494914594414279593521,
  202610759184433974688480043575888538675657164276624481171125053739161483032805010813027725390913182659860935562698573267820181273490537223726,
  5560234456396645069728404568615102624774521227821644262295723752495892513492377890872670617253400369348252986196236558424437777963,
  5178371869397019101055852196946183037399577236918515452106558584886916324309690192694389800980349152506528495882424299048,
  209197063053779155998341646682058313259063256046216670973530347004507009131530657490375159895642731169240258084,
  27770961386678406865416734132711410456029631392438810034917970776868581449657062527018438829803040,
  7786803092902909791817314188778720496041259611200786156783527905226230232274142089756,
  6753975064033743944969921434392224672256785098539149995121897901590,
  24850523912064720879804703890643670066657785548304,
  22601419834304325267844163946152552972,
  110269842392893045041053838857,
  102696793519792188934,
]
def dblH7Chunk_20 : List Nat := [
  70673265760093532082942523302838155146264704075582462917060625817663189881586428956965275007005001242920884734276838550979098571319322729974855568103222163350184332098606811153045350685474398490783223110452043429584879568333020998204997514092486156403025621516198365728990232617275338975197654119919310400616558282014754553103665114048468978464726235566821674583673,
  42949298720936687970435853838311399241183206336566035911601270042051006275703608476536028670974735784934014398611826955233617420930879013859803759521438462669425808280356248864300979013834008362690420038457068723787654799299110097413698619514537414656231891307302705497314213617746974314954195022646884,
  1264827340014115251177369006284618693693082236485872673078827051505183256858588039016421814074944454488226712822643706081705473359132917390038987760031511282963215149897914731526905549285780265057959413695456648710978857480349334776102045084738947439245411840613169032456147854217366110,
  32311460665811293096920727954383671191742493844092950875794805092043270659356092799898200719538513351277371946481832693628677079524515177635144642369825908433621893698972091821183517436917434156473954801414238896071624904341959081334462590472339646356420192761810520,
  28698342072363030561029198354802068841478129929439112256335069421491885800935502911721207783682367178518242105164487913964380687698761561026407920006777815888315701764745303546249506324487460757014702615238162024739413587795903714187020627592512130643,
  12161626511201856058128609151044782367502576785613950628857157450074588572566259203020381578941340581039926366516817068545173013259149435268298211961918150882959662083800146432591416183894729307778416669323981692228162858166257228,
  10801694215702411806253524882221481185879734605052715168237598549875102755850140723325394307669795511753391254542280212599943358885843810407249727561660455857060362010063447318779383084368334303683218459141936534087,
  10059861667177092094821525996322300220514207917350192498321491631511158390755196826805590290508708820290603028672974993234888933574087088186854936942857445543475306204617219804127638171038400488779198498372,
  1008905739348957604146995345976639028839322173155132529574850576608799561625547283556048530824277548671567817428045191643554225759828450149269844520965231416101932808043622330722333524920735953472,
  16632510697514758454866255871027689483819562504036405210784076302627497958046131019494315833874922780646878151173946667076867111858032128274768142736127157980170655563658677872247356,
  464103338921219669807900077082988150150414984233154555643119639464323886192182893577762463643570287268995373849932733718745500253069026257850133898461485469284936204213563961,
  7217596777234100822574242193366167264601669763313009666816084127225295811254205883783467697932162420159589406623982889123142307117534848465637691345551709366650422,
  44626214377900935726949968262173342074557446847593729902484620306228104951825046262760538040211333124746156157396446559132838972418975431814417896598761637428,
  355074157090087347758775248715618338416013831559389936244409935593461846711574031538204786889142713603301327289385146373607857716366168533961962171953,
  330688578160561013742140725921484025582684047109810576070481851318349919013282313512828933903149062398170425826111013417698310423983417948718,
  5560234456396645069730551063823401802351766133143379636206601080888377032095215843056069018136605187161071613246638678971494522411,
  304942703027448006571834338235652080684843652780003574267721239367439793607049465962125778211272972037441867610533902958120,
  4599318017450920880434833773206590903237933422230933015212707070904320796581296326912424437950713029048867,
  4283448697487749918166625312033761024493702480901959274249534149530109112864901988299140098950688,
  7786803092902909793502310855475634679317051220896204385869458166149721165817724276252,
  3379045216967950378801470702359683943540495531213323997101867151894,
  19001662863269650359726927569895269051828520617488,
  58460305313793213083106372095062539,
  3635632473023520664716808,
  3385960573724165,
]
def dblH7Chunk_21 : List Nat := [
  65819607824174251484631116784026990780853390764056204740945832634031018131958720234190369962719270254411627291028237483444715450815225699893064394689371961495079409422918046967168665198119728351741305655289481794074996903848853891906326184135383140671090801727211443454949401893909404962507685758098317683317287156372102492585466349542577730924567427082870,
  42949298101699488654993557371419321756559868051188605094884583693708364920715112383482574414499900821947738532701231738045539955843962799730436293509643675736182430039188586259594313097783929594840316198482999645260976796963948709610756342571631952861246186747518636906239969971384696062735459959180900,
  148851454767292759611807290749555238213751767814462089039418142459156623592551109368247092268453381905551387385284399317264922476291403358168434200458453938005017296248584439086106036474822170634206294018516879090683925622954116306403893977948287696713748964308652623990034133594161758,
  32311460665811293187815686680402997689536360776823609503489589842765601006633381739802836400551322379412606983328978065133233402000654147378139570477424859137292062874278188120881718204774729783345550407129667175210846535131431821525882660656718207635888188391689816,
  28025724680042022032255076518361395353005986259217883062827216231925669727476077062227741976252311697771720805824695228483513824243707348914872976183667637777626144124545253625827263890927658900491938319509477998753713987283007913580490622868917842,
  12161626511201856058128609151044782367502576785613950628857157450074588572566259203020381578941340581039926366516817068545173015474833240824015425568724985738904516940016501377859851231286526998582125138886698364311589292779505228,
  350346279084535246342636866604689691309214592926018455093360600194478622222441390239351480018504006876403489309484094682911808995710362823523670189746332340264177003096527674531616668838158530852697462650718484705863,
  10059861667177092181843174944149491860126442184741694288281262884708330301626799621219510450703350902529590575283063686159651310302969958851463379519875331526423520880045782526790437825467943337924120020548,
  858322895289091963746066101514294688143339449723040304439718918243238934933253723957213573064183461776578918009898974323993207612760510291960850675640472822995375826292404170837257134782269952576,
  16632510457709461199001429465102454564462573029086873247640361710005066534295109890933937848963479184516409490992303907032647170462237388844623426241963935542998991144116709747592764,
  15127180138469576613885380766158437421512742793881101709876403456732770609364068860676423989598822814802141584879614678266274041670353211116240131162388737102534983814712,
  14426403177709175601678742789180868369217364856232375379402425194301517779770487204554358283609677281458911857680288043187415012870160423874326435373669792007327286,
  381257973089172921101829647561961691978659962307808431923796395347435121475589473167209690464880911091374287942646302462572649920722099230835390221859430402612,
  281491299936439170194614207975733454544649735339236526066376799537606618836778017585325426081756792214967757548271164892991968564496361902738140825137,
  11933241189526283800066543027233575014279084380649552804160565939078635012095418360318572925506863566554066511746614365225392822818318585390,
  33305885194341947673341695759354026403059915197904613827552442558576349476771111992855515282840191114733649540716800472658252561963,
  41357609182197778694600469691688247704500149648962465325747758989881861317481240220964065905217313858015678895970093825576,
  270843528074003364888819279197608907492206189697728623737767996153493571403464663051169174439613636732939811,
  4283448697487749981157599686501302308741626264754185697008561625088789057428238888010715345454624,
  3895773895681259042209425895870190161230929458960760490608297607730742547088899311132,
  3379045216967950346658364106311859040648281988157852478931415860758,
  5858139634332514901526018295687089481817845154320,
  16876866893573394854157256945632779,
  6057025887114931251187208,
  5641063220409861,
]
def dblH7Chunk_22 : List Nat := [
  65819607824174251484631116784026990793050203931656499270171970419678497664292604291402717212965092858645120614254965608277212907986379215229638968639342309622309029413733988522194696306524838651508603666371781922355257463977608530331565063024879781674680946561149894280378696935831622298642942728658464879026934723045109090338319450338398488294468317351542,
  182193092260194832099325648278889669445414995255952245417386912116485994334014651214476685858503779275137586435277775397353042969226536542866255932281769229274367078115968328978839445133322189454137822774436182381525243144675711598357562815306333506524528816838798625759804306612710099191684508689558116,
  120833742352484860984487986847300082626533865490348428186499188596331212520875511982313453418370071437895135089361266534248220700895283238637510879640981449841893908614193744326934823317898390113000725295131587376706362268647750831747044798672933330096954150994809560948389285852087902,
  129108056509061284663180619757092894964541512011764927396985976357659365051693675489435891261319264015309929293931689667119005812867275339610177685209944560133014240882896790575720539865838795553610409665017622668988025455756483633105982536239800163960012920880893528,
  28025724680042022032255076518361395353005986259217883062827216231925669727476077062227741976252311697771720805824695228480840515330821836939851484381619277101881691157466427551411232831720894001604151143940406650153693358290058600836790493893365330,
  1310411243842810156723228842943349771213236568025353203994391584912140993266825738429840697611940373774644500398820505377159374255041491157973393840728603632231323180302862280692190817770946265412909794391369998624498434433078839884,
  70030821928815001993017242758743924632088244381652618965478941491058578579744737411949519769814904316455192935762062746268122293264710083003861008336271610527774917798665411608755226369265819129392721741789020323399,
  10059861943054384876105474673287834112817200036471797083696740162511688954510750035010099453702349458778609709263273889583929526449330939101133175531023121207716851590536711261775915289060166745553417274948,
  862746986575755722213543734776642254118357160051946085480074870281103473555748254448365831829351976976115436763101650315572370416917202699114585506757592216719835174557945896113408478819737476672,
  8321322764254617290991996381723809127510259810392844601408091841030914665157993089320895932359594430697878884292647505715580384174319791186381384206209277354055144895064747299309116,
  15127180138469576613885380766158437421512742793881101709876403456732770609364068860676423989598822814802141584879614678264831095022133487835454129870214389508288110674488,
  7217596975166351301422825568455552005214407413795191005226356880813997728167846461348321351322832706980153965473667044710321695937795681013669550959444131273770550,
  13758090188702750779799216069393986100404133659584403399851248724930150729022923125351526984575825004581568586011917282554356079001853513032711711333911891508,
  12512910313548712561938575421324473154172705183523985481175469590135318786442965402589407923936284971162996846621217904630581261316482003697156656,
  262159202188662411826303422428419305518874652068350954043098538683361018855849297331017838867154710194997263651593741861164540578142145558062,
  5429916312417173592559592095607329998814984598364890831879056133688474882672920539918757487005058880496117548741150573712115242,
  4938480117213815578190017682089703078243631865022575719357832184711993348651363175825403354360454358977610464101926,
  4599318143580627716687427818141828418563721188159178806134014005247821866452786732790980560980701438631459,
  8561680543848869631631616106293227639166407146905146699455383625146072308943819693642746334023200,
  7786803092902909769912357521624649002384989035250252104231645466818023655400079887900,
  6753975064033743955190442079448080352487996821897619076623314328086,
  24850523912064720879804703890736005229068623547920,
  77950426461347176627732318659806731,
  3643896614368542543840776,
  3393664678659589,
]
def dblH7Chunk_23 : List Nat := [
  65819607824174251285232023407722515072096052023306928174882449760814719921972014089352491827037280669833903276054516679331603201500263789621953828930736178556059569901996155947470229557758093701406899074769207505037032442117074831917226742739830592270771104491896696478456356174166931095645363320930539976198576866539338160895778965727376494882641412026998,
  42949298101699488311120471379056626877323812259069850663059939202400212275104651601804815588620909124833946845770786200377211990451728651640554273410445523227443961903433410944508180477667293664433680076914142661894446215188925478003820564639054823106632983642209569378544289048474639924607195809437284,
  18200819247269287941035907465230964436621699472988280145081637410150781780034560857845002867469303752954743876584837724158281814290587938673818337271686541859175227744559621172431245155648503367177349969161259264225412670069632825834394258784460250660626492795882429431919059734109,
  32311460665811293096920727954383671191742493844092950875794805092043270139251196221497111347340616527668744966921694292492753767644573310467527202251604060996228733529626353267664302767908912163982420089613840868227131667693199766113948636685026994448542952747699800,
  28025724680042022032255076518361395353005986259217883062827216231925669727476077062227741976252311697771720805824695228480840515330821836939851484381618960828433302504634085494384283520007285895522170522693517602284583581831937220885762331633312338,
  12161626511201855952925890872576262169742041573757212388131156504197493295909448180192150192858767440897169293099378922958524066191307207986337433224975862614033964143382654498891219112768293449044815145595323661295279494649623116,
  70030821928815001993583234903987128824904290982865000769133001196334576457083116424431778840259278062415811740516885716296276658743864291447972612739285359625709687514735946407883737305341360512040457283557878793799,
  9824083659352629007347354565555616487363053788008659392562789893822037490191309640118936533443248992258277887334802771821446921333984804029724829779330956200009720618000160350973971846119970921989837379,
  310500084981597502595896065100872845058073769011976069437054785328615063141703985628592321538275682510459442979136511099483303269589132332750934048333529052550900652035723357660893422358255979072,
  16632510457709461177406478494342570099091283316465147557553900643709671620226787110886231711726851623148736716968113650377173582846651870842818264943660758218311840500298322758615612,
  15127180138469576613885380766158437421512742793881101709876403456732770609364068860676423989598822814802141584879614678264831095022133487835454129870215069070885269539384,
  7217596777234100822574242193366167264601669763313009666816081911541490255536992276976690812239556862626422390626136550918022955321830142249782070306551892828751414,
  412206570140600509873163372527738479567473980787499381899791863283443303871130053275495498293752560731380340053260565830180351068418277422944603481679869165108,
  212452779422577039442947650172630900330365886688525791968493624349594991232606547018281360179502181420746340368592219162877814399031613560064809520,
  50621411239636251520422800245587798482185778687701895553328990071750356032956230772059051422262266436312190611989280712463860869269350780462,
  10853219480372373107764449467096814562838988939686766221900689500968556864488538174417443109633411278049210105050499200450563626,
  9870945614577406684729390746517830415398769790403774405591321449717149500273075216664084530394525337594462038147622,
  4599318143580627716685652044417045354380717640826567867193133491888125353473093711102532047939680489609763,
  8561680543848869700180617836721570167376070129901962632882018944680725523583969384745157161651744,
  7786803092902909731157356969827767569919530748761778067505823514825647291187526124060,
  6753975064033744009266069636510487308555133131763859991976651398678,
  23407577263844997599018702593746955989541267194384,
  81848457013649564823797166960021003,
  6066470620080670541614600,
  5649865764279813,
]
def dblH7Chunk_24 : List Nat := [
  65819607824174251285232023407722515072096052023306928174882449760814719916802872892209024703905468590435069608787527384833031842612170042568096074890990422647116149737583801541405588002238063265896258860063401358521139546326143444984003405220574660250336044277755761861133785777975806152734917798274217946611418506095980980581230126263621921544280364144246,
  42949298101699488654993557371419321748601076105400061229121889079436194832542761814819441599110494524349870292458729702546683483315563479851698862883957658494868675546848677697295659271337155023169568614714324759030670710054070895578624699209280265727315745799281891527641224435835616666078637528307300,
  118001701516098497055425431361478147364641995971964772996511020467225092974561361131668026705805639902772903913976493806040352686417832017307845518779727483059865488699249241106647968831346841754663161740663076147530779678554248817107251706178206726375050682032427876334929535970909,
  15786693782196818220112286245296153105175731725427405528156572546808601187768583894069627748082770187371843618769654976337448037183815713213123252213984575260348372434382138175281719239953805022728989285028844841902753985118148869003447015154729765599567311373911,
  28025724680042022111093885893345725107639634218085692445207356466218021983160425571659556192555107015748441645146088285928980925932918389552113465772858919675595350693348455328147268940493750226989456842961042906180659771066479584948372835608301138,
  825338349304079521261834765934628116649758132285749459580692320131931418567568246283335347223475256546120643047422769584959064539749403471791621113601477682964197099536549397861024247301852822046298226285663528252825925771609353804,
  366573798561318136457553772240129955178370250850554526819551049680595693217164842566966443946617961378721446826308309340838304235903690406677824572419308643636552541950604323872216034398593309933037387280398491333191,
  431384161945135492144317561910625074707961599203829659892272455702880856132701128501969758884435358725164754916725663756647403626123426062958709093895486965484513251370216255446339018038562100844783732291,
  310500084981597502595896065100872845058073769011976069437054785328615063141703985628592321538275682510459442979136511099483303269589132332750934048333529052550901936165098286688844723875034779200,
  16632510457709461310574491749173383436831004349779543770516383682824206180760204813121546674114260113232669289612513254650245102140855015339667721172765950392175942471612416126894652,
  15127180138469576656439458668991235800390516313559703392142709902538358329873914882760862169062714553200610205690305304305205331572763962423767147931449781632425037663800,
  14426403385707115048912932308278625380941787799436372775524550350820499366703608522510753614759053034411333044767118220679027941354508169052486956110525164933564982,
  6883236672624684105072479684195822952115180990130121386527432267841355984965704537662988431145738062789542215999118953298110217422173575507466559394351679028,
  53080396912012822074278858190317471381256435073235702831727499093475701327613112638042591904150078290722491583157272012352505092392588382044176944,
  47682077005281413104844485230470804103334659445077026247729596636069681709896575035257942886547341400854996066031626675898453285164733697582,
  5429916312417173686485339435522533506259851452323228531020681179032303157496630573988021295464874047535522154569214270810108458,
  4938480117213815573918043509858522443938492239851895026808061704936460771984689450358189861111020919860517557776934,
  29818842733565641889084709734331019753200489993157874707284227562872743495381090414444400334430366855795235,
  27770961386678406865416734132711410456029631392438810034917970776868581449657062527018438837153312,
  7786803092902909793502310855475634677874104572676481105083456845641174674352979853852,
  150091531877643600876885939098314239387024552243868151064593861081622,
  19001662863269650359726927569895269051828527967760,
  115626310256841391302083547458712075,
  3652160755713564422964744,
  3401368784643589,
]
def dblH7Chunk_25 : List Nat := [
  32158063181710856765332902829770992189555016765204028135651199738328641313407883000732238654661682625389239209121435689449146108658346924237099148037276790321815999041561646630141764868088267041572410150570088126326348293905127043657979602803644898632995425906615571034424092299638585882383349248276465263820213304729612723395760089428978593867225848437,
  42949298101699488654993557371419321748601076105400061229121889079433798060025552503147155681594127696967260466979340399184566911572021032085947634798486809964516232451216901244020079394016712255853386437230432916213308221393735655867715437858596399328176365869536450390343321466982589320875968572690020,
  35526826712486371624638741726359256986867547216348299979692350944517149456634176947253469541196401807056470721099079367469945173395656476684762695518608547621541932632264466521669171034042410781895048679328000811803156558698763508981270521478069074312178796949806614955135340124,
  2386185050283928419732330191203036037798525193929668866441803924066083938930259146158995255320467288553517984326789487890151127392625246831755648462746627756184513359838184908068126273367144830322910209630101137619998916548696828147531665405971602851234290498119255,
  118886539896391673540704063397118942661702570740545780083778636795293405045269532527346973338252984791687015930039110947238940793402707881625397665093221617351143397085994990666231242522101815370422334969519158196679809067664140906023992730923680338,
  12161626511201856058128609151044782367502576785613950072523934178778588475656152403859126248533095341902808524751664658924246493008076400280923875689314151585679613005888418937632772179424377863770097835346850233514378911385912908,
  70030821928815001993030988002392970605286643313189231360072717805294606441040096339479290429845233793596038230225809421830620664959899152231883545591957289312701400807098669736319012880084302510457963505040627749447,
  431384161945135492144317561910625074707961599203829659892272455702880856132701128501969758884435358727380438722281380970254210460979370917814925448840755400531905049061019963915901734710645527279396980291,
  17859022116560031845809147735613122726051014934052571742936526356847701006316896682523745772233738157733196837990209512266836528121200873186481033320504804265236524744553792307261307980860991,
  8321322764254617290991996381723809127510259810805643648275254794150693123039910001076927457275791762096800369310815063493300282314907813438882609683935410133202658132283670975743548,
  7568198758285024510678389951789653215583559503031084375563059627587603518568969929505481296129391902027730860780970363485040058961403155225593667858399489926412451710520,
  14426403177709175642240276593154849203422413127489009859426608113276933298327947110864121143540466547500670631350941735650553772690705586167551957798089070031670838,
  381257973089172921101829647561961691978659962307808431923796416708336218899532539979266490865079009379897122785644938869227700140054876160575215643617599750708,
  49998281577889963027825410945026153883458243862281087874739309522263402568636511064170632720204265056742928354935178973306896256800368869070881328,
  11933241189526283800066543027233575014279084380649552804160565939078635012095418360318572925506863566554066511746614365225392822818326986286,
  10853219636852630901618379564055044297018943671582340179302778723539299800991483025717182431896493259550030881424949589223063082,
  9870945614577406721041170463522770461793745593761843243602785560442339704088783550407531653334279758712757155794470,
  27549982516676587462267763121191995289249105984785818938578225205088138824033190338334263759048846424614435,
  4283448697487749918166625312033761024493702480901959274249534149530109112864901988299140106300960,
  171066861336860740593335378481443202149988958109761637149396953107789300880378693323292,
  150091531877643600876885939098314240671153927172896102366110639881750,
  5858139634332514901526018295687769044415003908624,
  16876866893573394854205678427946507,
  6073554169804975009435144,
  5656471432377861,
]
def dblH7Chunk_26 : List Nat := [
  62770469497846843214405369186460599351110796209514124448689686663832287643087133333819892728071409419955622569872958351871657843434199824404231271813854490805409427523549371529677219503794838344363573670205587527740774463037331283369585243122706929695074256522358687183007301123729670495424414326179119194544920911315820817777184950874294709142949492,
  20984115336179669908417441868399307461031919570548286038877330592891792142470253829971631064198291014312981057765303371512024311478502962061872681345825289404000239914993984864261903425606618072717281640168027589459114327683799070542157301544606694474142686370614934051951966699227021191486787940963,
  35526826712486371732266502984533111237078076751942986045510552006071927411837848324022659048848195006914250962598705506571792896009268456651556802859052305951679319699862015166253223626291399158653846570527530344219879153269452542726375459985366709306941584384917072119836197468,
  874414633615198023772625678848257104484373431142281562206055919368866828439104436741846165989170264131731198701373460376706250823159420775372491788069581042670542018871130564483888464720942759102469552674499546826975756351593877559985262330514616712554793146517079,
  2007214110193977918058971060177325121840611128799731175429139295520453462051160517852370371885537107127772598476927285819846602117947497916222958248960678326110394591488546966057794599510430699024648801425255769326257694665605827468141022477981473362,
  12161626511201856058128609151044782367502576785613952330291241235269301978243143147511527016930875046199451754248565216408865828767031474959294466448446500792847840731699317912953243943079579092439138022334402872434457613833340492,
  70030821928815001993030988002392970605286643313189231360072717805294606441040096339479290429845233793596038230225809421830620664959899152231883545591957289312701400807098669736319014164213677439485914806557406549575,
  63692661505060643315229977566343638700046973521889280745039264448717820684177178519522410891383052599237224707047049452395901575879472357391775775159911024392901441046891001498133291725259686909931596355,
  985259511082966410299800142555311551600900559721809110912940016219530821899948519097703643383083543624577946707075382464408423593582470848896332540005108804787043757855099932346028832930405951,
  49844844282148694288918405982045401671850210458532625071781203423708151434501930394854659938177604151283485395577231073163004895819260870646258017456122745056499101752889699203024444,
  7568198758285024569599420894094241182522552529203895360520955409534641143137460396975085134994526002094611332232594743867305078552215981084744040815778636817151450678840,
  7217596777234100828817739440717366424163398268729290366709766032779315489357919625764352127198593046214800701886148799403757341211125074070102424935217205220476470,
  497959533311391492061370077510396818838597457668021283192336640056076594715191064405762525339154094201056884015989993072205450148059402365674021975848061043252,
  12512910133139258386193381093716286710794608163829812560406517276520013111175426463858877460289870916021359864762045308067806155199385894344333872,
  11933241189526283800066543027510696175380342992875919316408419087277316878221733632104070432606421169591659824965640311424281883705230770734,
  5429916461324848700908741591675718959918453793291075895435229895766512899683866095818714572994493850562558309985959310773989930,
  295743710065983226496751317845518961441571125726048977463600618588231754666860282616220282941087830886259489671634470,
  9193034616201531190935683148845782797119887074333865075044375475020944509157097119406967541294067089139235,
  4283448697487749981157599686501302308741626264754185697008561625088789057428238888010715352804896,
  3895773895681259042209425895870190161230929458960760490608297607730742547088906661404,
  6753975161411647438450221355061861389150385591268449129247360958998,
  24850523912064720879804703890736005229068631948816,
  2603121818105700225719022431879691,
  3660424897058586302088712,
  3409073964369413,
]
def dblH7Chunk_27 : List Nat := [
  59862584588858454908757561861477469779120250901712536286058127082664764063918240865531215281309941585416834015093786899057430253558479994770450315964587594647595648002163115417271049302947396044303409007185319746416248345701895111874341390869356909555486756988209568279844586708363918699935617543683910666878301303952748352153746939317456998002,
  20984115336179669908417441868399307461031919570548286038877330592891792142470253829971631064198291014312981057765303371512024315301524864721168971220340668529636493333774959380498296036951824267608883621724979909171311688894254613339372037369011917312225189206690900911413452117580234238220441616995,
  35526826712486371732266502984533111230494718355043515303475387438400926307360286501019149904550859586536208798863035155894915740752712822405409803198564459990342324914848471778918273901394630192263315739088301829332115951443855815547866892274966202427459659932772415429515690588,
  15786693782196818083551350338642006403531530172983509917460583673892925173058767931117683762363870871559543787029449062622965744750672893336430040586414824136117816607451601476711226697464429109019432817125859766904163798981315907475838476507180072927217591403095,
  2007214110193977918058971060177325121840611128799731175429139295520453462051160517852370371885537107127772598476927285819846602117947497916222958248960678326110394591488546966057794599510430699024648801425255769326258978794980756496092323994726719058,
  11876588389845562556766219874067170280764235142201123117699154471463465308257961331893677977083100919826961449952797518480709465828199609649339722352845851157890247076062909118782004081470465514831431747743972370389048741453387,
  959328242368399421396339683409717315504030504144716403383285530501415183828672513117793035977629901830088792711499075290917273946861868195151814469918408139145587787375713714624048322900509479750741042980956900689479,
  1083304288812618310375464746908467452215522393127235837267434002655384175750215545243716755719779998592858005224888232829779472210265985990370075124137613821307392303234200912956929636584740478035231247939,
  57928138180669196404497280078353824148049326796514869102180474556775549198720609672123651816070843020407370212449414086690370864399945900968302503180760925928339886619846785387321818145968703,
  365396598091214506876648753519926798443822603768083285973161770962499237241821515017516493793418895610433690554757606482302689979188994655662136955789475725388918664710213358589939260,
  751306267978148587941038342985562215954432218399869117236133469010287085344610803217321160466599641336812874168271328822191473602727317197127376958014044200848820887381560,
  14426403177709175623509642387382193462380747351879058425859741896400057995844187697520442675610089312093709601615797210435639798652370540228364347842532308516867638,
  6721910813110043135301898644042542599293774244123408912410741702447939188552945503745555996148468038267270384250347315711096082467970762786529863904405043,
  49998281577889963027825410945027605420355871770974983348848149710475359435778000008203900411031510212297466447081640710151119340342902612261080624,
  5830328405350568500637782312299687370466559031192077646897191751868260908794598330838719919964289338215770033249958701512869444156218925,
  319755599769709320939067763049787116156190618057445027891350066290952549021305500820702000013663767927132643532931815812372644394,
  357268443814479610151434044224591497510386384932279068593881151065407706684017988426168492116080662454429047630530086,
  36732935966019811763949993458505475057859527058196293486029447611515388447176969548946147173944684357408291,
  4183055368640380802979939077725265072492634988565353285347836255764740192310007549513477762591,
  7786803092902909769912357521624649002384989035250252104231645466818023655400088288796,
  26987099198233196932787722444203985213674413638319172196410289308182,
  23407577263844997599018702593747635552138425979408,
  5203073202804122578092121550084619,
  6082998902770714299862536,
  5665276123730437,
]
def dblH7Chunk_28 : List Nat := [
  59862584588858454908757561861477469779120250901712536286058127082664764063918240865531215281309941585416834015093786899057430253558479994770450315964587594643299806205990743396234434526769804429548865163831115366263241002758579411827575055351588021726651094832780593010665382769013541817492321682339598718541546441901087848618620965212419788402,
  40959644231082421069652816155041474198596370503098500119842091881531533895469019762437709820898491691234067528925512098246228966260147727212938673627156939690742795472555107797496550655827604415069008661528908516972193142618247942636239418158300230289263263385957984543761181785368523173927906914,
  35526826712486371732266502984533111230494718355043515303475387438399808407123727709119751918613390502376167894729013308588162576933199777076748206638881488024596785928945276012544062335787410516649528901794952260026982545304368746816242254650642467533155177631386202038103505500,
  15786693782196818083551350338642006403531530172983509917460583673892925173058767931117683762363870871559543787029449062622965744750672893336430040586414824136117816607451601476711226697464429109019432817125859766904163798981315908759967851436208024228734370203223,
  118886539896391673055631168858388307200308493731824125520300201055689660631570267747137398638995492645181665541573993718715083442004972089425087949801133931169370669958869041399105161755788932539255764500425714830068240961957670534351484069462595154,
  11876588715543982657817001153091236139807766581320376146496291034593552178328137853481704383431241508417551594255086169339458135486518078635888017203752088924738843133737361383623787271123941284874823069256652688164684887378507,
  91586858868419404478749305307408222585091229730450132160529938167299524345099696140392988185284446711008159648880947696307943345200390061848186164612851046185087175667643560590873035168924298950791667213355343414855,
  921617191168670612456442888664527940520540474196773591314619089321802249663049171816610999899493619318618127903895374746373633705736155996060816341053833657185483983288713211740004083058128381671171425859,
  8934952037955216844554665445280640130807163393918617105157672898551061271238094959807255266644687247638440032443625172023030819302090663704997832245449537139494180847220244991235279325855295,
  16632510457709461177406478494342570099091283316465147557553900643711123157124415102695654727590144937515778214579214477830879647615969610576639400668336464638770421688262661550116412,
  336166719368362572660429496498774546628184645141760833564399590781121044337120150799064290181209947800443931491094741663077830966955343950438492447833179962352289429888568,
  14426403177709175739014481808555008035570812628140289846885218896462189740147363814783086176820343330921029159641140160669774401611168391495038551182420903655642678,
  6721910813110043135301898644042542599293774244123408912410741702447939188552945503745555996148468038267270384250347315709811953093041734835228347159193139,
  40587305536883773790680409522605602269870039582936615118271884328192233962236767837911016531725270965517648295465061256794106560609833383394018864,
  258973420455181542836351061284515225496319854975057612093027957023705811352465150496350755693838480600018479837092659601632419666131420717,
  46039905318717730115552331195056284270491031463918166585543976972758497170576657274122272994884284740976173099615408057128534570,
  290816023852775579997858370052005844769328739910129141109200705878677171331030387224107794695364924160900156510703142,
  204294006888682622488206288192194766286985659954857953926465515584167134705338700681032831528581667091383843,
  4183055368640380802979939077725265072492634988565353285347834971635365263282056247996732559903,
  7786803092902909731157356969827767569919530748761778067505823514826326853784684947996,
  182776467215304225723053960863976854207067553012186013951879808533,
  19001662863269650359781445312321534656218623116816,
  77950426461347263193778109278062091,
  3635647482422666574431752,
  5508850801156,
]
def dblH7Chunk_29 : List Nat := [
  57089409436090903195149957524754972247238398458206688200052382548012508453291169038325515061674062333504518523305689715440206769522171015520525279965007395408244750978625407616873788168856998485854538924393958803573845239354987251161900893086773786120877023519718399823682037643562203098376881850221888810636156011603425952854633186594416,
  1861161932051945133589419755260576763343604289940963096445315315795806243825524264548343605168517524602254955498585217248384348768618572177149024850283469774726442864705551696518150056836126769265265038594338297318148931921219779161729717195436674355590632469743455869300710470315920248200241350242,
  35526826712486371724578805751837101869292091120464526740009622080289801860422413730387589279578208497022922578390649487605091759547073753377627371204574898924775894858999951741436099638194925783637930372099511883190746334380469833231178684540837829864405765086331493245304966748,
  945395198119481606657410236041274631586801987420655132490109703010822638740199511940306304809318046723206932820727235069851443509835727166126882853484957670042458337623932054512077708220024543603908763084145924067929339191736979756298304359772561656448179570214487,
  14021400735761362896531995597097314602677486581873587898158202001463289836763316168903337659426264518998057753624217657532417622873023911628774437447089985476309469181404118165979400420584488206746775366242505776713077325703458193255192112192816722,
  23738712174673577294590086849605716769733624850701132695999891329243218360300866654340346048674465410893704656254496234964978404254721134604919868818876171138309904469511192723094653712134063808996370359453833355758788442784331,
  10801694215702411890348430346482173518565318902075091793949505034850224286063229992570746255699454336127258530645099124277665659714122942214095964547513701240190449334158216898378638126021840545896900608306324290119,
  926367523016355463348007767282844086532516328917636524573035506872195436428484896416204442087725648496340193504569421907252852615464317683125018227029861392628959117309207220186125730904970285334774416963,
  57928138180669196404082140529793245002396534160465071697782042410098828227280303007069025289138794341527707740745638900658263228030696343362566645254909678415914824703313759559796541434464831,
  16632510457709461310574491749173383436831004349779543770516383682825657717657832807118220414760565351972213014341235447457120597803385191499259463307394656012008085699848497118842428,
  64170262342324932608194185035919772657084921983705390144295446835735072307652314787189873470637439911611804217918433079504945416289833271754654975861845479420497636408888,
  7217596777234100828817739440717366424163398270129377160386270590885736558780361187963174296481682016995253839638356263716498306629320420232162060659374260509214262,
  295165021322151639325987787742362682832610640883075279556577118951945397953393346567550193979104210153602031338935984998833946429485014493091358315569492531,
  40587305536883773790532330405925077277272784631471612088891595077874200251832373401683755822190974558082348658168711624636781009907804550595610160,
  258973420455181542836351061284515227712003660530774825699834791879650666208681505441619190741230278290822188306655376273715846100744668717,
  43366596405832217992469382107147615991684378464085081075363265550613215700556406805169847654312744817484595902016396099405440554,
  4938480252644557095579007260801687295503478150090095849379744915855444920978844376282161812173207970890762934027814,
  8977572737946872392793922636532429017393774743171923988149377602986140615541925650734829852906173252130,
  8361016156102411760495841291665751787915793483350531143314070064693727834963057804665458158111,
  7786803092902909793502310855475634677874104572676481105083456845641854236950138678812,
  3299848935188890689123401972196479641575237465044133426462548501,
  19001662863269650359781445312321534656218630467088,
  15592737518644366902855740193112587,
  6057045511582193355329032,
  5517447035396,
]
def dblH7Chunk_30 : List Nat := [
  1681957910069780831111583131122659128389661045145730018856821850973800107778074555830880011611437501364219313594820873197334695715139060657868828490068117612009108946329930146968616034251719620567310704814961619531559956875807985067199884141313098730338769499404843984146308313900842236496204942714343386025906348590889601600395611655295600,
  40959643097817123384891370619117163888152319275442157661057729761172300601676567532096890135740981850561155699359728770478837414675597204074672469636381590527940567283970116485882739080270775187197130038402470278599842294534067700560189836559055727598167442885975048563577021622857336392357252706,
  35526828529587815690231566841670683817171498476585259121095010435367215675887653065427100472644958940068419941375805269068372337902339114794770212157653356865432669538996548087048040058343575982659596507571376453609418072677035291454861039142073347478289169623352575471125142108,
  535748206799975040991454115262736326645247557987583100222199911491478374859271859249972933283665040700814401708967499003662976961161751604523606675954809491721811666114560113948427375374874700620671175703003596613973221487290514317829875620124012331932090607076951,
  13371849761735308548480983349892916300466047844499104460382089623390241815155043374491855171343674443305756346473397248468515377985096792064739248515418025001608584762556753561671502153969485748841303742483613602538147824612289342737773233744,
  23182336442319467201526892329619718361533312465505482649042370730180660465142251555381696683972102426336098224255674808358083502077982494262253417419475258959324006375939080041904050055095935602865664076833256131475763367498,
  10801694511923399348067506392081883077305762145734093925934086996923200154929955371266487169036681498027237655491022224459734872310168190137635730139465318734542361523009883071147569311902717931819666344827197962823,
  333396927600295508871162175855833952644725514665473862641693858386675577291648407996914505880902617153625621382442031372955447510233798681545362862761347645242995918959626911214212076792556156359498794563,
  535074719802114027005152806806877293573572529808838115283494703015796937626951544927040184345285347436292769660747858836685987604125339303543869955988192510532278609941368606503355752214704703,
  8321322764254617290995208778535536168594743162756601332496339192088310300890416493521102182786583357521464152836384168614911304154906090430184673995859451794095636394760382000924220,
  453225916915253583796777419026355615381264633040189995745234022914378795109553607009533655901924108661128294775324935272227018312520735856764129721638566975430958911151672,
  7217596777234100828817739440717366424163398268729290366709766032779315489357919625764352127198593046214800701886148799403757341211125074070102424935217205227826742,
  43580287478418882545846689148015252514449133014273602804096251416601473697795919087174699477856636007796187637109024793642086260854887177960321018493689395,
  40587305536883773790590505910850129842610246735883825101229263339469178942043815395291791891264839198819392204050514288718030749611994392672875056,
  37799873889315662710629784988803418604536018877231157494962107695818165282008021918973900872958145072234466947116946109378809631438770733,
  35203875870737864366259309989036998242614487640825537818536370646564352278048715265077406677119587571862736106297465347973842474,
  219359019588678242820975916539935721758547074631296993534046560826222363873890650045280670257949228495915523347563046,
  4491521501416914883446264420725603889821734119188381579813776796894745360702715302194607964877693650466,
  183681643717795930038678771534395174028929865460635052478019644930000152534982623979658652157471,
  25257542244324583285066673332466608521783387428522960308584727403600552455354934363676,
  182776467215304225723053960863976854207067553012186013951887158805,
  2862162629033909758308119209551109068870454799,
  81848457013649659467056585848655371,
  3643919702108316142405128,
  5523897883140,
]
def dblH7Chunk_31 : List Nat := [
  57089409436090903207503610680718749201314156687579914832690799181654809228858464099263772157446049778504525892114534042343865018433970089339449624170522881993325480354272966001896177928843373998725756552157757605762686317965616367448579221002193709378765813592763001075725297641940644889479901718156017031468202022701808631359625847511664,
  163663905328011697405517304121263235669181934957787332972391650341721318168263201509522317947232225933789911863939597946406156812828338315221766221938398974964107779482189471274561783752405487188073319813153083387563862674641565134752732410750687387713171446093190492092808203541772974489279067746,
  1285855944185554577131523588146345221197156898201967864526751616635643174090683819911473368483737450761665170667201747592507552519158893524213956765365987378519164513272202472038719558527311740680474303746256270967373835104999570952155540334720580712660666856198037224079648319068,
  535748206799975040991454115262736326645247557987583100222199911491478374859271859249972933283665040700814401708967499003662976961161751604523606675954809491721813881798365669665640982181709556565526031919358541882408268879088205121538345182840684415358525220324951,
  13371849761735308548480983349892916300466047844499104460382089623390241815155043374491855171343674443305756346473399927065876016291188202621375106138935226069151499356816112225246601832873771470039615177855870515927401194975605437706344072784,
  11598230849458557094045794413465878380508189278695272609050232988684318421734414838883173338730252128110349228682357228599639424337504414972544838609489302583575913689802358629006320790019871631242632283463200035270347982410,
  10801694215702411890348430346482173518565318902075090282772469274585514906809055449184226186557591892025632744027078996169753300601667542995708092911682519317436579705084068617871065243463407814834433194184269192775,
  9593831698586551764987650942925406725940482214852206438049599505685583486514950820428648958440672844002224499350393331856881759115219535185278154081379332715215599260573243540277584596187190495544898,
  75758874020586858078185231571430323794849610807826406492971428917185395767074547150680507413687718992089325728480147748947671514306687370046330260082808541117961366259963881779266423298732607,
  49844844282148694288918405982045401671850210459005047607750740379568304110999660178569388605962683042250029303524038378106669803003432227671058046902488775653701900097093375080007228,
  64170262342324932418305559819813916455726584288468314953492534085474337813579986815878634429429113147761783300589573287854668114790529149386579493331247376424882356992568,
  14426403177709175695310002103956639691841833871728040418507007080776949742184017646550738000372231329996672160224606064032294561208869973420788453864477628244705846,
  43580287478418882545846689148015252514449133014273602804096251416601473697795919087174699477856636007796187637109024793643370390229816205911622535272489523,
  40587305536883773790532330405925078661818994849085111036646536832151821489076828063757231687907835407586046534909666035063323811649978060693844528,
  37799873889315662710491875564609726217829421750709053211744497602688335116796543264467041773899434654118817912571794935163837866771784237,
  44960845037810283315969073432672152607901397913982584556195290012459469893141266869260032220285090243632157697109689735240233,
  32017738586307918345716621920651144569581523962947083908162832589790054280614627596714446361677472108730683561608742,
  8977572737946872334513855772927700323087965253220112941190854996128041326872804659798924752453045849634,
  27120079479178131704508529426475986773466436906678525426071088080231304484994664381888803389983,
  25257542244324583285066673332466608521783387428522960308584727403600552455354941713948,
  3222508637397718788031070097931566509849049696232972392346132,
  2795080692415927471759617989432739465528846,
  20790104983210431298895584179131915,
  6066497171092955634601480,
  5532496214532,
]
def dblH7Chunk : Fin 32 → List Nat
  | ⟨0, _⟩ => dblH7Chunk_0
  | ⟨1, _⟩ => dblH7Chunk_1
  | ⟨2, _⟩ => dblH7Chunk_2
  | ⟨3, _⟩ => dblH7Chunk_3
  | ⟨4, _⟩ => dblH7Chunk_4
  | ⟨5, _⟩ => dblH7Chunk_5
  | ⟨6, _⟩ => dblH7Chunk_6
  | ⟨7, _⟩ => dblH7Chunk_7
  | ⟨8, _⟩ => dblH7Chunk_8
  | ⟨9, _⟩ => dblH7Chunk_9
  | ⟨10, _⟩ => dblH7Chunk_10
  | ⟨11, _⟩ => dblH7Chunk_11
  | ⟨12, _⟩ => dblH7Chunk_12
  | ⟨13, _⟩ => dblH7Chunk_13
  | ⟨14, _⟩ => dblH7Chunk_14
  | ⟨15, _⟩ => dblH7Chunk_15
  | ⟨16, _⟩ => dblH7Chunk_16
  | ⟨17, _⟩ => dblH7Chunk_17
  | ⟨18, _⟩ => dblH7Chunk_18
  | ⟨19, _⟩ => dblH7Chunk_19
  | ⟨20, _⟩ => dblH7Chunk_20
  | ⟨21, _⟩ => dblH7Chunk_21
  | ⟨22, _⟩ => dblH7Chunk_22
  | ⟨23, _⟩ => dblH7Chunk_23
  | ⟨24, _⟩ => dblH7Chunk_24
  | ⟨25, _⟩ => dblH7Chunk_25
  | ⟨26, _⟩ => dblH7Chunk_26
  | ⟨27, _⟩ => dblH7Chunk_27
  | ⟨28, _⟩ => dblH7Chunk_28
  | ⟨29, _⟩ => dblH7Chunk_29
  | ⟨30, _⟩ => dblH7Chunk_30
  | ⟨_, _⟩ => dblH7Chunk_31

def W_DblH7N4E1N4E2 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ dblH7Chunk c ∧ w = decWord (unpack55Word v)

def B_DblH7N4E1N4E2 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ dblH7Chunk c ∧ w = invWord (decWord (unpack55Word v))

theorem DblH7N4E1N4E2_inv_iff (w : Word) : B_DblH7N4E1N4E2 w ↔ W_DblH7N4E1N4E2 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; exact ⟨c, v, hm, invWord_invWord _⟩
  · rintro ⟨c, v, hm, heq⟩; exact ⟨c, v, hm, by rw [← invWord_invWord w, heq]⟩

def checkDblH7Packed (v : Nat) : Bool := checkJointNfa4Only m4_15 dblH7Nfa4OpNat v

def dblObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 37, .neg 45, .pos 1, .pos 37, .neg 44, .neg 65, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1]
  | ⟨_, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .neg 37, .neg 45, .neg 52, .neg 60, .pos 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 88, .pos 1, .pos 59, .neg 37, .neg 45, .neg 52, .pos 1, .pos 45, .pos 37, .neg 57, .neg 68, .neg 123, .neg 139, .neg 1, .pos 13, .neg 12, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 37, .neg 45, .pos 1, .pos 37, .neg 44, .neg 65, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1]
def dblObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 60, .pos 52, .pos 45, .pos 37, .neg 78, .neg 1, .pos 127, .pos 78, .neg 77, .neg 89, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .neg 37, .neg 45, .neg 52, .neg 60, .pos 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 88]
  | ⟨1, _⟩ => [.pos 282, .pos 232, .pos 65, .pos 44, .neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 89, .pos 77, .neg 78, .neg 199]
  | ⟨_, _⟩ => [.pos 109, .pos 96, .pos 65, .pos 44, .neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def dblObsM1 : Word := [.pos 1]
def dblObsM2 : Word := [.pos 44]
def dblObsM3 : Word := [.neg 37]
def dblObsPre : Word := [.pos 3, .neg 15]
def dblObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def dblObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 37, .neg 45, .neg 52, .pos 1, .pos 45, .pos 37, .neg 57, .neg 68, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13]
  | ⟨_, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 44, .neg 1, .pos 65, .pos 44, .neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 12, .neg 13]
def dblObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 60, .pos 52, .pos 45, .pos 37, .neg 78, .neg 1, .pos 127, .pos 78, .neg 77, .neg 89, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .neg 37, .neg 45, .neg 52, .neg 60, .pos 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 88]
  | ⟨1, _⟩ => [.pos 194, .pos 164, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 89, .pos 77, .neg 78, .neg 145]
  | ⟨_, _⟩ => [.pos 139, .pos 123, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def dblObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 65]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 37, .neg 45, .neg 52, .pos 1, .pos 45, .pos 37, .neg 57, .neg 68, .pos 1, .pos 57, .neg 37, .neg 45, .pos 1, .pos 37, .neg 44, .neg 65, .neg 96, .neg 109, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 65]
  | ⟨_, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 44, .neg 1, .pos 65]
def dblObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 89, .pos 77, .neg 78, .neg 234, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13]
  | ⟨1, _⟩ => [.neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_, _⟩ => [.neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 12, .neg 13, .pos 1, .pos 139, .pos 123, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def dblObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 65, .pos 44]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 37, .neg 45, .neg 52, .pos 1, .pos 45, .pos 37, .neg 57, .neg 68, .pos 1, .pos 57, .neg 37, .neg 45, .pos 1, .pos 37, .neg 44, .neg 65, .neg 96, .neg 109, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 65, .pos 44]
  | ⟨_, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 44, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 65, .pos 44]
def dblObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 89, .pos 77, .neg 78, .neg 234]
  | ⟨1, _⟩ => [.neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_, _⟩ => [.neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 12, .neg 13, .pos 1, .pos 139, .pos 123, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]

section
set_option maxRecDepth 8192

private theorem dblH7Chunk_0_ok : dblH7Chunk_0.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_1_ok : dblH7Chunk_1.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_2_ok : dblH7Chunk_2.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_3_ok : dblH7Chunk_3.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_4_ok : dblH7Chunk_4.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_5_ok : dblH7Chunk_5.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_6_ok : dblH7Chunk_6.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_7_ok : dblH7Chunk_7.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_8_ok : dblH7Chunk_8.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_9_ok : dblH7Chunk_9.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_10_ok : dblH7Chunk_10.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_11_ok : dblH7Chunk_11.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_12_ok : dblH7Chunk_12.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_13_ok : dblH7Chunk_13.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_14_ok : dblH7Chunk_14.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_15_ok : dblH7Chunk_15.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_16_ok : dblH7Chunk_16.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_17_ok : dblH7Chunk_17.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_18_ok : dblH7Chunk_18.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_19_ok : dblH7Chunk_19.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_20_ok : dblH7Chunk_20.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_21_ok : dblH7Chunk_21.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_22_ok : dblH7Chunk_22.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_23_ok : dblH7Chunk_23.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_24_ok : dblH7Chunk_24.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_25_ok : dblH7Chunk_25.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_26_ok : dblH7Chunk_26.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_27_ok : dblH7Chunk_27.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_28_ok : dblH7Chunk_28.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_29_ok : dblH7Chunk_29.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_30_ok : dblH7Chunk_30.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_31_ok : dblH7Chunk_31.all checkDblH7Packed = true := Eq.refl true
private theorem dblH7Chunk_all_ok (c : Fin 32) : (dblH7Chunk c).all checkDblH7Packed = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact dblH7Chunk_0_ok
  | 1, _ => exact dblH7Chunk_1_ok
  | 2, _ => exact dblH7Chunk_2_ok
  | 3, _ => exact dblH7Chunk_3_ok
  | 4, _ => exact dblH7Chunk_4_ok
  | 5, _ => exact dblH7Chunk_5_ok
  | 6, _ => exact dblH7Chunk_6_ok
  | 7, _ => exact dblH7Chunk_7_ok
  | 8, _ => exact dblH7Chunk_8_ok
  | 9, _ => exact dblH7Chunk_9_ok
  | 10, _ => exact dblH7Chunk_10_ok
  | 11, _ => exact dblH7Chunk_11_ok
  | 12, _ => exact dblH7Chunk_12_ok
  | 13, _ => exact dblH7Chunk_13_ok
  | 14, _ => exact dblH7Chunk_14_ok
  | 15, _ => exact dblH7Chunk_15_ok
  | 16, _ => exact dblH7Chunk_16_ok
  | 17, _ => exact dblH7Chunk_17_ok
  | 18, _ => exact dblH7Chunk_18_ok
  | 19, _ => exact dblH7Chunk_19_ok
  | 20, _ => exact dblH7Chunk_20_ok
  | 21, _ => exact dblH7Chunk_21_ok
  | 22, _ => exact dblH7Chunk_22_ok
  | 23, _ => exact dblH7Chunk_23_ok
  | 24, _ => exact dblH7Chunk_24_ok
  | 25, _ => exact dblH7Chunk_25_ok
  | 26, _ => exact dblH7Chunk_26_ok
  | 27, _ => exact dblH7Chunk_27_ok
  | 28, _ => exact dblH7Chunk_28_ok
  | 29, _ => exact dblH7Chunk_29_ok
  | 30, _ => exact dblH7Chunk_30_ok
  | 31, _ => exact dblH7Chunk_31_ok
  | _ + 32, h => omega

private theorem dbl_obs_diag : ∀ i : Fin 3, W_DblH7N4E1N4E2 (dblObsU i ++ dblObsV i)
  | ⟨0, _⟩ => ⟨⟨22, by decide⟩, dblH7Chunk_22[17]'(by decide), List.getElem_mem (l := dblH7Chunk_22) (n := 17) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨17, by decide⟩, dblH7Chunk_17[5]'(by decide), List.getElem_mem (l := dblH7Chunk_17) (n := 5) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨26, by decide⟩, dblH7Chunk_26[5]'(by decide), List.getElem_mem (l := dblH7Chunk_26) (n := 5) (by decide), by rfl⟩
private theorem dbl_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_DblH7N4E1N4E2 (dblObsU i ++ dblObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨4, by decide⟩, dblH7Chunk_4[10]'(by decide), List.getElem_mem (l := dblH7Chunk_4) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨21, by decide⟩, dblH7Chunk_21[19]'(by decide), List.getElem_mem (l := dblH7Chunk_21) (n := 19) (by decide), by rfl⟩
  · exact ⟨⟨18, by decide⟩, dblH7Chunk_18[14]'(by decide), List.getElem_mem (l := dblH7Chunk_18) (n := 14) (by decide), by rfl⟩
private theorem dbl_obs_ann :
    ∀ i : Fin 3, B_DblH7N4E1N4E2 (dblObsU i ++ (dblObsM1 ++ (dblObsM1 ++ (dblObsM1 ++ (dblObsM2 ++ (dblObsM3 ++ dblObsTail))))))
  | ⟨0, _⟩ => ⟨⟨31, by decide⟩, dblH7Chunk_31[21]'(by decide), List.getElem_mem (l := dblH7Chunk_31) (n := 21) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨12, by decide⟩, dblH7Chunk_12[18]'(by decide), List.getElem_mem (l := dblH7Chunk_12) (n := 18) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨12, by decide⟩, dblH7Chunk_12[9]'(by decide), List.getElem_mem (l := dblH7Chunk_12) (n := 9) (by decide), by rfl⟩
private theorem dbl_obs_pre : W_DblH7N4E1N4E2 (dblObsPre ++ dblObsTail) :=
  ⟨⟨22, by decide⟩, dblH7Chunk_22[23]'(by decide), List.getElem_mem (l := dblH7Chunk_22) (n := 23) (by decide), by rfl⟩
private theorem dbl_obs_p1_diag : ∀ i : Fin 3, W_DblH7N4E1N4E2 ((dblObsP1 i ++ dblObsM1) ++ dblObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨22, by decide⟩, dblH7Chunk_22[17]'(by decide), List.getElem_mem (l := dblH7Chunk_22) (n := 17) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨14, by decide⟩, dblH7Chunk_14[9]'(by decide), List.getElem_mem (l := dblH7Chunk_14) (n := 9) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨24, by decide⟩, dblH7Chunk_24[12]'(by decide), List.getElem_mem (l := dblH7Chunk_24) (n := 12) (by decide), by rfl⟩
private theorem dbl_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_DblH7N4E1N4E2 ((dblObsP1 i ++ dblObsM1) ++ dblObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨1, by decide⟩, dblH7Chunk_1[16]'(by decide), List.getElem_mem (l := dblH7Chunk_1) (n := 16) (by decide), by rfl⟩
  · exact ⟨⟨16, by decide⟩, dblH7Chunk_16[18]'(by decide), List.getElem_mem (l := dblH7Chunk_16) (n := 18) (by decide), by rfl⟩
  · exact ⟨⟨18, by decide⟩, dblH7Chunk_18[12]'(by decide), List.getElem_mem (l := dblH7Chunk_18) (n := 12) (by decide), by rfl⟩
private theorem dbl_obs_p2_diag : ∀ i : Fin 3, W_DblH7N4E1N4E2 ((dblObsP2 i ++ dblObsM2) ++ dblObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨21, by decide⟩, dblH7Chunk_21[6]'(by decide), List.getElem_mem (l := dblH7Chunk_21) (n := 6) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨18, by decide⟩, dblH7Chunk_18[14]'(by decide), List.getElem_mem (l := dblH7Chunk_18) (n := 14) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨24, by decide⟩, dblH7Chunk_24[12]'(by decide), List.getElem_mem (l := dblH7Chunk_24) (n := 12) (by decide), by rfl⟩
private theorem dbl_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_DblH7N4E1N4E2 ((dblObsP2 i ++ dblObsM2) ++ dblObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨11, by decide⟩, dblH7Chunk_11[22]'(by decide), List.getElem_mem (l := dblH7Chunk_11) (n := 22) (by decide), by rfl⟩
  · exact ⟨⟨18, by decide⟩, dblH7Chunk_18[15]'(by decide), List.getElem_mem (l := dblH7Chunk_18) (n := 15) (by decide), by rfl⟩
  · exact ⟨⟨26, by decide⟩, dblH7Chunk_26[5]'(by decide), List.getElem_mem (l := dblH7Chunk_26) (n := 5) (by decide), by rfl⟩
private theorem dbl_obs_p3_diag : ∀ i : Fin 3, W_DblH7N4E1N4E2 ((dblObsP3 i ++ dblObsM3) ++ dblObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨16, by decide⟩, dblH7Chunk_16[8]'(by decide), List.getElem_mem (l := dblH7Chunk_16) (n := 8) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨18, by decide⟩, dblH7Chunk_18[14]'(by decide), List.getElem_mem (l := dblH7Chunk_18) (n := 14) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨12, by decide⟩, dblH7Chunk_12[9]'(by decide), List.getElem_mem (l := dblH7Chunk_12) (n := 9) (by decide), by rfl⟩
private theorem dbl_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_DblH7N4E1N4E2 ((dblObsP3 i ++ dblObsM3) ++ dblObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨11, by decide⟩, dblH7Chunk_11[22]'(by decide), List.getElem_mem (l := dblH7Chunk_11) (n := 22) (by decide), by rfl⟩
  · exact ⟨⟨18, by decide⟩, dblH7Chunk_18[15]'(by decide), List.getElem_mem (l := dblH7Chunk_18) (n := 15) (by decide), by rfl⟩
  · exact ⟨⟨26, by decide⟩, dblH7Chunk_26[5]'(by decide), List.getElem_mem (l := dblH7Chunk_26) (n := 5) (by decide), by rfl⟩
end

/-- `[机证]` 11TH ATLAS FAMILY `DblH7_n4e1_n4e2(2693)` (`1,620` UNFILTERED WORDS) HAS `4 <= r_K` OVER EVERY `[FieldK K]`! -/
theorem theorem_DblH7N4E1N4E2_rK_ge_4_every_field (K : Type) [FieldK K] :
    utDblH7N4E1N4E2.isClosed 0 = true ∧
    utDblH7N4E1N4E2.astSize = 79 ∧
    (∀ w, B_DblH7N4E1N4E2 w ↔ W_DblH7N4E1N4E2 (invWord w)) ∧
    (∀ w, W_DblH7N4E1N4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_DblH7N4E1N4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_DblH7N4E1N4E2 B_DblH7N4E1N4E2) := by
  have htri3 := (theorem_triangular_Km_rank_ge_m K 3 W_DblH7N4E1N4E2 B_DblH7N4E1N4E2 dblObsU dblObsV
    dbl_obs_diag dbl_obs_upper).1
  have hno3 : ∀ rep : LinearRep K 3, ¬ SignedPromiseCertifies rep W_DblH7N4E1N4E2 B_DblH7N4E1N4E2 :=
    theorem_semigroup_invertibility_rank_gt_3factors K W_DblH7N4E1N4E2 B_DblH7N4E1N4E2
      dblObsU dblObsV dbl_obs_diag dbl_obs_upper
      dblObsM1 dblObsM2 dblObsM3 dblObsPre dblObsTail dbl_obs_ann dbl_obs_pre
      dblObsP1 dblObsQ1 dbl_obs_p1_diag dbl_obs_p1_upper
      dblObsP2 dblObsQ2 dbl_obs_p2_diag dbl_obs_p2_upper
      dblObsP3 dblObsQ3 dbl_obs_p3_diag dbl_obs_p3_upper
  refine ⟨utDblH7N4E1N4E2_isClosed, utDblH7N4E1N4E2_astSize, DblH7N4E1N4E2_inv_iff, ?_, ?_, ?_⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_15 dblH7Nfa4OpNat (List.all_eq_true.mp (dblH7Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_15 dblH7Nfa4OpNat (List.all_eq_true.mp (dblH7Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · intro r hr rep hcert
    by_cases hr3 : r < 3
    · exact htri3 r hr3 rep hcert
    · have heq : r = 3 := by omega
      subst heq
      exact hno3 rep hcert

/-- `[机证]` 11TH ATLAS FAMILY CROWN JEWEL (`DblH7_n4e1_n4e2(2693)`, `1,620` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, EXACT Side-B `4 = r_K = r_+ = r_NFA` holds! -/
theorem theorem_DblH7N4E1N4E2_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utDblH7N4E1N4E2.isClosed 0 = true ∧
    utDblH7N4E1N4E2.astSize = 79 ∧
    (∀ w, B_DblH7N4E1N4E2 w ↔ W_DblH7N4E1N4E2 (invWord w)) ∧
    (∀ w, W_DblH7N4E1N4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_DblH7N4E1N4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_DblH7N4E1N4E2 B_DblH7N4E1N4E2) ∧
    SignedPromiseCertifies (nfaToNonNeg K dblH7NFA4).rep W_DblH7N4E1N4E2 B_DblH7N4E1N4E2 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_DblH7N4E1N4E2 B_DblH7N4E1N4E2) ∧
    NonNegPromiseCertifies (nfaToNonNeg K dblH7NFA4) W_DblH7N4E1N4E2 B_DblH7N4E1N4E2 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_DblH7N4E1N4E2 B_DblH7N4E1N4E2) ∧
    NFAPromiseCertifies dblH7NFA4 W_DblH7N4E1N4E2 B_DblH7N4E1N4E2 := by
  have hbase := theorem_DblH7N4E1N4E2_rK_ge_4_every_field K
  have h4 := hbase.2.2.2.2.2
  have hnfa : NFAPromiseCertifies dblH7NFA4 W_DblH7N4E1N4E2 B_DblH7N4E1N4E2 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_15 dblH7Nfa4OpNat (List.all_eq_true.mp (dblH7Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 dblH7Nfa4OpNat (unpack55Word v) hpd.1).mp hc.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_15 dblH7Nfa4OpNat (List.all_eq_true.mp (dblH7Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 dblH7Nfa4OpNat (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2] at ht; cases ht
  have hnn := theorem_nfa_compiles_to_nonneg K dblH7NFA4 W_DblH7N4E1N4E2 B_DblH7N4E1N4E2 hnfa
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    h4, hnn,
    fun r hr nn hcert => h4 r hr nn.rep hcert, hnn,
    fun r hr A hA => h4 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W_DblH7N4E1N4E2 B_DblH7N4E1N4E2 hA),
    hnfa⟩

end Track59EDblH7
