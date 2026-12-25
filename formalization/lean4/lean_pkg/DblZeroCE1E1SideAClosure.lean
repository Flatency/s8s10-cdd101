/-!
# Sprint 62E Pillar 2A (17th Atlas Family) + Pillar 1 (`W[734]` `Y21` Bottleneck):
# `DblZeroC_k4e1_k5e1(1864)` (`62`c / `76` AST, `1,174` Unfiltered Words)
# Exact Side-A Closure `r_K = 3 < 4 = r_+ = r_NFA` Over Every `[OrderedFieldK K]` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* Certifies the 17th Global Unfiltered Atlas family `utDblZeroCK4E1K5E1` (`62` cells / `76` AST,
  double zero-Church pure-`e1`, `587` pos + `587` neg = `1,174` unfiltered words),
  proving exact Side-A separation `r_K = 3 < 4 = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`
  with an explicit exact order-4 `SL_3(Z)` relation `M[-1]^4 = I_3` (`rfl`, zero extra foundations).
* Also machine-proves Sprint 62E Pillar 1's universal Boolean-rank `>= 3` obstruction
  `theorem_CplH7jK1_W735_Y21_boolRank_ge_3` on `W[734]`'s newly discovered `21`-letter
  upper-triangular fooling block `Y21` inside `Cpl_H7jK1_n4e1(2084)` (`W = 735`).
-/

namespace Track62EDblZeroCE1E1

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
-- SECTION 6: 17TH ATLAS FAMILY `DblZeroC_k4e1_k5e1(1864)` (`62`c / `76` AST, `1,174` WORDS)
--   EXACT Side A `r_K = 3 < 4 = r_+ = r_NFA` OVER EVERY `[OrderedFieldK K]`
-- ============================================================================

/-- Zero-Church `k = 4, end = 1` body (`utZeroC4E1Body`): ZERO Church numerals! -/
def utZeroC4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))

/-- Zero-Church `k = 5, end = 1` body (`utZeroC5E1Body`): ZERO Church numerals! -/
def utZeroC5E1Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.var 0)))))) (.app (.var 1) (.var 0))))))))))

/-- Left-associated 5-fold self-application chain on De Bruijn variable `idx`. -/
def utLeftChain5 (idx : Nat) : UTerm :=
  .app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)

/-- `62`-cell / `76`-AST closed UTLC term `utDblZeroCK4E1K5E1` (double zero-Church pure-`e1`). -/
def utDblZeroCK4E1K5E1 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain5 1) (utLeftChain5 0))) utZeroC5E1Body)) utZeroC4E1Body

theorem utDblZeroCK4E1K5E1_isClosed : utDblZeroCK4E1K5E1.isClosed 0 = true := rfl
theorem utDblZeroCK4E1K5E1_astSize : utDblZeroCK4E1K5E1.astSize = 76 := rfl

/-- 7-vertex, 12-edge `H_7` conflict graph inside `DblZeroC_k4e1_k5e1(1864)` (`chi = 4`, directed `K_3` on `(0, 2, 3)`). -/
def Dz45H7Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 2) ∨
  (i = 0 ∧ j = 3) ∨
  (i = 0 ∧ j = 5) ∨
  (i = 0 ∧ j = 6) ∨
  (i = 1 ∧ j = 2) ∨
  (i = 1 ∧ j = 4) ∨
  (i = 1 ∧ j = 6) ∨
  (i = 2 ∧ j = 3) ∨
  (i = 4 ∧ j = 2) ∨
  (i = 4 ∧ j = 6) ∨
  (i = 5 ∧ j = 3) ∨
  (i = 6 ∧ j = 5)

theorem dz45H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, Dz45H7Edge i j → c i ≠ c j) : False := by
  have n02 : (c 0).val ≠ (c 2).val := fun h => hc 0 2 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n03 : (c 0).val ≠ (c 3).val := fun h => hc 0 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => hc 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n14 : (c 1).val ≠ (c 4).val := fun h => hc 1 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n16 : (c 1).val ≠ (c 6).val := fun h => hc 1 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n23 : (c 2).val ≠ (c 3).val := fun h => hc 2 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n42 : (c 4).val ≠ (c 2).val := fun h => hc 4 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n46 : (c 4).val ≠ (c 6).val := fun h => hc 4 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n53 : (c 5).val ≠ (c 3).val := fun h => hc 5 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have n65 : (c 6).val ≠ (c 5).val := fun h => hc 6 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩)))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_Dz45H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, Dz45H7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
    exact (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge 0 2 (Or.inl ⟨rfl, rfl⟩)
        · exact hedge 0 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact hedge 2 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v Dz45H7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact dz45H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def dz45H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .neg 40, .neg 49, .neg 56, .pos 1, .pos 49, .pos 40, .neg 55, .neg 76, .pos 1, .pos 55, .neg 40, .neg 49, .pos 1, .pos 40, .neg 48, .neg 61, .neg 97, .pos 1, .pos 61, .pos 48, .neg 40, .neg 1, .pos 49, .pos 40, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 48, .neg 1, .pos 61, .pos 48, .neg 40, .neg 1, .pos 49, .pos 40, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .neg 40, .neg 49, .neg 56, .pos 1, .pos 49, .pos 40, .neg 55, .neg 76, .pos 1, .pos 55, .neg 40, .neg 49, .pos 1, .pos 40, .neg 48, .neg 61, .neg 97, .neg 1, .neg 1, .pos 4, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .neg 40, .neg 49, .neg 56, .pos 1, .pos 49, .pos 40, .neg 55, .neg 76, .pos 1, .pos 55, .neg 40, .neg 49, .pos 1, .pos 40, .neg 48, .neg 61, .neg 97, .pos 1, .pos 61, .pos 48, .neg 40, .neg 1, .pos 49, .pos 40, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨6, _⟩ => [.pos 186, .pos 166, .neg 167, .neg 213, .neg 1]
  | ⟨_ + 7, h⟩ => by omega
def dz45H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 15, .neg 4, .pos 1, .pos 1, .pos 56, .pos 49, .pos 40, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨2, _⟩ => [.pos 8, .neg 4]
  | ⟨3, _⟩ => [.pos 15, .neg 4, .pos 1, .pos 1, .pos 109, .pos 76, .pos 55, .neg 40, .neg 49, .neg 1, .pos 56, .pos 49, .pos 40, .neg 68, .neg 1, .pos 89, .pos 68, .neg 40, .neg 49, .neg 56, .neg 1, .pos 63, .pos 56, .pos 49, .pos 40, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨4, _⟩ => [.pos 14, .neg 15, .pos 1, .pos 63, .pos 56, .pos 49, .pos 40, .neg 78, .neg 90, .neg 120, .neg 1, .pos 128, .pos 120, .pos 90, .pos 78, .neg 40, .neg 49, .neg 56, .neg 63, .neg 1, .pos 15, .neg 14, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 48, .neg 1, .pos 61, .pos 48, .neg 40, .neg 1, .pos 49, .pos 40, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨5, _⟩ => [.pos 15, .neg 4, .pos 1, .pos 1, .pos 167, .pos 76, .pos 55, .neg 40, .neg 49, .neg 1, .pos 56, .pos 49, .pos 40, .neg 68, .neg 1, .pos 89, .pos 68, .neg 40, .neg 49, .neg 56, .neg 1, .pos 63, .pos 56, .pos 49, .pos 40, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 4, .pos 1, .pos 1, .pos 112, .pos 90, .pos 78, .neg 40, .neg 49, .neg 56, .neg 63, .neg 1, .pos 14, .pos 63, .pos 56, .pos 49, .pos 40, .neg 5, .neg 1, .pos 3, .neg 36, .neg 45, .neg 53, .neg 60, .neg 135, .neg 1, .pos 6, .neg 2]
  | ⟨6, _⟩ => [.pos 8, .neg 4]
  | ⟨_ + 7, h⟩ => by omega

private def dz45PairOpNat_d8 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_d64 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_d8 dz45PairOpNat_d8 dz45PairOpNat_d8 dz45PairOpNat_d8 dz45PairOpNat_d8 dz45PairOpNat_d8 dz45PairOpNat_d8 dz45PairOpNat_d8
private def dz45PairOpNat_lo_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), .id) ((.mat (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), .id) ((.mat (Int.ofNat 2) (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)), .id) ((.mat (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 2)), .id) (.id, .id) (.id, .id) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)), .id)
private def dz45PairOpNat_lo_8_0_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0)), .id) (.id, .id) (.id, .id) ((.mat (Int.negSucc 1) (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 5) (Int.ofNat 14) (Int.negSucc 11) (Int.negSucc 0) (Int.negSucc 2) (Int.ofNat 2)), (.mat m4_6 m4_2 m4_4 m4_8)) ((.mat (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)), .id) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)), .full) (.zero, .zero) ((.mat (Int.ofNat 5) (Int.ofNat 12) (Int.negSucc 13) (Int.negSucc 2) (Int.negSucc 6) (Int.ofNat 9) (Int.negSucc 3) (Int.negSucc 9) (Int.ofNat 11)), (.mat m4_2 m4_2 m4_4 m4_8))
private def dz45PairOpNat_lo_8_0_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1)), .id) ((.mat (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)), .full) (.zero, .zero) (.id, .id) ((.mat (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 15) (Int.negSucc 3) (Int.negSucc 6)), (.mat m4_1 m4_8 m4_4 m4_9)) ((.mat (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 0) (Int.negSucc 6) (Int.negSucc 22) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 7) (Int.ofNat 1)), .id) ((.mat (Int.negSucc 10) (Int.negSucc 8) (Int.negSucc 7) (Int.ofNat 4) (Int.ofNat 5) (Int.ofNat 2) (Int.ofNat 4) (Int.ofNat 3) (Int.ofNat 3)), .id) (.id, .full)
private def dz45PairOpNat_lo_8_0_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 5) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 2)), .full) (.zero, .zero) (.id, .id) ((.mat (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 4)), .id) ((.mat (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 3) (Int.negSucc 0) (Int.negSucc 4) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1)), .id) ((.mat (Int.ofNat 20) (Int.ofNat 3) (Int.ofNat 17) (Int.negSucc 8) (Int.negSucc 1) (Int.negSucc 7) (Int.negSucc 46) (Int.negSucc 6) (Int.negSucc 39)), .id) (.id, .full)
private def dz45PairOpNat_lo_8_0_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) (Int.ofNat 5) (Int.ofNat 8) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2)), .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 4) (Int.negSucc 4) (Int.ofNat 5)), .full)
private def dz45PairOpNat_lo_8_0_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)), .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_0_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1)), .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_0_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 5) (Int.ofNat 5) (Int.negSucc 7) (Int.ofNat 3) (Int.ofNat 4) (Int.negSucc 5) (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 5)), .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_lo_8_0_0 dz45PairOpNat_lo_8_0_1 dz45PairOpNat_lo_8_0_2 dz45PairOpNat_lo_8_0_3 dz45PairOpNat_lo_8_0_4 dz45PairOpNat_lo_8_0_5 dz45PairOpNat_lo_8_0_6 dz45PairOpNat_lo_8_0_7
private def dz45PairOpNat_lo_8_1_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id)
private def dz45PairOpNat_lo_8_1_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id)
private def dz45PairOpNat_lo_8_1_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id)
private def dz45PairOpNat_lo_8_1_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 2) (Int.negSucc 17) (Int.negSucc 44) (Int.ofNat 67) (Int.negSucc 66) (Int.ofNat 67) (Int.negSucc 66) (Int.ofNat 0) (Int.ofNat 67)), (.mat m4_9 m4_8 m4_8 m4_4)) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, (.mat m4_1 m4_12 m4_0 m4_4))
private def dz45PairOpNat_lo_8_1_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 2) (Int.ofNat 8) (Int.negSucc 23) (Int.negSucc 0) (Int.ofNat 25) (Int.ofNat 25) (Int.ofNat 1) (Int.negSucc 24) (Int.ofNat 25)), (.mat m4_2 m4_1 m4_9 m4_7)) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id)
private def dz45PairOpNat_lo_8_1_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_lo_8_1_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2)), .id) (.id, .full) (.zero, .zero) ((.mat (Int.negSucc 31) (Int.ofNat 98) (Int.ofNat 64) (Int.ofNat 59) (Int.ofNat 118) (Int.ofNat 0) (Int.ofNat 177) (Int.negSucc 176) (Int.ofNat 0)), .id) (.id, (.mat m4_0 m4_8 m4_2 m4_4)) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_lo_8_1_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) ((.mat (Int.negSucc 50) (Int.ofNat 12) (Int.ofNat 48) (Int.ofNat 67) (Int.ofNat 67) (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) (Int.negSucc 66)), (.mat m4_2 m4_14 m4_4 m4_0)) (.id, (.mat m4_0 m4_2 m4_1 m4_12)) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_lo_64_1 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_lo_8_1_0 dz45PairOpNat_lo_8_1_1 dz45PairOpNat_lo_8_1_2 dz45PairOpNat_lo_8_1_3 dz45PairOpNat_lo_8_1_4 dz45PairOpNat_lo_8_1_5 dz45PairOpNat_lo_8_1_6 dz45PairOpNat_lo_8_1_7
private def dz45PairOpNat_lo_8_2_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) ((.mat (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)), .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id)
private def dz45PairOpNat_lo_8_2_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 4) (Int.ofNat 3) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0)), .full) (.zero, .zero) (.id, .id)
private def dz45PairOpNat_lo_8_2_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 5) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 5) (Int.negSucc 1)), (.mat m4_3 m4_2 m4_2 m4_6)) ((.mat (Int.negSucc 32) (Int.negSucc 17) (Int.ofNat 42) (Int.negSucc 24) (Int.negSucc 49) (Int.ofNat 0) (Int.ofNat 25) (Int.negSucc 49) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_12 m4_10)) ((.mat (Int.negSucc 12) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 67) (Int.negSucc 66) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 67) (Int.ofNat 1)), .id)
private def dz45PairOpNat_lo_8_2_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, (.mat m4_2 m4_1 m4_0 m4_0)) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) ((.mat (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)), .id) ((.mat (Int.ofNat 3) (Int.negSucc 1) (Int.negSucc 2) (Int.negSucc 9) (Int.negSucc 14) (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 4)), (.mat m4_1 m4_9 m4_5 m4_8)) (.id, (.mat m4_1 m4_2 m4_1 m4_0))
private def dz45PairOpNat_lo_8_2_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 34) (Int.ofNat 48) (Int.negSucc 23) (Int.negSucc 49) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 49) (Int.negSucc 199) (Int.negSucc 199)), (.mat m4_15 m4_0 m4_8 m4_4)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, (.mat m4_13 m4_2 m4_12 m4_5)) ((.mat (Int.ofNat 83) (Int.ofNat 107) (Int.negSucc 143) (Int.ofNat 134) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 66) (Int.ofNat 201) (Int.ofNat 0)), (.mat m4_4 m4_0 m4_0 m4_6)) (.id, .id)
private def dz45PairOpNat_lo_8_2_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 20) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 8) (Int.negSucc 13) (Int.ofNat 21)), .id) ((.mat (Int.negSucc 977) (Int.ofNat 25151) (Int.ofNat 7186) (Int.negSucc 1626) (Int.ofNat 0) (Int.negSucc 10778) (Int.negSucc 3570) (Int.ofNat 0) (Int.ofNat 0)), .id) (.id, .full)
private def dz45PairOpNat_lo_8_2_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (Int.negSucc 7) (Int.ofNat 10) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1)), .id) (.id, .id) ((.mat (Int.negSucc 1216) (Int.ofNat 611) (Int.negSucc 0) (Int.ofNat 2179) (Int.negSucc 2178) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id) (.id, .id) ((.mat (Int.negSucc 2996084) (Int.ofNat 545566) (Int.negSucc 951956) (Int.negSucc 1157346) (Int.negSucc 17847508) (Int.ofNat 17847509) (Int.negSucc 2010128) (Int.negSucc 17847508) (Int.ofNat 0)), .id) ((.mat (Int.negSucc 149) (Int.negSucc 28) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_1 m4_6 m4_9)) (.id, .full)
private def dz45PairOpNat_lo_8_2_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.negSucc 25422948) (Int.ofNat 0) (Int.negSucc 31111239) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)), .id) ((.mat (Int.negSucc 5592) (Int.ofNat 27785) (Int.negSucc 11113) (Int.negSucc 5589) (Int.ofNat 27785) (Int.ofNat 5557) (Int.negSucc 11191) (Int.negSucc 27784) (Int.negSucc 5556)), .id) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 4) (Int.ofNat 474) (Int.ofNat 474) (Int.negSucc 8) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 14) (Int.negSucc 315) (Int.negSucc 78)), .id)
private def dz45PairOpNat_lo_64_2 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_lo_8_2_0 dz45PairOpNat_lo_8_2_1 dz45PairOpNat_lo_8_2_2 dz45PairOpNat_lo_8_2_3 dz45PairOpNat_lo_8_2_4 dz45PairOpNat_lo_8_2_5 dz45PairOpNat_lo_8_2_6 dz45PairOpNat_lo_8_2_7
private def dz45PairOpNat_lo_8_3_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 34881) (Int.ofNat 36709) (Int.ofNat 36709) (Int.negSucc 18465) (Int.ofNat 0) (Int.ofNat 73418) (Int.ofNat 7400) (Int.ofNat 0) (Int.ofNat 0)), .id) ((.mat (Int.negSucc 113413) (Int.ofNat 35876) (Int.negSucc 21155) (Int.ofNat 76865) (Int.ofNat 76865) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 153730) (Int.ofNat 0)), .id) ((.mat (Int.negSucc 24) (Int.negSucc 15) (Int.negSucc 15) (Int.negSucc 4) (Int.ofNat 32) (Int.negSucc 31) (Int.ofNat 3) (Int.negSucc 4) (Int.ofNat 15)), .id) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def dz45PairOpNat_lo_8_3_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (Int.ofNat 3) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_4 m4_2 m4_7 m4_12)) ((.mat (Int.ofNat 66) (Int.ofNat 39) (Int.negSucc 12) (Int.negSucc 24) (Int.ofNat 325) (Int.negSucc 324) (Int.negSucc 74) (Int.negSucc 324) (Int.negSucc 324)), (.mat m4_0 m4_0 m4_8 m4_4)) ((.mat (Int.ofNat 31737225) (Int.negSucc 220209863) (Int.ofNat 186080476) (Int.ofNat 107422213) (Int.ofNat 0) (Int.negSucc 144786460) (Int.negSucc 23352654) (Int.ofNat 0) (Int.ofNat 0)), .id) (.id, (.mat m4_1 m4_0 m4_0 m4_2)) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_3_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .id) (.id, .id) (.id, .id) ((.mat (Int.ofNat 2) (Int.ofNat 20) (Int.ofNat 18) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 58) (Int.ofNat 59)), (.mat m4_1 m4_0 m4_0 m4_2)) ((.mat (Int.negSucc 880) (Int.negSucc 51044) (Int.negSucc 102089) (Int.negSucc 25415) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 3529) (Int.ofNat 0) (Int.ofNat 1201259)), .id) (.id, .id) ((.mat (Int.ofNat 698) (Int.negSucc 569) (Int.ofNat 0) (Int.ofNat 1397) (Int.ofNat 0) (Int.negSucc 4825) (Int.negSucc 1396) (Int.negSucc 4825) (Int.ofNat 0)), .id)
private def dz45PairOpNat_lo_8_3_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, (.mat m4_0 m4_1 m4_4 m4_8)) ((.mat (Int.negSucc 4717) (Int.negSucc 6018) (Int.negSucc 8247) (Int.negSucc 7875) (Int.negSucc 15751) (Int.ofNat 0) (Int.ofNat 15752) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_13 m4_15 m4_4 m4_8)) ((.mat (Int.negSucc 1) (Int.negSucc 11) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 6) (Int.ofNat 34) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_0 m4_15 m4_0)) (.id, (.mat m4_13 m4_0 m4_1 m4_1)) ((.mat (Int.ofNat 56) (Int.ofNat 102) (Int.negSucc 103) (Int.negSucc 16) (Int.ofNat 679) (Int.ofNat 679) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 2)), .id) (.id, .full) (.zero, .zero) (.id, .id)
private def dz45PairOpNat_lo_8_3_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.negSucc 70609849) (Int.negSucc 48176112) (Int.ofNat 96352226) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 25422949) (Int.ofNat 0) (Int.ofNat 0)), .id) ((.mat (Int.ofNat 16782) (Int.ofNat 37019) (Int.ofNat 37019) (Int.negSucc 8786) (Int.negSucc 37018) (Int.ofNat 0) (Int.negSucc 17570) (Int.ofNat 37019) (Int.negSucc 37018)), .id) ((.mat (Int.negSucc 3490361) (Int.ofNat 666522) (Int.negSucc 1061497) (Int.negSucc 1326271) (Int.negSucc 15046116) (Int.ofNat 15046117) (Int.negSucc 2161286) (Int.ofNat 0) (Int.ofNat 15046117)), (.mat m4_1 m4_3 m4_4 m4_8))
private def dz45PairOpNat_lo_8_3_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 59) (Int.negSucc 1) (Int.ofNat 96) (Int.ofNat 4917373) (Int.ofNat 1) (Int.negSucc 3022367) (Int.negSucc 3014350) (Int.negSucc 0) (Int.ofNat 0)), .id) ((.mat (Int.negSucc 19273) (Int.ofNat 30738) (Int.ofNat 10246) (Int.negSucc 47977) (Int.ofNat 0) (Int.ofNat 763327) (Int.ofNat 31588) (Int.ofNat 0) (Int.ofNat 0)), .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.negSucc 1458607) (Int.ofNat 729310) (Int.ofNat 2) (Int.ofNat 2691276) (Int.negSucc 1345641) (Int.ofNat 1) (Int.negSucc 1377254381) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_5 m4_2 m4_12 m4_8))
private def dz45PairOpNat_lo_8_3_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 2957) (Int.negSucc 4657) (Int.ofNat 2957) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1)), .id) ((.mat (Int.ofNat 254) (Int.negSucc 129) (Int.negSucc 0) (Int.negSucc 84) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_2 m4_2 m4_4 m4_5)) ((.mat (Int.ofNat 196) (Int.ofNat 309) (Int.negSucc 193) (Int.negSucc 195) (Int.negSucc 308) (Int.ofNat 194) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)), (.mat m4_8 m4_8 m4_13 m4_8)) ((.mat (Int.ofNat 48045048162341) (Int.negSucc 331882419882567) (Int.ofNat 280806020394345) (Int.ofNat 58600256291830) (Int.ofNat 0) (Int.ofNat 608695442580635) (Int.negSucc 117200552082269) (Int.ofNat 0) (Int.ofNat 608695442580635)), .id) (.id, (.mat m4_0 m4_0 m4_0 m4_8)) ((.mat (Int.ofNat 368430968) (Int.negSucc 2570350067) (Int.ofNat 2168617425) (Int.ofNat 351914376) (Int.ofNat 0) (Int.ofNat 3448494283) (Int.negSucc 963765506) (Int.ofNat 0) (Int.ofNat 3448494283)), .id) (.id, .id) ((.mat (Int.ofNat 102) (Int.ofNat 0) (Int.ofNat 118) (Int.negSucc 35) (Int.ofNat 59) (Int.ofNat 0) (Int.negSucc 47) (Int.negSucc 58) (Int.ofNat 0)), .id)
private def dz45PairOpNat_lo_8_3_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) ((.mat (Int.negSucc 430) (Int.negSucc 133) (Int.negSucc 339) (Int.negSucc 856) (Int.negSucc 270) (Int.ofNat 255) (Int.negSucc 275451335) (Int.ofNat 275451336) (Int.ofNat 0)), .id)
private def dz45PairOpNat_lo_64_3 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_lo_8_3_0 dz45PairOpNat_lo_8_3_1 dz45PairOpNat_lo_8_3_2 dz45PairOpNat_lo_8_3_3 dz45PairOpNat_lo_8_3_4 dz45PairOpNat_lo_8_3_5 dz45PairOpNat_lo_8_3_6 dz45PairOpNat_lo_8_3_7
private def dz45PairOpNat_lo_8_4_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 1675) (Int.ofNat 1850) (Int.ofNat 2109) (Int.ofNat 2426) (Int.ofNat 2109) (Int.ofNat 2405) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)), (.mat m4_0 m4_0 m4_4 m4_2)) (.id, .id) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)), .id) ((.mat (Int.ofNat 890) (Int.ofNat 149) (Int.negSucc 297) (Int.ofNat 1656) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 759) (Int.ofNat 10281) (Int.ofNat 0)), .id) ((.mat (Int.negSucc 112655749) (Int.negSucc 128692218) (Int.ofNat 128692219) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0)), .id) ((.mat (Int.negSucc 89) (Int.negSucc 117) (Int.ofNat 118) (Int.ofNat 33) (Int.ofNat 118) (Int.ofNat 0) (Int.ofNat 42) (Int.ofNat 59) (Int.ofNat 0)), .id) (.id, .id) (.id, .full)
private def dz45PairOpNat_lo_8_4_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 16964008158527) (Int.negSucc 5391761442115) (Int.negSucc 26242237281010) (Int.negSucc 8482004079259) (Int.negSucc 2695880721053) (Int.ofNat 0) (Int.negSucc 39582685703192) (Int.negSucc 12580776698294) (Int.ofNat 0)), (.mat m4_5 m4_8 m4_0 m4_0)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) ((.mat (Int.negSucc 11950) (Int.ofNat 2991) (Int.negSucc 2985) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 10107) (Int.ofNat 0) (Int.negSucc 10106) (Int.ofNat 10107)), (.mat m4_3 m4_2 m4_4 m4_8))
private def dz45PairOpNat_lo_8_4_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 56940) (Int.ofNat 581618) (Int.ofNat 581618) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 1)), .id) (.id, .full) (.zero, .zero) (.id, .id) ((.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)), .id) (.id, (.mat m4_11 m4_2 m4_4 m4_9)) ((.mat (Int.ofNat 27526366470) (Int.negSucc 27526366468) (Int.ofNat 25221351) (Int.negSucc 27526366468) (Int.ofNat 27526366470) (Int.negSucc 25221350) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_9 m4_2 m4_0 m4_4)) ((.mat (Int.ofNat 395388) (Int.negSucc 278504) (Int.ofNat 41260) (Int.ofNat 2200496) (Int.ofNat 3418391) (Int.negSucc 3418390) (Int.negSucc 67936) (Int.ofNat 0) (Int.ofNat 0)), .id)
private def dz45PairOpNat_lo_8_4_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, (.mat m4_1 m4_0 m4_4 m4_12)) ((.mat (Int.negSucc 1391) (Int.ofNat 596) (Int.negSucc 297) (Int.ofNat 732) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1098) (Int.ofNat 9089) (Int.ofNat 0)), .id) ((.mat (Int.negSucc 112655749) (Int.negSucc 128692218) (Int.ofNat 128692219) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0)), .id) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_4_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 165678311) (Int.ofNat 48220010) (Int.ofNat 191662548) (Int.ofNat 282658731) (Int.ofNat 282658731) (Int.ofNat 0) (Int.ofNat 2261269848) (Int.negSucc 2261269847) (Int.ofNat 0)), (.mat m4_2 m4_2 m4_4 m4_8)) ((.mat (Int.negSucc 71) (Int.negSucc 82) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_0 m4_7 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .id)
private def dz45PairOpNat_lo_8_4_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) ((.mat (Int.ofNat 11951) (Int.negSucc 2989) (Int.ofNat 2987) (Int.ofNat 0) (Int.ofNat 10107) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 10107) (Int.negSucc 10106)), .id) ((.mat (Int.ofNat 273915) (Int.ofNat 2912471) (Int.ofNat 2912471) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_4_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) ((.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_4_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (Int.ofNat 13514) (Int.ofNat 61890) (Int.negSucc 10314) (Int.ofNat 10664) (Int.ofNat 0) (Int.negSucc 63952) (Int.negSucc 1332) (Int.ofNat 0) (Int.ofNat 0)), .id) (.id, (.mat m4_1 m4_0 m4_4 m4_10)) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 178158917158980) (Int.negSucc 212093948998889) (Int.negSucc 114530732459359) (Int.negSucc 545015466864776) (Int.ofNat 0) (Int.negSucc 2543405512035625) (Int.negSucc 1090030933729553) (Int.ofNat 0) (Int.ofNat 2543405512035626)), .id) ((.mat (Int.negSucc 6393743) (Int.negSucc 2054729) (Int.ofNat 2054730) (Int.ofNat 5026586) (Int.ofNat 4109460) (Int.ofNat 0) (Int.ofNat 5361695) (Int.ofNat 0) (Int.ofNat 0)), .id) (.id, .full)
private def dz45PairOpNat_lo_64_4 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_lo_8_4_0 dz45PairOpNat_lo_8_4_1 dz45PairOpNat_lo_8_4_2 dz45PairOpNat_lo_8_4_3 dz45PairOpNat_lo_8_4_4 dz45PairOpNat_lo_8_4_5 dz45PairOpNat_lo_8_4_6 dz45PairOpNat_lo_8_4_7
private def dz45PairOpNat_lo_8_5_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 6779065600) (Int.ofNat 0) (Int.ofNat 5152613238) (Int.negSucc 16101145271) (Int.negSucc 69560278712) (Int.ofNat 28339372809) (Int.negSucc 24151717926) (Int.ofNat 0) (Int.ofNat 31774448301)), (.mat m4_1 m4_14 m4_4 m4_2)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_5_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, (.mat m4_1 m4_0 m4_4 m4_8)) (.id, .id) ((.mat (Int.ofNat 527225205) (Int.negSucc 250030465) (Int.negSucc 81210524) (Int.ofNat 376878308) (Int.negSucc 376878307) (Int.ofNat 0) (Int.negSucc 1507513231) (Int.negSucc 3015026463) (Int.ofNat 0)), .id) ((.mat (Int.ofNat 182) (Int.ofNat 241) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2)), (.mat m4_2 m4_15 m4_0 m4_0)) (.id, .full)
private def dz45PairOpNat_lo_8_5_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_5_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 23146382203) (Int.negSucc 26718576607) (Int.negSucc 11114935145) (Int.ofNat 152407793071) (Int.ofNat 152407793071) (Int.ofNat 0) (Int.negSucc 152407793070) (Int.ofNat 0) (Int.ofNat 0)), .id)
private def dz45PairOpNat_lo_8_5_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.ofNat 1643174) (Int.ofNat 2865195) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0)), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_5_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_5_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, (.mat m4_10 m4_2 m4_4 m4_8)) ((.mat (Int.negSucc 257430532) (Int.negSucc 7519936202) (Int.negSucc 7648651529) (Int.ofNat 2260328602) (Int.ofNat 8395506236) (Int.ofNat 0) (Int.negSucc 4520657203) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_5 m4_2 m4_0 m4_0)) ((.mat (Int.ofNat 30717272) (Int.ofNat 0) (Int.negSucc 39707978) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1)), .id) (.id, .full)
private def dz45PairOpNat_lo_8_5_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .full) ((.mat (Int.negSucc 3077778) (Int.negSucc 3065818) (Int.ofNat 14459457) (Int.ofNat 740962) (Int.ofNat 788766) (Int.ofNat 0) (Int.negSucc 788765) (Int.negSucc 788765) (Int.ofNat 0)), (.mat m4_2 m4_2 m4_4 m4_8)) ((.mat (Int.negSucc 1) (Int.ofNat 2912471) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_10 m4_2)) (.id, .full)
private def dz45PairOpNat_lo_64_5 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_lo_8_5_0 dz45PairOpNat_lo_8_5_1 dz45PairOpNat_lo_8_5_2 dz45PairOpNat_lo_8_5_3 dz45PairOpNat_lo_8_5_4 dz45PairOpNat_lo_8_5_5 dz45PairOpNat_lo_8_5_6 dz45PairOpNat_lo_8_5_7
private def dz45PairOpNat_lo_8_6_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_6_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (Int.ofNat 164475924590823897) (Int.negSucc 195804672131933255) (Int.negSucc 105734522951243899) (Int.ofNat 984869970259247837) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1969739940518495673) (Int.ofNat 0) (Int.ofNat 984869970259247837)), .id) ((.mat (Int.negSucc 15969) (Int.negSucc 9633) (Int.negSucc 9633) (Int.ofNat 5441) (Int.ofNat 4817) (Int.ofNat 9634) (Int.ofNat 5808) (Int.ofNat 0) (Int.ofNat 0)), .id) ((.mat (Int.ofNat 46316795689) (Int.negSucc 52084550728) (Int.negSucc 16029871339) (Int.ofNat 152407793071) (Int.ofNat 152407793071) (Int.ofNat 0) (Int.negSucc 152407793070) (Int.ofNat 152407793071) (Int.ofNat 0)), .id)
private def dz45PairOpNat_lo_8_6_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (Int.negSucc 289249253524) (Int.negSucc 149219331508) (Int.negSucc 204488090308) (Int.negSucc 37023) (Int.ofNat 0) (Int.negSucc 24084) (Int.negSucc 39554) (Int.ofNat 240850) (Int.negSucc 361274)), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_6_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_6_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_6_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (Int.negSucc 248712028) (Int.ofNat 240520833) (Int.negSucc 3287159) (Int.negSucc 527225204) (Int.ofNat 527225205) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 70296693) (Int.ofNat 0)), (.mat m4_9 m4_4 m4_4 m4_8)) (.id, (.mat m4_1 m4_0 m4_14 m4_10)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_6_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.id, .id) (.zero, .zero)
private def dz45PairOpNat_lo_8_6_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .full) ((.mat (Int.ofNat 205883011) (Int.negSucc 72280167) (Int.ofNat 37711392) (Int.negSucc 51508809) (Int.ofNat 0) (Int.negSucc 37557403815) (Int.ofNat 51461006) (Int.ofNat 37557403816) (Int.ofNat 37557403816)), .id) ((.mat (Int.ofNat 1) (Int.negSucc 7194516) (Int.ofNat 7194517) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_0 m4_6 m4_2)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.zero, .zero)
private def dz45PairOpNat_lo_64_6 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_lo_8_6_0 dz45PairOpNat_lo_8_6_1 dz45PairOpNat_lo_8_6_2 dz45PairOpNat_lo_8_6_3 dz45PairOpNat_lo_8_6_4 dz45PairOpNat_lo_8_6_5 dz45PairOpNat_lo_8_6_6 dz45PairOpNat_lo_8_6_7
private def dz45PairOpNat_lo_8_7_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .full) ((.mat (Int.negSucc 1914194854) (Int.negSucc 55916633265) (Int.negSucc 56873730679) (Int.ofNat 52382709382) (Int.ofNat 0) (Int.ofNat 52891279376) (Int.negSucc 104765418763) (Int.ofNat 0) (Int.ofNat 52891279376)), (.mat m4_4 m4_2 m4_0 m4_0)) ((.mat (Int.ofNat 178828544) (Int.ofNat 0) (Int.negSucc 227891010) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0)), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_7_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.zero, .zero) (.id, .full) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_7_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_7_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_7_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def dz45PairOpNat_lo_8_7_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_7_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_lo_8_7_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .id) (.id, .id) ((.mat (Int.negSucc 3866139) (Int.ofNat 1599785) (Int.ofNat 399939) (Int.negSucc 2300987) (Int.ofNat 5560721) (Int.ofNat 11121442) (Int.negSucc 1150493) (Int.negSucc 5560720) (Int.ofNat 0)), .id)
private def dz45PairOpNat_lo_64_7 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_lo_8_7_0 dz45PairOpNat_lo_8_7_1 dz45PairOpNat_lo_8_7_2 dz45PairOpNat_lo_8_7_3 dz45PairOpNat_lo_8_7_4 dz45PairOpNat_lo_8_7_5 dz45PairOpNat_lo_8_7_6 dz45PairOpNat_lo_8_7_7
private def dz45PairOpNat_lo_512 : T512 (Mat3Op × Nfa4Op) := T512.mk dz45PairOpNat_lo_64_0 dz45PairOpNat_lo_64_1 dz45PairOpNat_lo_64_2 dz45PairOpNat_lo_64_3 dz45PairOpNat_lo_64_4 dz45PairOpNat_lo_64_5 dz45PairOpNat_lo_64_6 dz45PairOpNat_lo_64_7
private def dz45PairOpNat_hi_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .full) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def dz45PairOpNat_hi_8_0_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_hi_8_0_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_hi_8_0_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_hi_8_0_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_hi_8_0_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_hi_8_0_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_hi_8_0_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_hi_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_hi_8_0_0 dz45PairOpNat_hi_8_0_1 dz45PairOpNat_hi_8_0_2 dz45PairOpNat_hi_8_0_3 dz45PairOpNat_hi_8_0_4 dz45PairOpNat_hi_8_0_5 dz45PairOpNat_hi_8_0_6 dz45PairOpNat_hi_8_0_7
private def dz45PairOpNat_hi_8_1_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def dz45PairOpNat_hi_8_1_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_hi_8_1_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_hi_8_1_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_hi_8_1_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_hi_8_1_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_hi_8_1_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def dz45PairOpNat_hi_8_1_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full)
private def dz45PairOpNat_hi_64_1 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_hi_8_1_0 dz45PairOpNat_hi_8_1_1 dz45PairOpNat_hi_8_1_2 dz45PairOpNat_hi_8_1_3 dz45PairOpNat_hi_8_1_4 dz45PairOpNat_hi_8_1_5 dz45PairOpNat_hi_8_1_6 dz45PairOpNat_hi_8_1_7
private def dz45PairOpNat_hi_8_2_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def dz45PairOpNat_hi_8_2_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def dz45PairOpNat_hi_8_2_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id)
private def dz45PairOpNat_hi_8_2_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .id)
private def dz45PairOpNat_hi_64_2 : T64 (Mat3Op × Nfa4Op) := T64.mk dz45PairOpNat_hi_8_2_0 dz45PairOpNat_hi_8_2_1 dz45PairOpNat_hi_8_2_2 dz45PairOpNat_hi_8_2_3 dz45PairOpNat_d8 dz45PairOpNat_d8 dz45PairOpNat_d8 dz45PairOpNat_d8
private def dz45PairOpNat_hi_512 : T512 (Mat3Op × Nfa4Op) := T512.mk dz45PairOpNat_hi_64_0 dz45PairOpNat_hi_64_1 dz45PairOpNat_hi_64_2 dz45PairOpNat_d64 dz45PairOpNat_d64 dz45PairOpNat_d64 dz45PairOpNat_d64 dz45PairOpNat_d64
private def dz45PairOpNat_tbl : T1024 (Mat3Op × Nfa4Op) := T1024.mk dz45PairOpNat_lo_512 dz45PairOpNat_hi_512
def dz45PairOpNat (k : Nat) : Mat3Op × Nfa4Op := getT1024 dz45PairOpNat_tbl (.id, .id) k

def dz45MatOp (l : SignedLetter) : Mat3Op := (dz45PairOpNat (encLetter l)).1
def dz45Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K dz45MatOp
def dz45NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_6 (fun l => (dz45PairOpNat (encLetter l)).2)

private def mulMat3Int (a b : Mat3Op) : Mat3Op :=
  match a, b with
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8, .mat b0 b1 b2 b3 b4 b5 b6 b7 b8 =>
    .mat (a0*b0 + a1*b3 + a2*b6) (a0*b1 + a1*b4 + a2*b7) (a0*b2 + a1*b5 + a2*b8)
         (a3*b0 + a4*b3 + a5*b6) (a3*b1 + a4*b4 + a5*b7) (a3*b2 + a4*b5 + a5*b8)
         (a6*b0 + a7*b3 + a8*b6) (a6*b1 + a7*b4 + a8*b7) (a6*b2 + a7*b5 + a8*b8)
  | _, _ => .zero

/-- `[机证]` Exact order-4 `SL_3(Z)` relation `M[-1]^4 = I_3` (pure definitional equality `rfl`). -/
theorem theorem_DblZeroCE1E1_Mneg1_order4 :
    let m := dz45MatOp (.neg 1)
    let m2 := mulMat3Int m m
    mulMat3Int m2 m2 = .mat 1 0 0 0 1 0 0 0 1 := rfl

def dz45Chunk_0 : List Nat := [
  775255683184256606822922101706507673193851396230548933039848364412862678143290583094633849227065655648726095061047044808261915319707615897175699345965088717679553040745113900587314708025588377415025091810474677589652388352167869795031777797287506273646497640998154842470675062686737748743556644890957203939922338671632812917334442723541652259355084553035724202989565583709537858272866169145188752229853684769112339348651093595466500147934885436662046929469820876098920399410498106489724445826554655413415692494624491430106982944424380423966860773622355500789955661360129535084952950551252371123082546958654675814361369051423030848727748380217729053634705316837926637278,
  22103012161409615446915178455178415550321033439682489172177495480954593469013429243384179045696809372694464699124433130748656134835481518686921107971444055768175239996675622019806329980732114136110053092128375510666824,
  16628458196411725940691012453377064627146426485611419703520109886612492600759674832317720977048096007998747782528882258432319600318663487996920224363375820912869094441999792068171324,
  425894474776276990355648361035899963966898480422842325628643059818300038280361749670478475582152676174921915625363261808002228445111933161986684510531084851,
  39789199319896835598936846049517941950053187831290110252406257104061192419978000751887902121218585568760261961624236168326722978057772,
  8559594619009103175310429131885387721403471876266525386026016834760378934639909498954829495537184,
  3543185717427385447516639749925816126370533676488867914037723250695341592,
  6054682020243750488389128
]
def dz45Chunk_1 : List Nat := [
  225864103085452509537944719302662465370335235730893283853443018509358113367991599278556385540465143395149431094724243513052450224707835888410519457628067680356969081207801440040632260677970912412028136205087922389291759559253418136571351861319039080873650269337416266659943009914613716694612015969803936471503241606081513312365109394310594471718079427634447701688255017092994452884680077420131231612065334783388166544438438295845775234461663658197994295499000599332785218251632589852112365297427591328578718928554,
  29379942556120124598700383095688429241932243556354336355447050348523277521498122721015884250753396239331177556017381552532751719389150643746731335665552936058512726365176150880951056336273684132382119419828783396159378276029966304870059288605524775418452,
  73716392293293684160616299978576575062738770123585809234185065189151170569427018412491160193444081039706434058896894967439741292091615071549783357465215985461706779552214876501340734748218935517472418414521541190,
  7935832045754292054442144444576599598235641142817679078043295189600767995220188606737610797296538157958938124550209753986713036243828730555270956004042564957102526185936534074,
  462320830540020856722917559064606334784370868528017043913023980418595520338516697588461780174691983655079727446335534802966868107409188763963482672,
  271102989168633293615353027501271811853157028115849871337376634039332503403461748764434249158839234527191279691894310,
  7971743698240353835632529078530113554707712034923080020532052665962318540313366086987293,
  3721691732689859693288368649,
  199690783689518000115207
]
def dz45Chunk_2 : List Nat := [
  186830407143964794902796917377426366925515969690544794120855210783339766240481407455721209928894385016704730793678348423035113074061130950763887776364904865229345942971414166183184432015145252632254798880891554079447066106472886035665761260797205916971624328308191995567707926925909916664022290614996568078360421110904730940421010423801472344673409834503512614881837645124645476493228160419284460612811784858467367677223971094760037505260265779776013085318751419056926369261807702493892258,
  29379942556120124605059497201752129989901476306709246083264638555409608531250108584422578770969581530042400349449807730348098035857760278953118867008838132294292981179559838717959400160702037773585173431395227284877152548331509327893339646287940627216980,
  78920022525421746060903919927473773512902384773325569033774929655448620720207240158431233969053078124617130927393507721392634815140486072721362567715845903513347486598919328428577662698768699018432294541835896390,
  7935831581167477662305360715174504046917522272664843131223045009327315288338207606058063546086132626507568025670474919707636600753471268572780166212421539489733581385934833210,
  12509861550570590416904222536823559437730196208568475277871814496816373518452825953684245163232175051622288805893704453997711457617890572580281904,
  4938480117213815454335083086444444570450581813999071829816937709169569046838580640766067270758434783599195891705382,
  7971743698240353887395705752156981718655873473904994578094768894098001790875244736139805,
  19475551235821537183912597344844299,
  74340528593763195336143772169
]
def dz45Chunk_3 : List Nat := [
  134044243261449317312187932063024258117411733217386428417956279568017118745340852965347092252563285187163094192366569836156952043216508383423542453123650534817143979512834053219209870089471608796954383016356191489885084989126080993907271131680973342442599687135345399544757200163416854806401381835745941913723308128539941527649129165127080505556622950660554330420914591459904583481280882659582857465648155383618072477898719923509623596181822115476,
  102745655092979309894371219921107196651819844165712554064907492515358880540040093471898938848037457063885498208361138900302747148306261579524642018117910078450167227816053841665523148755703830777621568042400933706270707680526212814061621743800338108911188,
  78920022525249477642328962627971951315814966107104859051312762210273456180280253363507212642598529739137265013823702890307499307639689748015527358075400764166357103675328340130550378445175837118470087337014462022,
  7935832075238373498360436258963744762206491853106126112546736036289879714573337867730539711876691718029847528041058789997213337256833369029889949777412517597474924408216762938,
  473416530472981357284267580482156886819195769372689452966936555948641812826641098330584862898884591262801640905047587638238072941987009294298606501425,
  271102989168633293615353027501271811853157028115849871337376634039332503402082924694151207812148276043347597119720998,
  8975385487222089324530255025334480737031475817695497561367153568178895733038998642336213424281311252002,
  7080330720157549491259398775152909297091438009336826182483081925292032536,
  6071226462994948360769032
]
def dz45Chunk_4 : List Nat := [
  134044243261449318211594756841793780935448640288586637568849079231091624097123851505507398152051315765691661490680270725230279626276785649412034491636285618143831132346922627237651079151568369966301022030577046128358387397813576896912348660095403242311248353107978347409212241649837109571242379125190044124853336069300138658544003495771418104289925030201792524531621403850861656543811868183537699384438210833108558517882351410710464130869232668308,
  29379942556120124535109242034695972069222237556455947984659683036788684076950963453493079506348757430762683074343695459491743579601147607411759840981370478789442193149246629453100980582827542273902762793347781346281092722914991186084846017821598862544468,
  78920022525249477642328962627971951315814966107104859051312762210273456180280253363507212642598529739137265013823702890309518439787902585186195166875078367920548344738500053558411307067892285981390452523586815558,
  15858133503352857498836233231382687981157442783900092473447671280791330425133584864409592959889858781952643364133657131447583361450745279116168674382067074136043763573656140346,
  12509861550570590416904222536823559437730196208568475277871814496816373329400171489079292789075689680712104468914189867752428307596026138886528560,
  36947800336819133801907330925101900973947630347512123280983322141345304268902471594594003905424473200249099703169574,
  36947800336823615500002281675864367877392901378486835852122989378800671849114184745233450511447678990878782210967078,
  81849724663036144867101164842257931,
  81849724663036232587088806853753355,
  219781614119184494497287
]
def dz45Chunk_5 : List Nat := [
  121912529049449693213847855397211329806749362242050717629747715804124087152376119188609474666332742478195886407874078929793917290765262176083745258958051891813434127253577409041424388071001582491669072295296048773617465163168842367151745874892683162466027484118581870549076010021722534651617568107065465891513936805142847262333998617748763401970529317970718679943944463535131778883262123052165572518984597273340567395492822450188586640,
  29379942556120124535109242034695972069222237556455947984659683036788684076950963453493079506348757430762683074343695459491743579601147607411759840981372694474205290307310768340109128564467937491423087032223805267516336776368458190093559817233952531287636,
  10548529507521886265081033430190646177310633422955858557472157984577957933095613961218689134808201173957840040751243681628852291924955328047660042232476345840335570119260342956817066959838114122501578171866950214,
  15858133503352857454215048266436925419204236378884779662842240442055869676651730959225990296222024032655212733238856000009779116338156110172866543158669591426990310022484856378,
  406164622093464842181824074779415096251390915320246053341525134867000616340982198155948916536263130435858465642948215462825125688565175074706562223665,
  423317559662188476935897739435312815740071043065365315727725044215022437199273975427495782377954254107623653967703448060281438645257772,
  8559594619009103117877467966513963367158982507245059640944043680014442624745091233821448064742944,
  198042292042797288657818119419461335859650891052101272794767773636730291736,
  6064133679755612279289352
]
def dz45Chunk_6 : List Nat := [
  113539890432217803982876106535281361832050012650015500960636619296040467128507903952719154456940239740718050308408289151074287752402259200889379958583090353583390011688300789372459415412509425069828585065245673780904584716231415390178324538183103466840486493072083099325258294140661633249016076426082724604302958403847038058875127339501644859063000714379100762255438103838946464362798373263483468926497360014673850867424926349,
  14702504297901706491904987669960875089018525982652686866856546926395001825408404392072927950701634387647460258026728940051887064772298820070226233282209894092544353642720402744058024203264592244644189044206927396066248224094511221775295967721392487532116,
  916007930001955511148713657313476263561938741717902148539364557071419033632960647891257436878537913871656794890557996820052934406714885143906348661376397477051493536971515018906646405479138082274075726692458107484522056,
  7935831581167477662305360715174504046917522272664843131223045009327315288337991871349104199673745993685397511240208230384775765105316380505534619831835835734299281993005794874,
  49112050590377294052972440044061117612397039661661446171194238774635359088730639281009637684362088850133394116779800145372007054874876982538829018704434,
  39789199319896835598936846049516626160545492121169282888595636377801613458381483734472530905058505267170822989552626531188792002350636,
  8559594619009103175310429131885387721403471876266525386026016834760378934639909498954829502887456,
  198042292042797288657818119419461335859650891052101272794767773636735542808,
  6080681582396124367425032
]
def dz45Chunk_7 : List Nat := [
  110878799250212699226026505479797737289081836440437226693931711312334561939629114969811994665673098363867037367756677389757352489554183998810467709992038045553653994505630935821025638910270365138501252973408904825285265990506493523207394168381938820255611386442216637050332903115676194885714924023238380404303342705850704006539197663572819778127012549834811563557923588539168768943347435957562978165995425450999901566537356,
  1063208925510428470220202791411174563885315416416745964519061283194764844516804808795699484777317929809404947457514944381650104676425302658080350332108122040659115077856076861710045963152474549348543126043981717650771202549845311593576899588575093795748394014084695,
  21079075013551345252108117222092550406681606544195279126171340692762615762084153343819402647019541867550975928030427295157551845313857137991223786616213327571765602141767424034097362161764883378499222367669061190,
  15858133503352857536592620362292881018570978315911953953426018568795841868705255581473849153504897635297931914165449394370991707205499266388895840213574423341205722934611556922,
  13117540585251107360211356600852373796869312960446304056075795086886779971101222401333116511841532209723743592770513582386468177542743706034362323570226,
  11377652964240845732836835874786965443561391758852618803896601884888244058109583366593258253679389621256552745920882921056774170621484,
  8358979120126077276217057393243984074361134150713214242241488367485716690345666038185556814367,
  7971743698240353889121142338854621836360052112738159844676048340984041741713797206948381
]
def dz45Chunk_8 : List Nat := [
  110878799250212699226026505479797737289081836440437226693931711312334561939629114969811994665673098363867037367756677389757352489554183998810467709992038045553653994505630935821025638910270365138501252973408904825285265990506493523207394168381938820255611386442216637050332903115676194885714924023238380404303342705850706222223960760730883917014020697816451958775443912778044792864582680011016445170004139250412255235280524,
  1157045355244680465462504434377538510889273776537895371610629329955038160698561229423063858297084749331543022864817604025238347346969469388007411807865240350693875603609981729413359792041563796007177476026688297252207598596122115639480483351276398094036098645,
  82753641539711832681939094534294411388287956177028558129469638674887880428539971876466440835087723066443224776536797228273271368027436992058901790420644068546954602357995702563373176663547051758749919672918692014851656,
  15858133503352857536592620362292881015625827976971675868352899188146348734295859540223683267233474043708219556106717954610083560129174037337423630940419226114194413721588708922,
  13117540585251107448227113485507845238819115662029269600884467691051374531651313995359198036956833908019824943307918022568142456148879774975060713934386,
  11377652964240845732836835875033337388694721692304181847352030634961767120198227857720323605482213005310648547048867917437865415424556,
  4183055368640380701724568610266832375193398433079166314270575239061933470185821929922572708383,
  7784905955312845576309902231527475924547090987958530842163549425259006691982931147292
]
def dz45Chunk_9 : List Nat := [
  110878799250212699202027447788360704914111340478530754171949176514267475423510559632712404834578858864878064940831968185440403613380953383378484593802298787131902374095591124033602718616972658438122620702950505353501238047510707921551222788231352403933526531761520184163398162734997988595279311644278621712617483693751907133886318373780370909439842747425434746681493516447273833361461995533825293002987420526356991567726220,
  15055364401051347447793375857419102331578650946486700027804895086745207959668611258840925627516518044360627931402239070977050586516007391538945087696038471568267746190248330330148363394010080708325794559281176711617869376238673480767609026638850726827878997,
  77297239765332718162402397366333354629641051158510184619627539858258778484898308482115032993099747372548890133890411239482899372715086179269115812581834441752062318740853100132794402562423068245470719126015561841826376,
  15858133503352857454215048266436925419204236378884779662842242878227131102028032857021233831011999070947985364202866777958070383480973408771201950373229667683935279787588718138,
  6410514074926740280911817474726306146671034299004433037340339441771771360257100243933906487856125439228459126221192485837315058088977689438613897777,
  46836901274192308506446503244717524277879477459452154037070054998357462299443007124707246736263888571029277209761042953421328986847648467357009456,
  228327217317770448452774204802532994736864825442078245441531060753930842482952500834951942686,
  5585396181718004387251654493500442658475534,
  5079888234575268495291835846154,
  4731014772056150312455
]
def dz45Chunk_10 : List Nat := [
  103263928787980879845123223763295174496352058349671544667286031427110988109848051921196658941524903164131627362996310168356079248134934700446654664168412598904131328776097971977296023272883760219554063587403395542410424023410964684142938617832355577436766151116714053008144759816600381116745624806328877807529824231100249806911587822980517777266374482974252361812158502804676950460995492608742177229748006106561161,
  15786694765048565433608658835522753497023566542152606831389610281517189173994375066218260011747370501402240643998579058471747944860369936487472978197118774279353171415168486426856457467170126258365063532106862989890457758412932260035736998002964989488571266921047,
  11060934876879269412293609710095587006019674752109362342759925530836816817653666504998848508558267868023898343638338736066426736286940575335970813481678674951691442958047789870834550316667388287932055567802943477384776,
  15858133503352857454215048266436925419204236378884779662842242878227131102028032857021233625089076117422249473422575659665001391074814853934455055342477103941820405448313933370,
  13117540585251107380085982938626516067003221995424470343224427069617192307238765691966529675812182650940394936756597492293354227071801074754622228270642,
  12216661670479092151123431139488121305470646322189182095300215377366896691826379300405379861445661829527228691401438398646626786834321642326575,
  4085015008437871779005468357836542423882131687071523399893171186542592686677000493140543006,
  6752329559476422737466264827878763105473901688505098269066769993238,
  6071226462945470333336072
]
def dz45Chunk_11 : List Nat := [
  352664066335435514859308554798460433266262323748332117181929388132131801470192592068592029946711125578231532389688757477859622790243223670937127195460567717551684740146477700913566642978144212105397302300366649364809532723458582781862858059543945309935266309999638107378136127296485966497447531506894950280231409204440185779802321386398344781161395539512761561612065698074465334154285295772930566391963259506312,
  1000231309780182731433464898197364047704460699396219850755256762945028816620003409854606327499511962370301890613961790620526115721163634334060119269875711110972891311955796639592370535816854374560497792192884678184353006773899044933963922343948861079848164260427351,
  77297239765332718162402397366335910772986368621106863229423087547669701663455186491406747920520117562833241942967289282420164818664391247938662303272842988088520849586463819718988414026798246660302534310807351004345928,
  8126292045044094462321086729178874636499447657580673139247857701160836827723097976556072664961732319262563868714044200957146457350997369886607308572070418019814322827835364533819,
  49112050590377294052972440044061117612397039661661446171194238774635359088729648004675607929867501498111632153358511614423085355161150102936347280934450,
  12216661670479092233094492448035483470949452055645426363576639155905111256662117312996832688298853028584108635138643926538659684498682408570415,
  4085015008437871779005468357836542423882131687071523399893171186542592686677000493145794078,
  6752329559476422749146859862572817039564178719528659358479025823254,
  6064133679755612271939080
]
def dz45Chunk_12 : List Nat := [
  91716793082935126217835353622147310704675609278411481871916181748361880864103949391199310981158714437935883407942613209131460109825764742412777163069449514364395925726696348046868254962326762934194324405272021672958637367913186180928227607294029980674367006368507020297581135975131203246866623295780877896685328106354674706171990409514668231138402336862679924596029849361285031691694815403854270084,
  32303588463845012358589797971550130519101173363784260145974608689527925264399676740136201264081495449789004835250145804342739351626545519919339075934554816566063488827830514363700111018978969023380577762494368814266724590272612164608835504797299434916523353875232344,
  11060934876879269412293609710095587006019674752109362342759925530836816817653666504998848178220644354184016078570776094707655420857501958062042012609433001602306604721560586678953635387996485600583990002406955193206344,
  16628458196411725857910998451027365508367501365225486719744465113769175602064765442301352000851305091036848037202187562420299065834807558844596574403921129267368156492285704937468476,
  14422888401307188813767637140138220257683717849340694077407234800185806693783510913280763779666684769793067393160215152827352868781186115589815630648506225166823990,
  36188065969233171562279354520357288638975198519955741074768990418125771119213353571897215174484249716598081240183661549096,
  356159012580401223818765533617835574509951054622326239618492282292173112534178878665707049043886564526723618825765,
  19532889837073430127687375047537482646162958,
  3745857242948763109088560649,
  3466095526413893126
]
def dz45Chunk_13 : List Nat := [
  83415937372533449888094988600783840166763187931780462608786267489121670646048489547428743850817718010531969970696650415815792681654244751282158133447446057818957743420748443619689126708661473529424300118885770559559073743210972375510360391798541206724943565749086078161090709642471005737550083136544341905811180934512354816159816158118372899846704144839516136913281849140669023074127488,
  32303588463845012428508996991655178803125518828146843554413801652882656985488991747110004311467049036765011085305531623066272968202443412496226081781531024501064462379853021155840210543029724928567052837094905533103191365569783430350065353596034240996197180089831000,
  23732928594086142782961694900728114675156343250822606071745767007620564548239070167607879490026931303875593778295953876177434779817071067454057590027600332302020937902284212542047720444377739316846220617066932641379551028078155,
  8321323023208852545278726053116352500319535646971190656938326296730814901356004488498496979386014795519951502888360742996371608692408954970723797962894936592458739175254813741733436,
  14769037722938561345298060431501537543868127077724870735265008435390266277628294910496206749026268157806303913976794787112740691579999196387992347532310863936726307383,
  10347914940354549513836001608935213322354288268080216839257332039073242138265282945765324963851356548915168359137805340200,
  347811535723048070135513216423667553232374076779615468377433869425950305209159061196979540081920473170628533796,
  20911713907356471474338135729527309241170446,
  71049141104420597455777492373002,
  3472858629961982470
]
def dz45Chunk_14 : List Nat := [
  2811362425118942201015850856935468524080011725614048852345169707214558547055714700427750091209781872619308291753132238073474753596924833536354041418876148666597637140222538133084469571124476030585658419154140089467429982831488897080971971789445300898603686133587604104484854309826411932819334188531379454769655940104473828754133199829975197069028747869669228772907942385738906063786894976,
  32303588463845012218751079509280043423159243256597287912891827386750485137113397043626794412882056476698787381700968141546259119534502476791503320029428256347117779859292288751147454011681912408468550359256277622599369852945643679324925135116673298674650870695606872,
  22633484453283446168652309631255468170482249999560252856608326411274163307395134808343962594014838930686967027619425232817013835636273965455860543906662226419741202543623846192614488532324849133026020156293124412455789129,
  539885386584034033669474315548432374861757206272443567714501658247385455479650688483959255354834738092772707894967151862218269708166012065605804213415903206649589339467463987751729248829,
  15123494628289086853592510568898087516427829720470119350769900501391824209982957430280633463948947419000123583653583504902533763846958229927931678981519529982341924523576,
  10347915089588100939033061763469356618493040234447273039542806723113032712897827748493294716792855074627958444624589826600,
  4599318017450920729278664185148146534758230498059719642453768951044947883895207793233978814220460861548067,
  6752329559476422794453477597010935954092959886950700585623840481814,
  6080681582337850246969864
]
def dz45Chunk_15 : List Nat := [
  83415937372533450068643831746384399622078018856972274553597513578863813480861942650956696415654243571433052409734459561953116383015063718351853833449502713093848335875331693277291124671540571688247661478271826242615042260599271310537452946632473702290754190276641513931353051000670464527679525880041185398109704315403368512357071931620179586350239752097916768516196050990438714817121920,
  32303588463845012435500916893626601518472341459720327805877402432793726202761515669850976966448711014566617255302717312272538432764621427997063770805373072575726349126644588175849627610931674250169806572320407697840457320006920092178889555485170657106846831104506456,
  937992120322002443416282785088999693887425271519131800104309306441133090440151703440647615363622823804576557967931388743734204832476042387360101029249431016500729381858831379360405919210637396248653544133077102064150848073,
  16628458196411725940691012453377064627146426485611419703520109886612492600759674832069946458475863991707217462228933169627833387519541260960954031728215245731693131230682555348600380,
  15858133503352857498836233231382687981157442783900092473447671280791330664786295771206113779780575395676060603291782728388125883816129779048177114937385365978435969577924966970,
  271102989168633293615353027501271811853157028115849871337376634039332503403461748764434249158839234527038447571450406,
  276030668336213191792746285633707985649660963103355595034904946045547184872322262966635304753417095393838547702122022,
  5585396181718004387250576623478672320378382,
  3728953559829476121625242121,
  3480747635564398086
]
def dz45Chunk_16 : List Nat := [
  83415937372533450068643831746384399622078018856972274553597513578863813480861942652199646512386060695180971660072690996873909812682000434409395733675057890250361928568153177383406146817329899118929205826189284438325971867558709313728947444299164999491484456825876041203724886597814772848556702047127770269552552132398387560377895672362045107775392514254728114077319138760377491402002048,
  32303589613375511579615869053328846222534703284231713811308474275838895534970394783240293428984189824616178462094159718161723196760335987381396665890585984514363711393086492586805898144812190725433927070287536125966245770356778961413039808123009968208454774282640984,
  22103012480170546433819477698713732559633991633691668852791936379759256109745283039419303831939097078522099347566252438721084350498908168384174438660598577208296706937060260383164276719259761999408235623050946812055112,
  17027541193125607363267596752258114178197940721266093776404592523891192423177907028039625173479284727508190681322427565698901388820010251224016928489692411629253766380218936676966934077,
  491022898662808105354519571436351156864254522836239236962229968637425786691574729487874042529105952865186471076383124329566516924538529624993138180267035938095058863352700473,
  382422827802118956714993549495148088706402751540900207651020967318320858776206491520790973090040215844017914948040064510504,
  252484333858483744426959219855509523165558491010079040506274098567042968610378843447334326628733683417874979,
  184441257308048464970493800397460661697807620328014039243355182613,
  6054682020243750481038856
]
def dz45Chunk_17 : List Nat := [
  278202894608294615825691302871807109479189282445116329954832165633236425776058106309478091734742173213908393271538006022550992817124137939255952607063827597725988011899983012933175382014132973142450961373510552314007621905749132924457125538270596049000821418422710901477898138861520250859646755048315598944890558615088694577938134192939439496235818506566570363289855096470313635454,
  32303588463845012428508996991655178803125518828146843554413801652882656985488991747110004311467049036765011085305531623066272968202443412496226081781528588329803037003551123219878329739415780285065509601207479764787127193484562731314463778850318677891458621060943448,
  90988591113714652445823907520194864192948851764225215854662315062643639794882220726087453333804370504536548468148793987526838315681604962303769124524003580450880426860502113293647337787623629166016585948677732353638336114529740364,
  502456396172569841543752178811969130428109248546611622380055632705571638512501966181005332075302687394264827185630663654539349519304063253954464983962140603117966286275612566759444028,
  15123494628289086850319119961001947219434829535758961747923406296278278754195984044097650230799675922575684769801283955848247016956902727377912963070692206442273387329080,
  38742576686069727623320742147961957890949736240783714363465662528582302961561976360123818415538609937377239439773199494696,
  252484333858483744426959219855509523165558491010079040506274098567042968611662973430412122196368160217247267,
  6439523369651659704665050672627321112895824497824264481683988,
  6054664703873496427531784
]
def dz45Chunk_18 : List Nat := [
  2463195016611657865070781681405048030859015443974902457986086522802275078346813025253967533900924802834073159496123953071782002263064952862210713141830670305384753943227987932204742730389455092428213809286743941229919361278436047976720497939905688293197983863353697581394020042168318987973564612045600683583680941044423859001763161645079910910258163166791150335876831532053171837,
  32303588463845012435500916893626601518472341459720327805877402432790915693431077459109367519119245400512197066929726711880211154160564014407361277682125220079965731749030625186358580486453968796292573483776181915353876040128631887348539617705061151729173012446649944,
  1007161370172174370926256268961262533650125661704647829940404464958277193155965452889068046261786794079956652900128382856550233668012440189305349423970561410619667263807494115782878205073626438050640014021514706302995135903391820364,
  465110756052640904917140504772451464816695328000035665113220043997542852218833795715491180227747258470960589254544196005209375990011969544709194447148594644903282081166326447810283068,
  7568198758285024320871254969726983211172642785635721791279673634662423098473614496275817164896049996553169396310848153664213027241245738799673297465664115902325891008056,
  42597913556337033962954340977650022961602112392701960857725562311483816054853794187227371162977502184021977960598336892629349467957804,
  8358979120126077276217057393243984074361134150713214242241487083355733612550098432335822847519,
  7784905955312845593159868898590802459624876439360346267670672748142579873901606187548
]
def dz45Chunk_19 : List Nat := [
  75866353083741569270063184145678314618706298330809908796798039092085503835607544398005026246805067395537710044422473913030550086673220408534442549213753831960609664319405694794266398448270675765612392008603831076491902922241231059136276876650364233825887246368883172684891627735855623039288119730352711644995807201706518893417503536957625835804592463774536527287967553687164,
  16165574432969541326251404168262750869951913466739955681213943609379102734631665768058474021392785258106780815188011041240074212959002348464484283129956812558269361660511122962395089341822758987962889705713535572482632287827279271936722732852316211013729063339558488,
  24302518880344210278134542565277013803347554074151825100155834854428894641023035558924772908653951487508480213461203107130607897713179830004163050786806065702448031232414720537430104661584255729460367882949578378124232596578635340,
  17027541193125607363267596752258114178197940721266093776404592523891192423177907028293346280497250312190717729309575432634695270726311411708846309748095556484794874913040181031337734717,
  7568198758285024320820133081499095227607534758829294712481294778094160038741799014368499445818392153137958365506500538106540406678989330177698974535868620229024336053816,
  39789199319896835598936846049516626160545492121169282888595636377801613458381483734472530905058505267170822989552626531188792009700908,
  265034782328941836323884910906492992311166995807851310165223937439071756181184719617268736080415,
  7784905955312845576309902231527475924547090987958530842163549425259006809630679502364
]
def dz45Chunk_20 : List Nat := [
  75866353083741569270063184145678314618706298330809908796798039092085503835607544399135482774350803715770754624893644174220671459517422747042719993325885881770665126370666427441649938678372944808850243617393489966829543988457467202501494105422136674276701008213170652949258810195850995813932518187416532825270895444226350447527512466178797766485343094844078510267978831892092,
  32303588463845012435500916893626601518472341459720327805877402432791633370239395479945058726139906425754649968352826941232262669027688500776626607405726932871986434448017575136217000335775706061715885105571556272143528732713473790899354897610228021712615459359046232,
  84989213916972733200973699450984772638809736571252375780228379126934069671581907031596279642201577534065663807155201211270427633858729264780963511461460778317369848683764124104817241945563863092525317968488301233556964463846898252,
  705666840674773283862992497216995704566020634388602377271825935600359458499214157149704651005837810084243197467296506242396139972901975993238447132563360965128922509211648608131448851005,
  15123494846394166478589623170498903496402848501190325383396482311975325401833569062037241098373621065440910005651293382007715244114853630796353973205529270801313493432888,
  39789199319896835598936846049780916063616244488305305470295612682100109684448005421878796169669038986194360078243658597027064710183468,
  265034782328941836323884910906492992311166995807851310165223937439071756181184719777797437918751,
  7784905955312845576309902231527475924547090987958530842163549425259006809630686852636
]
def dz45Chunk_21 : List Nat := [
  72351792415372437578062980550311217442831224846093148187613798811708482263932865018372882085996680374382463196266399726837113029523228204741498491231958631411770918684009070983075077074590298376994540549122012245966922476227722010148953608007198850363156100635156892421979611942953535935761577521618137512437680513210274168995446097899848035772500796358051965538668154,
  1272184821955738797345667599336065541439992511339692217788779473442632204961872126624156728193422656132949796971871190603130025077842492347383031890018673377640900255999265553148902802508768659596401316045427266530344524741898239768038093420545180075663814645960266496601,
  25483038037475810636605206104927910025858964860857824156221004688317632627105370534235102677464725834965692148310291954751867686577114114827612411241624701450604273654912915491370537577686803833629604984643429450590064332075911324962382,
  689127774096458285022453610563472367740254525770119509054517515234726033690638825341508448247888486410393747526656744377339980442287085930896921027893907192508713387902000593878367804,
  15123494846394166478586704336894720402902737372943333985501753651386004391801500654721331242783986698835417768591439333625014668978221172005777250594513047866519305850424,
  11377652964240845732836835875033337388694721692304181847352030634961767120198227857720323605482213005310648547048867917691852605623852,
  233807070533396939215640785717793786610549581252688123332127806212025182702543360854990789489183,
  29146675219631882207137287476203996698210776048169508362983224519013550707750740166172
]
def dz45Chunk_22 : List Nat := [
  72351792415372437578062980550311217442831224846093148187613798811708483357334127382811000889555979769782769869570954297453540820741380510557750775538810655903681865246199045105891990776373606072969958638627535007861916276588711038393150716573662016070606802167993158217420935699894274837231189677779358980914121425581122358086893094563783361268675681392106043072319098,
  33078874586977292733952938899073639954915677654753615673218460091178632571125140971463740135567264179972761567593294787821836973084353024795265645983464379260914108874769996939486208343834323007197066348105273622674973422298597161880939415152873494233718481831644168793,
  24302518880344210278134542565277013803347554074151825100155834854428894273756324737837136815085264636502033549263942463487826519485630905852330408196827486276843534876773893843364563931495725050973290353225856761681336561760734796,
  8934952594229592215962565568768736127449347996511436189372211933324169065232151539996699342389812583101169319228942699266405358542026879141118366390175463527462808456623069660125806257169983,
  7568198758285024320820133081499095227607534758829294712481294778091939979510627087716776033843212150413731693437981770967466333432954981940455754990630882384425403811384,
  36188065969233171562279354520597658905550128555028373257569558229170170020050141303617052626276780744041716460054575324712,
  9190794871461439309563933764521052565856503701531998813261334732889171925601108903299293513249508940218915,
  22519888740278489151421384244404525344584223363914916847172116,
  6064109436839235717959176
]
def dz45Chunk_23 : List Nat := [
  70656047280637145873517064316220567571138036311359420597046414617719160062455582851037983272205089266560150928904266590289010650576042992359995614303614650197052602903277676236196418529586921866148328050584374011620235120333072458919662475467654386591133099107828458094504043366078984634470153901991360730685789412183655171423513511307149517849908818839704508720761,
  947447343059362349598816150612673347234420861794137324776006227759052561754188087210421850144083962853438773680228451878223928806516436873052443487236034147456582111610525472141311399321118706747242415039152358871552592562546364784128736674601893911412879828631375988131418,
  24302518880344210330735901581054744738234030316635821982304372786659269071459294204197138781459529161540864328439275553562718742121763967694370175638172031440203370461712625565951864301050329250854369338597492421066307221114064460,
  17436202181760621943759981499133848460385669253521151653228199823236687681992435577724103081071760844145573644040174872644480237283842532940439820065239490058622401450065154929738272847422,
  15123494628289086850319119961001947219434829535758961747923406296278278754195984044097650230799675922575684769801283955848247016956902727377912963070692206442273379978808,
  310782903765449674911546318998012017660220184989997452108375450383231590450559392989059100882527938471904316083705758671613242090027,
  251048430378626282429419266585417049691078285016697550449775868442472686596684797960700637785161905972770,
  5585396181718004387250576623357726029789710,
  17765059817132560172183161782794,
  3488638840190067206
]
def dz45Chunk_24 : List Nat := [
  65803571865555966340310060832335891466601628822984956230005808549056821233473660884895145578408737832780810273349197565800853253243283875000541676155952365126514376865096956847151047508841928335636603652177136413597476807562310069161269562749656700515933009284294572896710557132988470477462588108755179573135922490065508036322892361132968437816233637711478,
  16950834368976882367020573453510024119585946729101595924965026834520899941301745752539971584377978695351732704844393544835745807342879696977167806930228323977121055702828810373514921564258450738176906745368843312337460503796127421334675074923369515786267438050576769332826,
  712780159659434413575690770887016502811228017984573205592229309187170264686630107777993224336103554963593317225615015302043959453687782223447276767617345210626363339014361999741778311594803048175597869396324254329619058237950567565493838,
  9593831698586551524378522355313105040486859723102945285289354406756713038964420500557916378071901093755466638994750690176211142868581577304410756278443761323104169635307499292408404754476720883500610,
  7217597199773346851036098491546544754087918720704400655489094051154796029750458371143041219781060279236897371947825153244332828984469170386792899083996021506302518,
  385005077680205865304649468667151100580732457333729431163851626674861506398223332714674854631042993885442823710004318356008,
  32141459244557399055146044837590655645130773779081474010296491190448849148131406661090758585843112044331555,
  6439523369651659704665050672627321112895824497970499532361236,
  6054682020214063662905864
]
def dz45Chunk_25 : List Nat := [
  65803571865555966340310060832335891466601628822984956230005808549056821233473660884895145578408737832780810273349197565800853253243283875000541679246140053917076126130735894910977559094744818056967865020476303836423894294557236046218492528890425514977751155669284832570001522397523472252367342522581044926094312516200268775872909751980442886449478131889782,
  1403778068125790072870409870447665958457996903079971157972115734074785933819355737060022691683107031015019466684991242175984717718841368895310521514768289121199389723152091409646010351124249612879574164052827711376566537579286916274061569577103315386819212977387334984009306,
  25483038037475810564901726404839304779383648985883177476595022119160063684927752627315444205832040927966507915194562135083905110029291891219341520332709557414753537278302697151813954108859917692207492900748038430798818986170247297371726,
  19171307043099064050961682383960302454777958653682196273887091472833165942150031085009349257712083187708098869129663195819830509078375997758453567794402894821828440091169337122707960813166055934409282,
  14422888401307188813767637140138220257683717849340694077407234800185806911746381748531451903345964997857718665992963659289785831621092965222648776887022328063209014,
  37834547544902793013153106867304346597322373475852414239726921872737591571356130912862975869171582761487443611718657575,
  271102989168633293615353027501271811853157028115849871337376634039332503403461748764434249158839234527191279699244582,
  19532889837073430127687375047537482653513230,
  3721691732689893778153014793,
  64618817399987708422
]
def dz45Chunk_26 : List Nat := [
  2037507162678396331955448672685732093088679946649395240567372652405677672308541616503844468793155475306337519176217515927969494431105899372699813771187581875799313875160697330849761765497132690981605863620043399314078351048311445353806348904549356248206189954048418852906412833833241233698692137291889923068612163842015241494683013538963950778996417568373,
  1099765955568929223785134832056741872203991699769357108485076146414521193769086951611908682640657749591354691029487424437442358614095171719498483497465747764854028656986769393383310864044213584740685261902640914356266107692215229026016831996627486952418859606012426494603704923,
  712780159659434413575690770887016502811228017984573205592229309187170264686630107777993224336103554963593317225615015302043959453687780003388045595690693487214388159011637773069709792827663974102351835048087011110073820500105968633251406,
  19171307319580099150415038957851025583039090664862609582334785126230734903772237459114537026730240124145365893422326661611306995811573398897486219419806242047915517225009033088452640312877720625221186,
  14084851954401551606430783831516231614569974630846606332737399541100746723074451129974471620097454565182034643181864131100705840584731406884186866759035928586805,
  40624536091078646872637472958966295078537118811970991220567958353538757447194958159961655595902563684633175623310455504151525930,
  246566732283675531666952363140146018716365713877030312994408299381877899034827122490636838082390781462050,
  22519888740278489151421384244404525344584223364079843595521556,
  6071192986563540185779720
]
def dz45Chunk_27 : List Nat := [
  64261300649956998198392342889038052427293256470292745322737041185718371764283422499864157791498822056309106353780655524591135072172672169983307027219828017586712345214328150331779459405787254947541406219210651574384490964322195501251180298617763067136996598679700415288469677945559998408212679580350976711023399446359602749361253938397226933623330596469,
  118457675261613855894614041045727642017873272959929744404977503672022513225820053741548636018947062826755262059177388082120535523157193512182334856587019235423586984216652204832086599488180872493707478969035394537574708323472008913903442328972749005877026198742445624135258,
  26720902478542555426385115518006249015862413190891063416270077401477507525859674988943866875013606980722356757696737124666831435015320532192587442132462322479071214827294328451850952860455117014091921088960785512500815338328540222425474797136,
  17436202181760621943759981499133848457147442210307888377059354470367296450548717224409028852271242280993172798238286564834287616713786043613806647159413856119237875345005366175484648994366,
  52888917665873008506339838938427457199126947093224612361363226242546831195196983319267797090464945678966647749552588244333773458529686061435506328690714846410062411337272,
  40624536091078646872637472958966295078537118811970991220567958353538757447194958159960276771832280643286484656743939118081248810,
  4491521501416914774724138245201053721242411986293165974684244686719596493243974057974263398639039677986,
  6439523369651659704665050672627321112895824497970499539711508,
  6064133679716029849156104
]
def dz45Chunk_28 : List Nat := [
  31404358575889507215650647643940175736564000586217129730594011191958989880193818657317593444415669597667729163254131978900859085166325440947950961406430911797768288619238689954061152035725429301199976010516298991940599870738610265788281961253588837196046452562030133758724348449652540590691004567249041927049130342665319076600012333093573125262542452,
  34685713998914301623214751741763737251017760730544592889147936774801121299300098302581830472336439515381422700158114751755112172348623286767324951214436408468842759105518977144497471921947441328889164884702987338507649672511012585695023529906670760982594623070542305452235355,
  26094630950375230091883731051446179866479580017518411935970308800837255415806271455541569098767202766320390482895856822357498429563682584715448674514120010292041332003123691519809606800479736513438043317079908692896602295777993158661211727,
  19171307043099064050961682383960302451217490366290517675593841689881328476939167186494255562115322661321205707016544837752028756938431757451824476971511755886105606843755990568773467186045465105807938,
  14084852157527735902545622708740554280954272021716763622496726281917957031944365298410170803194512674064291646379319375388059061127578495812000681837582281766453,
  40624536091078646872637472958966295078537118811970991220567958353538757447194958159961655595902563684633175623310627027969642026,
  8975385487222089324530255025334480737031475817695497561367153568178895733038998642336213424281318602274,
  22519888740278489151421384244404525344584223364079843602871828,
  6080637719529279476207112
]
def dz45Chunk_29 : List Nat := [
  31404358575889507215650647643940175736564000586217129730594011191958989880193818657317593444415669597667729163254131978900859085166325440947950961406430911797768288619238689954061152035725429301199976010516298991940599870738610265788281961253588837196046452564049265906937185620320349390368608321440282990220843770526247699316461196013938311834895988,
  1099765955568929223785134832056741872203991699769357108485076146414521193769086951611908682640657749591354691029487424437442358614095171719498483497465747764507002693537030333984954106057761823292302244675798209104886023472094687823824180709688012163373403252282627867739272795,
  25483038037475810636605206104927910025858964860857824156221004688317632241998311968302313573014846451484756330952985178083494560120783774136180346205195322550821613284300479999814069141093492688904339176835848332906838179470696444004942,
  838120815628878970935550010400135922607248044029790672441105768000520795358520321052661617505220167422058311589452689759918559021485683730339525730303056245942610128250957622243816120782013064376357950064196,
  6883237075589510775600527278467697862708967896179581313599676180987163572073419924872437687716069978689966854898189447198052837735124858553122822578757439028,
  303498929458446948155806952146496110996308774404294386824585400764874600049374407215878028205593689913969058675493904952747306538,
  8975385487222089324530255025334480737031475817695497561367152189354825449997651982115807004803184201250,
  5997273483920525484406436488616579317390755282687505,
  3737424315094604064429712905
]
def dz45Chunk_30 : List Nat := [
  59847999969457274785543617938656844995089856649963289744994982073463098648717940218605538091558842193677686431326855259349801927576035297541054900743922631464972722844126569317582487786440792586001786285643342104643309301448297615728758934462115681754850029655697661863342685669084931620593173022335515512771286570798201083358072897345033342578,
  35518171134888244946736575343651882075510437491211189563556577288772562152749987052176296901688399036902770367420105082204705963235633390005836937637870299865910568357194608890665403435177549927867346826721648872870048975058596675914951287179135862834377206326974298592538267228,
  93446628937253362796010351231516864890286960368615456701026143170885340668833216329220725693062747378795610103875184294337924513347649885717886707709962722629402539031010399618396258193484594705436430998721629922734015123809236548282332329552,
  9593831698586551524378522355313105040486859723102945285289354406756713038964420500557916378071901094013921088672515304210744399162487049863154169586412464876933069037298274393724971189235355551270466,
  14084851954401551514973167062113667795380261587776454371229422498842824183184934600314342051773177010341220068131796294642276780590500249612190667922004618446389,
  40624536091083574551805052857143688336669554985767495155555464077236285771461137156939645513815869296230588106783599007685936682,
  4491521764363733236550852042292652549797840340210729902704400052528383745147400420164768585946452998690,
  20973280761650287687239594985176367074795275334343185,
  3745897431542927262558987785
]
def dz45Chunk_31 : List Nat := [
  59847999969457274785543617938656844995089856649963289744994982073463098648717940218605538091558842193677686431326855259349801927576035297541054900743922631464972722844126569317582487786440792586001786285643342104643309301448297615728758934462115681754850029657619462048487809472362361646431745598072878679921290074168748286008586783444250398322,
  35518171134888244946736575343651882075510437491211189563556577288775652340438777520486778691723904785643161785567860079652754433952548838161461165986691988183865211865797006889931395711610068737612518638441170994354295646795909656547080162432701418037469073765969576588684670556,
  26720902093184235614088940596680888183275089937938853822433596212057349949599641013306107025125252357124985610106612696745894411320284010069478511996289726533030159015918482571527872411834169351710372326188667682980457218053367722411938549328,
  9593831698586551524459567581462257455596621569344150482240509504279505502468613450417878207015929705410453644391276322156820508030209864998742016025495418798832879582969638210504005619293924721661506,
  14084851954401551609479366400184191313039352857014275482641440351857345942850468389998300904326123739402816389371205792816326857224687945236263969678154318680629,
  40624536091078646872637472958966295078537118811970991220567958353538757447194958159960276771832280643286484656743939118088599082,
  4491521501416914774724138245201053721242411986293165974684244686719596493243974057974263398639044929058,
  2930854532130723518983159018186768834869432682000,
  3737424315094550188350515721,
  3384858912513541
]
def dz45Chunk_32 : List Nat := [
  59847999969457274785543617938656844995089856649963289744994982073463098648717940218605538091558842193677686431326855259349801927576035297541054900743927144894734328481482882416959700529415340288963042772699145618409455486955455097243956520600987697478675446929322011149302488655473260209818621008565933437577873473362814354686783876231312969330,
  35518171134888244946736575343651882075510437491211189563556577288772562152749987767530882760156624312165966861201996635582239123633673414347286914381184641029185362601675626208728066180685713149307158825086844905009033691952757142882491855719316536411364336021545492078772894300,
  26720902093184235671924746471348434390103869697081187364753577956910955910187224364064148640631964224079178090833049331771892978175408316656689905112084041235030207303595097205447033383383257044899553019782676922406943096545808303184813231696,
  536236192677038911084609456104444166471743201398356385186123754673106639153557432973438866102468246490172408965576657168217856573810193798868110568429656718704440943712545028660278148146442875210565186,
  13754738236720265210883748188150615937885015343990987851531252670465285009177695191651119022051510591309611695442406271580868902102994185517319449617788571188,
  45739161400475813125234507065323290985447391552535301233822702220301478252495303080426191617140629189213173572700284556832171096349951795150383,
  4085015247586610018107287071227485784945966170390174650223707478770287475660916625351791134,
  16078660277416517950679219409055236805078772876816,
  3728953559829520102094538249,
  5638862047571461
]
def dz45Chunk_33 : List Nat := [
  59847999969457274785543617938656844995089856649963289744994982073463098648717940218605538091558842193677686431326855259349801927576035297541054900743927144894734328481482882416959700529415340288963042772699145618409455486955455097243956520600987697478675446931243811334447612458750690235657193584303296604727876976733361557337297762330530025074,
  124211875295122010558550812703560800392545314991057813260676226048277267826257456787767569578652323333661095836302774640342094451993747140305503536887037972664641091079869900240951859990950453716478429983958362638626063540931388962699017601283012835914189418661705706078503702108,
  93446628937253362796010351231516864890286960368615456701026143170885340668833216329220725693062747378795610103875184294337924510911478800891903837041409939716766215479971154167742650861439381968266297521316692515905801443886925976290229597776,
  536236192677038911084609456104444166471743201398356385186123754673106639153557432973438866102468246490172408967595789316430693744478002598545714322620897781876154371573473651376727011066808061782918722,
  13754738236720265127547191148429626170958355879805113251238522984924308620820529583257887868201623347283268340152589506708578748692707843363939266603748691508,
  5970256123353261805043318698105276807678469160609162744350749106553019036047674629390849323390632988933028481707333233892972881508644685358,
  265034782328941836323884910906492992311166995807851310165223937439071756181184719777797445269023,
  16078660277416517950679219504789342829303318981136,
  3745897431542865689898396169,
  3391463505822213
]
def dz45Chunk_34 : List Nat := [
  59847999969457274656006175821254047574804307098916029854086271870125366361638644670979506898592024147347556457452080909025292615518341222014479789546512669328036396228286225697027074688544251382125244181658039302805167876210576693268943344393586347576255751719290421006399475179163137141500796814327366591605733817104530043719475528276870445682,
  35518172398810395238840181203626463861555120340694784846233961467490646857589317100089873711854283212232310335281661865498925662487095351238391643853697412547879573166717206056877510049760110394330427436987919610225551867796657124139482092501617397385552119357185154811324021340,
  26720902478542555426385115517427634011515969377160906661809624177280303281815229296728979654304087097158061581440928204594767001149206652151256665746980247902913667268997839923777150901787003396029195435636169442112475841148800610213245750864,
  708504611251996210586431653191862832692453183860523830361288318417144751796025348948229788456466741714165081832307113561062481261363547666661993649697604616039252166872842439505564878700518986922067522,
  13754738236720265210883748188150615937885015343990987851531252670465285009177695191651119022051510591309611695442404892756798619061647525396171216937252043316,
  378270281565808544104754994417927317555426541082790171114285602110438622851839473616284240536636794391887696127359024680056726269950321945134,
  4085015008437871778979586736550315656357761724748017599455279451071772604639072131483698718,
  246832875841243040118259294802782118610261935561756892283655644803374778648079111965212
]
def dz45Chunk_35 : List Nat := [
  1853101969280393252079601254705023250688718641549162603557645209007821606345297929241355149127371510354657874973979702124751833645046553440533729163860318182302754106311766160198175190233230690350417068402996620866900428311780901475809580466613759443961397611018008966608487895037348295782352518168633389651681453582494934662429767473289697905,
  35518171134888244708417608821005699842029782729521635284010622825413242208265245733335082811556852140197447128899360516986644938122865377651329477171664581027998622531108032415820560473493630402663238782510995858648570210250972844713743532818546557716529174010568744427915425372,
  26720902093184235671924746471348434390103869697081185319955243990142450113838580634180878592804344037472336194104240953467948360258363876116101229487033549889933512356024467897322538672432166381270834559490848465239404427700122686372878224976,
  607432510563536821128366838292202194951421420493935181725892563698051895604468642829517317284122397368451717757327080298951630432027753352319211927402064549919621145607963134316141793174593244660190207280708,
  452710090636162184554796411032311656221857212064027112384090182704546862754611187234399029445308006826100603610393272218476155980128195782758678993420568115,
  333700601957130402119730783221411276216405033672777285982199701770321310610774869983634012246730328592713781916505473758152291871410756781614,
  8163065546998122340055720110589828197618295069055873283438953483872770205415689490415582750,
  7784905955312845542609891678252064018269250034104570332550832681603826699524771569180
]
def dz45Chunk_36 : List Nat := [
  57075500459153437409919374407440991396989685678447041669052757985553342380538039790791515584418593759189127773037522073863170261425928451003074757888253084563126477608625612311031192274157675178760128000635491908366999835588156299744995377414015073626189559744896593020107966781993805596497539516844455479646213214620242339146421466302064,
  127192960302204938811956032208446259601966402550843200778932455473435922254087635750673991248539979093668962136374041231712321424185798150698556116209029410809301455632864693702342741075469820460491146638532025416085102761756728492054268068459215816034089250400761886231946842660445,
  93446628937253362796010351231513774702598169975056001990112683884361904838479034398823333085106237833249476088788086882105567166488057488958564158260785980346578572026617564325642841342162926101243860165624542899582158829771697633812144983632,
  75263998532779456786946849584309326737163174491864563027888137989196891258885571700749399212905895100221645844752930375417593351023413203408026651137578469206585605711299109928755758244525515390185937840708,
  425894474776276990355648361035899963966898480422842325628643059818300038280361749412518785591190734947016827725479255353750841880717510645222178226425160243,
  333700601957130402119730783221411276216405033672777285982199701771312586944804624448405131025405558385782313105190757995361819329166833625646,
  4085015008437871779005468357836542423882131687071523399893171186542592686676889442461952542,
  7784905955312845594844865565287716637070363391345859223316453457992228263392380084764
]
def dz45Chunk_37 : List Nat := [
  57075500459153437422273027563404768318899268038446607620685801242552713274612982828042342341209664368512409219478066304249924260167888940290107733426936654835276062965842411799877734781659836767303821873006896087977773407854896230951395847827742203506507998411039219505297045723992844063631757621265132649581430050790750925644867668294256,
  124211875295122010558550812703560800392545314991057813260676226048277267826257456787767569578652323333661095836302774640344063890806443506541558707235380283993458452766469427443694083081513496543448385389191431070395608165778055168021746160604702945345790283594494029523385588316,
  28018896633262753043278924975105259007665860706764171585712130581654247357321704343312339311932332449686701845496838106480984343836844062669400380751173533605875232508423606230093699338669916358978365142272391513664253592471249873240163403398396498,
  19171307043099064050961682383960302454777958653682196273887091472833165939471432692860891799561402814953246975578807650364679884863998612102322649694155488166312503749477291691266127501145263308814914,
  13754738435085679592329709676504447539994406271207776975094459259685504914008169236728682424994641283265909810917304077527401426882400874816406915857013946932,
  44667149805152161255111823305979776352975968313022755111154982637013162355952444414478702751113895692590989817090121637531417086279249799726,
  4085015008437871779027899033463703491399803157303873353779858631896419404478341728440012318,
  29146675219631882207137287476203996698210776048169508362983224519013550707750745417244
]
def dz45Chunk_38 : List Nat := [
  57075500459153437422273027563404768318899268038446607620685801242551445249450746613769210402319162673147888079654412430856201266239288810034883340757507089783936336790385700668827784161078580678489089519063019994533303366200170358181733434471384703505658810755797423075784963051270494271221522613654985159216928819426837207356887453523568,
  35518171134888244708417608821005699842029782729521635284010622825410152020576455269696540213966474295345615434988703836229262458828475298408798387151700655999057997321577165782559185177138358655422544485562075956067228755854890219741012084064498272474930444361892339011991637596,
  28018896633262753043278924975105259007665860706764171585712130581654247357321704343312339311932332449686701845496838106480984343836844062669400382066963041301656967881830426127290333961364655076970246199203369665277269844115936450396626462112222802,
  720031092286591862201515014879361435566791436330684352220268030410368709872261330366414723961571060278195510351203797934406042934333503917084197194238893165319488067536028037915756722736091799501377,
  14422888401307188848106871193788611907230895954773544829937253372883322877335030174401301552023987663295919813745615612007104594579345734352848482981953568850425398,
  40624536091083574551805052857143688336669554985767495155555464077236285771461137168357626976971540957430226945044333150527817258,
  8975385487222089324530255025334480737031475817695497561367152189354825449997651982115807004803191551522,
  5856712386641138168365660633414628239639409455632,
  3721691732689893778158265865,
  5647664591442437
]
def dz45Chunk_39 : List Nat := [
  54431438883927762422484754950943938633908925703475042378154268656965631315613736859273138262832473804953848622359924101465186984183706315471731523524724826952454098176646374956892475700950738301046376094731761647115078350193601132145987429030027083166769821961405189610397486981559560738114137105484896013446195516621976942581649006,
  37243501815936576244596768278908572212964556263210523682131135438411633221155737474793518560625310106911324865782779222026423097010538831053639603646824459590355182918624754421839720684739502639895432018497618849643475597433648612494281910794806082397223417603699630763982990553908830,
  104902703368537778411304563441386535982948940317631794325811219321158680593871775984691555493723952750197761629199823754168453125778031450511302937491199007184900397717995792018277261158635702032346924973942531240673838595663577543930346140080277074,
  720031092286591862201515014879361435566791436330684352220268030410368709872261330366414723961571060278195510351203797934406042934333503917084197194238893165319488067536028037915756722952695594356289,
  14422888401307188773184905827690204586546530098425846211141325004114941909075906514068256270750832562768230365047852299220248464049793738386743044565274228240158262,
  40624536091078646872637472958966295078537118811970991220567958353538757447194958159961655595902563684633175623310627027976992298,
  251048430378626282429419266585417049691078285016697550449775868443218450408962157723528009584982263605794,
  16078660277416517950679219504789342953548137104912,
  3737424315094604064424461833,
  3399167612855813
]
def dz45Chunk_40 : List Nat := [
  54431438883927762304671137663948727617757237657238901969400350817636868997977803402117849053494887036638425759021702932864439040275411773122395779452301821336765348158484108077597806812759018959809731478942957712938703367590803002942365302406200054064123791978549391564384298061293793860632772639641636760265301285796099931119400558,
  18637639489195137727076462577149780480458965571248518645537705010695595283553105324765718243244217087774832431165514507269897711182536948986707402104159438155424661813690465141037186595658742464727759625595963852807844811309121869001792520290790800000038413086509959239507482572863070,
  28018896633262753043278924975105259007665860706764171585712130581654247357321704343312339311932332449686701845496838106480984343836844062669400380751173533605875232508423606230093699338669916358978365142272391513664253592471249873240410793518829138,
  70095060889403761166098387524773671046982681836806762058183679347109879608159485925686917466023839172182274837748082704299682146891405064061308886052648042521053557946625268020439667854947518327361,
  7217597226588962710921292690694594750499610975663132296673880806601918915997282845392455521393177803501973838175271148427066998244148061557907521798745181147273782,
  40624536091083574551805052857143688336669554985767495155555464077236285771461137156939645513815869296230833942236428091109943850,
  33603828648505091678091304562134944605889269385885960084236093624713859616453359872351439218116574002722,
  20481719493799109069569916977711295971479761068560,
  3728953559829520102099789321,
  5654270260590085
]
def dz45Chunk_41 : List Nat := [
  54431438883927762422484754950943938633908925703475042378154268656965631315613736859273138262832473804953848622359924101465186984183706315471731523524724826952454098176646374956892475700950738301046376094731761647115078350193601132145987429030027081244969636816281386332967461142986985000750969955481392642898992866108090843364593262,
  37243501815936576244596768278908572212964556263210523682131135438411633218214669163748443738020878447861569556955536111245212677949520768239519693147555597441706816697676814041512617264967275494674535506288967216569128060822229550032103263845038022428916562384827390403473682192141918,
  104902703368537778411304563441386535982948940317631794325811219321158680593871775984691555493723952750197761629199823754168453125778031450511302935271139776012973745994583816838274536931963633513579785899869285206325601352444032306192501541148034642,
  18283183789553031638586926333620613709451472439488714843966273019058894244425602242832763710508519715342455969605175382686168793470466177326850810200816524625942943605832834820651395764684791360,
  15123494628289086752117251712330650953941660850856226220816653236374131927764301807062232608030833517358648498341239225805639697904091535091048900410351528746993408020024,
  37834547544902793013153106867304346597322373475852414239726921872737591571356130912864259999154660557055078096045765159,
  36947800336823615500002281675864367877392901378486835852122989378800671849114184745233450511447678990620396974254630,
  14974419285931175528726744935651629188621,
  71049141104420597455777499723274,
  3406873867373061
]
def dz45Chunk_42 : List Nat := [
  54431438883927762069043363179855285387026347311317282675964555259645685412723947666715525056920550540889038128943048515463509029531389197739297789017124268279695436826064752210706366774831774075589478969889792474290350604221534141633858686527402114881304104750821987543388229982650156528113639239310524990119986867861775749766347374,
  18637639489195137727076462577149780480458965571248518645537705010695595283553105324765718243244217087774832431165514507269897711182536948986707402104159438155424662160716428590776245994015500451179521073978981079650550062689206089122333722483442086939513202131966312969306109437295198,
  27362203743420657328050940386660796815466362569811135861507663827876818852031717748395990813852656855556347925232147381205811835256545472654263801561252154464379629460327467770270124390976209316758550163198992047607319686589731187438647531719249,
  19631418412133441541444619393062359100842481985799686400613761500950342710274298534347109250195389304417076738933612055892377019945995187819635886900215089575501578956560720842671634561372492763642862147,
  463575132811430076984111524897087135971181785153563763081308347089455987460721855728024606151995398989927018097042710751719583723651272481544887289262661866036,
  333700601957130402119730783221411276216405033672777285982199701771312586944804624448405131025405558385782313105190757995361819584253535454766,
  8163065664722636780195681527223539407538308284245998787776435501270288443217609459079592478,
  3804466695001229438004520123672245465109247422843727655609297739847183867056854555
]
def dz45Chunk_43 : List Nat := [
  54431438883927762434266116679577606505297916449019057865796853296810542096721423748657605234127253682822272155063542788950993271126700843816694198188652432013901745766693474347397570707078924609264501012103696073537888323921132622743719235426279764905897464015742531610218705274584831109159107620961692462790897686540679447426267758,
  139439610151437344988964049574447144937579943994361872637300075618976710962857475467081864740726046749445425365016435206042750077784808375366224859809703608430775722548173935897633317893488703042545178471579144630852047778760201153259045447861268599490438374050231036040499337510258270,
  867562367241356556726732897862553642053373616386587617202490847535316390564538906403536870203245490842156986180008947287285478896689083020948261215188778489279109698184084160412384963801550086279993846278484566516403050075204274369424125186569809,
  9824083659352628761046597203417351634530940487008410093814281732382213634527860173227907283984312018340304531856666953888584200222934901758711824410107308850004868692960909527556101754156978914981587523,
  13754738236720265151340983459095378706426036706812943721903732909026195491391537695619474659934743174161347722784957318986598418545410400011904949142582635060,
  5693679927209150128319316931623161300084873203372644526406803869138937066411574309907782174669923646122303975668480519138985241478700,
  251048430378626282429419266585417049691078285016697550449775868443218450408962157723528009809282639857186,
  20911713907356471474338135729630663338364430,
  5079888359824161295181079907850,
  5663076026734085
]
def dz45Chunk_44 : List Nat := [
  53155702035085705490707768506781190072176685257299842004713376970545707624906711085505332410725386589010365095955805921799661835120924237187090104341742661374738884725259255907527350144607643763311326504345510069622658039990958105535242126708864278294818352345915019074747355151993885568723475429856402063574988029583678968035949,
  18637638398093220731900065804165985973456499660139112206532032133266346097026046824172107222217996328818987088844524119301404906795698853562019540683520807976432575336656336782456351678885123216647241413112694154060370260309138104638352818218630875675738003461090895153059567000094302,
  990190473860528758000771320807910118145230614037016373611112388963592093919222065057325628378724613980767268182258069870667629573890289904624549981307351999598662441462349949134556542292679240320383688475919624465304615488131820777037087444751610789213780,
  17436202181760621943759981499133848457147442210307888377059354470367643476512166963468427209029228732754621181255513407539538996798006164155008839810700795594026920801359095974111513426494,
  15123494628289086752117251712330650953941660850856226220816653236374131927764301807062232608030833517358648498341239225805639697904091535091048900410351528534787659676216,
  10596265051738215361569855245563169423082276954178343344383502271853614652631416326941231501921442915924408236444818713755177,
  34410320536069213878365495871626183276430611851147223126257759871706992247248240509287873759351371778993699,
  16078660277416517950679219504789342953548142355984,
  3745897431542927262553736713,
  5506701218308
]
def dz45Chunk_45 : List Nat := [
  51909865268638384268269305182403505929860044196581880930094021470037108722318398341443204956576467302724617666899567520164149683094608981542128864765953587251405905475879214045470358267343461785583102760965216193605827025561061286043089066973530715557893836688053530895632865606736614800521819136794538149534172777577042677356,
  39052642160147511203199663563965593254684232468807945540931915968445694200275469137427895727382633161435044454735833573317450874368422509266726245215507956069579812890664381945533151754194154160619331865081357955966033880363639135026463005630789595113696334367409039067287344262512050715232,
  26720902093184235677708327058782861049532108433331128329213823740619417122843614001269614865095337818313419438208991532836169459058292230977821297536900722019975529455732465719810898154448330181899267182775681508134905514754345247541404793424,
  20102572454024644181950114630288604121525198424644705358873610674888024705555717023108341776976887404116329173156216246444575794758324016773372242653404320527872260325215336142251901674465269434406699798084,
  13754738236720265243632193750179874329139993024428003401017031593610689397314910537107715726880980214260562880245318157047194196508484321519789032888822576692,
  11377652800156820780085649874875778654420171480697576809882209521712343611159457813737844005383798788577489540570141293457738873966124,
  8559594619009103173457755704088329484924212412183965280993587597207251277689651839301578993449504,
  241047730313713906365487592580841912705333921447028215120757465628295682273514757659
]
def dz45Chunk_46 : List Nat := [
  51909865268638384279504887275292974963576170946849922588396442357726257084226696434705933202437178145918929435504991322362485743344388075322597150426352352730986757025025390232801645238049931635428295251179226665933281270559863684153994910734031283237611743598529827930012593043568714719093192817736831753219769967021584813676,
  39052642160147511465234138375174347449130478472039512730811395302652870318912104381621935227224022250433349169933036500688009044517168454591045753724638633081579397077941577132242869777094499834502941669874111586022597753622090806376398782079214612395714877325736072283719708363090739346016,
  26720902093184235671924746471348434390103869697081187364753577956910955910187224363667959779152985210504246020734518926958800620367720188138929493712160307094120731894851042744404418350562704410897021643749015671491523131435284362733054230096,
  20102572454024644181950114630288604121525198424644705358873610674888024705555717023407882789921443152932859850325046864584443876602801993776641192678966894145910574764869133423949112580063537285897450950212,
  13754738236720265210883748188150615937885015343990987851531252670465285217043287037402583983751263616426199594490970286645685035344212498877190376481735326260,
  11377652964240845732839031761131098232800087104203442697309131616605907707577402031629899797115032507466726219504544736574336906825260,
  8559594619009103173457755704088329484924212412183965280993587597207251277689651839429122346454560,
  7424264865219922583207980802776397723879863607812576957384410738689785590713882,
  5515297452548
]
def dz45Chunk_47 : List Nat := [
  51909865268638384279504887275292974953935543488520677438542226120764747315309234934868384099181334357592649411779408459778937194794606457699144569621181885700276382491067499176895339389065917900828773666041248441595392621688821446652032907720915503438398444278426922669766141301800275017405290437877859084966467026598139387500,
  1209205455980221463013329775266344641902068682538198918115462695147539503804699502836091462676497396332499395150805263258134048801956517674688018468662037895358127649721739393008454945064250917334526595215617244214838643680035311738576337581079027540176552474584938265873972386210118646367,
  102745655092979309894371219921110594349115679446643581780738901647351367049845102236799023620375407121366238531714836328999481281880287164856919701926189169745554528354100138685211668721861393303201723060999201283641499885733751695559540361517988608752212,
  670581210671543946677367216795088197632498514215167939868073938796640103563909726558639410847398508599210074498507937355345155051288664263751541445254248720891296926453735714699846434362942,
  15123494628289086853592510568898087516427829720470119350769900501390508420475261688331118969911981594796080740660532721057968896656624012148798185747702110878055209646648,
  37056579552494767679774059028845863566310603284434678860563446188160789626074474057622748338671871709796435189948069426406953,
  4599318286708462834228072491307676210992988508375787420369305653789064955030938030248723032218780667912739,
  5585396101167622875790789595699995970899470,
  5201805552205074939178839906564619,
  5521748301316
]
def dz45Chunk_48 : List Nat := [
  51909865268638384268269305182403505929860044196581876957727907197798542602447960044438801182349010340830434664019341720507482260860277575378017680021233067748770666681783596547985983923120956021338281418585372465075753223060145757424267851600430353125389371128314368923363529739868316018509392903723489395357673309403038615148,
  18637638398093220731900065804165985973456499660139112206532032133266346097026046824172107222217996328818987088844524119301404906795698853562019540683520807976432575336658777763397670157654063774295411050113914823638019247960594418610276285425156327100829771875579843425917630863640158,
  29379942556120124605059497201752129984445074532887090577676101413809768355567389771699762355765330017452151849604731015672098391430780339557374288602411009262128968155609595793263906976586173242791014768564815560369905808978250016388624224064395113339476,
  18283183138941825911342779936866103636498517903096131120831715338579692529998025768789686278047963609529987637102946106501418212027731014847974169403398516437683467830619498286816572663421472320,
  15123494628289086853592510568898087516427829720470119350769900501390508420475261688331118969911981594796080740660532721057968896656624012148798185747702111093559492873784,
  5057003936078745436016906433352630681592852820167124236475999238464494710855062914078956587069782317186088604645630503,
  34511629075272723734168390770300374357758613756082314948424349231632478663015462779965340953506843704316895690755622,
  79822534769391366831141188134225577484,
  81849724663036232587195459485830667,
  5530347682308
]
def dz45Chunk_49 : List Nat := [
  1426038566343007827843912075973493757035381219882754801598718832845127172503248673332132532094374608078453851330312176379914669730525621262875227485454370927597603602032496448458636421923790113598247507076146028447643050104063755140382477770332234905405828385673198737754229026343329035240559473223560972920444487331999872192108,
  37243501815936576333269251227545115906127243486456295338913494330270208706400878522786161438075860090311619387890940696982951676637209286174985419977776405965191713683174337731952144527156729749912263549607888132134126858393217907407447823096471957181121628679814263552021889653149278,
  14702504297901706491904987669960875089018525982652686866856546926395001825408804078035670463941889542105125200721574635973948128033468596894152375761227583434074838532747146673230086640772072485883464473883017435479326251443903553621907303915799216916052,
  18283183138941825911342779936866103636498517903096131120831715338579692529998025768789686278047963609529987637102946106501418212027731014847974169403399895261753750871966158586866753516731382336,
  15123494846394166478589623170498903496402848501190325383396482311975325401833569062037241098373621065440910005651293382007715244114853630796353973205529270973936830527032,
  37834547544907382272002336436085112706450331011570519912573941123891887973492161516975281307302293643570350429263699495,
  9868540849292851389916478884932021468462642406745720000117060944766972253244526970251223034827895896574927723050534,
  79822534769391448384299194895671765516,
  18191421252743741616315557665692171,
  185976534792708
]
def dz45Chunk_50 : List Nat := [
  51909865268638384268269305182403505929860044196581880930094021470037108722318398341439378989059900097802971479759143926110445961172088768454943545833529821221476616485213830580749399872786415518230802307764833844189578379813809562873644115744421870367945423704642661270352640757850102649983619550539796423223062679369235304044,
  18637638398093220731900065804165985973456499660139112206532032133266346097026553486322680566860577076933234729877827087589595277771832029606460636270787155230842833471024661830692529893229028406621567567124216620543556759398014803462507713248981227701879875886264843695919247826880094,
  29379942556120124598700383095688429241932243556354336355447050348523277521498122721013718829878643224915332289406734728860349576464107860825812241984320815690628512132708349981729342962861698130268848813162783156701712052273235684977463978786094437109332,
  68452207899584343495724139187056475026028004328333044374674915518470694354264063817527094025576799313359083764499652742594568706788535612259443847813860208979166197250804700503779200517550376512,
  15123494846394166478586704337222204889749944778431975083815451930387932795077369459919581553071927052950270126740049470494277080907323578691742557885701676423288545349176,
  9868540706972646309405764604778454363528584212770400745998611648781572306502632094843018515541684731307678360407590,
  276030668336213191792746285633707985649660963103355595034904946045547173454340799810963643528390814921197192191411750,
  19532889837073430127687375047407740269902350,
  3721678726556470525594437129,
  6071226462994948368119304
]
def dz45Chunk_51 : List Nat := [
  51909865268638384268269305182403505929860044196581880930094021470037108722318398342212868733218008287927773233814633744791903045993962958202325177034730557957969457208351448860583772147147409772442301566637044920509448876596576828292050716246752833030676692177689687286674715901183180789495105055730273360794868647265283608172,
  18637638398093220731900065804165985973456499660139112206532032133266346097026553486322680566860577076933234729877827087589595277771832029606460636270787155230842833471022220849751211414460087848973397930122995950965907771746558489490584246042455776276788107471775895423061183963334238,
  29379942556120124407926668490545165171314914238425706492209271697675362826988382079095385427428533582041188657695755083792627483066555648103079256570188808393836140145554701338688151941563865129479417905185477495922610533008402542519981932239036611147348,
  18283183138941825911342779936866103636498517903096131120831715338579692529998025768789686278047963609529987637102946106501418212027731014847974169403398516437683467830619498286816572663428822592,
  497760008665987178909380327762419753664632741426363675071227884910257563143796613726073988526525160951051994038399649248455796963954029254255013615847305986757537839671,
  10596265051738215361569855245792621177336873200074007592491834084467745498007375614457133789995883596419029447295579982634537,
  257073592707713313207725328983467058883664163857098291660570489285092031075005233111757453092005791716358691,
  20911713907356471474338051470555980863901198,
  81849724663036232587195459493180939,
  204687578714628
]
def dz45Chunk_52 : List Nat := [
  1708510871398430400114184241649203590524643178404209982514078092486344197494154509972331562829855330151371647094680577810759684756586693665555591138876629004286692147703059381311402497531701523600601213751127875402287742589516991500655502577643914680280930042076256196480303388705935813355115284920670774576832847271497305707,
  136572401194849122221758063031299834990992919061660631142369155512845870708226249466776300592567354488957978256497199778389994649279536621226894518384639204832024661137087210561154807875534686678200283727508845652681577178636107095331119302812355259918091437904106798712371089567219793803872,
  102745655092979309894371219921789659221803895353853938255694627211427804631729513754802173444095296224439352262582765826199554037142982856889996720371552179352142437490252932291357641727704907913632427779872741889096678304622400719560328527509951243882068,
  17436202181760621943759981499133848460385669253521151653228199823236687679556264492898120210403208061232937320489135627193826629951797320203269686587834552651794187770142844357746170115646,
  15123494846394166478589623170498903496402848501190325383396482311975325401833569062037241098373621065440910005651293382007715244114853630796353973205529270973936823176760,
  39672398526535401086280439959513044880332529910562523508188838429268278232639463792766790057511536575874293186327756282824233,
  8975385487222089324530255025334480737031475817695497561367153568178895733038998642336213307733074524706,
  3715299506837138123051289183273677212020749436370827788680954824069515495172634,
  252002046846468
]
def dz45Chunk_53 : List Nat := [
  49505105274809250133771233732608323984012645908910637788862248868977650377577207890929583539066219423106166343459266592131086312459689284398092716878390030517865946198422771439427703810027211383967045878706421045418028591139688998144040959511722842111229876098981596220293742934388672196154391208413604462511479102377578,
  39052642160147511465234138375174347449130478472039512730811395302649472621616269018501284049699277067800395740126017336563864853067126842449666319922001293492957417977876362462645635547206520161330989365899185657212142426092422489360605482930577173642975825373450973843258633281483181133408,
  29379942556120124605059497201752129984445074532887090577676101413811671775657956159057882329260529345052980038692764821710205462990981166510267731432916712711970026979368422566087892687359146312953540470956408596956656199047418404612077945503870282741332,
  18283183138941825911342779936866103636498517903096131120831715338579692529998025768789686278047963609529987637102946106501418212027731014847974169403399895261753750871966158586866974518572748352,
  468275927222068887094993182598448902954344294391860234224538773190904413882803658950685541657548859467684241367705463723722950863398103356354845218913112580697773586999,
  582114380137147340896347809597214644569970535957853009732815350474337835476535048936261419864825432620439061135082623228228137,
  4491521501416914774686195493308736850349834470761444963333758741254831917866413860580057435762168810018,
  7424264972289744746554498785575141853349403649413942537445505423666225800132122,
  2102786
]
def dz45Chunk_54 : List Nat := [
  49505105274809250133771233732608323984012645908910637788862248868977650377577207890929583539066219423106166343459266592131086312459689284398092716878390030517865946198422771439427703810027211383967045878706421045418028591139688998144039037711537696987426598668955757647718005571221522192651020661210953948625379885321834,
  39052642723349326737018423008010768540679748910203994491647156768912069255166694494273419022304032652944203860281312744579206124334606619497927836155266222454349641226670189070617869534373760305783503159970708300944102570125845048224529074702643572591989450065820510622953041851909224271456,
  29379942556120124535109242034695972069222237556455947984659683036788684520949172850045447810557135149465273799648898203100667422435786753198117093287813811262295171332230395569771538890944353773822363974955200098470018877082123625281374121331126073036372,
  757704000642448456601519330060091891620884124390055041382586523902036500024598511664546513032291724848020884508127130961537817465063078276184061891046152998267929650195572378542122819709667650112,
  14769037722938561345298060431501537543868127077724870735265008435390266054434315175199502110378685204268101010596060316495209337631934582363971205784070374570827910711,
  37056579552494767679774059029092002719283331640349054215751227626670254100531344694903861889307423481898717655095885132785193,
  4491521501416914774724138245201053721242411986293165974684244686719596493243974057974263264498616904226,
  7424264865219922633023133816993443144336858005206079088653681841813669629922842,
  4201986
]
def dz45Chunk_55 : List Nat := [
  49505105274809250026620373013382711740411866825081594629957080245971087679025452412851098514560359224314554928062611802714613382821183881635938731450104452094416188212594576170967644479767434867150046723415531855596405067396313924184761039658415629389127892964395565719655593356463318081995497351834671102692110591067754,
  39052642723349326737018423008010768540679748910203994491647156768912069255166694494273419022304032652944203860281312744579206124334606619497927836155266222454349641226670189070617869534373760303670461528045211563965810596287899309352778098943897878541454220640413814228853330302883172716128,
  29379942556120124535109242034695972069222237556455947984659683036788684520949172850045447810557135149465273799648901148251006362713871760752247760622641750877157981639745630484270439219719347599205476525288698617346666605489494961361771555878035253104212,
  68452207899808360513767956567161788131819025231256603572444999362411991804843247974303630337913905441584252771238362015917658346573637757872371959035789104024466365182251238301210613139597185600,
  497760008665987178909380327762419753664632741426363675071227884910257563143796613726073988526525160951051994038399649248455796963954029254255013615847306167077448977975,
  5178371727387593753860174837629888723776833930478489480939334922818695719887315216126519628147653621773610809644810241576,
  276030668336213191792746285633707985649660963103355595034904946045547173454340799810963643528604738615790166331107878,
  14623456333917163602272211851222294028,
  71049141104345576400825777917450,
  6080681582396124374775304
]
def dz45Chunk_56 : List Nat := [
  48344829369930908333760970442000316390637349520420541016131553051805629024699293118378893642080026064841481544095409773762787003871311969475837126394019525264176229649953168395893633294031914343441167304837491796422519928831742850527392113704921682184811570993033281534230206767796221046942400818580652064141584497257,
  20492301332667203046402350197817903118630508594816600440583848795093225460252783116572727991471228245278020276156430328764867818187327918645639329474172511346504572795305111769055078006309315082424265977730353251448135846444676256984058547247594437110709889747451082953079994621325141539077241442,
  29379942556120124535109242034695972069222237554449544221131610062754274615696983941172047140926752547003981912572600779849529833378868879591466688473145587940611971824771136587415894383683327882755774069852958141279090406800943008824438494526724340975188,
  17027541193125607363267596752258114178197940721266093776404592523891192423177907028039625173479284727508190681322427565698901388820010251224016928489691127499270688584651330753058728509,
  15858133503352857498836233231382687981157442783900092473447671280791330425133584864409592959889858781952643364133657131447583361450745279116168674382067074136043977978427739706,
  4938480117213815454335083086444444570450581813999071829816937709169569046838580640766067270758434783466154975308326,
  271102989168633293615353027501271811853157028115849871337376634039332503402082924694151207812148276043347597127071270,
  5585396181718004387250576623478672313028110,
  3728932281474158300642674185,
  72598172454846870445452808
]
def dz45Chunk_57 : List Nat := [
  48344829369930908333760970442000316390637349520420544715685789911110986696852742080985921424869354905377115569784440031378013977009783750288300787236804545952882440288938948043226669015784296111949924103684560942382958226224586972295266297007590164050915180511148321217293457022101403688514206258910847887788967880297,
  20492300132987958221634433950476165477602146543719334579070605794599906863744989906525543647621523036691689132245933522345333802610162885521616311268759053283663194882030086104525134100749279435644593475599715128495970828421856287797951801973820158220086131691229534215355475908979605717504755298,
  29379942556120124598700383095688429241932243556354336355447050348523277521498122721015884250753396239331177556017381552532751719389150643746731335665552936058512726365176150880951056336273684132382119419828783396159378276029966304870059288801237856695892,
  654864463546429635427116422651453318000486830288249941277415955856093851136630592342421299655662606053916088377449157573579252979774086195069864692631102266495407154739976283886568783421,
  502807448230715499883028041150823584628996631384308978649323487884724005572172522995583019549804495733950946382216319313476113330727454335992973496593444800609340276073165519418,
  4938480117213815454335083086444444570450581813999071829816937709169569046838580640766067270758434783599195886454310,
  9868540849292851389916478884932021468462642406745720000117060944766972253244526970251223034827895896574927715700262,
  20911713907356471474338135729630663345714702,
  3737394762211460704865617417,
  76228496304746933828290056
]
def dz45Chunk_58 : List Nat := [
  48344829369930908333760970442000316390637349520420544715685789911110986696852742081706289884837352007560220764777282015226691072800991553466303501603643568083115527608016516432547761787486736804258747922837768367708946549450009981819766853765572018227744999587886665737923841950958452791885526090437198990949317502569,
  39052642160147511203199663563965593254684232468807945540931915968442296502979633779444096016213721481967120207428940059144810396612886619291636755815929360911700824135976644109518389425656730011058920296476971333975699512919727429975397099016550272697328960336670579185735172766151808650848,
  29379942556120124535109242034695972069222237556455947984659683036788684076950963453493079506348757430762683074343692514341404639323062599857629173646542539174579382841731394538602080254052548448519650243014282827404444994507619850004448583274689682476628,
  1073382108377605306359109810984989192567102183213939194778174129200970590462247299836132534475333390903940978943475970294647830742377410642264912505402776755267409820057233960808651040261893475113755256387,
  13754738236720265210883748188150615937885015343990987851531252670465285217043287037402583983751263616426199594490971665469755318385559158998338609162271854132,
  11377652964240845732836835874786965443561391758852618803896601884888244058109583366593258253679389621256552745920882920899543996316204,
  8559594619009103173457755704088329484924212412183965280993587597207251277689651839429122353804832,
  7424264865219922583207980802776397722501039537529535610724289590457105054186010
]
def dz45Chunk_59 : List Nat := [
  47211747431573152363126907853654247958068805687233545732125815415741167906339725164354687165086179299079838718110729214803921564972307884613225488433292348889617851850852794107335666939369960294472698244236833819311125818951271602162298463641011231289727549373781080925120481133262235330170274884384536110577806952,
  42938834150457435105182797859485747723692096133588465795741412942758904320677771331147604019996370671841947566332254152908389572939214788507651798402245666890801070457734766099756730188735187274606120263860883372241458017399044656345522923949897307687672800348952441199732262838521585009959554100572772,
  26720902093184235614088940596680888183275089937938853822433596212057349545785621970474566757137615632712079854485357386094078391873210966748619442968650754123811656135143177413533556964464901524818932006501025504924650671859201923535622639184,
  20102572454024644051417442115772890435302240921945425596787442213353651122658149741342082516132993582107539441061652401535144338031009134116336412828250938399770264672084854997549801552357116927865241210436,
  13754738236720265127547191148429626170958355879805113251238520871882676695323792604965914030255884475532292581406895456173349323286011449264227717577697136180,
  5693679927209150128319316931623161300084871184240496313569633201330137388807820118666719002956495785193681259219617598773798669125164,
  8559594619009103117877467966513963367158982507245059640944043680014442624745091233633431564859936,
  7424264865219922633023133816993443142958033934923037741962865312568236306348570
]
def dz45Chunk_60 : List Nat := [
  47211747431573152434658292327577141599679918944457922483936106565268312395860210509376744752799235253449686100355851799444416306951732314357302169602642516731777304289059225635990509885049166754341028674345950697880369083850823656077140918023792493887987102650186545056635348271858858807467172974633323083356704360,
  143206542155290113182802182701112991474368901043214526762899926610689115943409398262609724531098827353623491461701303252313481737697690616244563701842547085263494535030109895505596103892858186293164022447277903665863089332584611726219801868582792551206342824649195710143621083814390105994601069154,
  29379942556120124535109242034695972069222237556455947984659683036788684520949172850045447810557135149465273799648901148251006362713871760752247760622643966561921078797809769371278587201359742816725800764164722538581910658942961965370485355290388921847380,
  502265304229080836802075460462683846219466037512349385680081121689827383192797431952824677722184526318322747364385839798103292321358475275129349023486438749740432501001584426955589825540759813696,
  497760008665987178909380327762419753664632741426363675071227884910257563143796613726073988526525160951051994038399649248455796963954029254255013615847306167077456328247,
  10347914940354549513836001608935213324276088453225340642534762064911814714002646112915328467221903751565682245237022395944,
  36947800336823615500002281675864367877392901378486835852122989378800671849113438981421173151662396136299170341077542,
  79822534769391448384299307045861983756,
  71049141104420597363418511456778,
  66169669017587413504519
]
def dz45Chunk_61 : List Nat := [
  47211747431573152679907150082083694500338918704547429514188685171360333745853918385119406922180060556713716326315692585071455961758983618307455982644663299685595195340109171063060748452211710735341950713996363253287599501309733100413816800258003367177034162161162194329647134319808033829639105272848820762989886056,
  40949663305718836982169351880886816550819440594297304101223289640871883167120735946143294825128969829889707964564727700092111160222398356070516230811909590932010849957543728843056222483377209466150570941909793629389798945324913384717775103369040719552285022253398954282569024759608739927160786530,
  29379942556120124598700383095688429241932243556354336355447050348523277521498122721015884250753396239331177556017381552532751719389150643746731335665552936058512726365176150880951056336273684132382119419828783396159378276029966304870059288801237849345620,
  8934952037955216621119073870329214116457447552938637129232622984638805063318127137032324741129125332360585791953325353492787779779145825589064968767206318522293054118189707016509824683479615,
  15123494628289086752117251712330650953941660850856226220816653236375447717271997547022454156428652772941162348747006649248379961905034883108326486071530962966640592948792,
  10347915089588100939033061763245282639728786088064788422249513937357045559210367506778546388595159097582429918403143275048,
  4938480406326899839860260188820928399993020332194457262183593006312983116069397377030231042320822070042047950097958,
  79822534769391448384299307045867234828,
  19019093003731969906164645844490,
  74441890922604427566599
]
def dz45Chunk_62 : List Nat := [
  45024630958150055277945430616049049337452703177674813968778434196229243727043052037886859046598606348167437579995073713824859214329926080630281069428981477275357585814357286481163215246871879435952602643206357524151641088536691880749437782660370056932140308108032406332312906697896509399912325782840532799078,
  157457258273335395715142104150706493742884160568337068840645614313909728512024461382898684536995429997507359468887637501251799143246036872063100783923823276171989138081036384379523238708440114712323825862366330999890042956026207876344871611689672672200613831585934911429209092607713392494792996906062640593510,
  26720902093184235671924746471348434390103869697081187364753577956910955910187224363665990340340288844268190850386176615629983258681120660936187270621597264267150776489617974134025227055843049565905318132922272349213840467171203351976754548304,
  20102572454024644186301197067443558103087831178323445862203488143809003889034963809176635204046680655555653532704239500374034443260924556560960538850757914118717816382354532884894130151616777528804812787268,
  508327128941810585288405158370977935107404823619314909014280669276572710427144208714845545675838268588015097255578807557481600586974177543965138229886426556980,
  39789199319896835598936846049516626160545492121169282888595636377801613458381483734472530905058505267170822989552626531002974533073452,
  8559594619009103175310429131885387721403471876266525386026016834760378934639909498763514468121120,
  7250258657441330679049624345756579120221632521560910010862675891499041402393,
  4731014706030638232071
]
def dz45Chunk_63 : List Nat := [
  45024630958150055580050611574252790928210180954501561655224499865879479703752602158216517675345322845807852353988540654986089745310477016614357232068193848145142592196492191398032727734066600184416161101848116233620347161478739857831258111547550370020089860511776110762246919557454832029430652807613383708262,
  45024630958150055580050611574252790928210180954501561655224499865875562425474089942921399458294203381920928028171156901264435579817875426431931040937722178671639095927997550096714381267016978447940632450121286122512416412678403408821034086445561418220599213456873170538703777906481408828680923567598612778598,
  26720902478542555426385115517427634011515969377160906661809624177280303281815229296728979654304087097158061581440928204225505241496304371414016170934068309156143529018130828074080398249626943983536168740981947621851543486781147115458312277584,
  20102573169379230040418339905551800615307089978022238519271650699229474682299031536146168456686004148932371924422194765051233177469806226814197998715804202435789715442950231141802949177874967133966093531716,
  51497717559967871877031850179831249194854270044680790324345721045838999222217507330088410520833552758444816026351418444594464028012721428289841185736450933300,
  11377652964240845732836835874786965443561391758852618803896601884888244058109583366593258253679389621256552745920882921056774163271212,
  8559594619009103117877467966513963367158982507245059640944043680014442624745091233821448057392672,
  27144956607028732269198901463489976430508099541225944052434735483502550709785,
  4731014724741682155015
]

def dz45Chunk : Fin 64 → List Nat
  | ⟨0, _⟩ => dz45Chunk_0
  | ⟨1, _⟩ => dz45Chunk_1
  | ⟨2, _⟩ => dz45Chunk_2
  | ⟨3, _⟩ => dz45Chunk_3
  | ⟨4, _⟩ => dz45Chunk_4
  | ⟨5, _⟩ => dz45Chunk_5
  | ⟨6, _⟩ => dz45Chunk_6
  | ⟨7, _⟩ => dz45Chunk_7
  | ⟨8, _⟩ => dz45Chunk_8
  | ⟨9, _⟩ => dz45Chunk_9
  | ⟨10, _⟩ => dz45Chunk_10
  | ⟨11, _⟩ => dz45Chunk_11
  | ⟨12, _⟩ => dz45Chunk_12
  | ⟨13, _⟩ => dz45Chunk_13
  | ⟨14, _⟩ => dz45Chunk_14
  | ⟨15, _⟩ => dz45Chunk_15
  | ⟨16, _⟩ => dz45Chunk_16
  | ⟨17, _⟩ => dz45Chunk_17
  | ⟨18, _⟩ => dz45Chunk_18
  | ⟨19, _⟩ => dz45Chunk_19
  | ⟨20, _⟩ => dz45Chunk_20
  | ⟨21, _⟩ => dz45Chunk_21
  | ⟨22, _⟩ => dz45Chunk_22
  | ⟨23, _⟩ => dz45Chunk_23
  | ⟨24, _⟩ => dz45Chunk_24
  | ⟨25, _⟩ => dz45Chunk_25
  | ⟨26, _⟩ => dz45Chunk_26
  | ⟨27, _⟩ => dz45Chunk_27
  | ⟨28, _⟩ => dz45Chunk_28
  | ⟨29, _⟩ => dz45Chunk_29
  | ⟨30, _⟩ => dz45Chunk_30
  | ⟨31, _⟩ => dz45Chunk_31
  | ⟨32, _⟩ => dz45Chunk_32
  | ⟨33, _⟩ => dz45Chunk_33
  | ⟨34, _⟩ => dz45Chunk_34
  | ⟨35, _⟩ => dz45Chunk_35
  | ⟨36, _⟩ => dz45Chunk_36
  | ⟨37, _⟩ => dz45Chunk_37
  | ⟨38, _⟩ => dz45Chunk_38
  | ⟨39, _⟩ => dz45Chunk_39
  | ⟨40, _⟩ => dz45Chunk_40
  | ⟨41, _⟩ => dz45Chunk_41
  | ⟨42, _⟩ => dz45Chunk_42
  | ⟨43, _⟩ => dz45Chunk_43
  | ⟨44, _⟩ => dz45Chunk_44
  | ⟨45, _⟩ => dz45Chunk_45
  | ⟨46, _⟩ => dz45Chunk_46
  | ⟨47, _⟩ => dz45Chunk_47
  | ⟨48, _⟩ => dz45Chunk_48
  | ⟨49, _⟩ => dz45Chunk_49
  | ⟨50, _⟩ => dz45Chunk_50
  | ⟨51, _⟩ => dz45Chunk_51
  | ⟨52, _⟩ => dz45Chunk_52
  | ⟨53, _⟩ => dz45Chunk_53
  | ⟨54, _⟩ => dz45Chunk_54
  | ⟨55, _⟩ => dz45Chunk_55
  | ⟨56, _⟩ => dz45Chunk_56
  | ⟨57, _⟩ => dz45Chunk_57
  | ⟨58, _⟩ => dz45Chunk_58
  | ⟨59, _⟩ => dz45Chunk_59
  | ⟨60, _⟩ => dz45Chunk_60
  | ⟨61, _⟩ => dz45Chunk_61
  | ⟨62, _⟩ => dz45Chunk_62
  | ⟨63, _⟩ => dz45Chunk_63
  | ⟨_ + 64, h⟩ => absurd h (by omega)

def W_DblZeroCE1E1 (w : Word) : Prop :=
  ∃ c : Fin 64, ∃ v ∈ dz45Chunk c, decWord (unpack55Word v) = w

def B_DblZeroCE1E1 (w : Word) : Prop :=
  ∃ c : Fin 64, ∃ v ∈ dz45Chunk c, invWord (decWord (unpack55Word v)) = w

theorem DblZeroCE1E1_inv_iff (w : Word) : B_DblZeroCE1E1 w ↔ W_DblZeroCE1E1 (invWord w) := by
  constructor
  · rintro ⟨c, v, hmem, rfl⟩; exact ⟨c, v, hmem, (invWord_invWord _).symm⟩
  · rintro ⟨c, v, hmem, heq⟩; exact ⟨c, v, hmem, by rw [← invWord_invWord w, heq]⟩

def checkDz45Packed (v : Nat) : Bool := checkJointPair m4_6 dz45PairOpNat v

section
set_option maxRecDepth 16384
set_option maxHeartbeats 80000000
private theorem dz45Chunk_0_ok : dz45Chunk_0.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_1_ok : dz45Chunk_1.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_2_ok : dz45Chunk_2.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_3_ok : dz45Chunk_3.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_4_ok : dz45Chunk_4.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_5_ok : dz45Chunk_5.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_6_ok : dz45Chunk_6.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_7_ok : dz45Chunk_7.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_8_ok : dz45Chunk_8.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_9_ok : dz45Chunk_9.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_10_ok : dz45Chunk_10.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_11_ok : dz45Chunk_11.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_12_ok : dz45Chunk_12.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_13_ok : dz45Chunk_13.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_14_ok : dz45Chunk_14.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_15_ok : dz45Chunk_15.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_16_ok : dz45Chunk_16.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_17_ok : dz45Chunk_17.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_18_ok : dz45Chunk_18.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_19_ok : dz45Chunk_19.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_20_ok : dz45Chunk_20.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_21_ok : dz45Chunk_21.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_22_ok : dz45Chunk_22.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_23_ok : dz45Chunk_23.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_24_ok : dz45Chunk_24.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_25_ok : dz45Chunk_25.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_26_ok : dz45Chunk_26.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_27_ok : dz45Chunk_27.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_28_ok : dz45Chunk_28.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_29_ok : dz45Chunk_29.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_30_ok : dz45Chunk_30.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_31_ok : dz45Chunk_31.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_32_ok : dz45Chunk_32.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_33_ok : dz45Chunk_33.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_34_ok : dz45Chunk_34.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_35_ok : dz45Chunk_35.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_36_ok : dz45Chunk_36.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_37_ok : dz45Chunk_37.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_38_ok : dz45Chunk_38.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_39_ok : dz45Chunk_39.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_40_ok : dz45Chunk_40.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_41_ok : dz45Chunk_41.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_42_ok : dz45Chunk_42.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_43_ok : dz45Chunk_43.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_44_ok : dz45Chunk_44.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_45_ok : dz45Chunk_45.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_46_ok : dz45Chunk_46.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_47_ok : dz45Chunk_47.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_48_ok : dz45Chunk_48.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_49_ok : dz45Chunk_49.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_50_ok : dz45Chunk_50.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_51_ok : dz45Chunk_51.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_52_ok : dz45Chunk_52.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_53_ok : dz45Chunk_53.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_54_ok : dz45Chunk_54.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_55_ok : dz45Chunk_55.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_56_ok : dz45Chunk_56.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_57_ok : dz45Chunk_57.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_58_ok : dz45Chunk_58.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_59_ok : dz45Chunk_59.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_60_ok : dz45Chunk_60.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_61_ok : dz45Chunk_61.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_62_ok : dz45Chunk_62.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_63_ok : dz45Chunk_63.all checkDz45Packed = true := Eq.refl true
private theorem dz45Chunk_all_ok (c : Fin 64) : (dz45Chunk c).all checkDz45Packed = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact dz45Chunk_0_ok
  | 1, _ => exact dz45Chunk_1_ok
  | 2, _ => exact dz45Chunk_2_ok
  | 3, _ => exact dz45Chunk_3_ok
  | 4, _ => exact dz45Chunk_4_ok
  | 5, _ => exact dz45Chunk_5_ok
  | 6, _ => exact dz45Chunk_6_ok
  | 7, _ => exact dz45Chunk_7_ok
  | 8, _ => exact dz45Chunk_8_ok
  | 9, _ => exact dz45Chunk_9_ok
  | 10, _ => exact dz45Chunk_10_ok
  | 11, _ => exact dz45Chunk_11_ok
  | 12, _ => exact dz45Chunk_12_ok
  | 13, _ => exact dz45Chunk_13_ok
  | 14, _ => exact dz45Chunk_14_ok
  | 15, _ => exact dz45Chunk_15_ok
  | 16, _ => exact dz45Chunk_16_ok
  | 17, _ => exact dz45Chunk_17_ok
  | 18, _ => exact dz45Chunk_18_ok
  | 19, _ => exact dz45Chunk_19_ok
  | 20, _ => exact dz45Chunk_20_ok
  | 21, _ => exact dz45Chunk_21_ok
  | 22, _ => exact dz45Chunk_22_ok
  | 23, _ => exact dz45Chunk_23_ok
  | 24, _ => exact dz45Chunk_24_ok
  | 25, _ => exact dz45Chunk_25_ok
  | 26, _ => exact dz45Chunk_26_ok
  | 27, _ => exact dz45Chunk_27_ok
  | 28, _ => exact dz45Chunk_28_ok
  | 29, _ => exact dz45Chunk_29_ok
  | 30, _ => exact dz45Chunk_30_ok
  | 31, _ => exact dz45Chunk_31_ok
  | 32, _ => exact dz45Chunk_32_ok
  | 33, _ => exact dz45Chunk_33_ok
  | 34, _ => exact dz45Chunk_34_ok
  | 35, _ => exact dz45Chunk_35_ok
  | 36, _ => exact dz45Chunk_36_ok
  | 37, _ => exact dz45Chunk_37_ok
  | 38, _ => exact dz45Chunk_38_ok
  | 39, _ => exact dz45Chunk_39_ok
  | 40, _ => exact dz45Chunk_40_ok
  | 41, _ => exact dz45Chunk_41_ok
  | 42, _ => exact dz45Chunk_42_ok
  | 43, _ => exact dz45Chunk_43_ok
  | 44, _ => exact dz45Chunk_44_ok
  | 45, _ => exact dz45Chunk_45_ok
  | 46, _ => exact dz45Chunk_46_ok
  | 47, _ => exact dz45Chunk_47_ok
  | 48, _ => exact dz45Chunk_48_ok
  | 49, _ => exact dz45Chunk_49_ok
  | 50, _ => exact dz45Chunk_50_ok
  | 51, _ => exact dz45Chunk_51_ok
  | 52, _ => exact dz45Chunk_52_ok
  | 53, _ => exact dz45Chunk_53_ok
  | 54, _ => exact dz45Chunk_54_ok
  | 55, _ => exact dz45Chunk_55_ok
  | 56, _ => exact dz45Chunk_56_ok
  | 57, _ => exact dz45Chunk_57_ok
  | 58, _ => exact dz45Chunk_58_ok
  | 59, _ => exact dz45Chunk_59_ok
  | 60, _ => exact dz45Chunk_60_ok
  | 61, _ => exact dz45Chunk_61_ok
  | 62, _ => exact dz45Chunk_62_ok
  | 63, _ => exact dz45Chunk_63_ok
  | _ + 64, h => omega

private theorem h7_W_in_DblZeroCE1E1 : ∀ i : Fin 7, W_DblZeroCE1E1 (dz45H7U i ++ dz45H7V i)
  | ⟨0, _⟩ => ⟨⟨53, by decide⟩, dz45Chunk_53[8]'(by decide), List.getElem_mem (l := dz45Chunk_53) (n := 8) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨46, by decide⟩, dz45Chunk_46[7]'(by decide), List.getElem_mem (l := dz45Chunk_46) (n := 7) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨50, by decide⟩, dz45Chunk_50[5]'(by decide), List.getElem_mem (l := dz45Chunk_50) (n := 5) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨33, by decide⟩, dz45Chunk_33[4]'(by decide), List.getElem_mem (l := dz45Chunk_33) (n := 4) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨59, by decide⟩, dz45Chunk_59[2]'(by decide), List.getElem_mem (l := dz45Chunk_59) (n := 2) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨39, by decide⟩, dz45Chunk_39[1]'(by decide), List.getElem_mem (l := dz45Chunk_39) (n := 1) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨4, by decide⟩, dz45Chunk_4[9]'(by decide), List.getElem_mem (l := dz45Chunk_4) (n := 9) (by decide), by rfl⟩
  | ⟨_ + 7, h⟩ => by omega

private theorem h7_B_in_DblZeroCE1E1 : ∀ i j : Fin 7, Dz45H7Edge i j → B_DblZeroCE1E1 (dz45H7U i ++ dz45H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨54, by decide⟩, dz45Chunk_54[8]'(by decide), List.getElem_mem (l := dz45Chunk_54) (n := 8) (by decide), by rfl⟩
  · exact ⟨⟨45, by decide⟩, dz45Chunk_45[6]'(by decide), List.getElem_mem (l := dz45Chunk_45) (n := 6) (by decide), by rfl⟩
  · exact ⟨⟨3, by decide⟩, dz45Chunk_3[3]'(by decide), List.getElem_mem (l := dz45Chunk_3) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨54, by decide⟩, dz45Chunk_54[8]'(by decide), List.getElem_mem (l := dz45Chunk_54) (n := 8) (by decide), by rfl⟩
  · exact ⟨⟨47, by decide⟩, dz45Chunk_47[7]'(by decide), List.getElem_mem (l := dz45Chunk_47) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨39, by decide⟩, dz45Chunk_39[4]'(by decide), List.getElem_mem (l := dz45Chunk_39) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨47, by decide⟩, dz45Chunk_47[7]'(by decide), List.getElem_mem (l := dz45Chunk_47) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨45, by decide⟩, dz45Chunk_45[3]'(by decide), List.getElem_mem (l := dz45Chunk_45) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨60, by decide⟩, dz45Chunk_60[5]'(by decide), List.getElem_mem (l := dz45Chunk_60) (n := 5) (by decide), by rfl⟩
  · exact ⟨⟨60, by decide⟩, dz45Chunk_60[5]'(by decide), List.getElem_mem (l := dz45Chunk_60) (n := 5) (by decide), by rfl⟩
  · exact ⟨⟨45, by decide⟩, dz45Chunk_45[3]'(by decide), List.getElem_mem (l := dz45Chunk_45) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨22, by decide⟩, dz45Chunk_22[3]'(by decide), List.getElem_mem (l := dz45Chunk_22) (n := 3) (by decide), by rfl⟩
end

/-- `[机证]` 17TH ATLAS FAMILY CROWN JEWEL (`DblZeroC_k4e1_k5e1(1864)`, `62`c / `76` AST, `1,174` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, `(W_DblZeroCE1E1, B_DblZeroCE1E1)` is `P_d`-sound and satisfies
    EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`! -/
theorem theorem_DblZeroCK4E1K5E1_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utDblZeroCK4E1K5E1.isClosed 0 = true ∧
    utDblZeroCK4E1K5E1.astSize = 76 ∧
    (∀ w, B_DblZeroCE1E1 w ↔ W_DblZeroCE1E1 (invWord w)) ∧
    (∀ w, W_DblZeroCE1E1 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_DblZeroCE1E1 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_DblZeroCE1E1 B_DblZeroCE1E1) ∧
    SignedPromiseCertifies (dz45Rep3 K) W_DblZeroCE1E1 B_DblZeroCE1E1 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_DblZeroCE1E1 B_DblZeroCE1E1) ∧
    NonNegPromiseCertifies (nfaToNonNeg K dz45NFA4) W_DblZeroCE1E1 B_DblZeroCE1E1 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_DblZeroCE1E1 B_DblZeroCE1E1) ∧
    NFAPromiseCertifies dz45NFA4 W_DblZeroCE1E1 B_DblZeroCE1E1 := by
  have hlb := theorem_Dz45H7_universal_lower_bounds K W_DblZeroCE1E1 B_DblZeroCE1E1 dz45H7U dz45H7V h7_W_in_DblZeroCE1E1 h7_B_in_DblZeroCE1E1
  have hnfa : NFAPromiseCertifies dz45NFA4 W_DblZeroCE1E1 B_DblZeroCE1E1 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_6 dz45PairOpNat (List.all_eq_true.mp (dz45Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_6 (fun k => (dz45PairOpNat k).2) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_6 dz45PairOpNat (List.all_eq_true.mp (dz45Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_6 (fun k => (dz45PairOpNat k).2) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utDblZeroCK4E1K5E1_isClosed, utDblZeroCK4E1K5E1_astSize, DblZeroCE1E1_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K dz45NFA4 W_DblZeroCE1E1 B_DblZeroCE1E1 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_6 dz45PairOpNat (List.all_eq_true.mp (dz45Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_6 dz45PairOpNat (List.all_eq_true.mp (dz45Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_6 dz45PairOpNat (List.all_eq_true.mp (dz45Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold dz45Rep3 dz45MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (dz45PairOpNat k).1) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_6 dz45PairOpNat (List.all_eq_true.mp (dz45Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold dz45Rep3 dz45MatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (dz45PairOpNat k).1) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

-- ============================================================================
-- SECTION 7: PILLAR 1 — UNIVERSAL `W[734]` `Y21` BOOLEAN-RANK >= 3 OBSTRUCTION
--   ON `Cpl_H7jK1_n4e1(2084)` (`W = 735`, `W = [91, 372, 734]`, `B = [151, 471, 580]`)
-- ============================================================================

/-- A Boolean relation `M` on `Fin k` embeds a `3 x 3` upper-triangular Boolean fooling set
    (diagonal hits `M u_i v_i` and strictly upper-triangular misses `¬ M u_i v_j` for `i < j`). -/
def HasBoolTri3 {k : Nat} (M : Fin k → Fin k → Prop) : Prop :=
  ∃ (u0 u1 u2 v0 v1 v2 : Fin k),
    u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧
    v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧
    M u0 v0 ∧ M u1 v1 ∧ M u2 v2 ∧
    ¬ M u0 v1 ∧ ¬ M u0 v2 ∧ ¬ M u1 v2

/-- A Boolean relation `M` on `Fin k` has Boolean (Schein) rank `<= 2` iff it is a union
    of at most 2 combinatorial rectangles `(a1 x b1) ∪ (a2 x b2)`. -/
def HasBoolRankLe2 {k : Nat} (M : Fin k → Fin k → Prop) : Prop :=
  ∃ (a1 a2 b1 b2 : Fin k → Prop),
    ∀ u v : Fin k, M u v ↔ (a1 u ∧ b1 v) ∨ (a2 u ∧ b2 v)

/-- Pure pigeonhole proof (zero extra foundations): `HasBoolTri3 M` strictly forbids `HasBoolRankLe2 M`. -/
theorem theorem_boolTri3_not_rank_le_2 {k : Nat} {M : Fin k → Fin k → Prop}
    (htri : HasBoolTri3 M) : ¬ HasBoolRankLe2 M := by
  rcases htri with ⟨u0, u1, u2, v0, v1, v2, _, _, _, _, _, _, h00, h11, h22, h01, h02, h12⟩
  rintro ⟨a1, a2, b1, b2, hcov⟩
  rcases (hcov u0 v0).mp h00 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · rcases (hcov u1 v1).mp h11 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · exact h01 ((hcov u0 v1).mpr (Or.inl ⟨ha0, hb1⟩))
    · rcases (hcov u2 v2).mp h22 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact h02 ((hcov u0 v2).mpr (Or.inl ⟨ha0, hb2⟩))
      · exact h12 ((hcov u1 v2).mpr (Or.inr ⟨ha1, hb2⟩))
  · rcases (hcov u1 v1).mp h11 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · rcases (hcov u2 v2).mp h22 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact h12 ((hcov u1 v2).mpr (Or.inl ⟨ha1, hb2⟩))
      · exact h02 ((hcov u0 v2).mpr (Or.inr ⟨ha0, hb2⟩))
    · exact h01 ((hcov u0 v1).mpr (Or.inr ⟨ha0, hb1⟩))

theorem theorem_boolTri3_dim_ge_3 {k : Nat} {M : Fin k → Fin k → Prop}
    (htri : HasBoolTri3 M) : 3 ≤ k := by
  rcases htri with ⟨u0, u1, u2, _, _, _, h01, h02, h12, _⟩
  have hn01 : u0.val ≠ u1.val := fun h => h01 (Fin.ext h)
  have hn02 : u0.val ≠ u2.val := fun h => h02 (Fin.ext h)
  have hn12 : u1.val ≠ u2.val := fun h => h12 (Fin.ext h)
  have l0 := u0.isLt; have l1 := u1.isLt; have l2 := u2.isLt
  omega

/-- Universal Hankel-block Boolean-rank `>= 3` theorem for every `PromiseSafeNFA k`. -/
theorem theorem_hankel_block_cut_rank3 {k : Nat} (A : PromiseSafeNFA k) (W B : Word → Prop)
    (P0 P1 P2 X T0 T1 T2 : Word)
    (hcert : NFAPromiseCertifies A W B)
    (hW02 : W (P0 ++ X ++ T2)) (hW10 : W (P1 ++ X ++ T0)) (hW21 : W (P2 ++ X ++ T1))
    (hB00 : B (P0 ++ X ++ T0)) (hB01 : B (P0 ++ X ++ T1)) (hB11 : B (P1 ++ X ++ T1)) :
    (∀ L R : Word, X = L ++ R →
      ∃ q0 q1 q2 : Fin k, q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 ∧
        (∃ s0 f0, A.init s0 ∧ nfaRun A s0 (P0 ++ L) q0 ∧ nfaRun A q0 (R ++ T2) f0 ∧ A.accept f0) ∧
        (∃ s1 f1, A.init s1 ∧ nfaRun A s1 (P1 ++ L) q1 ∧ nfaRun A q1 (R ++ T0) f1 ∧ A.accept f1) ∧
        (∃ s2 f2, A.init s2 ∧ nfaRun A s2 (P2 ++ L) q2 ∧ nfaRun A q2 (R ++ T1) f2 ∧ A.accept f2)) ∧
    (∀ L R : Word, ∀ a : SignedLetter, X = L ++ a :: R →
      HasBoolTri3 (fun u v => A.trans u a v) ∧ ¬ HasBoolRankLe2 (fun u v => A.trans u a v)) := by
  have hcut : ∀ L R : Word, X = L ++ R →
      ∃ q0 q1 q2 : Fin k, q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 ∧
        (∃ s0 f0, A.init s0 ∧ nfaRun A s0 (P0 ++ L) q0 ∧ nfaRun A q0 (R ++ T2) f0 ∧ A.accept f0) ∧
        (∃ s1 f1, A.init s1 ∧ nfaRun A s1 (P1 ++ L) q1 ∧ nfaRun A q1 (R ++ T0) f1 ∧ A.accept f1) ∧
        (∃ s2 f2, A.init s2 ∧ nfaRun A s2 (P2 ++ L) q2 ∧ nfaRun A q2 (R ++ T1) f2 ∧ A.accept f2) := by
    intro L R hX
    have heq02 : P0 ++ X ++ T2 = (P0 ++ L) ++ (R ++ T2) := by rw [hX]; simp [List.append_assoc]
    have heq10 : P1 ++ X ++ T0 = (P1 ++ L) ++ (R ++ T0) := by rw [hX]; simp [List.append_assoc]
    have heq21 : P2 ++ X ++ T1 = (P2 ++ L) ++ (R ++ T1) := by rw [hX]; simp [List.append_assoc]
    have heq00 : P0 ++ X ++ T0 = (P0 ++ L) ++ (R ++ T0) := by rw [hX]; simp [List.append_assoc]
    have heq01 : P0 ++ X ++ T1 = (P0 ++ L) ++ (R ++ T1) := by rw [hX]; simp [List.append_assoc]
    have heq11 : P1 ++ X ++ T1 = (P1 ++ L) ++ (R ++ T1) := by rw [hX]; simp [List.append_assoc]
    rcases hcert.1 _ hW02 with ⟨s0, f0, hi0, hr0, ha0⟩
    rw [heq02] at hr0
    rcases (nfaRun_append A s0 f0 (P0 ++ L) (R ++ T2)).mp hr0 with ⟨q0, hL0, hR0⟩
    rcases hcert.1 _ hW10 with ⟨s1, f1, hi1, hr1, ha1⟩
    rw [heq10] at hr1
    rcases (nfaRun_append A s1 f1 (P1 ++ L) (R ++ T0)).mp hr1 with ⟨q1, hL1, hR1⟩
    rcases hcert.1 _ hW21 with ⟨s2, f2, hi2, hr2, ha2⟩
    rw [heq21] at hr2
    rcases (nfaRun_append A s2 f2 (P2 ++ L) (R ++ T1)).mp hr2 with ⟨q2, hL2, hR2⟩
    have h01 : q0 ≠ q1 := by
      intro heq; subst heq; apply hcert.2 _ hB00; refine ⟨s0, f1, hi0, ?_, ha1⟩
      rw [heq00]; exact (nfaRun_append A s0 f1 (P0 ++ L) (R ++ T0)).mpr ⟨q0, hL0, hR1⟩
    have h02 : q0 ≠ q2 := by
      intro heq; subst heq; apply hcert.2 _ hB01; refine ⟨s0, f2, hi0, ?_, ha2⟩
      rw [heq01]; exact (nfaRun_append A s0 f2 (P0 ++ L) (R ++ T1)).mpr ⟨q0, hL0, hR2⟩
    have h12 : q1 ≠ q2 := by
      intro heq; subst heq; apply hcert.2 _ hB11; refine ⟨s1, f2, hi1, ?_, ha2⟩
      rw [heq11]; exact (nfaRun_append A s1 f2 (P1 ++ L) (R ++ T1)).mpr ⟨q1, hL1, hR2⟩
    exact ⟨q0, q1, q2, h01, h02, h12, ⟨s0, f0, hi0, hL0, hR0, ha0⟩, ⟨s1, f1, hi1, hL1, hR1, ha1⟩, ⟨s2, f2, hi2, hL2, hR2, ha2⟩⟩
  refine ⟨hcut, ?_⟩
  intro L R a hX
  rcases hcut L (a :: R) hX with ⟨u0, u1, u2, hu01, hu02, hu12,
    ⟨s0, f0, hi0, hL0, hR0, ha0⟩, ⟨s1, f1, hi1, hL1, hR1, ha1⟩, ⟨s2, f2, hi2, hL2, hR2, ha2⟩⟩
  rcases hR0 with ⟨v0, ht0, hR0'⟩; rcases hR1 with ⟨v1, ht1, hR1'⟩; rcases hR2 with ⟨v2, ht2, hR2'⟩
  have heq00 : P0 ++ X ++ T0 = (P0 ++ L) ++ (a :: (R ++ T0)) := by rw [hX]; simp [List.append_assoc]
  have heq01 : P0 ++ X ++ T1 = (P0 ++ L) ++ (a :: (R ++ T1)) := by rw [hX]; simp [List.append_assoc]
  have heq11 : P1 ++ X ++ T1 = (P1 ++ L) ++ (a :: (R ++ T1)) := by rw [hX]; simp [List.append_assoc]
  have hnt01 : ¬ A.trans u0 a v1 := by
    intro htr; apply hcert.2 _ hB00; refine ⟨s0, f1, hi0, ?_, ha1⟩
    rw [heq00]; exact (nfaRun_append A s0 f1 (P0 ++ L) (a :: (R ++ T0))).mpr ⟨u0, hL0, ⟨v1, htr, hR1'⟩⟩
  have hnt02 : ¬ A.trans u0 a v2 := by
    intro htr; apply hcert.2 _ hB01; refine ⟨s0, f2, hi0, ?_, ha2⟩
    rw [heq01]; exact (nfaRun_append A s0 f2 (P0 ++ L) (a :: (R ++ T1))).mpr ⟨u0, hL0, ⟨v2, htr, hR2'⟩⟩
  have hnt12 : ¬ A.trans u1 a v2 := by
    intro htr; apply hcert.2 _ hB11; refine ⟨s1, f2, hi1, ?_, ha2⟩
    rw [heq11]; exact (nfaRun_append A s1 f2 (P1 ++ L) (a :: (R ++ T1))).mpr ⟨u1, hL1, ⟨v2, htr, hR2'⟩⟩
  have hv01 : v0 ≠ v1 := fun heq => hnt01 (heq ▸ ht0)
  have hv02 : v0 ≠ v2 := fun heq => hnt02 (heq ▸ ht0)
  have hv12 : v1 ≠ v2 := fun heq => hnt12 (heq ▸ ht1)
  have htri : HasBoolTri3 (fun u v => A.trans u a v) :=
    ⟨u0, u1, u2, v0, v1, v2, hu01, hu02, hu12, hv01, hv02, hv12, ht0, ht1, ht2, hnt01, hnt02, hnt12⟩
  exact ⟨htri, theorem_boolTri3_not_rank_le_2 htri⟩

/-- Nonnegative linear representation corollary over EVERY `[OrderedFieldK K]`. -/
theorem theorem_hankel_block_nonneg_rank3 (K : Type) [OrderedFieldK K] {k : Nat}
    (nn : NonNegLinearRep K k) (W B : Word → Prop)
    (P0 P1 P2 X T0 T1 T2 : Word)
    (hcert : NonNegPromiseCertifies nn W B)
    (hW02 : W (P0 ++ X ++ T2)) (hW10 : W (P1 ++ X ++ T0)) (hW21 : W (P2 ++ X ++ T1))
    (hB00 : B (P0 ++ X ++ T0)) (hB01 : B (P0 ++ X ++ T1)) (hB11 : B (P1 ++ X ++ T1))
    (L R : Word) (a : SignedLetter) (hX : X = L ++ a :: R) :
    HasBoolTri3 (fun u v => nn.rep.mat a u v ≠ FieldK.zero) ∧
    ¬ HasBoolRankLe2 (fun u v => nn.rep.mat a u v ≠ FieldK.zero) :=
  (theorem_hankel_block_cut_rank3 (nonNegToNFA nn) W B P0 P1 P2 X T0 T1 T2
    (theorem_nonneg_support_to_nfa K nn W B hcert) hW02 hW10 hW21 hB00 hB01 hB11).2 L R a hX

/-- Concrete 6-word `Y21` Hankel bottleneck on `Cpl_H7jK1_n4e1(2084)` (`W = 735`, `W[734]`). -/
def cplW735Y21 : Word := [.pos 1, .pos 1, .pos 1, .pos 1, .pos 66, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 50, .pos 44, .pos 36, .neg 82, .neg 1]
def cplW735Y21_P0 : Word := [.pos 2, .neg 4]
def cplW735Y21_P1 : Word := [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 94, .pos 1, .pos 73, .pos 65, .neg 66, .neg 80, .neg 127, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
def cplW735Y21_P2 : Word := [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 49, .neg 61, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .neg 76, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 94, .pos 1, .pos 73, .pos 65, .neg 66, .neg 80, .neg 142, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
def cplW735Y21_T0 : Word := [.pos 104, .pos 82, .neg 36, .neg 44, .neg 50, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 66, .neg 1, .pos 80, .pos 66, .neg 65, .neg 73, .pos 1, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .pos 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 72, .neg 87, .pos 1, .pos 72, .pos 56, .neg 36, .neg 44, .neg 50, .neg 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def cplW735Y21_T1 : Word := [.pos 104, .pos 82, .neg 36, .neg 44, .neg 50, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 66, .neg 1, .pos 80, .pos 66, .neg 65, .neg 73, .pos 1, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .pos 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 72, .neg 87, .pos 1, .pos 72, .pos 56, .neg 36, .neg 44, .neg 50, .neg 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 101, .pos 94, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 36, .neg 43, .neg 1, .pos 52, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def cplW735Y21_T2 : Word := [.neg 1, .neg 1, .neg 1, .pos 4, .neg 2]

private def fastEvalPdNat : List Nat → Bool → Stack → (Bool × Stack)
  | [], ok, stk => (ok, stk)
  | k :: rest, ok, stk =>
      fastEvalPdNat rest (if ok then Nat.ble 1 k else false) (fastStep55 k stk)

private def fastCheckPdNatWord (ns : List Nat) : Bool :=
  match fastEvalPdNat ns true [0] with
  | (ok, stk) =>
      if ok then
        match stackCmp3 [0] stk with
        | .neg => true
        | _ => false
      else false

private theorem fastEvalPdNat_spec : ∀ (ns : List Nat) (ok : Bool) (stk : Stack),
    let r := fastEvalPdNat ns ok stk
    r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧ r.2 = evalWord (decWord ns) stk
  | [], ok, stk => by simp [fastEvalPdNat, decWord, evalWord]
  | k :: rest, ok, stk => by
      simp only [fastEvalPdNat]
      have ih := fastEvalPdNat_spec rest (if ok then Nat.ble 1 k else false) (fastStep55 k stk)
      refine ⟨?_, ?_⟩
      · rw [ih.1]; cases ok <;> simp [List.all]
      · rw [ih.2, fastStep55_eq]; rfl

private theorem checkPdNatWord_of_fast {ns : List Nat} (h : fastCheckPdNatWord ns = true) :
    checkPdNatWord ns = true := by
  unfold fastCheckPdNatWord at h
  have hf := fastEvalPdNat_spec ns true [0]
  rcases heq : fastEvalPdNat ns true [0] with ⟨ok, stk⟩
  rw [heq] at h hf; dsimp only at hf
  rcases hf with ⟨hok, hstk⟩
  rw [Bool.true_and] at hok
  cases ok with
  | false => cases h
  | true =>
      simp only [ite_true] at h
      cases hcmp : stackCmp3 [0] stk with
      | zero => rw [hcmp] at h; cases h
      | pos => rw [hcmp] at h; cases h
      | neg => unfold checkPdNatWord isStrictPdBool; rw [← hok, ← hstk, hcmp]; rfl

private def cplY21_w02_nat : List Nat := [4, 7, 2, 2, 2, 2, 132, 71, 87, 99, 107, 1, 16, 3, 1, 10, 4, 2, 100, 88, 72, 163, 1, 1, 1, 1, 8, 3]
private def cplY21_w10_nat : List Nat := [4, 7, 2, 2, 2, 2, 86, 71, 1, 1, 1, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 187, 2, 146, 130, 131, 159, 253, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 132, 71, 87, 99, 107, 1, 16, 3, 1, 10, 4, 2, 100, 88, 72, 163, 1, 208, 164, 71, 87, 99, 1, 3, 9, 2, 4, 15, 2, 108, 100, 88, 72, 131, 1, 160, 132, 129, 145, 2, 130, 71, 87, 99, 107, 2, 100, 88, 72, 111, 143, 173, 2, 144, 112, 71, 87, 99, 1, 108, 100, 88, 72, 129, 1, 1, 1, 1, 8, 3]
private def cplY21_w21_nat : List Nat := [4, 7, 2, 2, 2, 2, 112, 71, 87, 99, 2, 88, 72, 97, 121, 2, 98, 71, 87, 2, 72, 85, 103, 151, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 71, 1, 1, 1, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 187, 2, 146, 130, 131, 159, 283, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 132, 71, 87, 99, 107, 1, 16, 3, 1, 10, 4, 2, 100, 88, 72, 163, 1, 208, 164, 71, 87, 99, 1, 3, 9, 2, 4, 15, 2, 108, 100, 88, 72, 131, 1, 160, 132, 129, 145, 2, 130, 71, 87, 99, 107, 2, 100, 88, 72, 111, 143, 173, 2, 144, 112, 71, 87, 99, 1, 108, 100, 88, 72, 129, 1, 1, 1, 1, 14, 15, 2, 202, 188, 146, 130, 71, 87, 99, 107, 1, 16, 13, 2, 2, 2, 2, 72, 85, 1, 104, 86, 71, 1, 88, 72, 97, 1, 1, 1, 1, 8, 3]
private def cplY21_b00_inv_nat : List Nat := [4, 7, 2, 2, 2, 2, 130, 71, 87, 99, 107, 2, 100, 88, 72, 111, 143, 1, 174, 144, 112, 71, 87, 99, 1, 108, 100, 88, 72, 129, 1, 146, 130, 131, 159, 2, 132, 71, 87, 99, 107, 1, 16, 3, 1, 10, 4, 2, 100, 88, 72, 163, 207, 2, 164, 71, 87, 99, 1, 3, 9, 2, 4, 15, 2, 108, 100, 88, 72, 131, 1, 1, 1, 1, 8, 3]
private def cplY21_b01_inv_nat : List Nat := [4, 7, 2, 2, 2, 2, 98, 71, 87, 2, 72, 85, 103, 2, 86, 71, 1, 1, 1, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 187, 201, 1, 16, 13, 2, 2, 2, 2, 130, 71, 87, 99, 107, 2, 100, 88, 72, 111, 143, 1, 174, 144, 112, 71, 87, 99, 1, 108, 100, 88, 72, 129, 1, 146, 130, 131, 159, 2, 132, 71, 87, 99, 107, 1, 16, 3, 1, 10, 4, 2, 100, 88, 72, 163, 207, 2, 164, 71, 87, 99, 1, 3, 9, 2, 4, 15, 2, 108, 100, 88, 72, 131, 1, 1, 1, 1, 8, 3]
private def cplY21_b11_inv_nat : List Nat := [4, 7, 2, 2, 2, 2, 98, 71, 87, 2, 72, 85, 103, 2, 86, 71, 1, 1, 1, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 187, 201, 1, 16, 13, 2, 2, 2, 2, 130, 71, 87, 99, 107, 2, 100, 88, 72, 111, 143, 1, 174, 144, 112, 71, 87, 99, 1, 108, 100, 88, 72, 129, 1, 146, 130, 131, 159, 2, 132, 71, 87, 99, 107, 1, 16, 3, 1, 10, 4, 2, 100, 88, 72, 163, 207, 2, 164, 71, 87, 99, 1, 3, 9, 2, 4, 15, 2, 108, 100, 88, 72, 131, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 254, 160, 132, 129, 145, 1, 188, 146, 130, 71, 87, 99, 107, 1, 16, 13, 2, 2, 2, 2, 72, 85, 1, 1, 1, 1, 8, 3]
section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem cplY21_w02_pd : fastCheckPdNatWord cplY21_w02_nat = true := Eq.refl true
private theorem cplY21_w10_pd : fastCheckPdNatWord cplY21_w10_nat = true := Eq.refl true
private theorem cplY21_w21_pd : fastCheckPdNatWord cplY21_w21_nat = true := Eq.refl true
private theorem cplY21_b00_pd : fastCheckPdNatWord cplY21_b00_inv_nat = true := Eq.refl true
private theorem cplY21_b01_pd : fastCheckPdNatWord cplY21_b01_inv_nat = true := Eq.refl true
private theorem cplY21_b11_pd : fastCheckPdNatWord cplY21_b11_inv_nat = true := Eq.refl true
private theorem cplY21_w02_eq : decWord cplY21_w02_nat = cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T2 := Eq.refl _
private theorem cplY21_w10_eq : decWord cplY21_w10_nat = cplW735Y21_P1 ++ cplW735Y21 ++ cplW735Y21_T0 := Eq.refl _
private theorem cplY21_w21_eq : decWord cplY21_w21_nat = cplW735Y21_P2 ++ cplW735Y21 ++ cplW735Y21_T1 := Eq.refl _
private theorem cplY21_b00_eq : invWord (decWord cplY21_b00_inv_nat) = cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T0 := Eq.refl _
private theorem cplY21_b01_eq : invWord (decWord cplY21_b01_inv_nat) = cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T1 := Eq.refl _
private theorem cplY21_b11_eq : invWord (decWord cplY21_b11_inv_nat) = cplW735Y21_P1 ++ cplW735Y21 ++ cplW735Y21_T1 := Eq.refl _
end

/-- `[机证]` SPRINT 62E PILLAR 1 CROWN THEOREM (`W[734]` `Y21` BOOLEAN-RANK >= 3 BOTTLENECK):
    1. All 6 words of the `Y21` Hankel block inside `Cpl_H7jK1_n4e1(2084)` (`W = 735`,
       `W = [91, 372, 734]`, `B = [151, 471, 580]`) are exact `P_d`-sound (`W ⊂ P_d`, `B ⊂ ¬P_d`);
    2. For ANY promise language `(W, B)` containing this 6-word block (including `W = 735`
       and every super-horizon `W >= 735` of `Cpl_H7jK1_n4e1`), EVERY certifying `PromiseSafeNFA k`
       AND EVERY certifying `NonNegLinearRep K k` over EVERY `[OrderedFieldK K]` must embed
       `HasBoolTri3` and forbid `HasBoolRankLe2` (`boolRank >= 3`) on EVERY ONE of the
       21 letter occurrences (15 distinct letters) inside `cplW735Y21`! -/
theorem theorem_CplH7jK1_W735_Y21_boolRank_ge_3 (K : Type) [OrderedFieldK K] :
    cplW735Y21.length = 21 ∧
    (ValidWord (cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T2) ∧ inPd (cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T2)) ∧
    (ValidWord (cplW735Y21_P1 ++ cplW735Y21 ++ cplW735Y21_T0) ∧ inPd (cplW735Y21_P1 ++ cplW735Y21 ++ cplW735Y21_T0)) ∧
    (ValidWord (cplW735Y21_P2 ++ cplW735Y21 ++ cplW735Y21_T1) ∧ inPd (cplW735Y21_P2 ++ cplW735Y21 ++ cplW735Y21_T1)) ∧
    (ValidWord (cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T0) ∧ ¬ inPd (cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T0)) ∧
    (ValidWord (cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T1) ∧ ¬ inPd (cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T1)) ∧
    (ValidWord (cplW735Y21_P1 ++ cplW735Y21 ++ cplW735Y21_T1) ∧ ¬ inPd (cplW735Y21_P1 ++ cplW735Y21 ++ cplW735Y21_T1)) ∧
    (∀ (W B : Word → Prop),
      W (cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T2) →
      W (cplW735Y21_P1 ++ cplW735Y21 ++ cplW735Y21_T0) →
      W (cplW735Y21_P2 ++ cplW735Y21 ++ cplW735Y21_T1) →
      B (cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T0) →
      B (cplW735Y21_P0 ++ cplW735Y21 ++ cplW735Y21_T1) →
      B (cplW735Y21_P1 ++ cplW735Y21 ++ cplW735Y21_T1) →
      (∀ {k : Nat} (A : PromiseSafeNFA k), NFAPromiseCertifies A W B →
        ∀ L R : Word, ∀ a : SignedLetter, cplW735Y21 = L ++ a :: R →
          HasBoolTri3 (fun u v => A.trans u a v) ∧ ¬ HasBoolRankLe2 (fun u v => A.trans u a v)) ∧
      (∀ {k : Nat} (nn : NonNegLinearRep K k), NonNegPromiseCertifies nn W B →
        ∀ L R : Word, ∀ a : SignedLetter, cplW735Y21 = L ++ a :: R →
          HasBoolTri3 (fun u v => nn.rep.mat a u v ≠ FieldK.zero) ∧ ¬ HasBoolRankLe2 (fun u v => nn.rep.mat a u v ≠ FieldK.zero))) := by
  have hw02 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplY21_w02_pd); rw [cplY21_w02_eq] at hw02
  have hw10 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplY21_w10_pd); rw [cplY21_w10_eq] at hw10
  have hw21 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplY21_w21_pd); rw [cplY21_w21_eq] at hw21
  have hb00 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplY21_b00_pd); rw [cplY21_b00_eq] at hb00
  have hb01 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplY21_b01_pd); rw [cplY21_b01_eq] at hb01
  have hb11 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplY21_b11_pd); rw [cplY21_b11_eq] at hb11
  refine ⟨rfl, ⟨hw02.2.1, hw02.2.2.1⟩, ⟨hw10.2.1, hw10.2.2.1⟩, ⟨hw21.2.1, hw21.2.2.1⟩,
    ⟨hb00.2.2.2.1, hb00.2.2.2.2⟩, ⟨hb01.2.2.2.1, hb01.2.2.2.2⟩, ⟨hb11.2.2.2.1, hb11.2.2.2.2⟩, ?_⟩
  intro W B hW02 hW10 hW21 hB00 hB01 hB11
  exact ⟨fun A hA => (theorem_hankel_block_cut_rank3 A W B cplW735Y21_P0 cplW735Y21_P1 cplW735Y21_P2 cplW735Y21 cplW735Y21_T0 cplW735Y21_T1 cplW735Y21_T2 hA hW02 hW10 hW21 hB00 hB01 hB11).2,
    fun nn hnn => theorem_hankel_block_nonneg_rank3 K nn W B cplW735Y21_P0 cplW735Y21_P1 cplW735Y21_P2 cplW735Y21 cplW735Y21_T0 cplW735Y21_T1 cplW735Y21_T2 hnn hW02 hW10 hW21 hB00 hB01 hB11⟩

end Track62EDblZeroCE1E1
