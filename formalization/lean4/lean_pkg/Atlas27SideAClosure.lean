/-!
# Sprint 67E2 Pillar 1 (27th Atlas Family — First `e6`-Containing Dormant-`e6` Side-A Onset!):
# `Asym_L9R4_zc4e1_zc8e6(2259)` (`74`c / `91` AST, `1,582` Unfiltered Words)
# Exact Side-A Closure `r_K = 3 < 4 = r_+ = r_NFA` Over Every `[OrderedFieldK K]` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard Lean foundations.
* **HISTORIC FIRST `e6`-CONTAINING DORMANT-`e6` SIDE-A SHARP ONSET**:
  `utAsymL9R4Zc4E1Zc8E6 = ((L_9 x)(R_4 y))[x := zc4_e1, y := zc8_e6]` (`74`c / `91` AST,
  zero Church numerals!) places `zc8_e6` (`m = 6`) in the dormant `R_4` slot while `L_9(zc4_e1)` drives
  the sharp `K_4`-free `chi = 4` onset at step `2,259` (`791` pos + `791` neg = `1,582` unfiltered words,
  verified via pure-kernel `3.04x`-compressed Radix Prefix Trie `WordTrie` + top-26 zero-mul `FastMat3Op`!).
* Exact `M_3(Z)` WFA3 (`187` custom matrices, `264` killer letters, `max_abs = 637488744241431002087`)
  with order-4 finite-group generator `M[-1]^4 = I_3, M[-1]^2 != I_3`,
  `7v / 12e` `H_7` conflict core (`tri = [0, 2, 3]`), and exact 4-state NFA (`init = 1`, `acc = 15`).
-/

namespace Track67E2Atlas27SideA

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
inductive FastMat3Op where
  | id | zero | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12 | s13 | s14 | s15 | s16 | s17 | s18 | s19 | s20 | s21 | s22 | s23 | s24 | s25 | s26
  | mat (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Int)

def FastMat3Op.toMat3Op : FastMat3Op → Mat3Op
  | .id => .id
  | .zero => .zero
  | .s1 => .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0)
  | .s2 => .mat (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s3 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s4 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1)
  | .s5 => .mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)
  | .s6 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s7 => .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s8 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s9 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s10 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s11 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s12 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)
  | .s13 => .mat (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)
  | .s14 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1)
  | .s15 => .mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0)
  | .s16 => .mat (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0)
  | .s17 => .mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1)
  | .s18 => .mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s19 => .mat (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s20 => .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s21 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)
  | .s22 => .mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s23 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)
  | .s24 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s25 => .mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s26 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8 => .mat a0 a1 a2 a3 a4 a5 a6 a7 a8

def FastMat3Op.isZero : FastMat3Op → Bool
  | .zero => true
  | _ => false

def Nfa4Op.isZeroOp : Nfa4Op → Bool
  | .zero => true
  | _ => false

theorem FastMat3Op.toMat3Op_eq_zero {op : FastMat3Op} (h : op.isZero = true) : op.toMat3Op = .zero := by
  cases op <;> first | rfl | cases h

theorem Nfa4Op.eq_zero_of_isZeroOp {op : Nfa4Op} (h : op.isZeroOp = true) : op = .zero := by
  cases op <;> first | rfl | cases h

def stepFastMat3 (op : FastMat3Op) (st : Option (Int × Int × Int)) : Option (Int × Int × Int) :=
  match st with
  | none => none
  | some (v0, v1, v2) =>
      match op with
      | .id => some (v0, v1, v2)
      | .zero => none
      | .s1 => withStrictInt (Int.add v0 v1) fun u0 => withStrictInt (Int.sub v0 v2) fun u1 => some (u0, u1, v1)
      | .s2 => withStrictInt (Int.neg v0) fun u1 => withStrictInt (Int.sub (Int.sub v2 v0) v1) fun u2 => some (v1, u1, u2)
      | .s3 => withStrictInt (Int.sub v2 v0) fun u2 => some (v0, v1, u2)
      | .s4 => withStrictInt (Int.sub v1 v2) fun u1 => some (v0, u1, v2)
      | .s5 => withStrictInt (Int.sub v2 v0) fun u0 => withStrictInt (Int.neg v0) fun u1 => withStrictInt (Int.add v1 v1) fun u2 => some (u0, u1, u2)
      | .s6 => withStrictInt (Int.sub v2 v1) fun u2 => some (v0, v1, u2)
      | .s7 => withStrictInt (Int.add v0 v1) fun u1 => some (v0, u1, v2)
      | .s8 => withStrictInt (Int.sub v0 v2) fun u0 => some (u0, v1, v2)
      | .s9 => withStrictInt (Int.add v0 v1) fun u0 => some (u0, v1, v2)
      | .s10 => withStrictInt (Int.sub v0 v1) fun u0 => some (u0, v1, v2)
      | .s11 => withStrictInt (Int.add v0 v2) fun u2 => some (v0, v1, u2)
      | .s12 => withStrictInt (Int.add v1 v2) fun u1 => withStrictInt (Int.sub v2 v0) fun u2 => some (v0, u1, u2)
      | .s13 => withStrictInt (Int.sub (Int.sub v1 v0) v2) fun u0 => withStrictInt (Int.sub (Int.sub (Int.add v0 v2) v1) v1) fun u1 => withStrictInt (Int.sub (Int.sub (Int.sub (Int.add v1 v1) v0) v0) v2) fun u2 => some (u0, u1, u2)
      | .s14 => withStrictInt (Int.add v0 v2) fun u0 => some (u0, v1, v2)
      | .s15 => withStrictInt (Int.sub (Int.sub v1 v0) v2) fun u1 => some (v0, u1, v1)
      | .s16 => withStrictInt (Int.sub v1 v2) fun u1 => withStrictInt (Int.sub v1 v0) fun u2 => some (v1, u1, u2)
      | .s17 => withStrictInt (Int.sub (Int.sub v1 v0) v2) fun u1 => withStrictInt (Int.add v0 v2) fun u2 => some (v0, u1, u2)
      | .s18 => withStrictInt (Int.sub v1 v0) fun u1 => some (v0, u1, v2)
      | .s19 => withStrictInt (Int.sub v1 v0) fun u0 => withStrictInt (Int.neg v0) fun u1 => withStrictInt (Int.sub (Int.sub v2 v0) v1) fun u2 => some (u0, u1, u2)
      | .s20 => withStrictInt (Int.add v0 v1) fun u1 => withStrictInt (Int.add u1 v2) fun u2 => some (v0, u1, u2)
      | .s21 => some (v0, v2, v1)
      | .s22 => withStrictInt (Int.add (Int.add v0 v0) v1) fun u1 => withStrictInt (Int.add (Int.add v0 v1) v2) fun u2 => some (v0, u1, u2)
      | .s23 => withStrictInt (Int.add v0 v1) fun u0 => some (u0, v2, v0)
      | .s24 => withStrictInt (Int.add v1 v2) fun u2 => some (v0, v1, u2)
      | .s25 => some (v1, v0, v2)
      | .s26 => withStrictInt (Int.add v1 v2) fun u1 => some (v0, u1, v2)
      | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
          withStrictInt (Int.add (Int.add (Int.mul v0 a0) (Int.mul v1 a3)) (Int.mul v2 a6)) fun u0 =>
          withStrictInt (Int.add (Int.add (Int.mul v0 a1) (Int.mul v1 a4)) (Int.mul v2 a7)) fun u1 =>
          withStrictInt (Int.add (Int.add (Int.mul v0 a2) (Int.mul v1 a5)) (Int.mul v2 a8)) fun u2 =>
          some (u0, u1, u2)

private theorem int_add_eq (a b : Int) : Int.add a b = a + b := rfl
private theorem int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl
private theorem int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
private theorem int_neg_eq (a : Int) : Int.neg a = -a := rfl
private theorem int_ofNat_eq (n : Nat) : Int.ofNat n = (n : Int) := rfl
private theorem int_negSucc_eq (n : Nat) : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl

theorem stepFastMat3_eq (op : FastMat3Op) (st : Option (Int × Int × Int)) :
    stepFastMat3 op st = stepMat3Opt op.toMat3Op st := by
  cases st with
  | none => rfl
  | some v =>
    rcases v with ⟨v0, v1, v2⟩
    cases op <;> simp only [FastMat3Op.toMat3Op, stepFastMat3, stepMat3Opt, withStrictInt_eq,
      int_add_eq, int_sub_eq, int_mul_eq, int_neg_eq, int_ofNat_eq, int_negSucc_eq] <;> try rfl
    all_goals exact congrArg some (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

def fastAtomPos1 : Stack → Stack
  | [] => []
  | [0] => [1, 0]
  | 0 :: 0 :: tail => 0 :: tail
  | 0 :: 1 :: tail => 1 :: 0 :: tail
  | 0 :: (t + 2) :: tail => 1 :: 0 :: (t + 2) :: tail
  | 1 :: rest => 1 :: 1 :: rest
  | (h + 2) :: rest => (h + 2) :: rest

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

def fastStep64 (k : Nat) (s : Stack) : Stack :=
  match k with
  | 1 => fastAtomNeg1 s
  | 2 => fastAtomPos1 s
  | _ => fastStep55 k s

theorem fastStep64_eq (k : Nat) (s : Stack) : fastStep64 k s = stepLetter (decLetter k) s := by
  cases k with
  | zero => exact fastStep55_eq 0 s
  | succ k1 => cases k1 with
    | zero => simp [fastStep64, fastAtomNeg1_eq, decLetter, stepLetter, fastAtomNeg_eq]
    | succ k2 => cases k2 with
      | zero => simp [fastStep64, fastAtomPos1_eq, decLetter, stepLetter, fastAtomPos_eq]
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

theorem evalMat3AuxNat_zero_of_mem (f : Nat → Mat3Op) :
    ∀ (ns : List Nat) (v0 v1 v2 : Int), (∃ k ∈ ns, f k = .zero) → evalMat3AuxNat f v0 v1 v2 ns = Int.ofNat 0
  | [], _, _, _, ⟨_, hmem, _⟩ => by cases hmem
  | a :: rest, v0, v1, v2, ⟨k, hmem, hfz⟩ => by
      cases hmem with
      | head => simp [evalMat3AuxNat, hfz]
      | tail _ hrest =>
        unfold evalMat3AuxNat
        cases f a with
        | id => exact evalMat3AuxNat_zero_of_mem f rest v0 v1 v2 ⟨k, hrest, hfz⟩
        | zero => rfl
        | mat a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
          simp only [withStrictInt_eq]
          exact evalMat3AuxNat_zero_of_mem f rest _ _ _ ⟨k, hrest, hfz⟩

theorem evalNfa4AuxNat_m4_0_of_mem (f : Nat → Nfa4Op) :
    ∀ (ns : List Nat) (m : Mask4), (∃ k ∈ ns, f k = .zero) → evalNfa4AuxNat f m ns = m4_0
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | a :: rest, m, ⟨k, hmem, hfz⟩ => by
      rw [evalNfa4AuxNat_cons]
      cases hmem with
      | head => rw [hfz]; exact evalNfa4AuxNat_m4_0 f rest
      | tail _ hrest => exact evalNfa4AuxNat_m4_0_of_mem f rest _ ⟨k, hrest, hfz⟩

-- ============================================================================
-- ============================================================================

-- ============================================================================

-- ============================================================================
-- SECTION 5B: RADIX-TRIE PURE-KERNEL JOINT WFA3 + NFA4 + STACK ENGINE
--   (`3.04x` PREFIX SHARING + ZERO-LOOKUP REVERSE PASS + TOP-26 ZERO-MUL MAT3!)
-- ============================================================================

def evalMat3OptNat (f : Nat → Mat3Op) : Option (Int × Int × Int) → List Nat → Option (Int × Int × Int)
  | st, [] => st
  | st, k :: rest => evalMat3OptNat f (stepMat3Opt (f k) st) rest

theorem evalMat3OptNat_cons (f : Nat → Mat3Op) (st : Option (Int × Int × Int)) (k : Nat) (rest : List Nat) :
    evalMat3OptNat f st (k :: rest) = evalMat3OptNat f (stepMat3Opt (f k) st) rest := rfl

theorem evalMat3OptNat_none (f : Nat → Mat3Op) : ∀ ns, evalMat3OptNat f none ns = none
  | [] => rfl
  | _ :: rest => evalMat3OptNat_none f rest

theorem evalMat3OptNat_append (f : Nat → Mat3Op) (ns1 ns2 : List Nat) (st : Option (Int × Int × Int)) :
    evalMat3OptNat f st (ns1 ++ ns2) = evalMat3OptNat f (evalMat3OptNat f st ns1) ns2 := by
  induction ns1 generalizing st with
  | nil => rfl
  | cons k rest ih => exact ih (stepMat3Opt (f k) st)

theorem optMatVal_evalMat3OptNat (f : Nat → Mat3Op) (ns : List Nat) (st : Option (Int × Int × Int)) :
    optMatVal (evalMat3OptNat f st ns) =
      match st with
      | none => Int.ofNat 0
      | some (v0, v1, v2) => evalMat3AuxNat f v0 v1 v2 ns := by
  induction ns generalizing st with
  | nil =>
      cases st with
      | none => rfl
      | some v => rcases v with ⟨v0, v1, v2⟩; rfl
  | cons k rest ih =>
      unfold evalMat3OptNat
      rw [ih]
      cases st with
      | none => rfl
      | some v =>
          rcases v with ⟨v0, v1, v2⟩
          cases hfk : f k <;> simp only [stepMat3Opt, evalMat3AuxNat, hfk, withStrictInt_eq]

theorem evalNfa4AuxNat_append (f : Nat → Nfa4Op) (ns1 ns2 : List Nat) (m : Mask4) :
    evalNfa4AuxNat f m (ns1 ++ ns2) = evalNfa4AuxNat f (evalNfa4AuxNat f m ns1) ns2 := by
  induction ns1 generalizing m with
  | nil => rfl
  | cons k rest ih =>
      simp only [List.cons_append, evalNfa4AuxNat_cons]
      exact ih (stepMask4 (f k) m)

theorem decWord_append (ns1 ns2 : List Nat) :
    decWord (ns1 ++ ns2) = decWord ns1 ++ decWord ns2 :=
  List.map_append

theorem invWordNat_append (ns1 ns2 : List Nat) :
    invWordNat (ns1 ++ ns2) = invWordNat ns2 ++ invWordNat ns1 := by
  simp [invWordNat, List.reverse_append, List.map_append]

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

theorem hit_m4_0 (acc : Mask4) : acc.hit m4_0 = false := by
  rcases acc with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- Compact inverse action stored inside `PairEntry27`: 3 constructors only! -/
inductive InvAction where
  | kill
  | skip
  | push (m : FastMat3Op) (n : Nfa4Op)

structure PairEntry27 where
  matOp : FastMat3Op
  nfaOp : Nfa4Op
  invAct : InvAction

def mat3OpEq : Mat3Op → Mat3Op → Bool
  | .id, .id => true
  | .zero, .zero => true
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8, .mat b0 b1 b2 b3 b4 b5 b6 b7 b8 =>
      (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) &&
      (a5 == b5) && (a6 == b6) && (a7 == b7) && (a8 == b8)
  | _, _ => false

theorem mat3OpEq_sound {a b : Mat3Op} (h : mat3OpEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [mat3OpEq] at h <;> try cases h <;> try rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

def nfa4OpEq : Nfa4Op → Nfa4Op → Bool
  | .id, .id => true
  | .zero, .zero => true
  | .full, .full => true
  | .mat a0 a1 a2 a3, .mat b0 b1 b2 b3 =>
      (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | _, _ => false

theorem nfa4OpEq_sound {a b : Nfa4Op} (h : nfa4OpEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [nfa4OpEq] at h <;> try cases h <;> try rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

def InvActionSound (fE : Nat → PairEntry27) (k : Nat) : Prop :=
  match (fE k).invAct with
  | .kill => (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero
  | .skip => (fE (invNat k)).matOp.toMat3Op = .id ∧ (fE (invNat k)).nfaOp = .id
  | .push im in_ => im.toMat3Op = (fE (invNat k)).matOp.toMat3Op ∧ in_ = (fE (invNat k)).nfaOp

def checkPair27Entry (fE : Nat → PairEntry27) (k : Nat) : Bool :=
  withStrictNat (invNatFast64 k) fun ik =>
  match (fE k).invAct with
  | .kill => (fE ik).matOp.isZero && (fE ik).nfaOp.isZeroOp
  | .skip => mat3OpEq (fE ik).matOp.toMat3Op .id && nfa4OpEq (fE ik).nfaOp .id
  | .push im in_ => mat3OpEq im.toMat3Op (fE ik).matOp.toMat3Op && nfa4OpEq in_ (fE ik).nfaOp

theorem checkPair27Entry_sound (fE : Nat → PairEntry27) (k : Nat)
    (h : checkPair27Entry fE k = true) : InvActionSound fE k := by
  unfold checkPair27Entry at h
  simp only [withStrictNat_eq, invNatFast64_eq] at h
  unfold InvActionSound
  cases ha : (fE k).invAct with
  | kill =>
      rw [ha] at h; simp only [Bool.and_eq_true] at h
      exact ⟨FastMat3Op.toMat3Op_eq_zero h.1, Nfa4Op.eq_zero_of_isZeroOp h.2⟩
  | skip =>
      rw [ha] at h; simp only [Bool.and_eq_true] at h
      exact ⟨mat3OpEq_sound h.1, nfa4OpEq_sound h.2⟩
  | push im in_ =>
      rw [ha] at h; simp only [Bool.and_eq_true] at h
      exact ⟨mat3OpEq_sound h.1, nfa4OpEq_sound h.2⟩

def checkPair27Step (fE : Nat → PairEntry27) : Nat → Nat → Nat → Bool
  | 0, lo, _ => checkPair27Entry fE lo
  | d + 1, lo, half =>
      if checkPair27Step fE d lo (Nat.div half 2) then
        withStrictNat (Nat.add lo half) fun hi =>
        withStrictNat (Nat.div half 2) fun h2 =>
          checkPair27Step fE d hi h2
      else false

theorem checkPair27Step_sound (fE : Nat → PairEntry27) :
    ∀ (d lo half : Nat), half = 2 ^ d →
      checkPair27Step fE d lo (Nat.div half 2) = true →
      ∀ k, lo ≤ k → k < lo + half → InvActionSound fE k := by
  intro d
  induction d with
  | zero =>
      intro lo half hh h k h1 h2
      have hk : k = lo := by omega
      subst hk; exact checkPair27Entry_sound fE k h
  | succ d ih =>
      intro lo half hh h k h1 h2
      have hdiv : Nat.div half 2 = 2 ^ d := by
        subst hh; change (2 ^ d * 2) / 2 = 2 ^ d; omega
      unfold checkPair27Step at h
      rw [hdiv] at h
      cases hL : checkPair27Step fE d lo (Nat.div (2 ^ d) 2) with
      | false => rw [hL] at h; cases h
      | true =>
          rw [hL] at h; simp only [ite_true, withStrictNat_eq] at h
          have hpow : half = 2 ^ d + 2 ^ d := by
            subst hh; change 2 ^ d * 2 = 2 ^ d + 2 ^ d; omega
          by_cases hlt : k < lo + 2 ^ d
          · exact ih lo (2 ^ d) rfl hL k h1 hlt
          · exact ih (lo + 2 ^ d) (2 ^ d) rfl h k (by omega) (by omega)

/-- Zero-lookup reverse evaluator on pre-extracted `List (FastMat3Op × Nfa4Op)`. -/
def evalRevOps27 : Option (Int × Int × Int) → Mask4 → List (FastMat3Op × Nfa4Op) → (Option (Int × Int × Int) × Mask4)
  | mst, m4, [] => (mst, m4)
  | none, m4, (_, nOp) :: rest =>
      if m4.isZero then (none, m4_0)
      else evalRevOps27 none (stepMask4 nOp m4) rest
  | some v, m4, (mOp, nOp) :: rest =>
      let mst' := stepFastMat3 mOp (some v)
      let m4' := if m4.isZero then m4_0 else stepMask4 nOp m4
      evalRevOps27 mst' m4' rest

theorem evalRevOps27_none_m4_0 : ∀ ops, evalRevOps27 none m4_0 ops = (none, m4_0)
  | [] => rfl
  | (_, _) :: _ => rfl

theorem evalRevOps27_cons (mOp : FastMat3Op) (nOp : Nfa4Op) (ops : List (FastMat3Op × Nfa4Op))
    (mst : Option (Int × Int × Int)) (m4 : Mask4) :
    evalRevOps27 mst m4 ((mOp, nOp) :: ops) =
      evalRevOps27 (stepMat3Opt mOp.toMat3Op mst) (stepMask4 nOp m4) ops := by
  cases mst with
  | none =>
      dsimp only [evalRevOps27]
      cases hz : m4.isZero with
      | true =>
          have hm0 := Mask4.eq_m4_0_of_isZero hz
          subst hm0; simp only [ite_true, stepMat3Opt, stepMask4_m4_0]
          exact (evalRevOps27_none_m4_0 ops).symm
      | false => simp only [Bool.false_eq_true, ite_false, stepMat3Opt]
  | some v =>
      dsimp only [evalRevOps27]
      rw [stepFastMat3_eq]
      cases hz : m4.isZero with
      | true =>
          have hm0 := Mask4.eq_m4_0_of_isZero hz
          subst hm0; simp only [ite_true, stepMask4_m4_0]
      | false => simp only [Bool.false_eq_true, ite_false]

def fwd27Killed (fE : Nat → PairEntry27) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → (Bool × Stack × Option (Int × Int × Int) × Mask4)
  | [], ok, stk, mst, m4 => (ok, stk, mst, m4)
  | 0 :: rest, _, stk, mst, m4 =>
      match fE 0 with
      | ⟨opM, opN, _⟩ =>
          fwd27Killed fE rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
  | 1 :: rest, ok, stk, mst, m4 => fwd27Killed fE rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4
  | 2 :: rest, ok, stk, mst, m4 => fwd27Killed fE rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4
  | (n + 3) :: rest, ok, stk, mst, m4 =>
      match fE (n + 3) with
      | ⟨opM, opN, _⟩ =>
          fwd27Killed fE rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)

def fwd27Unkilled (fE : Nat → PairEntry27) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → List (FastMat3Op × Nfa4Op) →
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × Bool × List (FastMat3Op × Nfa4Op))
  | [], ok, stk, mst, m4, ops => (ok, stk, mst, m4, false, ops)
  | 0 :: rest, _, stk, mst, m4, ops =>
      let stk' := fastStep55 0 stk
      match fE 0 with
      | ⟨opM, opN, .kill⟩ =>
          let (ok2, stk2, mst2, m42) := fwd27Killed fE rest false stk' (stepFastMat3 opM mst) (stepMask4 opN m4)
          (ok2, stk2, mst2, m42, true, [])
      | ⟨opM, opN, .skip⟩ =>
          fwd27Unkilled fE rest false stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ops
      | ⟨opM, opN, .push im in_⟩ =>
          fwd27Unkilled fE rest false stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)
  | 1 :: rest, ok, stk, mst, m4, ops =>
      fwd27Unkilled fE rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4 ((.s1, .id) :: ops)
  | 2 :: rest, ok, stk, mst, m4, ops =>
      fwd27Unkilled fE rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4 ((.s2, .id) :: ops)
  | (n + 3) :: rest, ok, stk, mst, m4, ops =>
      let stk' := fastStep55 (n + 3) stk
      match fE (n + 3) with
      | ⟨opM, opN, .kill⟩ =>
          let (ok2, stk2, mst2, m42) := fwd27Killed fE rest ok stk' (stepFastMat3 opM mst) (stepMask4 opN m4)
          (ok2, stk2, mst2, m42, true, [])
      | ⟨opM, opN, .skip⟩ =>
          fwd27Unkilled fE rest ok stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ops
      | ⟨opM, opN, .push im in_⟩ =>
          fwd27Unkilled fE rest ok stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)

def fwd27Seg (fE : Nat → PairEntry27) (ns : List Nat) (ok : Bool) (stk : Stack)
    (mst : Option (Int × Int × Int)) (m4 : Mask4) (rk : Bool) (ops : List (FastMat3Op × Nfa4Op)) :
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × Bool × List (FastMat3Op × Nfa4Op)) :=
  match rk with
  | true =>
      let (ok2, stk2, mst2, m42) := fwd27Killed fE ns ok stk mst m4
      (ok2, stk2, mst2, m42, true, [])
  | false => fwd27Unkilled fE ns ok stk mst m4 ops

theorem fwd27Killed_spec (fE : Nat → PairEntry27)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int)) (m4 : Mask4),
      let r := fwd27Killed fE ns ok stk mst m4
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst ns ∧
      r.2.2.2 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4 ns
  | [], ok, stk, mst, m4 => by simp [fwd27Killed, decWord, evalWord, evalMat3OptNat, evalNfa4AuxNat]
  | 1 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd27Killed]
      have ih := fwd27Killed_spec fE h1 h2 rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h1]
      · rw [ih.2.2.2, evalNfa4AuxNat_cons, h1]; rfl
  | 2 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd27Killed]
      have ih := fwd27Killed_spec fE h1 h2 rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h2]
      · rw [ih.2.2.2, evalNfa4AuxNat_cons, h2]; rfl
  | 0 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd27Killed]
      cases he : fE 0 with
      | mk opM opN ia =>
        dsimp only
        have ih := fwd27Killed_spec fE h1 h2 rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
        · rw [ih.2.1, fastStep55_eq]; rfl
        · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
        · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
  | (n + 3) :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd27Killed]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      cases he : fE (n + 3) with
      | mk opM opN ia =>
        dsimp only
        have ih := fwd27Killed_spec fE h1 h2 rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ih.1]; simp [List.all, hb]
        · rw [ih.2.1, fastStep55_eq]; rfl
        · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
        · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]

theorem fwd27Unkilled_spec (fE : Nat → PairEntry27)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩)
    (hinv : ∀ k, InvActionSound fE k) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int)) (m4 : Mask4) (ops : List (FastMat3Op × Nfa4Op)),
      let r := fwd27Unkilled fE ns ok stk mst m4 ops
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst ns ∧
      r.2.2.2.1 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4 ns ∧
      (r.2.2.2.2.1 = true → ∃ k ∈ ns, (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero) ∧
      (r.2.2.2.2.1 = false → ∀ mst0 m40,
        evalRevOps27 mst0 m40 r.2.2.2.2.2 =
        evalRevOps27 (evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst0 (invWordNat ns))
                     (evalNfa4AuxNat (fun k => (fE k).nfaOp) m40 (invWordNat ns)) ops)
  | [], ok, stk, mst, m4, ops => by
      simp [fwd27Unkilled, decWord, evalWord, evalMat3OptNat, evalNfa4AuxNat, invWordNat]
  | 1 :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd27Unkilled]
      have hsnd := hinv 1
      unfold InvActionSound at hsnd; rw [h1] at hsnd; dsimp only at hsnd
      have ih := fwd27Unkilled_spec fE h1 h2 hinv rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4 ((.s1, .id) :: ops)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h1]
      · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, h1]; rfl
      · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf mst0 m40
        rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps27_cons, hsnd.1, hsnd.2]
        have happ : invWordNat (1 :: rest) = invWordNat rest ++ [invNat 1] := by simp [invWordNat, List.reverse_cons]
        rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl
  | 2 :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd27Unkilled]
      have hsnd := hinv 2
      unfold InvActionSound at hsnd; rw [h2] at hsnd; dsimp only at hsnd
      have ih := fwd27Unkilled_spec fE h1 h2 hinv rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4 ((.s2, .id) :: ops)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h2]
      · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, h2]; rfl
      · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf mst0 m40
        rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps27_cons, hsnd.1, hsnd.2]
        have happ : invWordNat (2 :: rest) = invWordNat rest ++ [invNat 2] := by simp [invWordNat, List.reverse_cons]
        rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl
  | 0 :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd27Unkilled]
      have hsnd := hinv 0; unfold InvActionSound at hsnd
      cases he : fE 0 with
      | mk opM opN ia =>
        rw [he] at hsnd; dsimp only at hsnd
        cases ia with
        | kill =>
            dsimp only
            have ih := fwd27Killed_spec fE h1 h2 rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨0, List.Mem.head _, hsnd⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
        | skip =>
            dsimp only
            have ih := fwd27Unkilled_spec fE h1 h2 hinv rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ops
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, he]
            · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf mst0 m40
              rw [ih.2.2.2.2.2 hf mst0 m40]
              have happ : invWordNat (0 :: rest) = invWordNat rest ++ [invNat 0] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons, hsnd.1, hsnd.2]
              cases evalMat3OptNat (fun j => (fE j).matOp.toMat3Op) mst0 (invWordNat rest) <;> rfl
        | push im in_ =>
            dsimp only
            have ih := fwd27Unkilled_spec fE h1 h2 hinv rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, he]
            · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf mst0 m40
              rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps27_cons, hsnd.1, hsnd.2]
              have happ : invWordNat (0 :: rest) = invWordNat rest ++ [invNat 0] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl
  | (n + 3) :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd27Unkilled]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      have hsnd := hinv (n + 3); unfold InvActionSound at hsnd
      cases he : fE (n + 3) with
      | mk opM opN ia =>
        rw [he] at hsnd; dsimp only at hsnd
        cases ia with
        | kill =>
            dsimp only
            have ih := fwd27Killed_spec fE h1 h2 rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨n + 3, List.Mem.head _, hsnd⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
        | skip =>
            dsimp only
            have ih := fwd27Unkilled_spec fE h1 h2 hinv rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ops
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, he]
            · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf mst0 m40
              rw [ih.2.2.2.2.2 hf mst0 m40]
              have happ : invWordNat ((n + 3) :: rest) = invWordNat rest ++ [invNat (n + 3)] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons, hsnd.1, hsnd.2]
              cases evalMat3OptNat (fun j => (fE j).matOp.toMat3Op) mst0 (invWordNat rest) <;> rfl
        | push im in_ =>
            dsimp only
            have ih := fwd27Unkilled_spec fE h1 h2 hinv rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, he]
            · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf mst0 m40
              rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps27_cons, hsnd.1, hsnd.2]
              have happ : invWordNat ((n + 3) :: rest) = invWordNat rest ++ [invNat (n + 3)] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl

/-- Left-child / right-sibling binary Radix Prefix Trie (`WordTrie`). -/
inductive WordTrie where
  | nil : WordTrie
  | node (edge : Nat) (here : Bool) (child : WordTrie) (sib : WordTrie) : WordTrie

inductive TrieMem : List Nat → WordTrie → Prop where
  | here (e : Nat) (c s : WordTrie) : TrieMem (unpack55Word e) (.node e true c s)
  | child (e : Nat) (h : Bool) (c s : WordTrie) (w : List Nat) :
      TrieMem w c → TrieMem (unpack55Word e ++ w) (.node e h c s)
  | sib (e : Nat) (h : Bool) (c s : WordTrie) (w : List Nat) :
      TrieMem w s → TrieMem w (.node e h c s)

def checkLeaf27 (acc : Mask4) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int))
    (m4 : Mask4) (rk : Bool) (ops : List (FastMat3Op × Nfa4Op)) : Bool :=
  if ok then
    match stackCmp3 [0] stk with
    | .neg =>
        if intNeZero (optMatVal mst) then
          if acc.hit m4 then
            if rk then true
            else
              match evalRevOps27 (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 ops with
              | (mstI, m4I) => intEqZero (optMatVal mstI) && !(acc.hit m4I)
          else false
        else false
    | _ => false
  else false

def checkTrie27 (acc : Mask4) (fE : Nat → PairEntry27) :
    WordTrie → Bool → Stack → Option (Int × Int × Int) → Mask4 → Bool → List (FastMat3Op × Nfa4Op) → Bool
  | .nil, _, _, _, _, _, _ => true
  | .node e here child sib, ok, stk, mst, m4, rk, ops =>
      match fwd27Seg fE (unpack55Word e) ok stk mst m4 rk ops with
      | (ok', stk', mst', m4', rk', ops') =>
          let okHere := if here then checkLeaf27 acc ok' stk' mst' m4' rk' ops' else true
          if okHere then
            if checkTrie27 acc fE child ok' stk' mst' m4' rk' ops' then
              checkTrie27 acc fE sib ok stk mst m4 rk ops
            else false
          else false

theorem checkTrie27_sound_aux (acc : Mask4) (fE : Nat → PairEntry27)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩)
    (hinv : ∀ k, InvActionSound fE k) :
    ∀ (t : WordTrie) (pref : List Nat) (ok : Bool) (stk : Stack)
      (mst : Option (Int × Int × Int)) (m4 : Mask4) (rk : Bool) (ops : List (FastMat3Op × Nfa4Op)),
      ok = pref.all (fun k => Nat.ble 1 k) →
      stk = evalWord (decWord pref) [0] →
      mst = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) pref →
      m4 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4_1 pref →
      (rk = true → ∃ k ∈ pref, (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero) →
      (rk = false → ∀ mst0 m40, evalRevOps27 mst0 m40 ops =
        (evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst0 (invWordNat pref),
         evalNfa4AuxNat (fun k => (fE k).nfaOp) m40 (invWordNat pref))) →
      checkTrie27 acc fE t ok stk mst m4 rk ops = true →
      ∀ w, TrieMem w t →
        checkPdNatWord (pref ++ w) = true ∧
        intNeZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) (pref ++ w)) = true ∧
        intEqZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) (invWordNat (pref ++ w))) = true ∧
        evalNfa4Nat acc (fun k => (fE k).nfaOp) (pref ++ w) = true ∧
        evalNfa4Nat acc (fun k => (fE k).nfaOp) (invWordNat (pref ++ w)) = false := by
  intro t
  induction t with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | node e here child sib ihC ihS =>
      intro pref ok stk mst m4 rk ops hok hstk hmst hm4 hrkt hrkf hchk w hw
      dsimp only [checkTrie27] at hchk
      rcases hseg : fwd27Seg fE (unpack55Word e) ok stk mst m4 rk ops with ⟨ok', stk', mst', m4', rk', ops'⟩
      rw [hseg] at hchk; dsimp only at hchk
      have hInv' :
          ok' = (pref ++ unpack55Word e).all (fun k => Nat.ble 1 k) ∧
          stk' = evalWord (decWord (pref ++ unpack55Word e)) [0] ∧
          mst' = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) (pref ++ unpack55Word e) ∧
          m4' = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4_1 (pref ++ unpack55Word e) ∧
          (rk' = true → ∃ k ∈ pref ++ unpack55Word e, (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero) ∧
          (rk' = false → ∀ mst0 m40, evalRevOps27 mst0 m40 ops' =
            (evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst0 (invWordNat (pref ++ unpack55Word e)),
             evalNfa4AuxNat (fun k => (fE k).nfaOp) m40 (invWordNat (pref ++ unpack55Word e)))) := by
        cases rk with
        | true =>
            dsimp only [fwd27Seg] at hseg
            rcases hk : fwd27Killed fE (unpack55Word e) ok stk mst m4 with ⟨a, b, c, d⟩
            rw [hk] at hseg; cases hseg
            have hs := fwd27Killed_spec fE h1 h2 (unpack55Word e) ok stk mst m4
            rw [hk] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, ?_, fun hf => by cases hf⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2.1, hmst, evalMat3OptNat_append]
            · rw [hs.2.2.2, hm4, evalNfa4AuxNat_append]
            · intro _; rcases hrkt rfl with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_left _ hkm, hkz⟩
        | false =>
            dsimp only [fwd27Seg] at hseg
            have hs := fwd27Unkilled_spec fE h1 h2 hinv (unpack55Word e) ok stk mst m4 ops
            rw [hseg] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2.1, hmst, evalMat3OptNat_append]
            · rw [hs.2.2.2.1, hm4, evalNfa4AuxNat_append]
            · intro ht; rcases hs.2.2.2.2.1 ht with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_right _ hkm, hkz⟩
            · intro hf mst0 m40
              rw [hs.2.2.2.2.2 hf mst0 m40, hrkf rfl, invWordNat_append, evalMat3OptNat_append, evalNfa4AuxNat_append]
      cases hHereB : (if here then checkLeaf27 acc ok' stk' mst' m4' rk' ops' else true) with
      | false => rw [hHereB] at hchk; cases hchk
      | true =>
          rw [hHereB] at hchk; simp only [ite_true] at hchk
          cases hCB : checkTrie27 acc fE child ok' stk' mst' m4' rk' ops' with
          | false => rw [hCB] at hchk; cases hchk
          | true =>
              rw [hCB] at hchk; simp only [ite_true] at hchk
              cases hw with
              | here =>
                  simp only [ite_true] at hHereB
                  unfold checkLeaf27 at hHereB
                  cases ok' with
                  | false => cases hHereB
                  | true =>
                      simp only [ite_true] at hHereB
                      cases hcmp : stackCmp3 [0] stk' with
                      | zero => rw [hcmp] at hHereB; cases hHereB
                      | pos => rw [hcmp] at hHereB; cases hHereB
                      | neg =>
                          rw [hcmp] at hHereB
                          cases hnz : intNeZero (optMatVal mst') with
                          | false => rw [hnz] at hHereB; cases hHereB
                          | true =>
                              rw [hnz] at hHereB; simp only [ite_true] at hHereB
                              cases hacc : acc.hit m4' with
                              | false => rw [hacc] at hHereB; cases hHereB
                              | true =>
                                  rw [hacc] at hHereB; simp only [ite_true] at hHereB
                                  have hpd_ok : checkPdNatWord (pref ++ unpack55Word e) = true := by
                                    unfold checkPdNatWord isStrictPdBool
                                    rw [← hInv'.1, ← hInv'.2.1, hcmp]; rfl
                                  have hmat_pos : intNeZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) (pref ++ unpack55Word e)) = true := by
                                    unfold evalMat3Nat
                                    have hv := optMatVal_evalMat3OptNat (fun k => (fE k).matOp.toMat3Op)
                                      (pref ++ unpack55Word e) (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0))
                                    dsimp only at hv; rw [← hInv'.2.2.1] at hv; rw [← hv]; exact hnz
                                  have hnfa_pos : evalNfa4Nat acc (fun k => (fE k).nfaOp) (pref ++ unpack55Word e) = true := by
                                    unfold evalNfa4Nat; rw [← hInv'.2.2.2.1]; exact hacc
                                  cases rk' with
                                  | true =>
                                      rcases hInv'.2.2.2.2.1 rfl with ⟨k, hkm, hkzM, hkzN⟩
                                      have hmI : invNat k ∈ invWordNat (pref ++ unpack55Word e) := by
                                        unfold invWordNat; exact List.mem_map_of_mem (List.mem_reverse.mpr hkm)
                                      have hm0 := evalMat3AuxNat_zero_of_mem (fun j => (fE j).matOp.toMat3Op)
                                        (invWordNat (pref ++ unpack55Word e)) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) ⟨invNat k, hmI, hkzM⟩
                                      have hn0 := evalNfa4AuxNat_m4_0_of_mem (fun j => (fE j).nfaOp)
                                        (invWordNat (pref ++ unpack55Word e)) m4_1 ⟨invNat k, hmI, hkzN⟩
                                      refine ⟨hpd_ok, hmat_pos, ?_, hnfa_pos, ?_⟩
                                      · unfold evalMat3Nat; rw [hm0]; rfl
                                      · unfold evalNfa4Nat; rw [hn0]; exact hit_m4_0 acc
                                  | false =>
                                      simp only [Bool.false_eq_true, ite_false] at hHereB
                                      have hrev := hInv'.2.2.2.2.2 rfl (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1
                                      rw [hrev] at hHereB
                                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hHereB
                                      refine ⟨hpd_ok, hmat_pos, ?_, hnfa_pos, ?_⟩
                                      · unfold evalMat3Nat
                                        have hv := optMatVal_evalMat3OptNat (fun k => (fE k).matOp.toMat3Op)
                                          (invWordNat (pref ++ unpack55Word e)) (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0))
                                        dsimp only at hv; rw [← hv]; exact hHereB.1
                                      · unfold evalNfa4Nat; exact hHereB.2
              | child _ _ _ _ w' hw' =>
                  have hc := ihC (pref ++ unpack55Word e) ok' stk' mst' m4' rk' ops'
                    hInv'.1 hInv'.2.1 hInv'.2.2.1 hInv'.2.2.2.1 hInv'.2.2.2.2.1 hInv'.2.2.2.2.2 hCB w' hw'
                  simpa [List.append_assoc] using hc
              | sib _ _ _ _ _ hw' =>
                  exact ihS pref ok stk mst m4 rk ops hok hstk hmst hm4 hrkt hrkf hchk w hw'

theorem checkTrie27_sound (acc : Mask4) (fE : Nat → PairEntry27)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩)
    (hinv : ∀ k, InvActionSound fE k)
    {t : WordTrie} (hchk : checkTrie27 acc fE t true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true)
    {ns : List Nat} (hmem : TrieMem ns t) :
    checkPdNatWord ns = true ∧
    intNeZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) ns) = true ∧
    intEqZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) (invWordNat ns)) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) ns = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (invWordNat ns) = false := by
  have h := checkTrie27_sound_aux acc fE h1 h2 hinv t [] true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false []
    rfl rfl rfl rfl (fun hf => by cases hf) (fun _ _ _ => by simp [evalRevOps27, evalMat3OptNat, evalNfa4AuxNat, invWordNat]) hchk ns hmem
  simpa using h


-- ============================================================================
-- SECTION 6: 27TH ATLAS FAMILY `Asym_L9R4_zc4e1_zc8e6(2259)` (`74`c / `91` AST, `1,582` WORDS)
--   FIRST `e6`-CONTAINING DORMANT-`e6` SIDE-A SHARP ONSET (`r_K = 3 < 4 = r_+ = r_NFA`)
-- ============================================================================

def utZc4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))
def utZc8E6Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 7)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.app (.var 7) (.app (.var 8) (.var 0))))))))) (.app (.var 1) (.var 0)))))))))))))
def utLeftChain9 (idx : Nat) : UTerm := .app (.app (.app (.app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)
def utRightChain4 (idx : Nat) : UTerm := .app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx)))

/-- `74`-cell / `91`-AST zero-Church closed UTLC term `utAsymL9R4Zc4E1Zc8E6` (dormant-`e6` Side-A onset). -/
def utAsymL9R4Zc4E1Zc8E6 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain9 1) (utRightChain4 0))) utZc8E6Body)) utZc4E1Body

theorem utAsymL9R4Zc4E1Zc8E6_isClosed : utAsymL9R4Zc4E1Zc8E6.isClosed 0 = true := rfl
theorem utAsymL9R4Zc4E1Zc8E6_astSize : utAsymL9R4Zc4E1Zc8E6.astSize = 91 := rfl

/-- 7-vertex, 12-edge `H_7` conflict graph inside `Asym_L9R4_zc4e1_zc8e6(2259)` (`chi = 4`, directed `K_3` on `(0, 2, 3)`). -/
def Atlas27H7Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 2) ∨
  (i = 0 ∧ j = 3) ∨
  (i = 0 ∧ j = 5) ∨
  (i = 0 ∧ j = 6) ∨
  (i = 1 ∧ j = 2) ∨
  (i = 1 ∧ j = 4) ∨
  (i = 1 ∧ j = 5) ∨
  (i = 2 ∧ j = 3) ∨
  (i = 4 ∧ j = 2) ∨
  (i = 4 ∧ j = 5) ∨
  (i = 5 ∧ j = 6) ∨
  (i = 6 ∧ j = 3)

theorem atlas27H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, Atlas27H7Edge i j → c i ≠ c j) : False := by
  have n02 : (c 0).val ≠ (c 2).val := fun h => hc 0 2 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n03 : (c 0).val ≠ (c 3).val := fun h => hc 0 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => hc 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n14 : (c 1).val ≠ (c 4).val := fun h => hc 1 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n15 : (c 1).val ≠ (c 5).val := fun h => hc 1 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n23 : (c 2).val ≠ (c 3).val := fun h => hc 2 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n42 : (c 4).val ≠ (c 2).val := fun h => hc 4 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n45 : (c 4).val ≠ (c 5).val := fun h => hc 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n56 : (c 5).val ≠ (c 6).val := fun h => hc 5 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have n63 : (c 6).val ≠ (c 3).val := fun h => hc 6 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩)))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_Atlas27H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, Atlas27H7Edge i j → B (u i ++ v j)) :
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
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v Atlas27H7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact atlas27H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def atlas27H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 83, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 89, .neg 76, .neg 84, .pos 1, .pos 76, .neg 83, .neg 94, .pos 1, .pos 83, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 90, .pos 84, .pos 76, .neg 107, .neg 115, .pos 1, .pos 107, .neg 76, .neg 84, .neg 90, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .neg 83, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .neg 83, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 101, .neg 76, .neg 84, .neg 90, .pos 1, .pos 84, .pos 76, .neg 89, .neg 108, .pos 1, .pos 89, .neg 76, .neg 84, .pos 1, .pos 76, .neg 83, .neg 94, .neg 121, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 83, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 227, .pos 212, .neg 213, .neg 248, .neg 1]
  | ⟨6, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 89, .neg 76, .neg 84, .pos 1, .pos 76, .neg 83, .neg 94, .pos 1, .pos 83, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 96, .pos 90, .pos 84, .pos 76, .neg 110, .neg 118, .neg 137, .neg 145, .pos 1, .pos 137, .pos 118, .pos 110, .neg 76, .neg 84, .neg 90, .neg 96, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .neg 83, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨_ + 7, h⟩ => by omega
def atlas27H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 90, .pos 84, .pos 76, .neg 107, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨2, _⟩ => [.pos 8, .neg 4]
  | ⟨3, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 121, .pos 94, .pos 83, .neg 76, .neg 1, .pos 84, .pos 76, .neg 89, .neg 1, .pos 108, .pos 89, .neg 76, .neg 84, .neg 1, .pos 90, .pos 84, .pos 76, .neg 101, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨4, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 90, .pos 84, .pos 76, .neg 107, .neg 1, .pos 115, .pos 107, .neg 76, .neg 84, .neg 90, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .neg 83, .neg 1, .pos 94, .pos 83, .neg 76, .neg 1, .pos 84, .pos 76, .neg 89, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨5, _⟩ => [.pos 8, .neg 4]
  | ⟨6, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 213, .pos 94, .pos 83, .neg 76, .neg 1, .pos 84, .pos 76, .neg 89, .neg 1, .pos 108, .pos 89, .neg 76, .neg 84, .neg 1, .pos 90, .pos 84, .pos 76, .neg 101, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 129, .pos 117, .pos 101, .neg 76, .neg 84, .neg 90, .neg 1, .pos 96, .pos 90, .pos 84, .pos 76, .neg 110, .neg 1, .pos 118, .pos 110, .neg 111, .neg 123, .pos 1, .pos 111, .neg 76, .neg 84, .neg 90, .neg 96, .neg 1, .pos 15, .neg 16, .pos 1, .pos 96, .pos 90, .pos 84, .pos 76, .neg 110, .neg 118, .neg 138, .neg 177, .neg 1, .pos 8, .neg 4]
  | ⟨_ + 7, h⟩ => by omega

private def a27_d8 : T8 PairEntry27 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩
private def a27_d64 : T64 PairEntry27 := T64.mk a27_d8 a27_d8 a27_d8 a27_d8 a27_d8 a27_d8 a27_d8 a27_d8
private def a27_8_0_0_0 : T8 PairEntry27 := T8.mk ⟨.id, .id, .skip⟩ ⟨.s2, .id, (.push .s1 .id)⟩ ⟨.s1, .id, (.push .s2 .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨.zero, .zero, (.push .s20 .full)⟩ ⟨.s20, .full, .kill⟩ ⟨.s15, .id, (.push .s9 .id)⟩
private def a27_8_0_0_1 : T8 PairEntry27 := T8.mk ⟨.s9, .id, (.push .s15 .id)⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s11, .full, .kill⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)), (.mat m4_9 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_2 m4_4 m4_0), (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)) (.mat m4_9 m4_2 m4_4 m4_8))⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s23, .id, (.push .s12 (.mat m4_0 m4_2 m4_4 m4_0))⟩
private def a27_8_0_0_2 : T8 PairEntry27 := T8.mk ⟨.s12, (.mat m4_0 m4_2 m4_4 m4_0), (.push .s23 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s7, .full, (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 1)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 1)), .id, (.push .s7 .full)⟩ ⟨.s20, .id, (.push (.mat (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 9) (Int.negSucc 6)) .id)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 9) (Int.negSucc 6)), .id, (.push .s20 .id)⟩ ⟨.s11, .full, .kill⟩
private def a27_8_0_0_3 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.s7, .full, .kill⟩ ⟨.zero, .zero, (.push .s7 .full)⟩ ⟨.s20, .id, (.push .s19 .id)⟩ ⟨.s19, .id, (.push .s20 .id)⟩ ⟨.s13, .id, (.push .s16 .id)⟩
private def a27_8_0_0_4 : T8 PairEntry27 := T8.mk ⟨.s16, .id, (.push .s13 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s7, .full, .kill⟩
private def a27_8_0_0_5 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .s7 .full)⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.s18, .full, .kill⟩ ⟨.zero, .zero, (.push .s18 .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_0_6 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_0_7 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_64_0_0 : T64 PairEntry27 := T64.mk a27_8_0_0_0 a27_8_0_0_1 a27_8_0_0_2 a27_8_0_0_3 a27_8_0_0_4 a27_8_0_0_5 a27_8_0_0_6 a27_8_0_0_7
private def a27_8_0_1_1 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 4) (Int.ofNat 2) (Int.negSucc 2) (Int.negSucc 5) (Int.negSucc 3) (Int.negSucc 4) (Int.negSucc 3) (Int.negSucc 0)), (.mat m4_1 m4_2 m4_12 m4_2), (.push (.mat (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 3)) .id)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 3)), .id, (.push (.mat (Int.ofNat 3) (Int.ofNat 4) (Int.ofNat 2) (Int.negSucc 2) (Int.negSucc 5) (Int.negSucc 3) (Int.negSucc 4) (Int.negSucc 3) (Int.negSucc 0)) (.mat m4_1 m4_2 m4_12 m4_2))⟩ ⟨.id, .full, (.push .s1 .id)⟩ ⟨.s1, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_1_7 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 4) (Int.negSucc 5) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_1 m4_0 m4_4 m4_10))⟩ ⟨(.mat (Int.negSucc 4) (Int.negSucc 5) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_0 m4_4 m4_10), (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_64_0_1 : T64 PairEntry27 := T64.mk a27_8_0_0_6 a27_8_0_1_1 a27_8_0_0_6 a27_8_0_0_6 a27_8_0_0_6 a27_8_0_0_6 a27_8_0_0_6 a27_8_0_1_7
private def a27_8_0_2_1 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_2_2 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s5, .id, (.push .s4 .id)⟩
private def a27_8_0_2_3 : T8 PairEntry27 := T8.mk ⟨.s4, .id, (.push .s5 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_2_4 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)), (.mat m4_14 m4_7 m4_2 m4_1), (.push (.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)) (.mat m4_1 m4_1 m4_6 m4_8))⟩ ⟨(.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)), (.mat m4_1 m4_1 m4_6 m4_8), (.push (.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)) (.mat m4_14 m4_7 m4_2 m4_1))⟩ ⟨.s3, .id, (.push .s7 .id)⟩
private def a27_8_0_2_5 : T8 PairEntry27 := T8.mk ⟨.s7, .id, (.push .s3 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_2_6 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s6 .id)⟩ ⟨.s6, .id, (.push .s22 .id)⟩ ⟨.s6, .id, (.push .s8 .id)⟩ ⟨.s8, .id, (.push .s6 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩
private def a27_8_0_2_7 : T8 PairEntry27 := T8.mk ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s17, (.mat m4_8 m4_0 m4_2 m4_3), (.push .s17 (.mat m4_0 m4_0 m4_14 m4_4))⟩ ⟨.s17, (.mat m4_0 m4_0 m4_14 m4_4), (.push .s17 (.mat m4_8 m4_0 m4_2 m4_3))⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s3, .id, (.push .s10 .id)⟩
private def a27_64_0_2 : T64 PairEntry27 := T64.mk a27_8_0_0_6 a27_8_0_2_1 a27_8_0_2_2 a27_8_0_2_3 a27_8_0_2_4 a27_8_0_2_5 a27_8_0_2_6 a27_8_0_2_7
private def a27_8_0_3_0 : T8 PairEntry27 := T8.mk ⟨.s10, .id, (.push .s3 .id)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .full, .kill⟩
private def a27_8_0_3_1 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s18, .id, (.push (.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)), .id, (.push .s18 .id)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, (.push .id (.mat m4_3 m4_3 m4_15 m4_3))⟩ ⟨.id, (.mat m4_3 m4_3 m4_15 m4_3), (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_3_2 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)), (.mat m4_3 m4_2 m4_4 m4_10), (.push (.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)) (.mat m4_0 m4_2 m4_4 m4_1))⟩ ⟨(.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_2 m4_4 m4_1), (.push (.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)) (.mat m4_3 m4_2 m4_4 m4_10))⟩ ⟨(.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_6 m4_15 m4_1 m4_8), (.push .s6 .id)⟩
private def a27_8_0_3_3 : T8 PairEntry27 := T8.mk ⟨.s6, .id, (.push (.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_6 m4_15 m4_1 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s9, .id, (.push .s11 .id)⟩ ⟨.s11, .id, (.push .s9 .id)⟩ ⟨.s21, (.mat m4_2 m4_1 m4_5 m4_5), (.push (.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)) .id)⟩ ⟨(.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)), .id, (.push .s21 (.mat m4_2 m4_1 m4_5 m4_5))⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_3_4 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)), (.mat m4_5 m4_0 m4_2 m4_2), (.push (.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_1 m4_4 m4_8 m4_8))⟩ ⟨(.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_8 m4_8), (.push (.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)) (.mat m4_5 m4_0 m4_2 m4_2))⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_3_5 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)), .id, (.push .s17 .id)⟩ ⟨.s17, .id, (.push (.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)) .id)⟩ ⟨.s14, .id, (.push .s10 .id)⟩ ⟨.s10, .id, (.push .s14 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)), .id, (.push .s24 (.mat m4_0 m4_2 m4_4 m4_8))⟩
private def a27_8_0_3_6 : T8 PairEntry27 := T8.mk ⟨.s24, (.mat m4_0 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)) .id)⟩ ⟨(.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s11, .full, .kill⟩
private def a27_8_0_3_7 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s26, (.mat m4_2 m4_6 m4_12 m4_11), (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_2 m4_0 m4_1 m4_4))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_0 m4_1 m4_4), (.push .s26 (.mat m4_2 m4_6 m4_12 m4_11))⟩ ⟨(.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)) .id)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)), (.mat m4_3 m4_2 m4_4 m4_8), .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)) (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)) (.mat m4_1 m4_0 m4_0 m4_4))⟩
private def a27_64_0_3 : T64 PairEntry27 := T64.mk a27_8_0_3_0 a27_8_0_3_1 a27_8_0_3_2 a27_8_0_3_3 a27_8_0_3_4 a27_8_0_3_5 a27_8_0_3_6 a27_8_0_3_7
private def a27_8_0_4_0 : T8 PairEntry27 := T8.mk ⟨(.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_0 m4_4), (.push (.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)) .id)⟩ ⟨.s24, .id, (.push .s3 (.mat m4_2 m4_0 m4_2 m4_1))⟩ ⟨.s3, (.mat m4_2 m4_0 m4_2 m4_1), (.push .s24 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)), .id, (.push .s8 .id)⟩ ⟨.s8, .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)) .id)⟩ ⟨.s11, .full, .kill⟩
private def a27_8_0_4_1 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨(.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_4_2 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_0 m4_10 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_0 m4_10 m4_4 m4_0), (.push (.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s4, (.mat m4_5 m4_12 m4_12 m4_15), (.push .s25 (.mat m4_2 m4_0 m4_4 m4_1))⟩ ⟨.s25, (.mat m4_2 m4_0 m4_4 m4_1), (.push .s4 (.mat m4_5 m4_12 m4_12 m4_15))⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_11 m4_1 m4_8 m4_0), (.push (.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)) (.mat m4_0 m4_3 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_3 m4_4 m4_8), (.push (.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_11 m4_1 m4_8 m4_0))⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_4_3 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s4, .id, (.push .s11 .id)⟩ ⟨.s11, .id, (.push .s4 .id)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_4_4 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)), (.mat m4_13 m4_2 m4_6 m4_2), (.push (.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)) (.mat m4_1 m4_0 m4_6 m4_14))⟩ ⟨(.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_6 m4_14), (.push (.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)) (.mat m4_13 m4_2 m4_6 m4_2))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_2 m4_0), (.push (.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_10 m4_4 m4_0))⟩ ⟨(.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_10 m4_4 m4_0), (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) (.mat m4_1 m4_0 m4_2 m4_0))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_3 m4_2 m4_4 m4_9), (.push .s10 (.mat m4_1 m4_2 m4_4 m4_0))⟩ ⟨.s10, (.mat m4_1 m4_2 m4_4 m4_0), (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_3 m4_2 m4_4 m4_9))⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_1 m4_8 m4_8), (.push (.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)) (.mat m4_1 m4_3 m4_4 m4_8))⟩
private def a27_8_0_4_5 : T8 PairEntry27 := T8.mk ⟨(.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)), (.mat m4_1 m4_3 m4_4 m4_8), (.push (.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_1 m4_8 m4_8))⟩ ⟨(.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)), (.mat m4_14 m4_8 m4_5 m4_2), (.push (.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)) (.mat m4_1 m4_2 m4_4 m4_12))⟩ ⟨(.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)), (.mat m4_1 m4_2 m4_4 m4_12), (.push (.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)) (.mat m4_14 m4_8 m4_5 m4_2))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_4_6 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .id, (.push .s25 .id)⟩ ⟨.s25, .id, (.push .s11 .id)⟩ ⟨(.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_4_7 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s18 .id)⟩ ⟨.s18, .id, (.push .s22 .id)⟩ ⟨.s14, (.mat m4_3 m4_2 m4_4 m4_8), (.push .s4 .id)⟩ ⟨.s4, .id, (.push .s14 (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_2 m4_0), (.push (.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_6 m4_4 m4_8))⟩
private def a27_64_0_4 : T64 PairEntry27 := T64.mk a27_8_0_4_0 a27_8_0_4_1 a27_8_0_4_2 a27_8_0_4_3 a27_8_0_4_4 a27_8_0_4_5 a27_8_0_4_6 a27_8_0_4_7
private def a27_8_0_5_0 : T8 PairEntry27 := T8.mk ⟨(.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_2 m4_0))⟩ ⟨.s25, (.mat m4_3 m4_0 m4_12 m4_8), (.push (.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)) (.mat m4_1 m4_10 m4_0 m4_1))⟩ ⟨(.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)), (.mat m4_1 m4_10 m4_0 m4_1), (.push .s25 (.mat m4_3 m4_0 m4_12 m4_8))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_1 m4_2 m4_2 m4_0), .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)) (.mat m4_1 m4_2 m4_2 m4_0))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s24 (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨.s24, (.mat m4_0 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s8, .id, (.push .s9 (.mat m4_5 m4_3 m4_5 m4_8))⟩
private def a27_8_0_5_1 : T8 PairEntry27 := T8.mk ⟨.s9, (.mat m4_5 m4_3 m4_5 m4_8), (.push .s8 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_5_2 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)), (.mat m4_1 m4_1 m4_0 m4_8), (.push (.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)) (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)), .id, (.push .s20 .id)⟩ ⟨.s20, .id, (.push (.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)) .id)⟩ ⟨(.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s20 .id)⟩
private def a27_8_0_5_3 : T8 PairEntry27 := T8.mk ⟨.s20, .id, (.push (.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)), (.mat m4_1 m4_2 m4_12 m4_8), (.push (.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)) (.mat m4_1 m4_4 m4_0 m4_8))⟩ ⟨(.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_0 m4_8), (.push (.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)) (.mat m4_1 m4_2 m4_12 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_5_4 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s17, (.mat m4_1 m4_6 m4_2 m4_4), (.push .s21 .id)⟩ ⟨.s21, .id, (.push .s17 (.mat m4_1 m4_6 m4_2 m4_4))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_3 m4_2 m4_4 m4_8), .skip⟩
private def a27_8_0_5_5 : T8 PairEntry27 := T8.mk ⟨.id, .id, (.push (.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)) (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)), (.mat m4_5 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)) (.mat m4_0 m4_0 m4_6 m4_12))⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_6 m4_12), (.push (.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)) (.mat m4_5 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)) (.mat m4_0 m4_0 m4_4 m4_12))⟩ ⟨(.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)), (.mat m4_0 m4_0 m4_4 m4_12), (.push (.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_5_6 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s6, (.mat m4_1 m4_0 m4_4 m4_0), (.push .s3 .id)⟩ ⟨.s3, .id, (.push .s6 (.mat m4_1 m4_0 m4_4 m4_0))⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_5_7 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)), (.mat m4_3 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)) (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)), (.mat m4_0 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)) (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_64_0_5 : T64 PairEntry27 := T64.mk a27_8_0_5_0 a27_8_0_5_1 a27_8_0_5_2 a27_8_0_5_3 a27_8_0_5_4 a27_8_0_5_5 a27_8_0_5_6 a27_8_0_5_7
private def a27_8_0_6_0 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)), (.mat m4_1 m4_0 m4_8 m4_1), (.push (.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)) (.mat m4_0 m4_6 m4_4 m4_8))⟩
private def a27_8_0_6_1 : T8 PairEntry27 := T8.mk ⟨(.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), (.push (.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)) (.mat m4_1 m4_0 m4_8 m4_1))⟩ ⟨(.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)), (.mat m4_1 m4_2 m4_6 m4_8), (.push .s24 .id)⟩ ⟨.s24, .id, (.push (.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)) (.mat m4_1 m4_2 m4_6 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)) (.mat m4_1 m4_10 m4_4 m4_8))⟩
private def a27_8_0_6_2 : T8 PairEntry27 := T8.mk ⟨(.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_1 m4_0 m4_4 m4_8), (.push (.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨.s7, (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)) (.mat m4_9 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_9 m4_2 m4_4 m4_8), (.push .s7 (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩
private def a27_8_0_6_3 : T8 PairEntry27 := T8.mk ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_6_4 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)), (.mat m4_1 m4_3 m4_4 m4_8), (.push (.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_0 m4_14 m4_4))⟩
private def a27_8_0_6_5 : T8 PairEntry27 := T8.mk ⟨(.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_14 m4_4), (.push (.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)) (.mat m4_1 m4_3 m4_4 m4_8))⟩ ⟨.s14, (.mat m4_9 m4_2 m4_0 m4_0), (.push (.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)) (.mat m4_0 m4_9 m4_2 m4_6))⟩ ⟨(.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)), (.mat m4_0 m4_9 m4_2 m4_6), (.push .s14 (.mat m4_9 m4_2 m4_0 m4_0))⟩ ⟨.s7, (.mat m4_3 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)) (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)), (.mat m4_0 m4_2 m4_4 m4_8), (.push .s7 (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.s17, .id, (.push (.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)) .id)⟩ ⟨(.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)), .id, (.push .s17 .id)⟩ ⟨.s20, (.mat m4_6 m4_1 m4_12 m4_8), (.push .s21 (.mat m4_1 m4_0 m4_0 m4_8))⟩
private def a27_8_0_6_6 : T8 PairEntry27 := T8.mk ⟨.s21, (.mat m4_1 m4_0 m4_0 m4_8), (.push .s20 (.mat m4_6 m4_1 m4_12 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩
private def a27_8_0_6_7 : T8 PairEntry27 := T8.mk ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)), .id, (.push (.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)) .id)⟩ ⟨(.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)), (.mat m4_13 m4_2 m4_4 m4_15), (.push (.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)) (.mat m4_0 m4_0 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)), (.mat m4_0 m4_0 m4_4 m4_8), (.push (.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)) (.mat m4_13 m4_2 m4_4 m4_15))⟩ ⟨.id, .full, .kill⟩
private def a27_64_0_6 : T64 PairEntry27 := T64.mk a27_8_0_6_0 a27_8_0_6_1 a27_8_0_6_2 a27_8_0_6_3 a27_8_0_6_4 a27_8_0_6_5 a27_8_0_6_6 a27_8_0_6_7
private def a27_8_0_7_0 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_6 m4_8), (.push .s25 (.mat m4_7 m4_2 m4_4 m4_8))⟩ ⟨.s25, (.mat m4_7 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_6 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_7_1 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s22 (.mat m4_5 m4_2 m4_4 m4_8))⟩ ⟨.s22, (.mat m4_5 m4_2 m4_4 m4_8), (.push .s22 .id)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_0), (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_7_2 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)), (.mat m4_5 m4_2 m4_6 m4_10), (.push (.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_4 m4_10))⟩ ⟨(.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_10), (.push (.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)) (.mat m4_5 m4_2 m4_6 m4_10))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)), (.mat m4_1 m4_0 m4_4 m4_8), (.push (.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_7_3 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_7_4 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, (.mat m4_1 m4_1 m4_0 m4_8), (.push (.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)) (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)), (.mat m4_0 m4_2 m4_4 m4_0), (.push .s22 (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s18, (.mat m4_1 m4_0 m4_2 m4_8), (.push (.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)), .id, (.push .s18 (.mat m4_1 m4_0 m4_2 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a27_8_0_7_5 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)), (.mat m4_5 m4_4 m4_4 m4_12), (.push .s25 (.mat m4_1 m4_2 m4_4 m4_10))⟩
private def a27_8_0_7_6 : T8 PairEntry27 := T8.mk ⟨.s25, (.mat m4_1 m4_2 m4_4 m4_10), (.push (.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)) (.mat m4_5 m4_4 m4_4 m4_12))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s20, (.mat m4_5 m4_2 m4_6 m4_4), (.push (.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_0 m4_10 m4_4 m4_1))⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_10 m4_4 m4_1), (.push .s20 (.mat m4_5 m4_2 m4_6 m4_4))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_64_0_7 : T64 PairEntry27 := T64.mk a27_8_0_7_0 a27_8_0_7_1 a27_8_0_7_2 a27_8_0_7_3 a27_8_0_7_4 a27_8_0_7_5 a27_8_0_7_6 a27_8_0_0_6
private def a27_512_0 : T512 PairEntry27 := T512.mk a27_64_0_0 a27_64_0_1 a27_64_0_2 a27_64_0_3 a27_64_0_4 a27_64_0_5 a27_64_0_6 a27_64_0_7
private def a27_8_1_0_0 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_12 m4_8), (.push .s9 .id)⟩ ⟨.s9, .id, (.push (.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_12 m4_8))⟩ ⟨(.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_4 m4_8), (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a27_8_1_0_2 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_1_0_3 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)), (.mat m4_1 m4_1 m4_0 m4_8), (.push .s22 (.mat m4_0 m4_2 m4_4 m4_0))⟩
private def a27_8_1_0_4 : T8 PairEntry27 := T8.mk ⟨.s22, (.mat m4_0 m4_2 m4_4 m4_0), (.push (.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)) (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)), (.mat m4_1 m4_2 m4_2 m4_8), (.push .s10 .id)⟩
private def a27_8_1_0_5 : T8 PairEntry27 := T8.mk ⟨.s10, .id, (.push (.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)) (.mat m4_1 m4_2 m4_2 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_64_1_0 : T64 PairEntry27 := T64.mk a27_8_1_0_0 a27_8_0_0_6 a27_8_1_0_2 a27_8_1_0_3 a27_8_1_0_4 a27_8_1_0_5 a27_8_0_0_6 a27_8_0_0_6
private def a27_8_1_1_3 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s25, (.mat m4_1 m4_0 m4_4 m4_8), (.push .id .full)⟩ ⟨.id, .full, (.push .s25 (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a27_8_1_1_4 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩
private def a27_8_1_1_5 : T8 PairEntry27 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_64_1_1 : T64 PairEntry27 := T64.mk a27_8_0_0_6 a27_8_0_0_6 a27_8_0_0_6 a27_8_1_1_3 a27_8_1_1_4 a27_8_1_1_5 a27_8_1_0_2 a27_8_0_0_6
private def a27_8_1_2_3 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩
private def a27_8_1_2_6 : T8 PairEntry27 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_64_1_2 : T64 PairEntry27 := T64.mk a27_8_0_0_6 a27_8_0_0_6 a27_8_0_0_6 a27_8_1_2_3 a27_8_1_1_5 a27_8_1_1_4 a27_8_1_2_6 a27_8_1_2_3
private def a27_8_1_3_2 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_1_3_4 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a27_8_1_3_6 : T8 PairEntry27 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩
private def a27_64_1_3 : T64 PairEntry27 := T64.mk a27_8_1_1_5 a27_8_0_0_6 a27_8_1_3_2 a27_8_0_0_6 a27_8_1_3_4 a27_8_1_3_4 a27_8_1_3_6 a27_d8
private def a27_512_1 : T512 PairEntry27 := T512.mk a27_64_1_0 a27_64_1_1 a27_64_1_2 a27_64_1_3 a27_d64 a27_d64 a27_d64 a27_d64
private def atlas27EntryTbl : T1024 PairEntry27 := T1024.mk a27_512_0 a27_512_1

def atlas27EntryNat (k : Nat) : PairEntry27 :=
  match k with
  | 0 => ⟨.id, .id, .skip⟩
  | 1 => ⟨.s2, .id, .push .s1 .id⟩
  | 2 => ⟨.s1, .id, .push .s2 .id⟩
  | _ => getT1024 atlas27EntryTbl ⟨.id, .id, .skip⟩ k

def atlas27MatOp (l : SignedLetter) : Mat3Op := (atlas27EntryNat (encLetter l)).matOp.toMat3Op
def atlas27Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K atlas27MatOp
def atlas27NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_15 (fun l => (atlas27EntryNat (encLetter l)).nfaOp)

-- Exact order-4 certification of M[-1] (`M[-1]^4 = I_3 ∧ M[-1]^2 ≠ I_3`)
def mulMat3Int (A B : Fin 3 → Fin 3 → Int) : Fin 3 → Fin 3 → Int :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def idMat3Int : Fin 3 → Fin 3 → Int :=
  fun i j => if i.val == j.val then 1 else 0

def mat3OpInt : Mat3Op → Fin 3 → Fin 3 → Int
  | .id => idMat3Int
  | .zero => fun _ _ => 0
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8 => fun i j =>
      match i.val, j.val with
      | 0, 0 => a0 | 0, 1 => a1 | 0, 2 => a2
      | 1, 0 => a3 | 1, 1 => a4 | 1, 2 => a5
      | 2, 0 => a6 | 2, 1 => a7 | 2, 2 => a8
      | _, _ => 0

/-- `[机证]` Exact order-4 finite-group certification of `M[-1]` in Atlas #27 (`M[-1]^4 = I_3` and `M[-1]^2 ≠ I_3`). -/
theorem theorem_Atlas27_Mneg1_order4 :
    let M := mat3OpInt (atlas27MatOp (.neg 1))
    let M2 := mulMat3Int M M
    let M4 := mulMat3Int M2 M2
    (∀ i j : Fin 3, M4 i j = idMat3Int i j) ∧ M2 0 0 ≠ idMat3Int 0 0 := by
  refine ⟨?_, by decide⟩
  intro ⟨i, hi⟩ ⟨j, hj⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> rfl

theorem getT512_ge {α : Type} (t : T512 α) (d : α) {k : Nat} (hk : 512 ≤ k) :
    getT512 t d k = d := by
  unfold getT512
  have hblt : Nat.blt k 512 = false := by cases hb : Nat.blt k 512; rfl; have := Nat.blt_eq.mp hb; omega
  rw [hblt]

theorem getT1024_ge {α : Type} (t : T1024 α) (d : α) {k : Nat} (hk : 1024 ≤ k) :
    getT1024 t d k = d := by
  unfold getT1024
  have hblt : Nat.blt k 512 = false := by cases hb : Nat.blt k 512; rfl; have := Nat.blt_eq.mp hb; omega
  rw [hblt, withStrictNat_eq]
  exact getT512_ge t.hi d (by change 512 ≤ k - 512; omega)

theorem atlas27EntryNat_ge_1024 {k : Nat} (hk : 1024 ≤ k) :
    atlas27EntryNat k = ⟨.id, .id, .skip⟩ := by
  have heq : atlas27EntryNat k = getT1024 atlas27EntryTbl ⟨.id, .id, .skip⟩ k := by
    cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
  rw [heq]; exact getT1024_ge atlas27EntryTbl ⟨.id, .id, .skip⟩ hk

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas27Pair_0_1024_ok : checkPair27Step atlas27EntryNat 10 0 512 = true := Eq.refl true

theorem atlas27EntryNat_inv_sound : ∀ k : Nat, InvActionSound atlas27EntryNat k := by
  intro k
  by_cases hlt : k < 1024
  · exact checkPair27Step_sound atlas27EntryNat 10 0 1024 rfl atlas27Pair_0_1024_ok k (Nat.zero_le k) hlt
  · by_cases h1024 : k = 1024
    · subst h1024; exact ⟨rfl, rfl⟩
    · have hge : 1024 ≤ k := by omega
      have hinv_ge : 1024 ≤ invNat k := by
        unfold invNat
        have hnz : Nat.beq k 0 = false := by cases hb : Nat.beq k 0; rfl; have := Nat.beq_eq.mp hb; omega
        rw [hnz]
        cases Nat.beq (Nat.mod k 2) 0
        · change 1024 ≤ k + 1; omega
        · change 1024 ≤ k - 1; omega
      unfold InvActionSound
      rw [atlas27EntryNat_ge_1024 hge, atlas27EntryNat_ge_1024 hinv_ge]
      exact ⟨rfl, rfl⟩
end

def atlas27Trie_0 : WordTrie := (.node 2102786 true (.node 1210107565283851686118408 false (.node 13980167683 true (.node 619575073425332063294204425 true (.node 1299343104384081987198268875512331 true (.node 619575073425332063294204425 true (.node 1608508853686418418528845225056788422570791308213771080566292 true .nil .nil) (.node 1131763277316 true (.node 619575073425332063294204425 true (.node 1608508853686418418528855848496160984828119281609260664882708 true .nil .nil) (.node 1411678425347357226565143543239803930125 true .nil (.node 91754751767810260486 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true (.node 1608508853686418418528855848496160984828119281609260664882708 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 1149021366833669 false (.node 1446920527598859738988635081263292182693390 true .nil (.node 68192343140428293 true (.node 513 false (.node 6292994 true .nil (.node 11265 false (.node 2469865344835495481651034341958787266894348005277658585472435733 true .nil (.node 9729 true (.node 1299343104384081987198278547538443 false (.node 590872834611255706119 false (.node 6292994 true .nil (.node 18545733362341717865734012097641989263157328329763421247785966858163741133899290 true .nil (.node 20382123351433338001740467019367962062804241625335738251111262517797691806713370 true .nil .nil))) (.node 94339972794266740436009124937087811564139999825757713 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 22579550723 true (.node 619575073425332063294204425 true (.node 1608508853686418418528845225056788422570791308213771080566292 true .nil .nil) (.node 1131763268100 true (.node 619575073425332063294204425 true (.node 1608508853686418418528855848496160984828119281609260664882708 true .nil .nil) (.node 1411678425347357226565143543239803930125 true .nil (.node 81369443324062702086 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true (.node 1608508853686418418528855848496160984828119281609260664882708 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 39925518291041115383671718023146767884 true .nil .nil))) .nil) (.node 3073 false (.node 6657 false (.node 634444875187540032811649992202 true .nil (.node 11777 true (.node 619575073425332063294204425 true .nil (.node 21357796262763096582 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) (.node 13825 false (.node 634444875187540032811649992202 true .nil (.node 19969 true (.node 619575073425332063294204425 true .nil (.node 30592438302401957382 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) (.node 22017 false (.node 634444875187540032811649992202 true .nil (.node 29185 true (.node 619575073425332063294204425 true .nil (.node 42132922253891417606 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) .nil))) (.node 4201986 true (.node 1100586419204 false (.node 81690886659 false (.node 537395715 false (.node 8392194 true .nil (.node 29169441098694236689466881319377182813933987152054000064215890933541778805502590848540 true .nil (.node 31089344111873519811870246041824736872534859699835715014973173213921936790536576831004 true .nil .nil))) (.node 122124284640564078684626264292590091 false (.node 8392194 true .nil (.node 32072139675690836977668459598014223519335729483617182422095365614173243084158736871419577752358432 true .nil (.node 34183095350947880070668067585522774173574029989311620546394995519588816372939671117379335970885152 true .nil .nil))) .nil)) (.node 121412393796843759651918539977251615434105830384144 true (.node 550296894980 true (.node 1428642851882447699249731558287059811377467919 false (.node 2307454569606411394642691822961503207397972609468554664226418579455242703136701157164263006479116277393125983062652396943410691149981061016751322677546604232934690359 true .nil (.node 1426200490780694258351045193955851 true (.node 550296894980 true (.node 1299343104488060035360295706261003 false (.node 513 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 1214191257946861543099997124987123573104698498058156499186486290708767522341462861222163887541502883873797016162367854421104718017661821098896247352213036091767831027997012675500284437245821004198395439836198695073171364238872061000590890634832 true .nil .nil)) (.node 1580068428148133152239984964732740262140450727440 false (.node 1733365570497031708781468951677393110349233500423186809363 false (.node 8392194 true .nil (.node 29169441098694236689466881319377182813933987152054000064215890933541778805502590848540 true .nil (.node 31089344111873519811870246041824736872534859699835715014973173213921936790536576831004 true .nil .nil))) (.node 327169 true (.node 550296894980 true .nil (.node 373249 true .nil .nil)) .nil)) .nil)) .nil) (.node 1540916956820086977911378144152371117687310 false (.node 8392194 true .nil (.node 39410425724136405216359179979212172411616948924614606605069874600440638316842189762333570027804370511089366894144038 true (.node 550296894980 true (.node 1768574188208239088691300702423923616177158835405824270220286102710783512 true .nil .nil) (.node 328193 true .nil .nil)) .nil)) (.node 211457 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) .nil) (.node 1285898758670432774 true (.node 550296894980 true (.node 1686643779931776004859746628988830383189755078267423051855673426454 false (.node 8392194 true .nil (.node 36976659597412515878836393844022738863313772430626416235857481702935908915206309646896060622825259883556122915373606 true .nil (.node 17595945190404 false (.node 329546772106919143672278735477898246422709978086677761375022019890524592537547807326284432836322048737826 true .nil (.node 401764158192442503630830472285818446530653850540076541173306892875513506669390998875571842802687430053823208728051238 true .nil (.node 1221315360762159885949110332599412923262537092172095292723027294452164048149641663671513099255702455584543512800377436352142570079698540074729851023480063035866102661829679660614378536161505831863688909733485599148656079806384808065179840417360 true .nil .nil))) .nil))) .nil) .nil) .nil)) .nil)) .nil) .nil)))
def atlas27Trie_1 : WordTrie := (.node 4620131368315126790 false (.node 95777490875628126726 false (.node 21944648423785229611347806160713526039086891710992 false (.node 863567398609508711189030961966538170103718822493356982186964475707927 false (.node 304295006781924720334720234336937538828089993184279744723622048847187474064148355295441325395802718753 true .nil (.node 356220066673746655737751265605380891404006722209803243583653819760216122263165771789005331047351963105686076800549 true .nil (.node 499850260825911535304187390954212427209229618651707133466755219184784939425126789633557583086192582351193696525340390146569242716268470427194595593458552371 true .nil (.node 665065805719581442817968077834666382685302172393312384536858183604448520786320719361906672682170601716118100428939636202562560121290250831643509344321842983316026552542338492323387 true (.node 550296894980 true .nil (.node 1521853168799428065716793061747389538242062 true .nil .nil)) .nil)))) (.node 1757938665697412535534420142930574923299630408383423283731 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) (.node 2582681811958156091129068833294067832211323610385095558061973575989943279649486412010245474482369401261603 true (.node 550296894980 true .nil (.node 376321 true .nil .nil)) .nil)) (.node 196097 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427585244183297964398738770171245331948872118305299 false (.node 563500254498309 true .nil (.node 304295006781924720334720234336937538828089993184279744723622048847187474064148355295441325395802718753 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 22305510482307778912561721821512359577914894 true .nil .nil)) (.node 105159793831270846920199 false (.node 513 false (.node 833214763836630710658516185863138298504350679882510891853672044883179309240003896714816428889386448834657073645645608911075306938872035970179041076948210726300225039084301494359108010557 true .nil (.node 972219030805250415993791327839114083523502855575912869538674835374962496264969353396275117973251413608844279933528950694050361854167698851183948414968573779994252314540973680470483207471723712064 true .nil .nil)) (.node 1656821832113856868241911612087014837823263492497097234 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6040714915948852802497468146281569156236637394387161972239867927069207 false (.node 8392194 true .nil (.node 17595945190404 false (.node 833214763836630710658516185863138298504350679882510891853672044883179309240003896714816428889386448834657073645645608911075306938872035970179041076948210726300225039084301494359108010557 true .nil (.node 972219030805250415993791327839114083523502855575912869538674835374962496264969353396275117973251413608844279933528950694050361854167698851183948414968573779994252314540973680470483207471723712064 true .nil .nil)) .nil)) (.node 14849 true (.node 1428642851882447699249731558287059811377467919 false (.node 2200560159307872194903079817735198218725178346127085365511339740233652785431576878704321867446056630509496672690060040419970217847806035057784388234659771187765 false (.node 8392194 true .nil (.node 34183095351039214006486917846506254508069468454350712566283956169702687732019329096257630336192032 true .nil .nil)) (.node 1426200490780694258351045194051083 true (.node 550296894980 true .nil (.node 1615768538914579522950401248882716697100082482704 true .nil (.node 332289 true .nil .nil))) .nil)) .nil) .nil)) .nil)) (.node 1956475476454675463618791979780328458522157818787337433519860463177239 true .nil .nil)) .nil)) .nil)) .nil)
def atlas27Trie_2 : WordTrie := (.node 4620131368315126790 false (.node 124150771433568880584573893379538911863767566 false (.node 35263690420068570489697744569280740584556511625625916025958084073461562252256418816012004150698831043955262500 false (.node 833214763836630710658516185863138298504350679882510891853672044883179309240003896714816428889386448834657073645645608911075306938872035970179041076948210726300225039084301494359108010557 true .nil (.node 972219030805250415993791327839114083523502855575912869538674835374962496264969353396275117973251413608844279933528950694050361854167698851183948414968573779994252314540973680470483207471723712064 true .nil .nil)) (.node 19811273050780701254824348169 false (.node 1817565536449495521067237587474074158077557866939743531803086357 true .nil (.node 122369 true (.node 550296894980 true (.node 1768574188179314203894638877464168298391587934517745830485920433127296536 true .nil .nil) (.node 128513 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1768574188179314203894638877464168298391587934517745830485920433127296536 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil)) (.node 125123316549792335174239366665 false (.node 513 false (.node 527905017105257107243909985885406407334236460014828605434565655233921821310784451076267361698233091165425101494988232178877057031716159221167292976 false (.node 8392194 true .nil (.node 94778432531279004204292779692633398445666621137742866088247437893105212576004544855482104567279760075836334625247104960273128462053188656117730650705219061888602573017107231114215403532956287782665528115987184548998532550001227 true .nil .nil)) (.node 717802918174751804259667383604540234897742773329454925819802242590855204110915731486968039887096532709035316740643001023908190430024194291246 true .nil (.node 890707763829464689096748696133018621655218461038944593088934127416466588732458593978583339329252632809034535300130491073984664105816934472833933204536882 true .nil (.node 937407182995310070691803311195916830829377070652444018347519423319441641338425330665748283440841135977854845042565370237413104143420956203693371078990243925556 true .nil .nil)))) (.node 1345623668168601622145524233 true (.node 550296894980 true (.node 1608508853806367882045467745936483478114137628944811781923348 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1395159176487818191445588837564674994721294 false (.node 2307454569606411394642691822961503207397972609468554664226418579455242703136701157164263006479116277393125983062652396943410691149981061016751322677546604232934690359 true .nil (.node 1426200490780694258351045193973259 true (.node 550296894980 true (.node 1299343104488060035360295706261003 false (.node 513 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 1214191257946861543099997124987123573104698498058156499186486290708767522341462861222163887541502883873797016162367854421104718017661821098896247352213036091767831027997012675500284437245821004198395439836198695073171364238872061000590890634832 true .nil .nil)) (.node 1580068428148133152239984964732740262140450768400 false (.node 1817565536449495521067237587474074158077557866939743531803086357 true .nil (.node 374273 true .nil .nil)) .nil)) .nil) (.node 1540916956820086977911378144152371117687310 false (.node 8392194 true .nil (.node 39410425724136405216359179979212172411616948924614606605069874600440638316842189762333570027804370511089366894184998 true (.node 550296894980 true .nil (.node 375297 true .nil .nil)) .nil)) (.node 228865 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) (.node 302738410645306870995460689882742773203419902654152551745209691555717147758504352994348714954271 true .nil .nil)) .nil) (.node 302738410645306870995460689882742773203419902654152551745209691555717147758504352994348714954271 true .nil (.node 1669174852721230284257222040399470474464210832972717430314361311914204878552319497089482159298370916377230952517618907975066941015086534059267773524200077705795459633109243517760960899817137810315240007050229879527305442229491441542007678791331606433363 true .nil .nil))) .nil) .nil) .nil) .nil)) .nil)) .nil)
def atlas27Trie_3 : WordTrie := (.node 7080330720157549541885679621169583849126075495720905985009579080231281176 false (.node 697584189221326206336336324527033047056910 false (.node 21944648423785229611347806160713526039086891729424 true (.node 550296894980 true (.node 1570809427585244183297964398738770171245331948872118305299 false (.node 537395715 false (.node 8392194 true .nil (.node 17595945190404 false (.node 329546772106919143672278735477898246422709978086677761375022019890524592537547807326284432836322048737826 true .nil (.node 401764158192442503630830472285818446530653850540076541173306892875513506669390998875571842802687430053823208728051238 true .nil (.node 1221315360762159885949110332599412923262537092172095292723027294452164048149641663671513099255702455584543512800377436352142570079698540074729851023480063035866102661829679660614378536161505831863688909733485599148656079806384808065179840417360 true .nil .nil))) .nil)) (.node 304295006781924720334720234336937538828089993184279744723622048847187474064148355295441325395802718753 true .nil (.node 356220066673746655737751265605380891404006722209803243583653819760216122263165771789005331047351963105686076800549 true .nil (.node 476694355798636946968257323221409251412610644008357175318484515366349162507178105958516676984970648146814056897488012453622095791119070460505099862577 false (.node 8392194 true .nil (.node 33630075957626646409406361383529383355282544390823012827069757651107531717126878046668029870628765961762 true .nil .nil)) (.node 665065805719581442817968077834666382685302172393312384536858183604448520786320719361906672682170601716118100428939636202562560121290250831643509344321842983316026552542338492323387 true (.node 550296894980 true .nil .nil) .nil))))) .nil) (.node 1757938665697412535534420142930574923299630408383423306259 true (.node 545263107 true .nil (.node 2582681811958156091129068833294067832211323610385095558061973575989943279649486412010245474482369401308707 true .nil .nil)) (.node 213505 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 19811273050780701254824231433 false (.node 537395715 false (.node 8392194 true .nil (.node 33630075917959438868538070231339196896169098971231058969283267352055164272599791667184548815016179011106 true .nil (.node 35843573390699241965188823442821181601506101820707035565706307124316059190428753731779645758688645352994 true .nil .nil))) (.node 228976697708718218353439688594552997114564772390294003601919767842802384516355387457277469 true .nil .nil)) .nil)) (.node 1451352280425479951588433324572934668 false (.node 8392194 true .nil (.node 17595945190404 false (.node 553548531216162076485390157359775908976904330296508919772155116502564807702777116571748125060086461801876791225208780545198188954088803371494715357662770 true .nil (.node 717802918174751804259667383604540234897742773329454925819802242590855204110915731486968039887096532709035316740643001023908190430024194291246 true .nil .nil)) .nil)) (.node 129537 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1268889750469703507993816465930 false (.node 19033948396398837214899517137418 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1395159176487818191445588837564674994721294 false (.node 2307454569606411394642691822961503207397972609468554664226418579455242703136701157164263006479116277393125983062652396943410691149981061016751322677546604232934690359 true .nil (.node 1426200490780694258351045194062347 true (.node 550296894980 true .nil (.node 344577 true .nil .nil)) .nil)) (.node 302738410645306870995460689882742773203419902654152551745209691555717147758504352994348714954271 true .nil .nil)) .nil) (.node 302738410645306870995460689882742773203419902654152551745209691555717147758504352994348714954271 true .nil (.node 1669174852721230284257222040399470474464210832972717430314361311914204878552319497089482159298370916377230952517618907975066941015086534059267773524200077705795459633109243517760960899817137810315240007050229879527305442229491441542007678791331606433363 true .nil .nil))) (.node 1285898758670512646 true (.node 550296894980 true .nil (.node 302593 true .nil .nil)) .nil)) (.node 21272192461307314789354059049141273100 false (.node 8392194 true .nil (.node 33630075917959438868538070231339196896169098971231058969283267352055164272599791667184548815016179011106 true .nil (.node 35843573390699241965188823442821181601506101820707035565706307124316059190428753731779645758688645352994 true .nil .nil))) .nil)) .nil) .nil)) .nil) .nil))) .nil)
def atlas27Trie_4 : WordTrie := (.node 4620131368315126790 false (.node 531661977654669417265834311151774874220517605058198398111653820553591544636066181675008747330044703296192838333962358299567643610483595795093007384898035609304295792751099285826433802812929772603307314830806879814 true .nil (.node 142883974706329880043287365047407115 false (.node 1132751014912621229497597930450936491457299989696821608461763235608119476761 false (.node 19490763157912409308057105549918731 true (.node 513 false (.node 8392194 true .nil (.node 105979035016109880427333726437053083890770424315288282809252108115119502109406269244337033862384646489734641950371588103069496610594972987156442485870235301292525715317616699537020032116105819539596308088087621549383810012600112373260942057123352146 true .nil (.node 16385 false (.node 6040714917555790846756458421823531248577917708905484158895515257799191 false (.node 8392194 true .nil (.node 32599540091514931324617770447805171289379898630423416421473059562311299411469942044560985630 true .nil .nil)) (.node 14849 true (.node 1428642851882447699249731558287059811377467919 false (.node 2307454569606411394642691822961503207397972609468554664226418579455242703136701157164263006479116277393125983062652396943410691149981061016751322677546604232934690359 true .nil (.node 1426200490780694258351045194103307 true .nil .nil)) .nil) .nil)) .nil))) (.node 1867447350617763880353888195250766095036729987137348237586334229 false (.node 8392194 true .nil (.node 32599540091514931324617770447805171289379898630423416421473059562311299411469942044560985630 true .nil .nil)) .nil)) (.node 32599540091394436929192869132274795825152752931564672480200337686856760643645856289059245598 true .nil .nil)) (.node 1426200490780694258351045193891339 true (.node 550296894980 true (.node 1330527338995773476208942803211256332 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 1214191257946861543099997124987123573104698498058156499186486290708767522341462861222163887541502883873797016162367854421104718017661821098896247352213036091767831027997012675500284437245821004198395439836198695073171364238872061000590890634832 true .nil (.node 833214763836630710658516185863138298504350679882510891853672044883179309240003896714816428889386448834657073645645608911075306938872035970179041076948210726300225039084301494359108010557 true .nil (.node 1554964188550430533014309280646135122513151336515896638960397494992854294805534581383203587921335188528774338825298778179216814566367148366995331803168899067174688764202905509942210226837062304569923066537333477012334034791492811725905051881112406941765204 true .nil (.node 927180319600344100946227386321176608584883552146828527010607562422716614022225716968798749898196614846081046994713736242342340330283831454452465453117917804712536158123944931478961188766270 false (.node 8392194 true .nil (.node 29649108993438337009377100662370226441539624913043517671058539529832723216600602 true .nil .nil)) .nil))))) .nil) .nil) .nil)) .nil)) .nil)
def atlas27Trie_5 : WordTrie := (.node 7784905955312845647139056693193131684512549857701535090963878701167664015301081169436 false (.node 843327537704598350770507385270684547949516285582355078936923734550 false (.node 19490763157912409308057105548887563 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6040714915948852802497468146281569156236637394387161972239867927069207 false (.node 8392194 true .nil (.node 29169441098694236689466881319377182813933987152054000064215890933541778805502590848540 true .nil (.node 17595945190404 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 833214763836630710658516185863138298504350679882510891853672044883179309240003896714816428889386448834657073645645608911075306938872035970179041076948210726300225039084301494359108010557 true .nil (.node 1554964188550430533014309280646135122513151336515896638960397494992854294805534581383203587921335188528774338825298778179216814566367148366995331803168899067174688764202905509942210226837062304569923066537333477012334034791492811725905051881112406941765204 true .nil .nil))) .nil))) (.node 14849 true .nil .nil)) .nil)) (.node 1865840412573504890078346233158424814722211664950692590255604245 false (.node 8392194 true .nil (.node 29169441098694236689466881319377182813933987152054000064215890933541778805502590848540 true .nil (.node 17595945190404 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 833214763836630710658516185863138298504350679882510891853672044883179309240003896714816428889386448834657073645645608911075306938872035970179041076948210726300225039084301494359108010557 true .nil (.node 1554964188550430533014309280646135122513151336515896638960397494992854294805534581383203587921335188528774338825298778179216814566367148366995331803168899067174688764202905509942210226837062304569923066537333477012334034791492811725905051881112406941765204 true .nil .nil))) .nil))) .nil)) (.node 19811273050780701254824413705 false (.node 1733365570497031708781468951677393110349233500423186809363 false (.node 8392194 true .nil (.node 29169441098694236689466881319377182813933987152054000064215890933541778805502590848540 true .nil (.node 17595945190404 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 1214191257946861543099997124987123573104698498058156499186486290708767522341462861222163887541502883873797016162367854421104718017661821098896247352213036091767831027997012675500284437245821004198395439836198695073171364238872061000590890634832 true .nil .nil)) .nil))) (.node 202241 true (.node 550296894980 true (.node 1686643779925646022696150662864845560447299894826646643148346360342 false (.node 8392194 true .nil (.node 29169441098694236689466881319377182813933987152054000064215890933541778805502590848540 true .nil (.node 17595945190404 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 1214191257946861543099997124987123573104698498058156499186486290708767522341462861222163887541502883873797016162367854421104718017661821098896247352213036091767831027997012675500284437245821004198395439836198695073171364238872061000590890634832 true .nil .nil)) .nil))) .nil) (.node 221697 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) .nil)) (.node 1540916956820086977911378144152371117687310 false (.node 8392194 true .nil (.node 39410425724136405216359179979212172411616948924614606605069874600440638316842189762333570027804370511089366894041638 true (.node 550296894980 true (.node 1768574188208239088691300702423923616177158835405824270220286102710783512 true .nil .nil) (.node 4930131327590988186962304964122447394506494366347007267361295885614183764172010358539892450948376981508419570729206195594196696265422874766879113398718266030466261356486500368393148989 true (.node 513 false (.node 8392194 true .nil (.node 117330016490964246692995113045586540607694932627229675682390800900254325865172431563545796606667676297912043686984620653209691665340125924350983125512309647011440934403747561067380994656468944504214719643444507686815729121863383542248338863133033463025236 true .nil .nil)) (.node 8042238037215832319757765358685691557380931020109646455432254289955141653866718102460110461233974477594557244610043492637694850911480050941188323949799806058969272389419363583366476602019518565520855616359346575502422690229247957362742701067857 true .nil .nil)) (.node 203265 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1768574188208239088691300702423923616177158835405824270220286102710783512 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 135681 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)
def atlas27Trie_6 : WordTrie := (.node 4620131368315126790 false (.node 264717343196444473562169758098253461252365833470168467994998651918988957725590313359363022118593217273209018742309 false (.node 513 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 1214191257946861543099997124987123573104698498058156499186486290708767522341462861222163887541502883873797016162367854421104718017661821098896247352213036091767831027997012675500284437245821004198395439836198695073171364238872061000590890634832 true .nil (.node 833214763836630710658516185863138298504350679882510891853672044883179309240003896714816428889386448834657073645645608911075306938872035970179041076948210726300225039084301494359108010557 true .nil (.node 1554964188550430533014309280646135122513151336515896638960397494992854294805534581383203587921335188528774338825298778179216814566367148366995331803168899067174688764202905509942210226837062304569923066537333477012334034791492811725905051881112406941765204 true .nil (.node 927180319600344100946227386321176608584883552146828527010607562422716614022225716968798749898196614846081046994713736242342340330283831454452465453117917804712536158123944931478961188766270 false (.node 8392194 true .nil (.node 29649108993438337009377100662370226441539624913043517671058539529832723216600602 true .nil .nil)) .nil))))) (.node 1276369111593039430151 false (.node 19490763157912409308057105548965387 true (.node 545263107 true .nil (.node 1956475476454675463618791979780328458522157818787337433519860463177239 true .nil .nil)) (.node 19811273050780701254824491529 false (.node 1733365570497031708781468951677393110349233500423186809363 false (.node 8392194 true .nil (.node 29169441098694236689466881319377182813933987152054000064215890933541778805502590848540 true .nil (.node 31089344111873519811870246041824736872534859699835715014973173213921936790536576831004 true .nil .nil))) (.node 303617 true (.node 550296894980 true .nil (.node 345601 true .nil .nil)) .nil)) .nil)) .nil)) (.node 162334555448491558022682922010733301264283369874960 true (.node 550296894980 true (.node 1025 false (.node 1395159176487818191445588837564674994721294 false (.node 2307454569606411394642691822961503207397972609468554664226418579455242703136701157164263006479116277393125983062652396943410691149981061016751322677546604232934690359 true .nil (.node 1426200490780694258351045193958923 true (.node 550296894980 true (.node 1299343104488060035360295706261003 false (.node 513 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 1214191257946861543099997124987123573104698498058156499186486290708767522341462861222163887541502883873797016162367854421104718017661821098896247352213036091767831027997012675500284437245821004198395439836198695073171364238872061000590890634832 true .nil .nil)) (.node 1580068428148133152239984964732740262140450730512 false (.node 1733365570497031708781468951677393110349233500423186809363 false (.node 8392194 true .nil (.node 29169441098694236689466881319377182813933987152054000064215890933541778805502590848540 true .nil (.node 31089344111873519811870246041824736872534859699835715014973173213921936790536576831004 true .nil .nil))) (.node 333313 true (.node 550296894980 true .nil (.node 379393 true .nil .nil)) .nil)) .nil)) .nil) (.node 1540916956820086977911378144152371117687310 false (.node 8392194 true .nil (.node 39410425724136405216359179979212172411616948924614606605069874600440638316842189762333570027804370511089366894147110 true (.node 550296894980 true (.node 1768574188208239088691300702423923616177158835405824270220286102710783512 true .nil .nil) (.node 334337 true .nil .nil)) .nil)) (.node 214529 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) (.node 335160141039672733619077602977577096685533874788502363509596282387061814615080939104124504857217771089035811 true .nil (.node 403816669792133761710037674707268735974598931446631841646141143534200661376621490940193848055306414366783017525671116327 true .nil (.node 540116374634822789987535743505457967345776005495235544596543508331326747076106642525023070240804122603708798138371268852770823886839451373212491791943074355 false (.node 24707477675862661135094538288181190445864058179750743706020104725 true .nil (.node 74767000081700344934669114744615772550849889111652026365868706030160581229277258214788509261094315279930078715120753834727240910061874002470727040532297972343620770970053745880597705171130567661121 true .nil .nil)) (.node 752664509579474516175115701872040901341725874905235085964498783512733802263393288430316687037659387063506853159470008207540196534388259690663938477727259279550557497003530112596243599933 true (.node 550296894980 true .nil .nil) .nil))))) .nil) .nil) .nil)) .nil)
def atlas27Trie_7 : WordTrie := (.node 6752329559476422841272959737739632104444516772246709744240338544150 false (.node 513 false (.node 2354288424177242203016057303353338584801347779839703323291955636812116695599152193052704896636736480748064870123919820414086751000281269732655748250409224303905466948641832271096559333359247643201 false (.node 513 false (.node 869483786944755465878032520624180474094108618146988411948285115900439 true (.node 550296894980 true .nil .nil) (.node 272907812702724 true .nil .nil)) (.node 1521853168799428065716793061747389538242062 true .nil .nil)) (.node 335160141039672733619077602977577096685533874788502363509596282387061814615080939104124504857217771089035811 true .nil (.node 403816669792133761710037674707268735974598931446631841646141143534200661376621490940193848055306414366783017525671116327 true .nil (.node 540116374634822789987535743505457967345776005495235544596543508331326747076106642525023070240804122603708798138371268852770823886839451373212491791943074355 false (.node 24707477675862661135094538288181190445864058179750743706020103701 true (.node 545263107 true .nil .nil) (.node 25113772174166065996087929635631509171938988689945110731283 false (.node 816068708568581 true (.node 550296894980 true .nil .nil) (.node 3425078661280801386331092562608105100508450547600853313630921632815931333620031469268632317421753402810385788930732613009244843689311461934 true (.node 545263107 true .nil (.node 3905500513701811351378896406911237440846745785444607264203045477433005815221163860772216699601812318724384755771830293258636659657075445858103127609183795 true .nil .nil)) .nil)) .nil)) (.node 752664509579474516175115701872040901341725874905235085964498783512733802263393288430316687037659387063506853159470008207540196534388259690663938477727259279550557497003530112596243598909 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809547377606503505653595320875591934635162018946621971 true (.node 513 false (.node 541081091 true (.node 2438725446566216953390482396052294887806124425010805321692251299377936873539144903017310801890848 true .nil .nil) (.node 302738410645306870995460689882742773203419902654152551745209691555717147758504352994348714954271 true .nil .nil)) (.node 1285898758670639622 true .nil .nil)) (.node 249816995889668 true .nil .nil)) .nil) (.node 249816995888644 true .nil .nil)) (.node 1451352280425479951588433324572934668 false (.node 8392194 true .nil (.node 57598401723864198331590809306941817597785316017886785564080618169385156596184290853778314331057905328410596778471621442786927639932453187760418479118889048694853174 true .nil .nil)) .nil)) .nil))))) (.node 1285898758670433798 true (.node 550296894980 true (.node 1686643779931776004859746628988830383189755078267423051855673426454 false (.node 8392194 true .nil (.node 36976659597412515878836393844022738863313772430626416235857481702935908915206309646896060622825259883556122915373606 true .nil (.node 17595945190404 false (.node 329546772106919143672278735477898246422709978086677761375022019890524592537547807326284432836322048737826 true .nil (.node 401764158192442503630830472285818446530653850540076541173306892875513506669390998875571842802687430053823208728051238 true .nil (.node 1221315360762159885949110332599412923262537092172095292723027294452164048149641663671513099255702455584543512800377436352142570079698540074729851023480063035866102661829679660614378536161505831863688909733485599148656079806384808065179840417360 true .nil .nil))) .nil))) .nil) .nil) .nil)) .nil)
def atlas27Trie_8 : WordTrie := (.node 4620131368315126790 false (.node 128059384359747584518 false (.node 21944648423785229611347806161894117659804303015440 false (.node 863567398609508711189030961966538170103718822493356982186964475707927 false (.node 304295006781924720334720234336937538828089993184279744723622048847187474064148355295441325395802718753 true .nil (.node 356220066673746655737751265605380891404006722209803243583653819760216122263165771789005331047351963105686076800549 true .nil (.node 476694355798636946968257323221409251412610644008357175318484515366349162507178105958516676984970648146814056897488012453622095791119070460505099862577 false (.node 8392194 true .nil (.node 16122381315 false (.node 335160141039672733619077602977577096685533874788502363509596282387061814615080939104124504857217771089035811 true .nil (.node 403816669792133761710037674707268735974598931446631841646141143534200661376621490940193848055306414366783017525671116327 true .nil .nil)) .nil)) (.node 665065805719581442817968077834666382685302172393312384536858183604448520786320719361906672682170601716118100428939636202562560121290250831643509344321842983316026552542338492323387 true (.node 550296894980 true .nil (.node 1521853168799428065716793061747389538242062 true .nil .nil)) .nil)))) (.node 1757938665697412535534420142930574923299630408383423284755 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) (.node 2582681811958156091129068833294067832211323610385095558061973575989943279649486412010245474482369401265699 true (.node 550296894980 true .nil (.node 380417 true .nil .nil)) .nil)) (.node 199169 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427585244183297964398738770171245331948872118305299 false (.node 563500254498309 true .nil (.node 304295006781924720334720234336937538828089993184279744723622048847187474064148355295441325395802718753 true .nil .nil)) .nil) .nil)) .nil) .nil))) (.node 19811273050780701254843105801 false (.node 537395715 false (.node 8392194 true .nil (.node 16122381315 false (.node 371876322562498504024625263774415982655466238223348219806864414000572030518872086714669290036676683270586915 true .nil (.node 454312875540656843029085372425940249481049250246302022155937646909786228314317257242367919099076915612146177657062571559 true .nil .nil)) (.node 17595945190404 false (.node 329546772106919143672278735477898246422709978086677761375022019890524592537547807326284432836322048737826 true .nil (.node 401764158192442503630830472285818446530653850540076541173306892875513506669390998875571842802687430053823208728051238 true .nil .nil)) .nil))) (.node 304295006781924720334720234336937538828089993184279744723622048847187474064148355295441325395802718753 true .nil (.node 356220066673746655737751265605380891404006722209803243583653819760216122263165771789005331047351963105686076800549 true .nil (.node 665065805719581442817968077834666382685302172393312384536858183604448520786320719361906672682170601716118100428939636202562560121290250831643509344321842983316026552542338492323387 true (.node 550296894980 true (.node 1570809427545281134810027095642320579415759990053566677523 false (.node 537395715 false (.node 8392194 true .nil (.node 33630075917959438868538070231339196896169098971231058969283267352055164272599791667184548815016179011106 true .nil (.node 35843573390699241965188823442821181601506101820707035565706307124316059190428753731779645758688645352994 true .nil .nil))) (.node 228976697708718218353439688594552997114564772390294003601919767842802384516355387457277469 true .nil .nil)) .nil) (.node 1521853168799428065716793061747389538242062 true .nil .nil)) .nil)))) .nil)) (.node 229910748721751991464721473508224234840779019729999190739806740 true (.node 550296894980 true (.node 1608508853847290043697115544307247860147619314774989321414164 true (.node 550296894980 true (.node 5265277774896723107929176705509368685275193985401780189219732783809799504314516610072151877277325135592662679095982375233860671797203099861467657972406883208367201383055552622130598392356974878815592051759910470 true .nil .nil) .nil) .nil) .nil) .nil)) .nil)
def atlas27Trie_9 : WordTrie := (.node 7424264865219922735923716253463121733432201078017517115826508221888323029461530 false (.node 884293016176136920257567705053735086186206821437989949158581563301701144 false (.node 513 false (.node 554067035140 false (.node 1811020152308433886125428348819387033457508443198435882967810382500017733145 true (.node 550296894980 true .nil (.node 1615768538914579522950401248882716697100082482704 true .nil (.node 304641 true .nil .nil))) (.node 335160141039672733619077602977577096685533874788502363509596282387061814615080939104124504857217771089035811 true .nil (.node 403816669792133761710037674707268735974598931446631841646141143534200661376621490940193848055306414366783017525671116327 true .nil (.node 540116374634822789987535743505457967345776005495235544596543508331326747076106642525023070240804122603708798138371268852770823886839451373212491791943074355 false (.node 24707477675862661135094538288181190445864058179750743706020104725 true .nil (.node 74767000081700344934669114744615772550849889111652026365868706030160581229277258214788509261094315279930078715120753834727240910061874002470727040532297972343620770970053745880597705171130567707201 true .nil .nil)) (.node 752664509579474516175115701872040901341725874905235085964498783512733802263393288430316687037659387063506853159470008207540196534388259690663938477727259279550557497003530112596243599933 true (.node 550296894980 true (.node 1608508853806367882045467745936483478114137628944811781923348 true .nil .nil) (.node 1521853168799428065716793061747389538242062 true .nil .nil)) .nil))))) (.node 335160141039672733619077602977577096685533874788502363509596282387061814615080939104124504857217771089035811 true .nil (.node 403816669792133761710037674707268735974598931446631841646141143534200661376621490940193848055306414366783017525671116327 true .nil (.node 540116374634822789987535743505457967345776005495235544596543508331326747076106642525023070240804122603708798138371268852770823886839451373212491791943074355 false (.node 24707477675862661135094538288181190445864058179750743706020103701 true .nil (.node 25113772174166065996087929635631509171938988689945110731283 false (.node 816068708568581 true .nil (.node 3425078661280801386331092562608105100508450547600853313630921632815931333620031469268632317421753402810385788930732613009244843689311556142 true .nil .nil)) .nil)) (.node 752664509579474516175115701872040901341725874905235085964498783512733802263393288430316687037659387063506853159470008207540196534388259690663938477727259279550557497003530112596243598909 true (.node 513 false (.node 541081091 true (.node 1608508853806367882045467745936483478114137628944811781923348 true .nil .nil) (.node 249816995888644 true .nil .nil)) (.node 1521853168799428065716793061747389538242062 true .nil .nil)) .nil))))) (.node 1285898758670493190 true (.node 550296894980 true (.node 1570809427585244183297964398738770171245331948872118305299 false (.node 563500254498309 true .nil (.node 304295006781924720334720234336937538828089993184279744723622048847187474064148355295441325395802718753 true .nil .nil)) .nil) (.node 1757938665697412535534420142930574923299630408383423401491 true .nil (.node 262657 true (.node 545263107 true .nil .nil) .nil))) .nil)) (.node 1757938665697412535534420142930574923299630408383423258131 true (.node 513 false (.node 8392194 true .nil (.node 40356275941515678941551800298713264549495755698805357163591551590851213636446402316628292846179092388064570265338424871 true .nil .nil)) .nil) .nil)) .nil)
def atlas27Trie_10 : WordTrie := (.node 4620131368315126790 false (.node 360793289946340130448173414867493673488150446695516116068954131918437979145594532584117803405703841602931429681520123431 false (.node 553662979 true .nil (.node 15295639952549037078630272173830004926725286705483338974491937949295109737413351156326607676073768903350100554227074341020791957736114231177309772513105685282061104665479787687128720673400238983212078946303004544267446013611640718139644629262830907540501480789136255796935473178599528824410014998880356053701477492623805659729406574 true .nil .nil)) (.node 437448482974605041641662349119959499800718295142186072966736110324250790534720288402884544627126795188967285577603855657702261150884396 true (.node 550296894980 true (.node 1299343104488060035360295706261003 false (.node 513 false (.node 833214763836630710658516185863138298504350679882510891853672044883179309240003896714816428889386448834657073645645608911075306938872035970179041076948210726300225039084301494359108010557 true .nil (.node 972219030805250415993791327839114083523502855575912869538674835374962496264969353396275117973251413608844279933528950694050361854167698851183948414968573779994252314540973680470483207471723712064 true .nil .nil)) (.node 1656821832113856868241911612087014837823263492497187346 true (.node 513 false (.node 8392194 true .nil (.node 29649108993436652012710403747383059753096686062696441306853344897777255692897818 true .nil .nil)) (.node 1956475476454675463618791979780328458522157818787337433519860463177239 true .nil .nil)) .nil)) .nil) .nil) (.node 327644162339566943045254833035629213604693110875100645978142487799201269692189926421055249492511 false (.node 2570381077294192217535348493894479181813857728848146171628938004568626608948645492323729075501857473660481335641178675060141876999856108960304623557340369133729481271 false (.node 24707477675862661135094538288181190445864058179750743706021155349 true (.node 545263107 true .nil (.node 3376938716571933141154977993667052812215110374936919815560654542515794283205883713291830446703056799349398462517627389997637176875 true .nil .nil)) (.node 66406435978283746499312480744073437000851613298071050693854379670622354014784413188558990877296390303948866805525402580167982265765508262496016187241946936453631215367541440515149372 true .nil .nil)) (.node 1920425273387989026426563231811148533579279242612304951386537927190 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6964470163153944322639433255120712556404331768436411294812372641198615256554745626627613 true .nil (.node 14849 true (.node 1608508853847290043697115544307247860147619314774989321414164 true .nil .nil) .nil)) .nil)) (.node 2184524705603393162319158397276091303250434491111124625152284643394094073160666651 true .nil .nil)) .nil)) (.node 371243074438421829130464506674214771707567607725463324666578489458612531977890737588916632576360342472162507300 true (.node 550296894980 true (.node 1025 false (.node 3777652086212388178148645329750533137822473995386383695041521590850878609938124963819386890143753705177844401553405567330192489435949207378177930981127172460704038753848 true .nil (.node 1440430635530648134865274892330155923231513870294015077062732619759817918586217548800602122556197159180856222322303705103963187007237641953463489317017250409815492528964654675500951704411645710853282937085806676118434662138455627 true .nil .nil)) .nil) .nil) .nil)))) .nil)
def atlas27Trie_11 : WordTrie := (.node 4302832643 false (.node 1074791427 false (.node 231025132403044013333647767370477298644447926944272 false (.node 24128396167834630014740760047051943794789119316162835650411028 false (.node 513 false (.node 1440430635530648134865274892330155923231513870294015077062732619759817918586217548800602122556197159180856222322303705103963187007237641953463489317017250409815492528964654675500951704411645710853282937085806676118434662138455627 true .nil (.node 1798657416642825791056543249048048411242467785249203008167201250755697243118961585235496661131584683350100409979872982121901406389665134698735156796468616260325398755028651400024000773078140120067606288721518154316703701476255349138520030799 true .nil .nil)) (.node 1346749081219557894 true (.node 550296894980 true .nil (.node 367105 true .nil .nil)) .nil)) (.node 25113772174166065996087929635631509171938988689945147212307 false (.node 537395715 false (.node 8392194 true .nil (.node 101767567022251147391176803825382746294135080914178895029468577818444586980483358766047279499364682198249664679718334683084259692632403693786508121784970257731356781642528403730557546874881802610501524245153541447505517142705106508785230 true .nil .nil)) (.node 1328329425981896894801557269026198136367462900436016067763120680306227307267906004252490660757253101711500562555337893203534743790487271706036237157270414465555693445549293662966432689906699956113317852913675743950715692617 true .nil (.node 1609555386244983219685762096259080504610747814984897121472068534035529384221488827146384311758995224544483697221683864061705405106284790599291743260036321711392945262398359488748089403147887365017807122691793742642784909527757224951373 true .nil (.node 3326617127839031880807064879657679307103853919809631138997387901726343397092058041929984454890656507454002872160198246102384691060874428329151611975533907036009350370697997464739032867339733324319496766532711851784826089989475198892542243481446073142499637807088877626016944051185237035612348428661792860773 true .nil .nil)))) .nil)) (.node 617348317201395518185897817336602661587518060672266507637671585305974678109158101867113712985312946913353580371400291264040 true (.node 550296894980 true (.node 2584774071885015790179282852498719962375589601366504243315407666357701557875422308379688863407835803266505840955240446504 true .nil .nil) .nil) (.node 2522683121524684251369587495897742370586281809777261146851080050815862899925533668108658394227325324386685924269297640047339485605787114605254820341504003125368122006993516293824796949832367592325704985028314102649451938860072194482350809695075041921891064721920883737808263398997369865823 true .nil .nil))) (.node 105649841188868 false (.node 117698063875 true (.node 550296894980 true (.node 1854484447949367560663261188487825912685777263093447460514289154509110091863578 true (.node 550296894980 true (.node 2350838323512076705605318385018994197564860516533580461386862491572691031472836539106686178034510238488464932 true .nil .nil) (.node 1615768538914579522950401248882716697100082482704 true .nil (.node 169473 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2350838323512076705605318385018994197564860516533580461386862491572691031472836539106686178034510238488464932 true .nil .nil) .nil)) .nil) .nil))) .nil) (.node 1285898758670396934 true (.node 550296894980 true .nil (.node 1757938665697412535534420142930574923299630408383423241747 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2710332057060532670128164860443926691572510331358188467683224126264733312535685311700521629846590875562101727469093076852543018 true .nil .nil) .nil)) .nil) (.node 154113 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 132609 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1854484447949367560663261188487825912685777263093447460514289154509110091933210 true (.node 550296894980 true (.node 2350838323512076705605318385018994197564860516533580461386862491572691031472836539106686178034510238488464932 true .nil .nil) (.node 1615768538914579522950401248882716697100082482704 true .nil (.node 237057 true (.node 545263107 true .nil .nil) .nil))) .nil) .nil)) .nil) .nil))) (.node 115868162 false (.node 563500254498309 true .nil (.node 184241437354240570874485143680330389916056198503334417 true (.node 550296894980 true (.node 1362459995146527320211331106082378067469 false (.node 1243513146908874624706228222929746437212971544189103796041437349703451760895208349240861 true .nil (.node 1345623668168601622145569289 true (.node 550296894980 true .nil (.node 1451352280425479951588433324572934668 false (.node 8392194 true .nil (.node 32072139675690836977668459598014223519335729483617182422095365614173243084158736871419577752358432 true .nil (.node 34183095350947880070668067585522774173574029989311620546394995519588816372939671117379335970885152 true .nil .nil))) (.node 184833 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) .nil) (.node 1707742848570304731558736392277171353309307207235407378 true .nil .nil)) .nil)) .nil)) (.node 202229611627762606619572547899284494163334522803514897 true (.node 550296894980 true (.node 3868315175103470732873500536261737877436749803701821382352276773042370020899498549500013153472066331667641460433055582744695271150478936863121086604448207921157684853477945 true (.node 545263107 true .nil (.node 2184524705603393162319158397276091303250434491111124625152284643394094073160666651 true .nil .nil)) .nil) (.node 1346749081219476998 true (.node 550296894980 true .nil (.node 2982619687331411089456721318547262119427271000717452675763458573085817593654194424893240451526539817898163742227393063 true .nil .nil)) .nil)) .nil))) .nil)
def atlas27Trie_12 : WordTrie := (.node 4302832643 false (.node 188341002564656181837965313251395238715535374 false (.node 168220618243 false (.node 1379071059168744707591 true (.node 545263107 true .nil .nil) (.node 207361 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) (.node 165151234 false (.node 563500254498309 true .nil (.node 450089151134926191280139406384834800685710632234046961928484175013761133084348579846413487513579313365761280124453 true (.node 550296894980 true (.node 1768574188237163973488101390016621366983088516263702848909755955412625944 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809588299768155153451966085257625416320992196486112787 true (.node 550296894980 true .nil .nil) (.node 815118375997886727682807215078839589025749054726784572841066706804171042073454428886727398539811555752680536706602894605965746826205314062078635302691769975953277116743663902264891 true .nil .nil)) .nil) (.node 815118375997886727682807215078839589025749054726784572841066706804171042073454428886727398539811555752680536706602894605965746826205314062078635302691769975953277116743663902264891 true .nil .nil)) (.node 1757938665697412535534420142930574923299630408383423407635 true .nil .nil)) .nil) (.node 2874200602624381058634511738976898308375372153592056651505107698012029016634626565113172025507431276572737802341926 true .nil .nil)) .nil)) .nil)) (.node 540116374634822789987535743505457967345776005495235544596543508331326747076106642525023070240804122603708798138371268852770823886839451373212491791943074355 false (.node 24707477675862661135094538288181190445864058179750743706020104725 true (.node 545263107 true .nil .nil) (.node 24525168138834048824304618784796395675721668642524522002 false (.node 230558525955 true (.node 545263107 true .nil .nil) (.node 220673 false (.node 838060013753861 true .nil (.node 3425078661280801386331092562608105100508450547600853313630921632815931333620031469268632317421753402810385788930732613009244843689311465006 true (.node 545263107 true .nil (.node 3905500513701811351378896406911237440846745785444607264203045477433005815221163860772216699601812318724384755771830293258636659657075445858103127609183795 true .nil .nil)) .nil)) .nil)) .nil)) (.node 752664509579474516175115701872040901341725874905235085964498783512733802263393288430316687037659387063506853159470008207540196534388259690663938477727259279550557497003530112596243599933 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809547377606503505653595320875591934635162018946621971 true (.node 550296894980 true .nil .nil) (.node 272907812702724 true .nil .nil)) .nil) (.node 272907812702724 true .nil .nil)) .nil) (.node 493190410144387001491310407168378030143886981225396069233509248457203551318333190581795221713026499555362 false (.node 287549782531 true .nil (.node 316989427186877492891143 true .nil .nil)) (.node 249816995889668 true .nil .nil))))) (.node 5121 false (.node 8705 false (.node 577024252557921798 true .nil (.node 17324546 true (.node 550296894980 true .nil (.node 31233 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 17921 false (.node 577024252557921798 true .nil (.node 24673794 true (.node 550296894980 true .nil (.node 40449 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 25089 false (.node 577024252557921798 true .nil (.node 34120194 true (.node 550296894980 true .nil (.node 47617 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 34305 false (.node 577024252557921798 true .nil (.node 43564546 true (.node 550296894980 true .nil (.node 55809 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 43521 false (.node 577024252557921798 true .nil (.node 50912770 true (.node 550296894980 true .nil (.node 65025 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 50689 false (.node 577024252557921798 true .nil (.node 59310594 true (.node 550296894980 true .nil (.node 74241 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 58881 false (.node 577024252557921798 true .nil (.node 68756994 true (.node 550296894980 true .nil (.node 82433 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 68097 false (.node 577024252557921798 true .nil (.node 78202370 true (.node 550296894980 true .nil (.node 89601 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) .nil)))))))) (.node 19033948396398837214899517132298 true (.node 550296894980 true (.node 5265277774896723107929176705509368685275193985401780189219732783809799504314516610072151877277325135592662679095982375233860671797203099861467657972406883208367201383055552622130598392356974878815592051759910470 true .nil .nil) .nil) .nil)))
def atlas27Trie_13 : WordTrie := (.node 16122381315 false (.node 113440653183558857920007 false (.node 1019520434723118649777689114315972062396361079828223952382882126289462587624898449089671710 true (.node 550296894980 true (.node 1299343104488060035360295706261003 false (.node 513 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 1214191257946861543099997124987123573104698498058156499186486290708767522341462861222163887541502883873797016162367854421104718017661821098896247352213036091767831027997012675500284437245821004198395439836198695073171364238872061000590890634832 true .nil .nil)) (.node 1580068428148133152239984964732740262140450688528 false (.node 1733365570497031708781468951677393110349233500423186809363 false (.node 8392194 true .nil (.node 29169441098694236689466881319377182813933987152054000064215890933541778805502590848540 true .nil (.node 17595945190404 false (.node 213950825856293947455039387101138148473718021790237557964249580013451480600 true .nil (.node 1214191257946861543099997124987123573104698498058156499186486290708767522341462861222163887541502883873797016162367854421104718017661821098896247352213036091767831027997012675500284437245821004198395439836198695073171364238872061000590890634832 true .nil .nil)) .nil))) (.node 284161 true (.node 550296894980 true (.node 1768574188179314203894638877464168298391587934517745830485920433127296536 true .nil .nil) (.node 324097 true .nil .nil)) .nil)) .nil)) .nil) (.node 1540916956820086977911378144152371117687310 false (.node 8392194 true .nil (.node 39410425724136405216359179979212172411616948924614606605069874600440638316842189762333570027804370511089366894105126 true (.node 550296894980 true (.node 1768574188208239088691300702423923616177158835405824270220286102710783512 true .nil .nil) (.node 4930131327590988186962304964122447394506494366347007267361295885614183764172010358539892450948376981508419570729206195594196696265422874766879113398718266030466261356486500368393284157 true .nil (.node 285185 true (.node 545263107 true .nil .nil) .nil))) .nil)) (.node 194049 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2350838323512076705605318385018994197564860516533580461386862491572691031472836539106686178034510238488464932 true .nil .nil) .nil)) .nil) .nil))) (.node 1285898758670416390 true (.node 550296894980 true (.node 1570809427585244183297964398738770171245331948872118305299 false (.node 537395715 false (.node 8392194 true .nil (.node 16122381315 false (.node 371876322562498504024625263774415982655466238223348219806864414000572030518872086714669290036676683270586915 true .nil (.node 454312875540656843029085372425940249481049250246302022155937646909786228314317257242367919099076915612146177657062571559 true .nil .nil)) (.node 17595945190404 false (.node 329546772106919143672278735477898246422709978086677761375022019890524592537547807326284432836322048737826 true .nil (.node 401764158192442503630830472285818446530653850540076541173306892875513506669390998875571842802687430053823208728051238 true .nil (.node 1221315360762159885949110332599412923262537092172095292723027294452164048149641663671513099255702455584543512800377436352142570079698540074729851023480063035866102661829679660614378536161505831863688909733485599148656079806384808065179840417360 true .nil .nil))) .nil))) (.node 304295006781924720334720234336937538828089993184279744723622048847187474064148355295441325395802718753 true .nil (.node 356220066673746655737751265605380891404006722209803243583653819760216122263165771789005331047351963105686076800549 true .nil (.node 499850260825911535304187390954212427209229618651707133466755219184784939425126789633557583086192582351193696525340390146569242716268470427194595593458552371 true .nil (.node 665065805719581442817968077834666382685302172393312384536858183604448520786320719361906672682170601716118100428939636202562560121290250831643509344321842983316026552542338492323387 true (.node 513 false (.node 541081091 true (.node 1570809427545281134810027095642320579415759990053566677523 false (.node 563500254498309 true .nil (.node 228976697708718218353439688594552997114564772390294003601919767842802384516355387457277469 true .nil .nil)) .nil) (.node 6549981267537666471570162421409291048548347064192560361905079348949616764425153231928263197185284753815513941926081790176889309643422587551480609360115932991040302306680839995899123834819421422812018933826404271683606491847055985637377292915974790785902045354897876650914368401143231382290832132227256522302469798642283178939290610033315151355025596809780797694015217457791156888758355609408917977863105684429443855425514507917 true .nil .nil)) (.node 1451352280425479951588433324572934668 false (.node 8392194 true .nil (.node 32072139675690836977668459598014223519335729483617182422095365614173243084158736871419577752358432 true .nil (.node 34183095350947880070668067585522774173574029989311620546394995519588816372939671117379335970885152 true .nil .nil))) .nil)) .nil))))) .nil) (.node 1757938665697412535534420142930574923299630408383423264275 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 8222195060474613359511600652889264196493802880039001095294136909098188813456202069632590741655146760487369252 false (.node 1846490421246157346026992905259645058965636306674109201386573333 true .nil (.node 372225 true .nil .nil)) (.node 14849 true .nil .nil)) .nil)) (.node 2582681811958156091129068833294067832211323610385095558061973575989943279649486412010245474482369401216547 true (.node 550296894980 true (.node 1768574188208239088691300702423923616177158835405824270220286102710783512 true .nil .nil) (.node 3932249090891216392795137790494909035843947268723359838163986948777556531123954815694837403416919859839841852221080819165130236716126792333481609739016080948 true .nil (.node 325121 true .nil .nil))) .nil)) (.node 177665 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427585244183297964398738770171245331948872118305299 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659597412515878836393844022738863313772430626416235857481702935908915206309646896060622825259883556122915373606 true .nil (.node 39410425724176768792498014543366203209102866279622557961939737927491275600129693951310116231190428022553445212488230 true .nil .nil))) (.node 304295006781924720334720234336937538828089993184279744723622048847187474064148355295441325395802718753 true .nil (.node 356220066673746655737751265605380891404006722209803243583653819760216122263165771789005331047351963105686076800549 true .nil (.node 499850260825911535304187390954212427209229618651707133466755219184784939425126789633557583086192582351193696525340390146569242716268470427194595593458552371 true .nil .nil)))) .nil) .nil)) .nil) .nil))) (.node 138753 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851882447699249731558287059811377467919 false (.node 2307454569606411394642691822961503207397972609468554664226418579455242703136701157164263006479116277393125983062652396943410691149981061016751322677546604232934690359 true .nil (.node 1426200490780694258351045194012171 true (.node 550296894980 true (.node 2350838323512076705605318385018994197564860516533580461386862491572691031472836539106686178034510238488464932 true .nil .nil) (.node 1615768538914579522950401248882716697100082482704 true .nil (.node 287233 true (.node 545263107 true .nil .nil) .nil))) .nil)) .nil) .nil)) .nil) .nil))) (.node 202229611627762606619572547899284494163334522803532305 true (.node 550296894980 true (.node 2295740550446605297093779735525159041901233316042344299716678670183677173534085163864153130560591653153315 false (.node 10665836298189349552437091680356042853807231745491396715099161851488424687311659297069244193066211542508658513580299005709526765509380168408946701669660932363437273815646481722461677193570634934399285201463027562739397599134023857637616549358823952466769120247040637955175986929190265946883999480206606409198786668186694055444087865014037401046643 true .nil (.node 1920425273387989026426563231811148533579279242612304951386538038806 true .nil .nil)) .nil) (.node 1346749081219511814 true (.node 550296894980 true .nil (.node 317953 true .nil .nil)) (.node 225793 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 888763955945408754811486055944905995775836206118834413135014690753042776607942506291412960179867805014586238371403223145883112235059454901938339533275237185698027962221869515111651501118491741714793994072310979063747144 true .nil .nil))) (.node 17595945190404 false (.node 99046320606724 false (.node 577024252557921798 true .nil (.node 110740994 true (.node 550296894980 true .nil (.node 121345 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 296123592671318609426685888503788432808712828126017980748169970281492893245182780142209352194236145657871907 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 5265277774896723107929176705509368685275193985401780189219732783809799504314516610072151877277325135592662679095982375233860671797203099861467657972406883208367201383055552622130598392356974878815592051759910470 true .nil .nil) .nil)) .nil) .nil)) .nil))
def atlas27Trie_14 : WordTrie := (.node 17595945190404 false (.node 228125317746088452750949610070562211353628234496504701903500860546298151448 false (.node 38772837655158531156664964571722210235158082312388212191613498226800368183761649792203249140223023644333409640326188836392 true (.node 550296894980 true .nil (.node 382465 true .nil .nil)) (.node 20286743603999438084959494638090 true (.node 550296894980 true .nil (.node 183809 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 182748110903346259207874893746881033037559310 false (.node 577024252557921798 true .nil (.node 160079362 true (.node 550296894980 true .nil (.node 188929 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 1784694785474917503578106915191543593080159618198689243172436357881979100304752815615159044320407634792399591697461668272265337439463532822624961113062365573329689651436047659587867829528149129073494963264816994072935454824059895289781889020260466019313826294744254611059427038383092985640476789484603831162347111 true .nil (.node 727625987049298979136151921146301012420829789191681118710868522026817935905604060641050010473703778571873730645688516417675771223525643807686735739257998018666299958 false (.node 24707477675862661135094538288181190445864058179750743706021154325 true (.node 545263107 true .nil .nil) (.node 25716502706346051579994039946886665392065524418503831016224276 true (.node 550296894980 true .nil (.node 349697 true .nil .nil)) .nil)) (.node 457284470036556972721259973959975892095971157783727672843925755053403810506529380354225349911484502881826 false (.node 577024252557921798 true .nil (.node 276611586 true (.node 550296894980 true .nil (.node 355841 true .nil .nil)) .nil)) (.node 661423685075126545344069555465321619908866575900762235440876517618884004466833882294448914314648696889788022764407613134782670735284157300270 true (.node 550296894980 true .nil (.node 318977 true .nil .nil)) (.node 253118755146244 true (.node 550296894980 true .nil (.node 339457 true .nil .nil)) (.node 937407182995310070691803311195916830829377070652444018347519423319441641338425330665748283440841135977854845042565370237413104143420956203693371078990243924532 true .nil .nil)))))))) (.node 99046320601604 false (.node 577024252557921798 true .nil (.node 103391746 true (.node 550296894980 true .nil (.node 115201 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 108185437377500677 false (.node 577024252557921798 true .nil (.node 113888770 true (.node 550296894980 true .nil (.node 124417 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 228125317746088452750949610070562211353628234496504701903500860546298151448 false (.node 19490763157912409308057105549903371 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851882447699249731558287059811377467919 false (.node 2307454569606411394642691822961503207397972609468554664226418579455242703136701157164263006479116277393125983062652396943410691149981061016751322677546604232934690359 true .nil (.node 1426200490780694258351045194054155 true (.node 550296894980 true .nil (.node 1615768538914579522950401248882716697100082482704 true .nil (.node 336385 true .nil .nil))) .nil)) .nil) .nil)) .nil) (.node 20286743603999438084959485184522 true (.node 550296894980 true .nil (.node 165377 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 182748110903346259207874893746881033037551118 false (.node 577024252557921798 true .nil (.node 147480066 true (.node 550296894980 true .nil (.node 170497 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 192861186626207930202076480769428724444708355599 false (.node 577024252557921798 true .nil (.node 163227138 true (.node 550296894980 true .nil (.node 189953 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 1084588175422805121032836047485108844466402537090059530302067268314023685099547336676450494145442985323991909669751803081947975703357795931014043215273909093632203633677900965378809776963481712939473117083290480687998827648557546912048354031212954194 false (.node 24707477675862661135094538288181190445864058179750743706021195285 true .nil (.node 25716502706346051579994039946886665392065524418503831062403604 true .nil .nil)) (.node 540116374634822789987535743505457967345776005495235544596543508331326747076106642525023070240804122603708798138371268852770823886839451373212491791943074355 false (.node 24707477675862661135094538288181190445864058179750743706020070933 true (.node 545263107 true .nil (.node 3799046403832921813813924454589655644535277516387351679950614513667108959393803515589821791321692236774969866432160018745465430512219262383133232 true .nil .nil)) (.node 25113772174166065996087929635631509171938988689945110712851 false (.node 3425078661280801386331092562608105100508450547600853313630921632815931333620031469268632317421753402810385788930732613009244843689311440430 true (.node 513 false (.node 8392194 true .nil (.node 57598401723864198331590809306941817597785316017886785564080618169385156596184290853778314331057905328410596778471621442786927639932453187760418479118889048694853174 true .nil .nil)) (.node 3905500513701811351378896406911237440846745785444607264203045477433005815221163860772216699601812318724384755771830293258636659657075445858103127609183795 true .nil .nil)) (.node 218625 true (.node 550296894980 true (.node 3124800113360878287507912114707160884657606107768964524894901082170308641853788852949910765278457383595658293924135742819552694742606528743383600 true .nil .nil) .nil) .nil)) .nil)) .nil))))))))
def atlas27Trie_15 : WordTrie := (.node 867933550727938237120591851508697261499840045037924231577162783938518336531193853800207968925652153334556873409573460103401476792050248927674159700464098814158230431857294448351222169061027091518353509836241171600967 false (.node 1888838418507628092443236227498486800055459414322747187987491364842149451010025899665390471412586338490794285706858475368743043611031710416180275679130220261352912469560 true .nil (.node 233985 true (.node 545263107 true .nil .nil) .nil)) (.node 638198005482647782567068612691069235254563796149849476414870035560191179406665728013134972247019810637041627805070151859777119429525402420089351129329981393126816726463032 true .nil (.node 752664509579474516175115701872040901341725874905235085964498783512733802263393288430316687037659387063506853159470008207540196534388259690663938477727259279550557497003530112596243582525 true (.node 550296894980 true (.node 1608508853806367882045467745936483478114137628944811781923348 true (.node 550296894980 true (.node 1428642851882447699249731558287059811377467919 false (.node 2307454569606411394642691822961503207397972609468554664226418579455242703136701157164263006479116277393125983062652396943410691149981061016751322677546604232934690359 true .nil (.node 1426200490780694258351045194144267 true .nil .nil)) .nil) (.node 1285898758670592518 true (.node 550296894980 true .nil (.node 384513 true .nil .nil)) .nil)) .nil) (.node 215553 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1608508853806367882045467745936483478114137628944811781923348 true .nil .nil) .nil)) .nil) .nil)) (.node 727625987049298979136151921146301012420829789191681118710868522026817935905604060641050010473703778571873730645688516417675771223525643807686735739257998018666299958 false (.node 24707477675862661135094538288181190445864058179750743706021120533 true (.node 545263107 true .nil .nil) (.node 25716502706346051579994039946886665392065524418503830991013396 true (.node 550296894980 true .nil (.node 307713 true .nil .nil)) .nil)) (.node 457284470036556972721259973959975892095971157783727672843925755053403810506529380354225349911484502862370 false (.node 577024252557921798 true .nil (.node 248257026 true (.node 550296894980 true .nil (.node 310785 true .nil .nil)) .nil)) (.node 505026979987852289527101856940419102867340268774805574895113470420176436549973187155758307034139135544901155 false (.node 577024252557921798 true .nil (.node 279759362 true (.node 550296894980 true .nil (.node 356865 true .nil .nil)) .nil)) (.node 661423685075126545344069555465321619908866575900762235440876517618884004466833882294448914314648696889788022764407613134782670735284157268526 true (.node 550296894980 true .nil (.node 276993 true (.node 545263107 true .nil .nil) .nil)) (.node 249816995847684 true (.node 545263107 true .nil .nil) (.node 253118755104260 true (.node 550296894980 true (.node 3124800113360878287507912114707160884657606107768964524894901082170308641853788852949910765278457383595658293924135742819552694742606528743383600 true .nil .nil) (.node 296449 true .nil .nil)) (.node 937407182995310070691803311195916830829377070652444018347519423319441641338425330665748283440841135977854845042565370237413104143420956203693371078990243882548 true (.node 550296894980 true .nil (.node 361985 true .nil .nil)) (.node 3960829349461744065157178626261506072847781688233387327469462437183953420719759740750355125377790475376385171124378615361096355889411503287320594110166524135828993314600013781607892193641458943412221081577200962224413793935314159527935739224552128773441536774390872158185808606009256075569522407557205426446501434125190005355 true .nil .nil)))))))))))
def atlas27Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas27Trie_0
  | ⟨1, _⟩ => atlas27Trie_1
  | ⟨2, _⟩ => atlas27Trie_2
  | ⟨3, _⟩ => atlas27Trie_3
  | ⟨4, _⟩ => atlas27Trie_4
  | ⟨5, _⟩ => atlas27Trie_5
  | ⟨6, _⟩ => atlas27Trie_6
  | ⟨7, _⟩ => atlas27Trie_7
  | ⟨8, _⟩ => atlas27Trie_8
  | ⟨9, _⟩ => atlas27Trie_9
  | ⟨10, _⟩ => atlas27Trie_10
  | ⟨11, _⟩ => atlas27Trie_11
  | ⟨12, _⟩ => atlas27Trie_12
  | ⟨13, _⟩ => atlas27Trie_13
  | ⟨14, _⟩ => atlas27Trie_14
  | ⟨15, _⟩ => atlas27Trie_15
  | ⟨_ + 16, h⟩ => by omega
def W_Atlas27 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas27Trie c) ∧ w = decWord ns
def B_Atlas27 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas27Trie c) ∧ w = invWord (decWord ns)
theorem Atlas27_inv_iff (w : Word) : B_Atlas27 w ↔ W_Atlas27 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas27Trie_0_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_0 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_1_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_1 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_2_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_2 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_3_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_3 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_4_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_4 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_5_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_5 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_6_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_6 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_7_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_7 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_8_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_8 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_9_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_9 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_10_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_10 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_11_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_11 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_12_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_12 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_13_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_13 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_14_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_14 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_15_ok : checkTrie27 m4_15 atlas27EntryNat atlas27Trie_15 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas27Trie_all_ok : ∀ c : Fin 16, checkTrie27 m4_15 atlas27EntryNat (atlas27Trie c) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas27Trie_0_ok
    | 1, _ => exact atlas27Trie_1_ok
    | 2, _ => exact atlas27Trie_2_ok
    | 3, _ => exact atlas27Trie_3_ok
    | 4, _ => exact atlas27Trie_4_ok
    | 5, _ => exact atlas27Trie_5_ok
    | 6, _ => exact atlas27Trie_6_ok
    | 7, _ => exact atlas27Trie_7_ok
    | 8, _ => exact atlas27Trie_8_ok
    | 9, _ => exact atlas27Trie_9_ok
    | 10, _ => exact atlas27Trie_10_ok
    | 11, _ => exact atlas27Trie_11_ok
    | 12, _ => exact atlas27Trie_12_ok
    | 13, _ => exact atlas27Trie_13_ok
    | 14, _ => exact atlas27Trie_14_ok
    | 15, _ => exact atlas27Trie_15_ok
    | _ + 16, h => omega

private theorem h7_W_in_Atlas27 : ∀ i : Fin 7, W_Atlas27 (atlas27H7U i ++ atlas27H7V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.here _ _ _), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  | ⟨_ + 7, h⟩ => by omega

private theorem h7_B_in_Atlas27 : ∀ i j : Fin 7, Atlas27H7Edge i j → B_Atlas27 (atlas27H7U i ++ atlas27H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  · exact ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  · exact ⟨⟨12, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  · exact ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  · exact ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨12, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
end

/-- `[机证]` 27TH ATLAS FAMILY CROWN JEWEL (`Asym_L9R4_zc4e1_zc8e6(2259)`, `74`c / `91` AST, `1,582` UNFILTERED WORDS):
    FIRST `e6`-CONTAINING DORMANT-`e6` SIDE-A SHARP ONSET: over EVERY `[OrderedFieldK K]`,
    `(W_Atlas27, B_Atlas27)` is `P_d`-sound and satisfies EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`! -/
theorem theorem_Atlas27_AsymL9R4Zc4E1Zc8E6_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymL9R4Zc4E1Zc8E6.isClosed 0 = true ∧
    utAsymL9R4Zc4E1Zc8E6.astSize = 91 ∧
    (∀ w, B_Atlas27 w ↔ W_Atlas27 (invWord w)) ∧
    (∀ w, W_Atlas27 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas27 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas27 B_Atlas27) ∧
    SignedPromiseCertifies (atlas27Rep3 K) W_Atlas27 B_Atlas27 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas27 B_Atlas27) ∧
    NonNegPromiseCertifies (nfaToNonNeg K atlas27NFA4) W_Atlas27 B_Atlas27 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas27 B_Atlas27) ∧
    NFAPromiseCertifies atlas27NFA4 W_Atlas27 B_Atlas27 := by
  have hlb := theorem_Atlas27H7_universal_lower_bounds K W_Atlas27 B_Atlas27 atlas27H7U atlas27H7V h7_W_in_Atlas27 h7_B_in_Atlas27
  have hnfa : NFAPromiseCertifies atlas27NFA4 W_Atlas27 B_Atlas27 := by
    constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie27_sound m4_15 atlas27EntryNat rfl rfl atlas27EntryNat_inv_sound (atlas27Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 (fun k => (atlas27EntryNat k).nfaOp) ns hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie27_sound m4_15 atlas27EntryNat rfl rfl atlas27EntryNat_inv_sound (atlas27Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 (fun k => (atlas27EntryNat k).nfaOp) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utAsymL9R4Zc4E1Zc8E6_isClosed, utAsymL9R4Zc4E1Zc8E6_astSize, Atlas27_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K atlas27NFA4 W_Atlas27 B_Atlas27 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrie27_sound m4_15 atlas27EntryNat rfl rfl atlas27EntryNat_inv_sound (atlas27Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrie27_sound m4_15 atlas27EntryNat rfl rfl atlas27EntryNat_inv_sound (atlas27Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie27_sound m4_15 atlas27EntryNat rfl rfl atlas27EntryNat_inv_sound (atlas27Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas27Rep3 atlas27MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (atlas27EntryNat k).matOp.toMat3Op) ns hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie27_sound m4_15 atlas27EntryNat rfl rfl atlas27EntryNat_inv_sound (atlas27Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas27Rep3 atlas27MatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (atlas27EntryNat k).matOp.toMat3Op) (invWordNat ns) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

end Track67E2Atlas27SideA
