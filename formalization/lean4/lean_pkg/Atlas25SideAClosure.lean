/-!
# Sprint 66E Pillar 2A (25th Atlas Family — First `e5`-Containing Dormant-`e5` Side-A Onset!):
# `Asym_L8R4_zc4e1_zc7e5(2237)` (`72`c / `86` AST, `1,574` Unfiltered Words)
# Exact Side-A Closure `r_K = 3 < 4 = r_+ = r_NFA` Over Every `[OrderedFieldK K]` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard Lean foundations.
* **HISTORIC FIRST `e5`-CONTAINING DORMANT-`e5` SIDE-A SHARP ONSET**:
  `utAsymL8R4Zc4E1Zc7E5 = ((L_8 x)(R_4 y))[x := zc4_e1, y := zc7_e5]` (`72`c / `86` AST,
  zero Church numerals!) places `zc7_e5` (`m = 5`) in the dormant `R_4` slot while `L_8(zc4_e1)` drives
  the sharp `K_4`-free `chi = 4` onset at step `2,237` (`787` pos + `787` neg = `1,574` unfiltered words)!
* Exact `M_3(Z)` WFA3 (`188` custom matrices, `247` killer letters, `max_abs = 637,488,744,241,431,002,087`)
  with order-4 finite-group generator `M[-1]^4 = I_3, M[-1]^2 != I_3`,
  `7v / 12e` `H_7` conflict core (`tri = [0, 2, 3]`), and exact 4-state NFA (`init = 1`, `acc = 15`).
-/

namespace Track66EAtlas25SideA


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



-- ============================================================================

-- ============================================================================
-- FAST ZERO-MUL `FastMat3Op` (TOP-18 ATLAS #23 MATRICES = 85.0% ZERO-MUL!)
--   + O(1) `T1024 PairEntry` LOOKUP + `invKill` SHORT-CIRCUIT
-- ============================================================================

inductive FastMat3Op where
  | id | zero | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12 | s13 | s14 | s15 | s16 | s17 | s18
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
-- SECTION 6: 25TH ATLAS FAMILY `Asym_L8R4_zc4e1_zc7e5(2237)` (`72`c / `86` AST, `1,574` WORDS)
--   FIRST `e5`-CONTAINING DORMANT-`e5` SIDE-A SHARP ONSET (`r_K = 3 < 4 = r_+ = r_NFA`)
-- ============================================================================

def utZc4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))
def utZc7E5Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 6)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.app (.var 7) (.var 0)))))))) (.app (.var 1) (.var 0))))))))))))
def utLeftChain8 (idx : Nat) : UTerm := .app (.app (.app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)
def utRightChain4 (idx : Nat) : UTerm := .app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx)))

/-- `72`-cell / `86`-AST zero-Church closed UTLC term `utAsymL8R4Zc4E1Zc7E5` (dormant-`e5` Side-A onset). -/
def utAsymL8R4Zc4E1Zc7E5 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain8 1) (utRightChain4 0))) utZc7E5Body)) utZc4E1Body

theorem utAsymL8R4Zc4E1Zc7E5_isClosed : utAsymL8R4Zc4E1Zc7E5.isClosed 0 = true := rfl
theorem utAsymL8R4Zc4E1Zc7E5_astSize : utAsymL8R4Zc4E1Zc7E5.astSize = 86 := rfl

/-- 7-vertex, 12-edge `H_7` conflict graph inside `Asym_L8R4_zc4e1_zc7e5(2237)` (`chi = 4`, directed `K_3` on `(0, 2, 3)`). -/
def Atlas25H7Edge (i j : Fin 7) : Prop :=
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

theorem atlas25H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, Atlas25H7Edge i j → c i ≠ c j) : False := by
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

theorem theorem_Atlas25H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, Atlas25H7Edge i j → B (u i ++ v j)) :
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
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v Atlas25H7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact atlas25H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def atlas25H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 73, .neg 66, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 79, .neg 66, .neg 74, .pos 1, .pos 66, .neg 73, .neg 84, .pos 1, .pos 73, .neg 66, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 80, .pos 74, .pos 66, .neg 97, .neg 105, .pos 1, .pos 97, .neg 66, .neg 74, .neg 80, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 66, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 66, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 91, .neg 66, .neg 74, .neg 80, .pos 1, .pos 74, .pos 66, .neg 79, .neg 98, .pos 1, .pos 79, .neg 66, .neg 74, .pos 1, .pos 66, .neg 73, .neg 84, .neg 111, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 73, .neg 66, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 217, .pos 202, .neg 203, .neg 238, .neg 1]
  | ⟨6, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 79, .neg 66, .neg 74, .pos 1, .pos 66, .neg 73, .neg 84, .pos 1, .pos 73, .neg 66, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 86, .pos 80, .pos 74, .pos 66, .neg 100, .neg 108, .neg 127, .neg 135, .pos 1, .pos 127, .pos 108, .pos 100, .neg 66, .neg 74, .neg 80, .neg 86, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 66, .neg 73, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨_ + 7, h⟩ => by omega
def atlas25H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 80, .pos 74, .pos 66, .neg 97, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨2, _⟩ => [.pos 8, .neg 4]
  | ⟨3, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 111, .pos 84, .pos 73, .neg 66, .neg 1, .pos 74, .pos 66, .neg 79, .neg 1, .pos 98, .pos 79, .neg 66, .neg 74, .neg 1, .pos 80, .pos 74, .pos 66, .neg 91, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨4, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 80, .pos 74, .pos 66, .neg 97, .neg 1, .pos 105, .pos 97, .neg 66, .neg 74, .neg 80, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 66, .neg 73, .neg 1, .pos 84, .pos 73, .neg 66, .neg 1, .pos 74, .pos 66, .neg 79, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨5, _⟩ => [.pos 8, .neg 4]
  | ⟨6, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 203, .pos 84, .pos 73, .neg 66, .neg 1, .pos 74, .pos 66, .neg 79, .neg 1, .pos 98, .pos 79, .neg 66, .neg 74, .neg 1, .pos 80, .pos 74, .pos 66, .neg 91, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 119, .pos 107, .pos 91, .neg 66, .neg 74, .neg 80, .neg 1, .pos 86, .pos 80, .pos 74, .pos 66, .neg 100, .neg 1, .pos 108, .pos 100, .neg 101, .neg 113, .pos 1, .pos 101, .neg 66, .neg 74, .neg 80, .neg 86, .neg 1, .pos 15, .neg 16, .pos 1, .pos 86, .pos 80, .pos 74, .pos 66, .neg 100, .neg 108, .neg 128, .neg 167, .neg 1, .pos 8, .neg 4]
  | ⟨_ + 7, h⟩ => by omega

structure PairEntry where
  matOp : FastMat3Op
  nfaOp : Nfa4Op
  invKill : Bool

private def a25_d8 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩
private def a25_d64 : T64 PairEntry := T64.mk a25_d8 a25_d8 a25_d8 a25_d8 a25_d8 a25_d8 a25_d8 a25_d8
private def a25_8_0_0_0 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.s2, .id, false⟩ ⟨.s1, .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)), .id, false⟩ ⟨.id, .full, false⟩ ⟨.s17, .full, false⟩ ⟨.s15, .id, false⟩
private def a25_8_0_0_1 : T8 PairEntry := T8.mk ⟨.s9, .id, false⟩ ⟨.id, .full, false⟩ ⟨.s11, .full, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)), (.mat m4_9 m4_2 m4_4 m4_8), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_2 m4_4 m4_0), false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), .id, false⟩
private def a25_8_0_0_2 : T8 PairEntry := T8.mk ⟨.s12, (.mat m4_0 m4_2 m4_4 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s7, .full, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 1)), .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 1) (Int.ofNat 0)), .id, false⟩ ⟨.s11, .full, true⟩
private def a25_8_0_0_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, false⟩ ⟨.s7, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.s13, .id, false⟩
private def a25_8_0_0_4 : T8 PairEntry := T8.mk ⟨.s16, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s7, .full, true⟩
private def a25_8_0_0_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, false⟩ ⟨.s18, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_0_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_0_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s7, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_64_0_0 : T64 PairEntry := T64.mk a25_8_0_0_0 a25_8_0_0_1 a25_8_0_0_2 a25_8_0_0_3 a25_8_0_0_4 a25_8_0_0_5 a25_8_0_0_6 a25_8_0_0_7
private def a25_8_0_1_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 1) (Int.negSucc 2) (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 9) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 2)), (.mat m4_1 m4_2 m4_12 m4_2), false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 3) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0)), .id, false⟩ ⟨.id, .full, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_1_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s7, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_1_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.negSucc 2) (Int.negSucc 1) (Int.ofNat 3) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_4 m4_10), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_64_0_1 : T64 PairEntry := T64.mk a25_8_0_0_6 a25_8_0_1_1 a25_8_0_0_6 a25_8_0_0_6 a25_8_0_0_6 a25_8_0_0_6 a25_8_0_1_6 a25_8_0_1_7
private def a25_8_0_2_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s5, .id, false⟩ ⟨.s4, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_2_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_2_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)), (.mat m4_14 m4_7 m4_2 m4_1), false⟩ ⟨(.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)), (.mat m4_1 m4_1 m4_6 m4_8), false⟩ ⟨.s3, .id, false⟩ ⟨.s7, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩
private def a25_8_0_2_3 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.s6, .id, false⟩ ⟨.s6, .id, false⟩
private def a25_8_0_2_4 : T8 PairEntry := T8.mk ⟨.s8, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s17, (.mat m4_8 m4_0 m4_2 m4_3), false⟩
private def a25_8_0_2_5 : T8 PairEntry := T8.mk ⟨.s17, (.mat m4_0 m4_0 m4_14 m4_4), false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s3, .id, false⟩ ⟨.s10, .id, false⟩ ⟨.id, .full, false⟩ ⟨.id, (.mat m4_1 m4_2 m4_4 m4_0), false⟩ ⟨.id, .full, true⟩
private def a25_8_0_2_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s18, .id, false⟩ ⟨(.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)), .id, false⟩ ⟨.s11, .full, true⟩
private def a25_8_0_2_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s7, .full, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_64_0_2 : T64 PairEntry := T64.mk a25_8_0_2_0 a25_8_0_2_1 a25_8_0_2_2 a25_8_0_2_3 a25_8_0_2_4 a25_8_0_2_5 a25_8_0_2_6 a25_8_0_2_7
private def a25_8_0_3_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)), (.mat m4_3 m4_2 m4_4 m4_10), false⟩ ⟨(.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_2 m4_4 m4_1), false⟩ ⟨(.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_6 m4_15 m4_1 m4_8), false⟩ ⟨.s6, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s9, .id, false⟩
private def a25_8_0_3_1 : T8 PairEntry := T8.mk ⟨.s11, .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_2 m4_1 m4_5 m4_5), false⟩ ⟨(.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)), .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_3_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)), (.mat m4_5 m4_0 m4_2 m4_2), false⟩ ⟨(.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_8 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)), .id, false⟩ ⟨.s17, .id, false⟩ ⟨.s14, .id, false⟩
private def a25_8_0_3_3 : T8 PairEntry := T8.mk ⟨.s10, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)), .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_0 m4_2 m4_4 m4_8), false⟩ ⟨(.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)), .id, false⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)), .id, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_3_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s12, .id, false⟩ ⟨.s12, .id, false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_2 m4_6 m4_12 m4_11), false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_0 m4_1 m4_4), false⟩ ⟨(.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)), .id, false⟩
private def a25_8_0_3_5 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)), (.mat m4_3 m4_2 m4_4 m4_8), false⟩ ⟨.id, .id, false⟩ ⟨(.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)), .id, false⟩ ⟨(.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_0 m4_4), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.s3, (.mat m4_2 m4_0 m4_2 m4_1), false⟩ ⟨.id, .full, true⟩
private def a25_8_0_3_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)), .id, false⟩ ⟨.s8, .id, false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)), .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_3_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s12, .id, false⟩ ⟨.s12, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)), .id, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_0 m4_10 m4_4 m4_0), false⟩ ⟨.s4, (.mat m4_5 m4_12 m4_12 m4_15), false⟩
private def a25_64_0_3 : T64 PairEntry := T64.mk a25_8_0_3_0 a25_8_0_3_1 a25_8_0_3_2 a25_8_0_3_3 a25_8_0_3_4 a25_8_0_3_5 a25_8_0_3_6 a25_8_0_3_7
private def a25_8_0_4_0 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_2 m4_0 m4_4 m4_1), false⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_11 m4_1 m4_8 m4_0), false⟩ ⟨(.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_3 m4_4 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_4_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s4, .id, false⟩ ⟨.s11, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)), (.mat m4_13 m4_2 m4_6 m4_2), false⟩ ⟨(.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_6 m4_14), false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_2 m4_0), false⟩
private def a25_8_0_4_2 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_10 m4_4 m4_0), false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_3 m4_2 m4_4 m4_9), false⟩ ⟨.s10, (.mat m4_1 m4_2 m4_4 m4_0), false⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_1 m4_8 m4_8), false⟩ ⟨(.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)), (.mat m4_1 m4_3 m4_4 m4_8), false⟩ ⟨(.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)), (.mat m4_14 m4_8 m4_5 m4_2), false⟩ ⟨(.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)), (.mat m4_1 m4_2 m4_4 m4_12), false⟩ ⟨.id, .full, true⟩
private def a25_8_0_4_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s11, .id, false⟩
private def a25_8_0_4_4 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨(.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)), .id, false⟩ ⟨(.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.s18, .id, false⟩ ⟨.s14, (.mat m4_3 m4_2 m4_4 m4_8), false⟩
private def a25_8_0_4_5 : T8 PairEntry := T8.mk ⟨.s4, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_2 m4_0), false⟩ ⟨(.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_3 m4_0 m4_12 m4_8), false⟩ ⟨(.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)), (.mat m4_1 m4_10 m4_0 m4_1), false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_1 m4_2 m4_2 m4_0), false⟩
private def a25_8_0_4_6 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_0 m4_2 m4_4 m4_8), false⟩ ⟨.s8, .id, false⟩ ⟨.s9, (.mat m4_5 m4_3 m4_5 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_4_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)), (.mat m4_1 m4_1 m4_0 m4_8), false⟩ ⟨(.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, false⟩ ⟨.id, .full, true⟩
private def a25_64_0_4 : T64 PairEntry := T64.mk a25_8_0_4_0 a25_8_0_4_1 a25_8_0_4_2 a25_8_0_4_3 a25_8_0_4_4 a25_8_0_4_5 a25_8_0_4_6 a25_8_0_4_7
private def a25_8_0_5_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)), .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨(.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)), .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_5_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)), (.mat m4_1 m4_2 m4_12 m4_8), false⟩ ⟨(.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_0 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s17, (.mat m4_1 m4_6 m4_2 m4_4), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), .id, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_5_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_3 m4_2 m4_4 m4_8), false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)), (.mat m4_5 m4_2 m4_4 m4_8), false⟩
private def a25_8_0_5_3 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_6 m4_12), false⟩ ⟨(.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_10 m4_4 m4_8), false⟩ ⟨(.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)), (.mat m4_0 m4_0 m4_4 m4_12), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_5_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s6, (.mat m4_1 m4_0 m4_4 m4_0), false⟩ ⟨.s3, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)), (.mat m4_3 m4_2 m4_4 m4_8), false⟩ ⟨(.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)), (.mat m4_0 m4_2 m4_4 m4_8), false⟩ ⟨.id, .full, true⟩
private def a25_8_0_5_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)), (.mat m4_1 m4_0 m4_8 m4_1), false⟩ ⟨(.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), false⟩ ⟨(.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)), (.mat m4_1 m4_2 m4_6 m4_8), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_5_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)), (.mat m4_1 m4_10 m4_4 m4_8), false⟩ ⟨(.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_1 m4_10 m4_4 m4_8), false⟩ ⟨(.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_10 m4_4 m4_8), false⟩ ⟨(.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_1 m4_0 m4_4 m4_8), false⟩ ⟨.s7, (.mat m4_1 m4_10 m4_4 m4_8), false⟩
private def a25_64_0_5 : T64 PairEntry := T64.mk a25_8_0_5_0 a25_8_0_5_1 a25_8_0_5_2 a25_8_0_5_3 a25_8_0_5_4 a25_8_0_0_6 a25_8_0_5_6 a25_8_0_5_7
private def a25_8_0_6_0 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_9 m4_2 m4_4 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_6_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)), (.mat m4_1 m4_3 m4_4 m4_8), false⟩ ⟨(.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_14 m4_4), false⟩ ⟨.s14, (.mat m4_9 m4_2 m4_0 m4_0), false⟩ ⟨(.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)), (.mat m4_0 m4_9 m4_2 m4_6), false⟩ ⟨.s7, (.mat m4_3 m4_2 m4_4 m4_8), false⟩
private def a25_8_0_6_3 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)), (.mat m4_0 m4_2 m4_4 m4_8), false⟩ ⟨.s17, .id, false⟩ ⟨(.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)), .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_6 m4_1 m4_12 m4_8), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_0 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_6_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)), .id, false⟩
private def a25_8_0_6_5 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)), .id, false⟩ ⟨(.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)), (.mat m4_13 m4_2 m4_4 m4_15), false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)), (.mat m4_0 m4_0 m4_4 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_6_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_6 m4_8), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_7 m4_2 m4_4 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩
private def a25_8_0_6_7 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_5 m4_2 m4_4 m4_8), false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)), (.mat m4_5 m4_2 m4_6 m4_10), false⟩ ⟨(.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_10), false⟩ ⟨.id, .full, true⟩
private def a25_64_0_6 : T64 PairEntry := T64.mk a25_8_0_6_0 a25_8_0_0_6 a25_8_0_6_2 a25_8_0_6_3 a25_8_0_6_4 a25_8_0_6_5 a25_8_0_6_6 a25_8_0_6_7
private def a25_8_0_7_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)), (.mat m4_1 m4_0 m4_4 m4_8), false⟩ ⟨(.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)), .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_7_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_1 m4_1 m4_0 m4_8), false⟩ ⟨(.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)), (.mat m4_0 m4_2 m4_4 m4_0), false⟩ ⟨.id, .full, true⟩
private def a25_8_0_7_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s18, (.mat m4_1 m4_0 m4_2 m4_8), false⟩ ⟨(.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)), .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_7_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)), (.mat m4_5 m4_4 m4_4 m4_12), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_1 m4_2 m4_4 m4_10), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_5 m4_2 m4_6 m4_4), false⟩
private def a25_8_0_7_4 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_10 m4_4 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_7_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_12 m4_8), false⟩
private def a25_8_0_7_6 : T8 PairEntry := T8.mk ⟨.s9, .id, false⟩ ⟨(.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_4 m4_8), false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_0_7_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.id, .full, true⟩
private def a25_64_0_7 : T64 PairEntry := T64.mk a25_8_0_7_0 a25_8_0_7_1 a25_8_0_7_2 a25_8_0_7_3 a25_8_0_7_4 a25_8_0_7_5 a25_8_0_7_6 a25_8_0_7_7
private def a25_512_0 : T512 PairEntry := T512.mk a25_64_0_0 a25_64_0_1 a25_64_0_2 a25_64_0_3 a25_64_0_4 a25_64_0_5 a25_64_0_6 a25_64_0_7
private def a25_8_1_0_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_1_0_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)), (.mat m4_1 m4_1 m4_0 m4_8), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_0 m4_2 m4_4 m4_0), false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩
private def a25_8_1_0_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)), (.mat m4_1 m4_2 m4_2 m4_8), false⟩ ⟨.s10, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_64_1_0 : T64 PairEntry := T64.mk a25_8_1_0_0 a25_8_1_0_1 a25_8_1_0_2 a25_8_0_0_6 a25_8_0_0_6 a25_8_0_0_6 a25_8_0_0_6 a25_8_0_0_6
private def a25_8_1_1_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_1 m4_0 m4_4 m4_8), false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_1_1_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩
private def a25_64_1_1 : T64 PairEntry := T64.mk a25_8_0_0_6 a25_8_1_1_1 a25_8_1_1_2 a25_8_0_7_7 a25_8_0_0_6 a25_8_0_0_6 a25_8_0_0_6 a25_8_0_0_6
private def a25_8_1_2_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩
private def a25_8_1_2_1 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_1_2_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩
private def a25_8_1_2_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩
private def a25_8_1_2_5 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩
private def a25_8_1_2_6 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_64_1_2 : T64 PairEntry := T64.mk a25_8_1_2_0 a25_8_1_2_1 a25_8_0_0_6 a25_8_1_2_3 a25_8_1_2_4 a25_8_1_2_5 a25_8_1_2_6 a25_8_0_0_6
private def a25_8_1_3_1 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a25_8_1_3_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩
private def a25_64_1_3 : T64 PairEntry := T64.mk a25_8_1_2_4 a25_8_1_3_1 a25_8_1_3_2 a25_8_1_3_2 a25_8_1_2_0 a25_d8 a25_d8 a25_d8
private def a25_512_1 : T512 PairEntry := T512.mk a25_64_1_0 a25_64_1_1 a25_64_1_2 a25_64_1_3 a25_d64 a25_d64 a25_d64 a25_d64
private def atlas25EntryTbl : T1024 PairEntry := T1024.mk a25_512_0 a25_512_1
def atlas25EntryNat (k : Nat) : PairEntry :=
  match k with
  | 0 => ⟨.id, .id, false⟩
  | 1 => ⟨.s2, .id, false⟩
  | 2 => ⟨.s1, .id, false⟩
  | _ => getT1024 atlas25EntryTbl ⟨.id, .id, false⟩ k
def atlas25MatOp (l : SignedLetter) : Mat3Op := (atlas25EntryNat (encLetter l)).matOp.toMat3Op
def atlas25Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K atlas25MatOp
def atlas25NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_15 (fun l => (atlas25EntryNat (encLetter l)).nfaOp)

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

/-- `[机证]` Exact order-4 finite-group certification of `M[-1]` in Atlas #25 (`M[-1]^4 = I_3` and `M[-1]^2 ≠ I_3`). -/
theorem theorem_Atlas25_Mneg1_order4 :
    let M := mat3OpInt (atlas25MatOp (.neg 1))
    let M2 := mulMat3Int M M
    let M4 := mulMat3Int M2 M2
    (∀ i j : Fin 3, M4 i j = idMat3Int i j) ∧ M2 0 0 ≠ idMat3Int 0 0 := by
  refine ⟨?_, by decide⟩
  intro ⟨i, hi⟩ ⟨j, hj⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> rfl

def checkInvKillEntry (fE : Nat → PairEntry) (k : Nat) : Bool :=
  if (fE k).invKill then (fE (invNat k)).matOp.isZero && (fE (invNat k)).nfaOp.isZeroOp else true

def checkInvKillPow2 (fE : Nat → PairEntry) : Nat → Nat → Bool
  | 0, lo => checkInvKillEntry fE lo
  | d + 1, lo => checkInvKillPow2 fE d lo && checkInvKillPow2 fE d (lo + 2 ^ d)

theorem checkInvKillPow2_sound (fE : Nat → PairEntry) :
    ∀ (d lo : Nat), checkInvKillPow2 fE d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → checkInvKillEntry fE k = true
  | 0, lo, h, k, h1, h2 => by
      have heq : k = lo := by omega
      subst heq; exact h
  | d + 1, lo, h, k, h1, h2 => by
      simp only [checkInvKillPow2, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        change 2 ^ d * 2 = 2 ^ d + 2 ^ d; omega
      by_cases hlt : k < lo + 2 ^ d
      · exact checkInvKillPow2_sound fE d lo h.1 k h1 hlt
      · exact checkInvKillPow2_sound fE d (lo + 2 ^ d) h.2 k (by omega) (by omega)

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

theorem atlas25EntryNat_invKill_sound : ∀ k : Nat, (atlas25EntryNat k).invKill = true →
    (atlas25EntryNat (invNat k)).matOp.toMat3Op = .zero ∧ (atlas25EntryNat (invNat k)).nfaOp = .zero := by
  have hlo : checkInvKillPow2 atlas25EntryNat 10 0 = true := Eq.refl true
  intro k hk
  by_cases hlt : k < 1024
  · have hc := checkInvKillPow2_sound atlas25EntryNat 10 0 hlo k (Nat.zero_le k) (by omega)
    unfold checkInvKillEntry at hc
    rw [hk] at hc; simp only [ite_true, Bool.and_eq_true] at hc
    exact ⟨FastMat3Op.toMat3Op_eq_zero hc.1, Nfa4Op.eq_zero_of_isZeroOp hc.2⟩
  · have hge : 1024 ≤ k := by omega
    have heq : atlas25EntryNat k = getT1024 atlas25EntryTbl ⟨.id, .id, false⟩ k := by
      cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
    rw [heq, getT1024_ge atlas25EntryTbl ⟨.id, .id, false⟩ hge] at hk
    cases hk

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

def jointFwdKilled (fE : Nat → PairEntry) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → Bool → List Nat →
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × Bool × List Nat)
  | [], ok, stk, mst, m4, rk, inv => (ok, stk, mst, m4, rk, inv)
  | k :: rest, ok, stk, mst, m4, rk, inv =>
      let ok' := okStep64 k ok
      let stk' := fastStep64 k stk
      match fE k with
      | ⟨opM, opN, ikill⟩ =>
          let mst' := stepFastMat3 opM mst
          let m4' := stepMask4 opN m4
          match rk with
          | true => jointFwdKilled fE rest ok' stk' mst' m4' true []
          | false =>
              match ikill with
              | true => jointFwdKilled fE rest ok' stk' mst' m4' true []
              | false =>
                  withStrictNat (invNatFast64 k) fun ik =>
                    jointFwdKilled fE rest ok' stk' mst' m4' false (ik :: inv)

def jointRevFastE (fE : Nat → PairEntry) :
    List Nat → Option (Int × Int × Int) → Mask4 → (Option (Int × Int × Int) × Mask4)
  | [], mst, m4 => (mst, m4)
  | k :: rest, none, m4 =>
      if m4.isZero then (none, m4_0)
      else jointRevFastE fE rest none (stepMask4 (fE k).nfaOp m4)
  | k :: rest, some v, m4 =>
      match fE k with
      | ⟨opM, opN, _⟩ =>
          let mst' := stepFastMat3 opM (some v)
          let m4' := if m4.isZero then m4_0 else stepMask4 opN m4
          jointRevFastE fE rest mst' m4'

def checkJointKilled (acc : Mask4) (fE : Nat → PairEntry) (v : Nat) : Bool :=
  match jointFwdKilled fE (unpack55Word v) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] with
  | (ok, stk, mst, m4, rk, inv) =>
      if ok then
        match stackCmp3 [0] stk with
        | .neg =>
            if intNeZero (optMatVal mst) then
              if acc.hit m4 then
                if rk then true
                else
                  match jointRevFastE fE inv (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 with
                  | (mstI, m4I) => intEqZero (optMatVal mstI) && !(acc.hit m4I)
              else false
            else false
        | _ => false
      else false

private theorem evalMat3Step_of_fast (fM : Nat → Mat3Op) (opM : FastMat3Op) (k : Nat) (rest : List Nat)
    (hfk : fM k = opM.toMat3Op) (mst : Option (Int × Int × Int)) :
    (match stepFastMat3 opM mst with | none => Int.ofNat 0 | some (v0, v1, v2) => evalMat3AuxNat fM v0 v1 v2 rest) =
    (match mst with | none => Int.ofNat 0 | some (v0, v1, v2) => evalMat3AuxNat fM v0 v1 v2 (k :: rest)) := by
  rw [stepFastMat3_eq]
  cases mst with
  | none => rfl
  | some v =>
    rcases v with ⟨v0, v1, v2⟩
    cases hmk : opM.toMat3Op <;> simp only [stepMat3Opt, evalMat3AuxNat, hfk, hmk, withStrictInt_eq]

theorem jointFwdKilled_spec (fE : Nat → PairEntry) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int)) (m4 : Mask4) (rk : Bool) (inv : List Nat),
      let r := jointFwdKilled fE ns ok stk mst m4 rk inv
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      optMatVal r.2.2.1 = (match mst with | none => Int.ofNat 0 | some (v0, v1, v2) => evalMat3AuxNat (fun k => (fE k).matOp.toMat3Op) v0 v1 v2 ns) ∧
      r.2.2.2.1 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4 ns ∧
      (r.2.2.2.2.1 = true → rk = true ∨ ∃ k ∈ ns, (fE k).invKill = true) ∧
      (r.2.2.2.2.1 = false → rk = false ∧ r.2.2.2.2.2 = (ns.reverse).map invNat ++ inv)
  | [], ok, stk, mst, m4, rk, inv => by
      cases mst with
      | none => simp [jointFwdKilled, optMatVal, decWord, evalWord, evalNfa4AuxNat]
      | some v => rcases v with ⟨v0, v1, v2⟩; simp [jointFwdKilled, optMatVal, decWord, evalWord, evalMat3AuxNat, evalNfa4AuxNat]
  | k :: rest, ok, stk, mst, m4, rk, inv => by
      unfold jointFwdKilled
      cases he : fE k with
      | mk opM opN ikill =>
        dsimp only
        have hfkM : (fE k).matOp.toMat3Op = opM.toMat3Op := by rw [he]
        have hfkN : (fE k).nfaOp = opN := by rw [he]
        have hfkI : (fE k).invKill = ikill := by rw [he]
        cases rk with
        | true =>
          have ih := jointFwdKilled_spec fE rest (okStep64 k ok) (fastStep64 k stk) (stepFastMat3 opM mst) (stepMask4 opN m4) true []
          refine ⟨?_, ?_, ?_, ?_, fun _ => Or.inl rfl, fun hf => absurd (ih.2.2.2.2.2 hf).1 (by decide)⟩
          · rw [ih.1, okStep64_eq]; cases ok <;> simp [List.all]
          · rw [ih.2.1, fastStep64_eq]; rfl
          · rw [ih.2.2.1]; exact evalMat3Step_of_fast _ opM k rest hfkM mst
          · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, hfkN]
        | false =>
          cases ikill with
          | true =>
            have ih := jointFwdKilled_spec fE rest (okStep64 k ok) (fastStep64 k stk) (stepFastMat3 opM mst) (stepMask4 opN m4) true []
            refine ⟨?_, ?_, ?_, ?_, fun _ => Or.inr ⟨k, List.Mem.head _, hfkI⟩, fun hf => absurd (ih.2.2.2.2.2 hf).1 (by decide)⟩
            · rw [ih.1, okStep64_eq]; cases ok <;> simp [List.all]
            · rw [ih.2.1, fastStep64_eq]; rfl
            · rw [ih.2.2.1]; exact evalMat3Step_of_fast _ opM k rest hfkM mst
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, hfkN]
          | false =>
            simp only [withStrictNat_eq, invNatFast64_eq]
            have ih := jointFwdKilled_spec fE rest (okStep64 k ok) (fastStep64 k stk) (stepFastMat3 opM mst) (stepMask4 opN m4) false (invNat k :: inv)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1, okStep64_eq]; cases ok <;> simp [List.all]
            · rw [ih.2.1, fastStep64_eq]; rfl
            · rw [ih.2.2.1]; exact evalMat3Step_of_fast _ opM k rest hfkM mst
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, hfkN]
            · intro ht; rcases ih.2.2.2.2.1 ht with hbad | ⟨k', hmem, hk'⟩
              · cases hbad
              · exact Or.inr ⟨k', List.Mem.tail _ hmem, hk'⟩
            · intro hf; exact ⟨trivial, by rw [(ih.2.2.2.2.2 hf).2]; simp [List.reverse_cons, List.append_assoc]⟩

theorem jointRevFastE_eq (fE : Nat → PairEntry) :
    ∀ (ns : List Nat) (mst : Option (Int × Int × Int)) (m4 : Mask4),
      jointRevFastE fE ns mst m4 =
      jointRevPair (fun k => ((fE k).matOp.toMat3Op, (fE k).nfaOp)) ns mst m4
  | [], _, _ => rfl
  | k :: rest, none, m4 => by
      simp only [jointRevFastE, jointRevPair]
      cases m4.isZero <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      exact jointRevFastE_eq fE rest none _
  | k :: rest, some v, m4 => by
      unfold jointRevFastE jointRevPair
      cases he : fE k with
      | mk opM opN _ =>
        dsimp only
        rw [stepFastMat3_eq]
        exact jointRevFastE_eq fE rest _ _

theorem checkJointKilled_sound (acc : Mask4) (fE : Nat → PairEntry)
    (hkill : ∀ k : Nat, (fE k).invKill = true → (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero)
    {v : Nat} (h : checkJointKilled acc fE v = true) :
    checkPdNatWord (unpack55Word v) = true ∧
    intNeZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) (unpack55Word v)) = true ∧
    intEqZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) (invWordNat (unpack55Word v))) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (unpack55Word v) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (invWordNat (unpack55Word v)) = false := by
  unfold checkJointKilled at h
  have hf := jointFwdKilled_spec fE (unpack55Word v) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false []
  rcases heq : jointFwdKilled fE (unpack55Word v) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] with ⟨ok, stk, mst, m4, rk, inv⟩
  rw [heq] at h hf; dsimp only at hf
  rcases hf with ⟨hok, hstk, hmst, hm4, hrkt, hrkf⟩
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
          cases hnz : intNeZero (optMatVal mst) with
          | false => rw [hnz] at h; cases h
          | true =>
              rw [hnz] at h; simp only [ite_true] at h
              cases hacc : acc.hit m4 with
              | false => rw [hacc] at h; cases h
              | true =>
                  rw [hacc] at h; simp only [ite_true] at h
                  cases rk with
                  | true =>
                    rcases hrkt rfl with hbad | ⟨k, hmem, hik⟩
                    · cases hbad
                    · have hkz := hkill k hik
                      have hmemInv : invNat k ∈ invWordNat (unpack55Word v) := by
                        unfold invWordNat
                        exact List.mem_map_of_mem (List.mem_reverse.mpr hmem)
                      have hm0 : evalMat3Nat (fun j => (fE j).matOp.toMat3Op) (invWordNat (unpack55Word v)) = Int.ofNat 0 :=
                        evalMat3AuxNat_zero_of_mem _ _ _ _ _ ⟨invNat k, hmemInv, hkz.1⟩
                      have hn0 : evalNfa4AuxNat (fun j => (fE j).nfaOp) m4_1 (invWordNat (unpack55Word v)) = m4_0 :=
                        evalNfa4AuxNat_m4_0_of_mem _ _ _ ⟨invNat k, hmemInv, hkz.2⟩
                      refine ⟨?_, ?_, ?_, ?_, ?_⟩
                      · unfold checkPdNatWord isStrictPdBool; rw [← hok, ← hstk, hcmp]; rfl
                      · unfold evalMat3Nat; rw [← hmst]; exact hnz
                      · rw [hm0]; rfl
                      · unfold evalNfa4Nat; rw [← hm4]; exact hacc
                      · unfold evalNfa4Nat; rw [hn0]; exact hit_m4_0 acc
                  | false =>
                    simp only [Bool.false_eq_true, ite_false] at h
                    have hinv := (hrkf rfl).2; rw [List.append_nil] at hinv
                    have hr := jointRevPair_spec (fun k => ((fE k).matOp.toMat3Op, (fE k).nfaOp)) inv (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1
                    rw [jointRevFastE_eq] at h
                    rcases heqr : jointRevPair (fun k => ((fE k).matOp.toMat3Op, (fE k).nfaOp)) inv (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 with ⟨mstI, m4I⟩
                    rw [heqr] at h hr; dsimp only at hr
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
                    refine ⟨?_, ?_, ?_, ?_, ?_⟩
                    · unfold checkPdNatWord isStrictPdBool; rw [← hok, ← hstk, hcmp]; rfl
                    · unfold evalMat3Nat; rw [← hmst]; exact hnz
                    · unfold evalMat3Nat invWordNat; rw [← hinv, ← hr.1]; exact h.1
                    · unfold evalNfa4Nat; rw [← hm4]; exact hacc
                    · unfold evalNfa4Nat invWordNat; rw [← hinv, ← hr.2]; exact h.2



def atlas25Chunk_0 : List Nat := [
  4451628502713448775672786820586423610452241288551537717915711812221808708593162236748076948332024808201525613343189189040439444586368555732273449223276000121434746914669083652227738745763228845585674552184049026614436982139008379283837897062109595858097460100065698370310786334281666770696667191690647051817026504547704062653648106796668180813033580620241725155512087546861387679144571086344417213652380040657735805294647967956809277880780987954387150999611745570925769226352819691822065288709713843779197516538282682651835283641156342925126243360334883721486229767082003623042011373324232988650732245267369298623228883784958805394660430920689296235280226009447216201506478949986795239249820614799375246203772848690383818480,
  87467949946341635185774358425434491634429623679190557065267525924696737211239545702829452210110217217358923569378150156562579256702861505411306879978952615257761443440586462803224307164565695159699272436651417250279125143057722012889043396409252237717876686951132212288676881526427054612662501629848667168770069947167183465683019922784238963534897149373128976646319121163972240356594742518402,
  59847999969457275083808947599781065008372122535734605502064371222749586329798830525043098492549910482841552636020212954469990838021629725897409101538533169569265924846121217643427192417296658704730791576302974808405218027846320510946931367199119827534337332576783290819743067181972756925114432723534571120708413366152181306563350458361300503154,
  39052642160147511651408634705682379192276782307878417674974467621014487233287223922371843893213667483728271447574708439714267039057040240658066303661252333730640382226705950326287274314630419274099370145281168852442746758078902042943312766356478632735275439051534630555156922045733378461280,
  29379942556120124738762507066054436779249505546174201871708859195159121465570827607136998831038779064917757817182587596688468383962527329373039945433112836209860294966582730448333353945221335490801387623627462229623095443965461487532152021961807545515604,
  104209988630393869116835634676167415701584986571424815639695524311039817167150852675404591275904132711667948998179729703458347721405265870003722500035562582212790525942855967651018939438956027619948988163213018998136941468903076541369232975,
  556449350783630157960840243697764422209717541677913597862138046624009474370868795428648930098934609354049394399527738598500665871104724018127720691868201806321491189624757463174731939991929322535489,
  15123494628289086834035130343137810684281693413545239750092911070309152574238599283982184951743018770279501322164403507061921170084394070052946857395784753161611172122168,
  631623268959115194772652069665669347678733492760080946615269818782884783519989451227895224350742399157816320572625476330868214512443736169006,
  36976659422956415868594811213060601186528607109608151307376992606630092175352498472698084304585469721491588402657830,
  28275593751344371409332839354194451606904908420920311123721604374712028696,
  3921512413702201069509811835513355,
  5666377783892485
]
def atlas25Chunk_1 : List Nat := [
  852402638160516936767987184132633540145173822879235156621227383159452730138858121114948298528516481126415518136088519628448676790272627650061623638760610138072785858973314233773885673255850956768587814089003843403210098347467696816949817423687548221007976165260632616852716230536369922114921994818946803221653830936017157074328712236521311889181258158486915224231156439965875664958107441265492183738353558208710531639548882002785830972529405135629405758413230367587552555500816684871675821555708429679987197915151234759678572696039973628333157777135364688140891939804179929583470570506703646982408557046727458878702481839524359957617565198090310889117085149574402836611839658299106,
  87467949946341636189166032297559001365112443056988349406825575513165883230533718678553708772029282982853497483379624326357300404604015147457800487548183086254471961030297313555264624803841807195900719742918372854383300981646233829936345548027506881873701933951940166084909661427993970834190162054690188714169753547530421759100963612619779571479427032033150562195068196569112213276373997850242,
  58445312470173120780938653648929381205956589354559778776518099198530281276946961478118744472403934311878329199208034490510821115447051677514260219384568065832155075389203369131070759073836453475064409884403844408447717073871128555996370681263916508368153105844223154969753176906358567862785006141744736063990707332187297461112663075921341041,
  39052642932310974338728974682203943609939328952809544830563995476977042646308535744065832521299218343466641892022347115403722077034970019101233153593550790669660222696807801072718513140409465542147932603279887665232588644553660240686307213469108668110617729371806030650902042015607866527328,
  29379942556120124681530480110992802263122560053296605862573863971475109299133771377526820564753707436948460477848934764108971530712374285345972025030960373026332856965285983098150630323111858087957948304147266906571841300014112591672136159386112343674452,
  25483038037475810763605385641198538291334885254755230710328274521220192227964072993687625963381375643463916112274026164974543027651512805882894779413925014284862917213697874648221294349230244649177264740118003742787725178728528492566094,
  780798319167687756113896539085280012217942577926185041320870800564137333476244146477936910514308457781832905614372927689251645209424779821043675249829178899800322132147029229665457105982514024954433,
  15123494628289086925690295492965035207103586189558136023124724334305058136796348747971150428607673471850470008288949215217104624170316383042067607497695496288872047840824,
  11930333662577238687122208430998657866814521628332359766554606419925237315769454286070777270375867299130932841641281505448178192197984730670,
  466932876513088738773306155941647571679121125127973400761310866605774715904674900987535178959055433750685158250021,
  26529452129648923878941395348254542804546240468820468394650675131543731736,
  3902476631508328568403776642221579,
  5676280913132037
]
def atlas25Chunk_2 : List Nat := [
  775255683184256610518775400244188440542687951964794735087004831402239442594562316221479976346487529668971108672929876437091185644269560407393895401365271152892806511748234910350116181922067841486375813555245116188607515457504356906565424127336471629867424931272246446362911438460623614550897395764829346464151813903315230231172529089709598237442385796827616308502143910996779291015725394814118939155699588999332747007018844676789639848374307748088010809741135062686365979607651332051100736404238053759534157164041393350324196130637022449335834995935854912733298159633972075554993271510423832070810332061609233318620395186964179780717289503877876684376263063431133794014,
  87467949946341635980914930173457566506840977272851421493242443988548740846669911806299309344988187038942199624997119249192441618008199956243190258122184902419049325727961091333137356970153607117391559112025078416501956611490041415699810407592417934046708521829453605265246060948613142225574396406081963105362318100817164914642708386069765388153368094442521993055156263537937609410869232406146,
  57075500459153438089684259770539638815940586890143686629057529993435434762844655985361432129804406571905831797068504001301850400782501791375803214167460420877431168937031699738801854193434653009616946585809342811865130074423326641124269572184136536138215158614547520305314045693199173721534542591173456279157812076306665597665475257116272,
  39052642932310974338728974682203943609939328952809544830563995476977042646308535744065832521299218343466641892022347115403722077034970019101233153593550790669660222696807801072718513140409465540036976908129915115841514970829819660575173103756424511917079126337673666143587915554514626678368,
  29379942556120124745121621172118137394772924607941576363628941231523144284007546119664878831221912314934348451958620978965711893564614563375916811438329124276869776880623185673939904852709070382918016329715417884518253875488232971081034500645639794927188,
  25483038037475810697417558081057913005846824272591290741920269307881788135195550609910178413913536581670094764554075719232748221825159102965325287708900476798977303054007420065824753636457111749947150850830818719210512405070308819603022,
  18721980074320988500952261023301005548348157788721213404319022584524206577920574883375236125843623046911255803937957239655880190755600460481228589322046528736499021269321225976698043276847904277057,
  15123494927316485180187295231324346612350874742683664187131750386371842004153971190407147563605850534958773431574270539650393456034285219064945179828768154295170773301816,
  11930333662577238896284448556038253628943974560576321587260775664397314654286718539560514903508217716098971031418772581913208720166040108590,
  455989137219813221458306792911765206717891723757786524180967643169701871000659082995639823202202572022153474596,
  7080330924393115125950253328357885079539015385244319082183752676697706008,
  3911360098913464468611701684569611,
  5683986092857861
]
def atlas25Chunk_3 : List Nat := [
  362949620080448028633772896716984048568265086462460889865189697218416350432584656049139446995140803869594535202508866966016313128402115738434146103822985109006784414144751594251658738743381954140154650203633446323834152623590497057965452920916200642786822547995019766328432802210772988426678960881849976531705113634154191474000840884645667841271417721531665563015338961756196058631173994253090440332249308011226709181404001269590884543354243841199727779541817787553616728488701030902238056814843025811103700141386725267096018806568038193864321992746575114025409765837901502,
  87467949946341634844998508277433955360982461235922483893440685466537023057088306974437850951209728012061210111050016003492526205270625272202684207139553983687564205041315273255471543874375895173504338349914024126464382009907616409329064843377778036749931282772588173271179909613262973532308869881083636996244977809916119864830769540522798932052404759685861602073480715193577968712500847316610,
  57075500459153437694367358779698433884021875892386060239853259299039446191595869565051172726201925738183548580188954309911719167729978299996766187227757615632310795637246339457919304292008074478846351219466185387044160869451828490206652991484756305250489552094252863712065760786030537533869202350172587509830869070198231989443447931027056,
  146327232323425026715424049754252695753041534409073822116820370398022627697195830022668994104555361775655306931271233610837684159620233912209897410268030440344209343615937283768302475745837724380543943804741175089674149691649200736242431772316250503180328708452037367932065063317901626326624,
  29379942556120124738762507066054436779249505546174201871708859195159121465570827607134752242472955199870987701400522482769367210421284507014505635428138242927801638590160313576953758761173471847020654494848264086376721981126863581947567815022150340841044,
  25483038037475810763605385641198538291334885254755230710328274521220192645463314312730259089371989773234320854189760828134365984085987966611287018056658758309764578812144812346485807995329696421431064708478542479654166920577068687979086,
  981993066325546640332268897037025047190367441091756196122799760785120575106229465896269858443019348213822109298126382659362733255171275818323474387683155844040694623018555192126587417220379532339777,
  15123494927316485180184432589482786975095184396110190017343864300366606215960202311978422829013280655616106545198061049816918999826956711127552996047795669475781156802104,
  11650716467360584617566855722358426779273177781530450831649209879847075613122078887280832067179687922600487913145168579116925835838944813,
  273166187170108118460366886417762136758754502013605070321612323312892605423429287736519173123429741805313571,
  28275593751344371409332839354194451606904908420920311123721604374720428568,
  3902476631508328568403776647472651,
  5692790784210437
]
def atlas25Chunk_4 : List Nat := [
  248340207639652153487748760223924040261206740313695529577908900037866464841602472865139713705684076662639375042241709649758520292722319046164375681474701192247596156782854766583314462008381523602271092400865507518911680365737858378958091092100389079161773876700930943797476099250184073416268850807166778570352929918655188321013363318534451823986027266899274702035555790267353788420715714118903401325744237553716994480336860188377199287879873799055978643601702797615112824864246373658381331899019911025677283637036134715887278,
  87467949946341634844998508277433955360982461235922483893440685466537023057088306974437850951209728012061210111050016003492526205270625272202684207139553983687564205041315273255471543874375895173504338349914024126464382009907616409329064843377778036749931282772588173271179909613262973532308869881083636996246897712947391661896503560780179452518613117835716752128244335605123374198771259805314,
  57075500459153437694367358779698433884021875892386060239853259299038070800045056063979072199279317915744303956429987230472109465382765131808527301370584491417139217148264238940042428845070427790690168820834863146449665903550134591175234812343424039252957783876036729131932072078617737127259647000318140003286459339338178374592053439494768,
  39052642160147511414732095671505555809289503759351403056871698641288412352958925656586793698948464799515477952091858452421118804001019006321163583587778822355858056162818455298565001703702907340270131410258956803511756995031864629306515859358308876623251726396602345848734082599257139854944,
  29379942556120124567065983023737033865346946484319342528459484708375871379079916937940012524416646402410148523609928406411686827820678726461443878479456511794752773783546335306728523881459790553128923122688206979217242260974310686725308304801132691708500,
  1221950536985679786267471436825317254815895800808086531577498257974893736369003456901062959647533415974638046096834492848747839937466455910423446828113662833445329134474134086173827165866808582060274794615052288495450746779819751594016334,
  9149390886866141819164009457671754951580271601022047122758328782000435800925928914062869839730190034068018271237508302493711142400641812625493908762406657198207363071608327761540944682872211008,
  56666565681797358346655920149924238963723584410336406709990590077886339020692866992569381321216257658367770166769947129602722312073568387381207021619493239832727951248952,
  11377652800156820834325994761302008417141574154141502844358790307386853141396926868429418125887439522441915681339276998078497975963180,
  273166187170108118460366886417762136758754502013605070321612323312892605424712150041191446610517440831577635,
  26529452129648923878941395348254542804546240468820468394650906028989746712,
  3921512457276718371036151490283019,
  247923600294436357
]
def atlas25Chunk_5 : List Nat := [
  930511569422370728156578851551683002413183930744455411041425668960750431551868371397343338507589049476932614336359546191008569338103767122512269176827271261516486442099690881664283579169099029110693300054511377920799708982175529791076028859285944855605365868599639670581799779267919127290728324747314524033769688631400054808225157320076659660282314235761447273155630614466376672503148435929487991461939028468274252621163350542652557678122278675229083816264178383266194886782420036358892916649988293365411140525585692524285614,
  87467949946341635185774358425434491634429623679190557065267525924696737211239545702829452210110217217358923569378150156562579256702861505411306879978952615257761443440586462803224307164565695159699272436651417250279125143057722012889041353148854557271175808098905046959582257156289480513928776452618138762312743383426489437152305196701962957000193005848394699782362218061073042755775300112002,
  213857489626785098179850880797011842620697340737192163973058703443824968441873627364847401165105734447117585171711816483879859341743501533186639851803001694348515554855186769596199320843719877352087448047772576744464120572430016366936178494671601814565690770277550957130266336528683976455147185184115714729174771417605332888732570579111536,
  39052642160147511651408634705682379192276782307878417674974467621017986716543110240674692669077040982626915959479087575302624290393357068529798143535309833043659883934362581885962569776939323481083247459794311842670220440477873125370334192862613478297026099767606179403566497443962899414624,
  29379942556120124745121621172118137394772924607941576363628941231525069011876736047487968192429589796877801416295188004867569125613823292284969657131587458186626892772356332595647460450209801588702042476443085518380016492731000113539388524637678641732180,
  101767567021869012809409799488444741896079088448657046523140160459999821452295754565824796167875129601238231443534892288533542696684829951175510253940979084192178247991070280909198183045855495722606433753137713865368106903225660684930638,
  9149390886866141819164009457671754951580271601022047122758328782000435800925928914062869839730190034068018271237508302491959824416668450236138642931545393008477686585938516332250988228292642368,
  15123494628289086834035130343137810684281693413545239750092911070309152574238599283982184951743018770279501322164403507061921170084394070052946857395784753161611180522040,
  11377653025120031965907070970629849079471259259384699398533188578881582851548629154937877729207865211266632871684250808233748156386860,
  9190794920639254309563059828475699649653259839831825977962707998270801668784981079161452831483336306898467,
  7080330924393115125950253328357885079539015385244319082183752676706105880,
  3911360098913464468611701689820683,
  5506702268932
]
def atlas25Chunk_6 : List Nat := [
  930511567169152842123483726852115693203698334956257103950286991743202794377847927148420327389812679287417630756661312065221918433023568398678860628281971695596988129023245476240696702219139125272866939822057201035101425334836063773936806761574400957961785342043501179712877785428598212616536856487538051655697260961756947943526799213655199749693323587542957499674387886468036033394693987752969192126541501976045040428987575615043915351084350972454195926778091962528175660000492011429671759771234761176913457362563420213218990,
  87467949946341635375093542176071339011730353376054787961046131534307346537501583354032752827873414183957019253096461644327396142981170564575852674594206301379016939756659890639597926767146246472469442792647022644393411349258474882096587846390562777656418503273399236844168393875304295354897085293384296906319349579977667750918025265847902060895999467338006010185374865618016172145751151873666,
  227933373160512115413371163788435136815902860718496212103530015421935862832958766652206189037794922054829520000577564676177225647996417561885721360204174009099998032529560019210716851320547152689046301766408756258930713909215425963085397035957343015639523924617362431492851233184495042736353915900387264250257448269576543728949841310518896,
  39052642160147511921895434647143090327773836768329508546015514826869411794471594102050097426549176575565852112165712623290279826301453641301405572621969297234770038453167885842979400189111855384716852239212804708555226041708117715483200279793968473483952669300470190475066154878541339037280,
  29379942556120124681530480110992802263122560053296605862573863971475109780477624851294549065246300896911837876621197105151752033175453030911232733744006667221286811042136112611820902024453582313046451336634710856638648170352771180790384593764488826588756,
  1221950536985679786267471436825317254815895800808086531577498257974893736369003456901062959647533415974638046096834492848747839937466455910423446828113662833445329132727992464478379635475364576120365992256384336395552435282535020769578574,
  18283183844820502528377104515978612490676520455211521143403242422057014515364840135706785593545819848868422403083595807602580800735639515465185379685210371486460144227552787699827732401513769536,
  15123494628289086925690295492965035207103586189558136023124724334305058136796348747971150428607673471850470008288949215217104624170316383042067607497695496288872056240696,
  11377653025120031965904917358002883676941083417491694617882452841303229627774382911384361499908231116129618547609387154938136939740716,
  34437197654467463370966549229864590975016920929409704457388252584850501432411836900467131570526836180586019,
  26529452129648923878941395348254542804546240468820468394650906028998146584,
  3921512457276718371036151495534091,
  5516373294596
]
def atlas25Chunk_7 : List Nat := [
  248340207639652153971514629762612701363492888555255267061439696136836831248645752010969554637629597121318620108449356134437109597817500043023127260085281282336901561285776572712637120856103503790064238274684774802171056747195084466276485220493578229198358280020664265511723189340193327990757304473891766221723430331424194149822583175485393924332303868024161524361228267349392973406758515722799027092341338066614857983789227058690246170337524581718270742517224755859533997014540883696308531788222467210748289925115223266561710,
  87467949946341635375093542176071339011730353376054787961046131534307346537501583354032752827873414183957019253096461644327396142981170564575852674594206301379016939756659890639597926767146246472469442792647022644393411349258474882096587846390562777656418503273399236844168393875304295354897085293384296906321269483008939547983759286105282581362207825487861160240138486029561577632021564362370,
  57075500459153438089684259770539638815940586890143686629057529993435434762844655985361432129804406571905831797068504001301850400782501791375803214167462345605300359088997965435010515667708515648008779581048985166887568725452024071005638158888398275129186767287764597725704506726109476155436772565528502929489282279855703046082401363679856,
  146327232323425026715424049754252695753041534409073822116820370398022627697195830022668994104555361775655306931271233610837684159620233912209897410268030440344209343615937283768302475745837724380543943804741175089674149691649200736242431772316250503180328708452037367932065063612570746752608,
  29379942556120124681530480110992802263122560053296605862573863971475109780477624851294549065246300896911837876621200047394672304868145697481953774676406306290760072551208035931790958491216713074595199337667906954421473295697891716541954845751915470392916,
  25483038926568908116765953130443402767354180286606302674515173710436310868131156297804419226948838159316915047870108090914631480902445353692245894571043331130243100335480931763043308840133565272337394620810593325466743230197397283630670,
  18283183138941825998503653668592993309327216649510724302167358747345136186587694281445573986282828088183073794265158734405878679645195210085626999746463507965488595553490014621743847270749572672,
  831028003510957992786761035999345855376308708661959504530030772733260914280448327039068676315075580537948114851105196976655350629897820783522223470158430742269171238337080,
  42631185817249857063072802060011712109997174224014466215620794200363760922705643924191663720609475449151290742126476667371036996550188,
  4491521501416914774589377502025224093485126851559408473138149068184819305921417979683474535197152187938,
  6752329559476422775500988622139130182377686461584982051435300523542,
  111735886193977088288551171092647435,
  5523898933764
]
def atlas25Chunk_8 : List Nat := [
  8722263358169592595818226130698897888734791818822223806270105746920653424338752306833965551921801824788986970633011509657077619051563350122113059319554145681091462632357696993422747527648929598247489121664433480497424634691772819398209317098510486316381568318122033388950207704296009844856178812818538902119034011290250864110222205433201131769729120932904496100380032175416881574632492497519034238924844245582475580737086993173874184841360467566825178931246353527304027368163522248510925177301426529831200720720760491,
  83415937372533450303816183495935908922605155638876492562549138951012360774268670752362682542906014649733470506075048595964984184935437684451395878037994650466828770924090241314750067098735155914004276296089620179323875561513549706957589227458374357958582359947759278103490272048863837113879206580596328896378259144488498779585499418366036670597211510138669051542816253983663868941962880,
  57075502105523865573223520671734792880563802940965847464716906137141214531271980125038847417512995585546420670586268720836096493169871851099043007729723182902504575474637905101364313958950115833255034050890701000361164758938845776277739864367790752617202238700302404694390261374945685648426163285392760271062996965537474300172464778395248,
  38137345859519054347078744829767948429957795222537517260717253536147790962820739138891370131369149481106342632527513251215411871104340503040387968536706968549075504265329880179080052155677801422412134075131356754689804592900439578375955031029550455954964252360248011676877447149653859935,
  29379942556120124681530480110992802263122560053296605862573863971475109780477624851294549065246300896911837876621200047394672304868145697481953774676408519788253671602702351822525829359771362109813842350615469181400248268817109543116126510566905925865044,
  25483038926568908116765953130443402767354180286606302674515173710436310868131156297804419226948838159316915047870108090914631480902445353692245894571043331130243100335480931763043308840133565272337394620810593325466742323848301170921038,
  18283183138941825998503653668592993309327216649510724302167358747345136186587694281445573986282828088183073794265158734405878679645195210085626999746464885428399555204146245803670303926128754240,
  600421490106135026793378741644053267289707678924033138651724962757126503133927808615273222640338225493711119386030890165436879496568001012171934254100240114460803186100792,
  11377653025120031965904917358002883676941083417491694617882452841303229627774382911384361499908231116129618547609387155108561246228012,
  8975385487222089371203680332975323466121914454206045367534630582764744941976569294046031781099185651234,
  6752329559476422785721509235855744952832703540090242073914532035094,
  20773625450483607142278764456161803,
  5533572054532
]
def atlas25Chunk_9 : List Nat := [
  231284841559503372521440329082314301681375465921792467894461163769201280689200569971814780580227473503676531432748010421839454097117942172670141503875026463577639959278097834699141280017998884707454116652253229194309101520441968028822355210069809938414894009838959443830099639142160382505381213714806885053599361958485855351282844128354790870429204154744273318523516089094866198584226917319255177087747706821049240213247363694716390499073172196351530003211822174405182444199630241804323646921164768145400788664787627,
  83415937372533450466310142327454601504936878302130471516464177074243949521615867985615535583741384627967317096997499597377625581713486116269439088018458747603825250833243388304277077354300746727661038078297040387197839616032849231543949601684304196779184442324557791551971817346024170858005089477671337152251099875159391132465969296154437455437968206368241733546554012208750960910012032,
  54431438883927762681974130271658570488749192906609114937448851975516524572018755081794974403259704555733214324562609401450304839729560049862087086550068118007202962383143116516304167579417298858074253677160657870456488394244284421310439156695960140116643350581780852884588607437985770673746521354777524394766064575632563649611042414,
  1590514266406076509882101801169120647601366577718948440236919245550824813251991887440913189178506013507186260214137185614148594576626576409858309483017240443851706971391577148670474259373360695732309974831034731510828057609520324129327606995424231214226618335680566860351039249806780284511,
  29379942556120124738762507066054436779249505546174201871708859195159121465570827607136998831038779064917757817182587596688468383962527329373039945433112836209860294966582730448333353945221335490801387623627462229623095443965461487532152022168515735719508,
  25483038926568908116765953130443402767354180286606302674515173710436310868131156297804419226948838159316915047870108090914631480902445353692245894571043331130243098589339310067595778448689559332428592262142641225609774621889370941034062,
  18283183138941825998503653668592993309327216649510724302167358747345136186587694281445573986282828088183073794265158734405878679645195210085626999746463507965488595553490014621743847270757972544,
  992913582287575327426500418066833231945067485847342943202850417982671416022711287219066176317059577832416171544489848718859123099374083384985162371283792774497681832689208,
  42631185817249857063072802060013067317053463782620234875631972908300123778096043498090210942153136329547508906589648100549540758687276,
  8975385487222089371203680332975323466121914454206045367534630582764744941976569294046031907543027027490,
  6752329559476422826643656935913207285162234416483985130992598384150,
  111735886193977201393078112777944587,
  5543243079172
]
def atlas25Chunk_10 : List Nat := [
  225864103085452510614699922155171135603716619293895989414013180191283782959222437067155219335863509624067428474926924658972993345576014728997622351094196339904883031587979310328743099521170943662590111493502049479417638817135558956632205589071954308721005202119390927381069875208901013539532890748571766672144389095912204616546820103029641390719291480922884987055143425895563615306315325885144448720214995356426717846789488537719263458686423773457648608057469000570300251999911931282427626984349523030543301611178,
  83415937372533450466310142327454601504936878302130471516464177074243949521615867986922776207123080175789907285959959431680716758348105302203148624039276869106359897244752791958318634310040544110829099077991302949189190566183394243168195155392939772667289140295877430224511013589574698646985731026724304517152089827728259835274194388837716242165699264734886591306468341879074302334078592,
  54431438883927762575941874713050847645047875577703864558484964370347894376550790167202622811563692907803725887474474681462923154985110301518983005715811965511311034793825173801961825446479865524511972132639933657011180731775669396852977903563762516892216530218620458384248698584898178530198546923115669427880436289858357391157484142,
  37243501815936576510819086747820262145540642184132200834200292853757288965808730374218479993925219351394796459731678946864116028463945188485901780440815988122008319681972640505743879907160934382751635578901990910037714669306789294340159305682452853083656785248303535220344404108643934,
  29379943403598783855474839072405056618555129085568058986670173109718348825953143879209187941132160552796939129495590328079101262944402840613772302664996770031406009818732497651695004993987335544828463518852895736396977271384593324671108945601787576599124,
  24302518880344210399251351968000925341925511603121977529838823815555755832637856477439523661977172511543193924211529461825824678976762567078839347125188980544513688494787263762131140898809703578000059794091526714715378425633181260,
  18283183138941825998503653668592993309327216649510724302167358747345136186587694281445573986282828088183073794265158734405878679645195210085626999746464885428399555204146245803670530425528258112,
  60396301686325237567486574258315265695290122881767666264406003277879807898782775344996911229530991070142364755164352300422997029637536290407307030212912772758355894432312,
  42631185817249857063072802060011712109997174224014466215620794200363760922705643924191663720609475449151290742126476667567849582104108,
  266763854658308709433952037517345836678471193372661201485949534485246684985070459024601022080583438311970,
  3299848844695263958968406017136384067317043021426681595157889557,
  5201805580038731841547750143024651,
  5550767668740
]
def atlas25Chunk_11 : List Nat := [
  225864110965761549380229439520351310168859304027972157736812846764309870599340070339483461022742075634333795085081174884910560267733640508552644755026991817025276628925755406783634016942559688443218408916051316999706694522770110750893903745735979898537661077594462444926583229941250255744151637366824364503924014283405332569193055753079509599053469722269911357227157045624241285916094412610449853590711871030878699517368744646428796221863918096805135391551171383766395497213146320250231538345586503242476605673130,
  81460876340364698496801808753571474333398456738319573371508694731784875719373783728623491499600264227812641750443376904686261345263584654273279465314171357317335867351197929638684377822877659644839020614910752770551092998803534475140108133799288101824821985959201937920476416044331500601393884737877130317415113041741903918907698458222494717908084163807286208761487223268450055658111,
  54431438883927762681974130271658570488749192906609114937448851975516524572018755081794974403259704555733214324562609401450304839729560049862087086550068118007202962383143116516304167579417298858074253677160657870456488394244284421310439156695960138196740319309983787150568350057465304465388371499627469631145653030227077379198553710,
  37243501815936576768775400778906908347867810028390415712371363474721347612830728628206345964955498290601589309850418685236244036008313790608792851087540909991045035216794451524184260811551404155260660775849598189724623390130634901073334778218827310376279894408973730609857177271156318,
  110084374379293789931373790465147302325316079792277616003639525984104424117328484593588909818269755899634947261136132880281270069176912162260809934267979594456398831579474415688302938620527539798258974223980040423507358118740326052509202474913024880688724,
  24302518880344210446592575082340199473831246262126024911460385737508036807735461810359009832646637743303069746916677074632495606128895769530361804787307631004525078191181665685376749842730111676628366762575474014553056651239231052,
  543407569124638826133633050486098068564177286794837497912244186156259252315301558035789970799740829447313861718288807225098306514750707048952852238152540826485831239867927210131574160148368478784,
  15123494628289086834035130343137810684281693413545239750092911070310507781294888874768263833703671420167127119858529594519255239794375832278025250946645255051888348368440,
  11377653025120031965904917358002883676941083417491694617882452841303229627774382911384361499908231116129618547609387155108561254627884,
  8975385487222089371203680332975323466121914454206045367534630582764744941976569294046031907543035427362,
  3299848844695263958968406027781904645695565680989472172511162901,
  111735886193977201393200158572809739,
  5559366000132
]
def atlas25Chunk_12 : List Nat := [
  225864103085452510614699922155171135603716619293895989414013180191283782959222437067155219335863509624067428474926924658972993345576014728997622351094179323205845831840430557997603610478998433135470575541651272045232758329825536200988802429736030141259379912845517771249763248288494475782026965466252727147447993550509560879327444893116414509797788523194267233416621214422299698173408329930154239842169965526554823642397494890334322245294919166036174663360765972450989078216408308460574927737252399740114922639018,
  3072069972407373623142532488833803941467671812808844218837208963950235607033030828967108907465800551430801281194400310392400681099034214936194680674560582300835880209138112080738881670939504539244406363482406823040523203802934769690664066923098991198234345890129190671472876081126450063952289591681471951289172422416227741917640294258228595606280033907027867360788245161403757665205887,
  54431438883927762363876542533338213086670547959415996377958240536347150800573622989147261178103371815372967082598855574283337866650919170183162660195339149099032097028492086205975821694464223189746036386379394691205097203636553285771581238330366313717418685420658700212083473365592682354424710213176693760494704556806332425789156974,
  37243502890243407412673356781034189752481534313603082083831809166465833994107841882112099499120690224738106444859587209916413323813135651420130438534419182127057101626238627091126333915457412600554279163231954141409414049979815326034185856142885332563075296865667901504630142751739486,
  110084374379293789931373790465866750481671938018580876069703030487560118604904079114558323898775992484112255559454567390847735911357777293870959656308552141453302653244253438124511674591920366762133323042512190914874574021147494627751903208733034737045076,
  24302518880344210399251351968000925341925511603121977529838823815555756230796160042505511369106282971605606893720401172755526442544186540856984411138416199196191451097065913758187233777246222983607092539796691373134455098996428364,
  18283183138941825915400638484247388959636725600017708034414276838441270981380383067591754348971193749334265213134786441716389351767360132442810428638225456797276351466917729867278413676459081280,
  15123494628289086925690295492965035207103586189558136023124724334306413343852638340752350262884149877572383184290829219796190517586845433592757345850410695703900096302648,
  11377653025120031965904917358269413326890000624759184724258019296049399613940843770682179523566770234846555523026440596687065096142380,
  8975385487222089371203680332975323466121914454206045367534629205301833982325913062937980084647494684194,
  205882678803600635991455998654778816866097481832609691111838977557,
  19490763145811333655218588682417675,
  238811131655684
]
def atlas25Chunk_13 : List Nat := [
  7932852311723393173286445863322021876897262535587491407814109831561521263519127666617319438884625765048428521034121794998170679765792874715874003704406409889171720926567738382275590563630366521690565715893565975873047713950448105059157857884666087844726979090521157003377272944177102403824554869805559885316173687251876675973310016555116027820739983267469378318340827082306490369982859127473376596952103821317811876660518977661266929447239174741021023051097863900290320793222900801705576930345834772434599,
  81460876340364698302852856156842379371487514369982687284464430053298120244098745106066865236487413792817107983862160937108510749422199983376255499312826341408350808204340661865297393060815080079285095805206132562220287012655762767325014751328199571420490405728701825761282084551340681461875925226419168385147010828319792904406134139784014660756215905766433678251260457305710142431871,
  54431438883927762693755492000292238124868274586092052688458689974826035786202759504419802423070742759188584428413134472378495899537426801038999659886602130871589634984850077635332417500555329439439833869822647374766532554790530512286014705606830354876183522025516718406809669823562020831812881165205933473284179235283163930968108654,
  37243501815936576430207738612486726318919932557495721807963211176318604008179501636929019285245956267029533240608642317727262111447145104263975531409591744717054672653018033107152665949645607619282116725931119990835071502957801394314241323104901927323506599863373154788404241335586398,
  29379942556120124738762507066054436779249505546174201871708859195159121465570827607136998831038779064917757817182587596688468383962527329373039945433112836209860294966582730448333353945221335490801387623627462229623095443965461487532152022168515744119380,
  91059660231581062885887729101313107505511543074209891476112448088544418038037920283000440527130376808538125930544600122419099584925768727827199237603574302933857579369018684682163952046912602664871764469879427296570712086364044876,
  18283183138941825998503653668592993309327216649510724302167358747345136186587694281445573986282828088183073794265158734405878679645195210085626999746464885428399555204146245803670530425536657984,
  14769037722938561418902724036867444080066476954068378766542555197397485407004766229994404465902643112141924400937863720113666203269325690269019421040547684461415438903,
  45437127323235690909873248807741856398817088970360304538771075587139100225268739198832665901620725563223328947528712575496806308253228,
  8975385487222089371203680332975323466121914454206045367534629205301833982325913062937980084647503084066,
  26333698771283376411844826633291739604347300176434508640059832853,
  111735886193977201393200158581209611,
  242112890912260
]
def atlas25Chunk_14 : List Nat := [
  210352337998759478542924925097681172411626417598920368522577667835504399308047659334820110034549973992103815756079721197092525560145024585535922145822977706343744015817475152207764886614766538513634129136798968182501644481875836687958023754611268773736660152744349767386512368915523913664560048682764520769554292030797720470885617430801895186689902562876841013956906650060877653010110611934236386906348298917978861566906660536453444734501513977246424046067031330668920332756109551043148600818087100230311,
  298073836560271270212435941359624645069040537649846763058515778344471412701976859217235963114315164188195993155168784943828231636672758713787320182187101219573744145460429890096635424194847313174482944193928269379684163254458787125365462379994846403858189280559935943685738125379033463456981790301569359619575956583595286760330624286745543355339713778591807338136504695270351572606,
  54431438883927763200354046331540346392303436849976688348432166440852439913462647428927513030973722003288026208061148245902999969902672686394421196632698682173074159188240042446573371931616271680339402018570494380899302871708986152356236524860365779610138412553403665838181933122231923324691846070479451072521053721457560715654073966,
  139548523257660891261505174402482364048152960716038921176178279170286314260310276484855842540401550825748006764927153894524537083630236578463614991474285303481956443806171661677713741849977162404237341235410654752039590370763124699525010115502254409454451811460223313237917344785763934,
  29379942556120124948613272566156737938171831486389283313595894394305482867882253292704388555981222025191278960002828209123915625157016707290907965680672221847753253551168419113359633051879336392613955022516581197557249092204826357473807722726971827830356,
  91059660231581062885887729101310212800808320037980227009884276673267814550427876836700993600745748833993581763296740955809780100201158464665585736591546973135522194312803872625724369359610799945920791420596864630112681385980345932,
  18283183138941825998503653668592993309327216649510724302167358747345136186587694281732096208255985397394457941838392716339925666706403031696817704636836449988563326818793261071992118685791686208,
  14769037722938561418902724036867444080066476954068378766542555197397485648972071512482678514746790151589949023852291308581069232470930447398926194045687308146969441847,
  42631185817249857063072802060011712109997174224014466215620794200363760922705643924191663720609475449151290742126476667567849590503980,
  8559594619009103214263655864502142480703461027046365393596159101748338328343489290739472454925856,
  205882678803600635991455998654778816866097481999962327365015584277,
  101503735470030133800478135291402,
  3228052995
]
def atlas25Chunk_15 : List Nat := [
  195905881001390029332307462810840329184662633240363592412787165305350404558127128406274067760303948063585598075735748031433742907748635999839927605786615399717253852047033296759831568983920897036630379461565293674398850548100479619962900447513380351489138782027687074210138113553004306456451813957168130822468459961739251594991695597851608424356357194490107177862035486349407046051277180691528921023115802282892506665320360875169787609853949300512349311106458833435390628793523224442885080354468,
  79551637051137400686379742340666386104968275751936218051234794973923945550877680767643423082507240032047957015490391540145030028732617171265874511047682866068451057844822396742940786774885660677574316044119577665432325816105005086834881866477441960980855979153597477251431424478775061886761242497534354753249789834338615416783716584277574637297992663398691813842156923762905998974,
  54431438883927762575941874713050847645047875577703864558484964370347894376550790167202622811563692907803725887474474681462923154985110301518983003083093374732651562960634055869652286458587307972253068994733208750618558453123692268548348394324451415188141393129008536105704408985069457875984685926099104665628212786477563075649969774,
  136277854743809464122563646877419851490335105368004946146924393622225735054533770329010667376737447246588121104306758950313259064797529868977048816408990361117021500706614259414656530828995373454451508638207963751325523193598911851870298173573101408016242746684735052224309242901085,
  29379942556120124567065983023737033865346946484319342528459484708373238660489138348029854747609364297387494667828148344889240855811602309669399752629672731194068854812729715373659976594319389571998187301927549426029714078580918167518563600828462417106516,
  24302518880344210399251351968000925341925511603121977529838823815555755832637856477439523661977172511543193924211527028059523608829033666499037533422926570687832363550437861750674044240229734713613218748545799362041001945937743436,
  18283183138941825998503653668592993309327216649510724302167358747345136186587694281732096208255985397394457941838392716339925666706403031696817704636837827451474286469449492341651990219184946752,
  14422888401307188916864676945652995309743430800675746223801973503798050316432038961580642077981349348535282292328787693888563017795267496110624356456115802150132278,
  42631185817249857063072802060291680228399158256545300975679771320778660781855512680698881678873797319095308683215815379709094329859628,
  8559594619009103214263655864502142480703461027046365393596159101748338328343489290873612877696544,
  6594072025635386934457582727407929561602897369530349115080901141,
  101503735470131696727474776849930,
  3235401219
]
def atlas25Chunk_16 : List Nat := [
  186830407143964795793467945642624060743685443336828172200979244118234997199185952456102293339500383892176690164047557185929166115678896914582646266029872262268594640829993345863182208425785182084906230065782184837493056333136437394211158004140613318036939378500837224132931467461752858206686107314471370002346639212281998308073782749835309540131862908614810705534800805533743566153000549648608940669501698737305337901647641423307711220375695002821983802847319958705701747249165293922029218,
  79551637051137400118169920279936410431801679899340119307374959281495013435816513476526798382943294167458118292089637046681143870915554146212229832953958615154506223729853050203029583580786900092816328326364629777333361370815404571911032317954002099880265238723957197387029004932021011443531862893667901285167595667549773383122182061111542242531016083868748441275511492873707064958,
  51909865268638384515737657806070871819256966501816859185646869636074566432970767099188934896658705839908888338000008038197028704325911763105979274626325634457748732827953257529529948610552771837766413898152213213688151063258773718729050191285340080704102224004274972581672590062418485173734923150041276010449931945001755872876,
  36370607242125562998846764402168224744756503317391888867108586822650794232613514681518697539349048972823212015473612416279848315634422266218744998922184970006090741350875111328052616402244263007372452190498846900375029284816827163502732160585898646164167195588117919772201647364701,
  29379942556120124745121621172118137394772924607941576363628941231522436293285957453713272892605049347159795669581420599046195823898311876835690279830284541858134723614381719198163016553469880635577422157954658581461319884453696518993332742507558624620116,
  1564724145386215578789122509739490630546892153482110187159767200883976454477242429724987314535113563581144087790699828105306283973897315881409310076380614487590922886201793625898255090221572982237111009320732489829246277965743739468,
  17436202181760622026883068172609962346074109265203680897844827304283779845586436362914072593956064659967422780458554416655629984930928459134263950217468261107824027703657821895602855336510,
  14422888401307188848186208610418641937055830156179018047174319666573522155701383193221109121397625878622560331944352572028129164060916517131750124170857414999936566,
  11377653025120031965904917358269413326890000624759184724258019296049399613940843770682179523566770234846555523026440596930057170062892,
  8559594619009103214263655864502142480703461027046365393596159101748338328343489290873612886096416,
  205882678803600635991455998654778816866097481999962519779554627093,
  20286743603987897599881605914122,
  3243799043
]
def atlas25Chunk_17 : List Nat := [
  178175360816921992711565929140161032759954317262203032817330645507673038590043805385243165583509788178694723752174239081281250862729062646249010509369887040263396422275976234923138298639897490863068359850845166578800536215658648526236066708940694362705942554832407504755932744995157178753339370764261982025992461799740363077695816334993030957565071391621868091896702274296931229124420759666267824841357829982012024735538454427621357554346998131811523460954191479911106160215115959968,
  79551637051137400686379742340666386104968275751936218051234794973923945550877680767643423082507240032047957015490391540145030028732617171265874511047682960826635402370514239332020893128801386805871259201871722382963943617066472761205385460130324568798113699350444381185808691775529053665793497428966540622567669856125197998659845410517815927862305430184263482335527525004181769854,
  51909865268638384526973239898960340628592706435585533832220915969893098510390345680683931097194417194501726762623859835354365542957473805747773193977346142689069833529395723170856517780493124840773267705775238788880384464527780330467302601365379791510703047217876035040241881274636454937018558621021326450337665505715671797356,
  36370607242125562998846764402168224744756503317391888867108586822649917782551818318410591655951585074890461583833826957843813379961722631395503206442504423797208524112493587104241351517606844978362437623506086494030756618924204364421384025623056647656523338411928661686720587850333,
  29379942556120124738762507066054436779249505546174201871708859195159121465570827607595175701487240896057155763088190228037527771133940624101129109455747922522181574881051729212732098742943100665075258273598486856519097245964943200512881808239196909866580,
  91059660231581062885887729101313107505511543074886262561323622486094993801091368234496797762386814123340384903785626065264219314100749913081789966064633273876290058184816345285740792930333352588945459421760421089764961410460171852,
  17436202181760622026883068172609962342839078962623340277106253580922291454989322041945469043052069282425938907755837938903301031154448557686983438542361450608228809413156082690662098131518,
  14422888401307189051099864609240700036130903302209966069372670981596887992215388013542989872531812531503412385489125349815874278985778829239559747194073012743716406,
  42631185817249857063072802060013067317053463782936889927295038629030372524680412904900240816186264783804141991139829103807186992107052,
  8559594619009103164241344197693101242586709577529237509724714096896920442308751888255855208971808,
  24707477660522725320366579432277514417233169515449989954615855637,
  5079888261756574064011474748938,
  2102786
]
def atlas25Chunk_18 : List Nat := [
  7256626891958652456034134575654432613743430472412921237785058620873661445959935578929821517973339989057685364912312109065354446272540668816478524462035322812912721758874281434347800531701080457420669237858171301437652318065896642108471708767512083969134913530218758839890295547661792483399719730822276313566306669838141713418884601936520519549276580914465361503566884234788251681063823146433261275551909602808143316319945475730665874975688387918211280695895170612481521403916455583,
  298073836560271270212435941359624645069040537649846763058515778344471412701976859217235963114315164188195993155168786153091963204609238836299934422523255279692299048747773588834270885312750816492401608682655761913108111171781037684398620830303705735993293853162257100469605330855440834987740801859958122679671423666828968315081955613148114979281335057972102133608178095357163474558,
  51909865268638384515737657806070871819256966501816855094876727466721988696707361206654049037032011629384996168370110395749767218981192368643996934123862799883179986610124446644920326515459160573051433445691944414728698138454242840829311483237989997525264175480171633417272578761770120138017773302080465942586646314814776807020,
  133083842523251429807191061403730323721030376335942330221605853146704819389193135086924479860095163326746212015924569287415292055466337762672899234774404649528341309283802987709625518387690794389112801404499964600903831243748937355342088060129981843765862057309311574437801994844,
  110084374379293789931373790465147302325316079792277616003639525984104424117328484593588909818269755899634947261136132880281270066500958026769982625913313587549839385507419174791352512310540377056205791621118393036971407315476665824707547162106813623582292,
  24302518880344210336129720765169060712669913332142436086923847288185097264614118573182780207972484361186706942880512407257481877537264321087256127407956492358351811689756745128133240184067992563532622017612487271572428463584317004,
  17436202181760622026883068172609962342839078962623340277106253580922668758972843463722037233403658284990009222691720758526016380844238264664982868007199901484207596836138213695580098543166,
  14422888401307188885647191442253363359439918900457401139201714059958481842778092021478910611233049914201098047790882539173502151630200869403339278359909848106850870,
  45437127323235690909873248807741856398817088970360304538771075587139100225268739198832665901620725563223328947529004595652044448087596,
  8559594619009103216116329292299200680185443017884571258662367108589538796913280565077871987539488,
  205882678803600635991455998654778816866097481999962519779563026965,
  101503735470131696839624967065098,
  4201986
]
def atlas25Chunk_19 : List Nat := [
  162049546649470353141810722867710865896146468795060978256343333610330599143935433526429652881887960872702406514414009514758293580922783211799305459910758489913781166983018358943087126729820315343219615226992299901988435118960057709647702003303356258099651502167924104964717843280621149898866062160269559476801204669755815749204035498246423408849186163732728244689291068808779816734403250765839083195809183888654600695702130581220141060062958745847981806501954419865685660,
  75866353083741569631738586692749414855767898463573575569593392241807986939980644806942596536592995678772528751321715023893944436816369643099592576906078476298002558972834454241305872294901415802039345277749753298170678893139953366354031568929260428311875397806892095121759120544106696888790890425100537088975264620285106392941786642759120052763365442912074731221777595240060,
  51909865268638384526973239898960340618961596094219258011301698660681218999885340567790238061390414930595896821786440623247216688223469009241640548887296623099528729323761890062013939579635984481543665624000082413698838417487266715585658850145370074870233613268513057584701310393966684872674888856793211298127852451396604000876,
  35518171134888244900805235075954947941945196143343676391734060090388914313464774153017784910335580938209989310678433836787250591617253946214413492988433965928434656624017707340115535493410351040643535185952258143943478219780803500715374952034406005098239844767174372830113435228,
  29379942556120124948613272566156737938171831486389283313595894394305482867882253292704388555981222025191278960002828209123915625157016707290907965680673577054809543258971158696306804406430373692050606626551973658305225204740237589884828166215795981946452,
  23732928594086142906376680434735410852215016923007360812836841128733466593774992437125700701395717203055778962444731194262558241661048222008653963720088569162462857874135632704364865404753644459234504557141433092492037449226827,
  727175100862689089136101807547062646800598667865791396536744013954081883166212724966869606184129098227091977013622343250784692549542318862903560744439418334327938158202012283415959315358270,
  14422888401307189016760630555764785490933333774485136706138092767489261622315310054541355337947840957065086517923004915865186671140695121267552395534052212959362614,
  42631185817249857063072802060291680228399158256545300975679771320778660781855512680698881678873797319095308683215815380005962473541164,
  8559594619009103164241344197693101242586709577529237509724714096896920442308751888454866817781280,
  3222508637397718709930084001109750065110601310014904144505364,
  19033948384581380522674403010058
]
def atlas25Chunk_20 : List Nat := [
  158251510399873391260513138009408518973984606788211881198246099665515368937942588509493697705616043518302455246124630648859239194576769241270643499356251442624956211128488706333528642883729172263564759624363723897894823882249397619904098160242209321172794455608141131023451226613112587631867860487347270914861841726601672572714955802235451993140423196129049732232351286780559526628115710207007032005554436190921682259040797596332289012857600331999528701628378655785627,
  75866353083741569631738586692749414855767898463573575569593392241807986939980644808131524957500987671473837768608027028386201671626518287140292828860062338977285684891416211941283439681332705528907672584346248773040696308291318107189815850108186946105995750627028525460856686358579722663305572795102954394726151530466166679726477742836371435088023648352507140890273788202620,
  1542850251230973840459878596769014582835808782942111330416418686238348225763315308601890353767562196106718244667821659924860275528785311027702275645271843095953476507193884691398514568338307733010885203232030000999185294841287486888489045441648005710979478461214490487211299732154519427371223321909430393148419194495048599211628,
  35518171134888244900805235075954947941945196143343676391734060090392097074944945831327271388498470332265676872422644421404692187935342195779561355800777912332576357732994852321227291521486753918873420713621574094202263435541389194831739643194802071548642637542229423156372298332,
  29379943403598783855474839072405056618555129085568054858023107834065138752593224950263217296485128449351114496148556913273535016395108600302990802493601284696124302185484557447450289576280445341920425021542088406558797414341744329524028217796128237686356,
  895021273605586325881118759018717046729441840137182636296354686991475432154409668794441650383337304942114700619640276454450610242947585646659270215781727351341672451331896310886052736400544102653361340606934610306549217146977867,
  17436202181760622200485339714400911427676487829482862254355627088617090611139802811983422003970753951994705679765014479309417090460210411020883404570209886601890931727512414047194511838782,
  14422888401307188885647191442253363359439918900457401139201714059958482079074288586408865737057412257412059593605753231036200422334893015038013861372741511862274614,
  5429916312417173507914586448172127314817309743865028213245097737021681828338356295776455419245349190030481602089401947158218282,
  8559594619009103216116329292299200680185443017884571258662367108589538796913280565280182131232288,
  3222508637397718709930084023198528349706437925827535226013204,
  101503735470131696839624975464970
]
def atlas25Chunk_21 : List Nat := [
  565487079953139853432788189192130262169655413189080084125972534143524065746536318862751208466187971319827452555565960857458946964056216981259011067242727538340003188256510257696626659732045675525799221456972089836755630254355579637712534813106573066500783449068129156372925098377246044601877269949561897200013703602322432094862896638194679784621757989121275477241697763765502231550596874087952531287831486330489785271492926050717079808431032186933972006424384153,
  75866353083741570173625700321833025078743243934570520449862284635471292067411118285792754251963844329879719748964683094162969616634957476869463454291994070083229623154092756483455439747935999644057616913277815228259824159089673897036099283416735615683585464685199375495449749511644824709563725821283349075377360380183275398052873587220710686769911734643261425818248314621564,
  51909865268638384515737657806070871819256966501816859185646869636074566432970767099184965518245415263875212025225266839456848945358021377099989246492551104930703327019880557958417942488022370982507125031047365306149102661399183108284847246554281921022045614437534782690546064043192808242217251347839102658437376393684923190892,
  35518171134888245116061293361492406977301272770890516471785729318994060334523259300451030770285494767202427690403700071068914240541324258457929270965290259117122369754519847047303125256990634857287161565963321946302111342631272403980739863294768583657991685970167891894133067356,
  29379942556120124567065983023737033865346946484319342528459484708375871379079916938623099766495403038378568305575904016243945740537904828822263524221558016970269492347519227727988596867799130340789545419914837780717977402357352379084334122522195345922644,
  1138030120158269802357509207749103433281086199738165858739519732049567379401068628673500343828958846605045763865890440390210449637348256921790025036887883053575948935680084363071601498383436888568444170296550110350877451973534283,
  17436202181760622026883068172609962346074109265203680897844827304283779843152670213214833520393728844515749481648591159693838367165860997203008871424855195808920338638304151797023692675646,
  57598401724005126928969082231453601403792135565480713583506835762259479755749140233532662195040089243414771804721814805708145333293815269300245434345046076511239734,
  5429916312417173507914586430654874686979414601954176263044209143699738110372172506442387213168827533469307036929754380585937450,
  8559594619009103164241344197693101242586709577529237509724714096896920442308751888454866826181152,
  3222508637397718709930084011505766254922742770872391022160404,
  19811273050927201422853080585
]
def atlas25Chunk_22 : List Nat := [
  147383204102398261185781596275511097606928586897139192166235564955359767867717376726822888378490425450493063648913457213673876668438227363184801524685788981436218061374364296119062716324897624275053763291900668174992856728713429865499803784863030394353383146306372605035647068948610580163050697960406358063369857341637337798535555883007037897861178391178333271283358640799239930591199622200675978488236019945241039501835847083594463889143249631378784416435864,
  75866353083741569286901331364353768505800502124901496159423831937517177282850261079875888111252926193561413826341893771982735132046443414934560102844158664337345520178212670013028101501573159941180115544240836089893061131503478196158771228531360150215674683466651211774558230978914714005871727641602007266211238209283166068378088986442400548446528583488605470633245628436092,
  51909865268638384515737657806070871819256966501816859185646869636074566432970767099998463355359916685708196688395304189663585046445996141919737743789893212848806662375546495854759603068976918385476968668043785044872481209358410257373039505901861775343308552042761491556225633281926906482821301162382380087891141842558527737452,
  35518171134888245116061293361492406977301272770890516471785729318997243096003430983432456440893512065146674976385008972377021828281937876936170272106491968810278089162568523394419498265144284798021524608403240115463801775733088453756501980954681920069887616535541814800614546012,
  29379942556120124745121621172118137394772924607941576363628941231525069011876736048182377321782811056902945862004128421372578801992298715930917921774425835849320057892587605192440509739173546501454956308369028073770526012011726108652712430489689481927252,
  23732929422118615467814684966992030634874645887507407622891640020940742332610447237085941459004616513212132312236454422506160550659937182154735452096018317276838329001777741837355595864479956470744120535264344257737269926675019,
  17436202181760622200485339714400911427676487829482862254355627088617090611139802811983422003970753951994705679765014479309417090460210411020883404570209886601890931727512414047194520238654,
  14084851954401551673577078511071293591967892938517225209307895793836002108520225425537505269280036912474974623834858675348009346439163618770567508080292003469877,
  5429916312417173507914586430654874688038769505092570657567305039442496814275320306995302284494325510969689699810829550126892586,
  8559594619009103216116329292299200680185443017884571258662367108589538796913280565280182139632160,
  194609138449880722084850835110003743255486822496001019149815316,
  6054664703873496427531784
]
def atlas25Chunk_23 : List Nat := [
  143928910256248300475069615769028731656515030444227938273531451781279924388939024664909264349856691466804651019961740514523408060750729949968599015073369870247455509061987307427830096139348341883700511467262563215017405930684484630661375763809214191228461656029990386582409598702524597960879076738599305649401347369455857195923715310368687557124134721328288582112141989240314911878345424635543910106392168117943116672097843388195612617276551298996787387031,
  75866353083741569188375258416529331590724747159187258451485442201909417848849062633377989203118049410180653287334381397203060986308910513917340810150714953421403916350607187538226606317447906176426120300592027883491576760997927362548736292297768206744832017249850733679369933887782126477139800218372871308564366016363923231528374627254618738711203960393491425433724227948156,
  51909866766003565838421782856798738867440809318364560990373234869495003778203663500825175485727409600755364108941893137704115809510651025538248184356892291273201931721485293657100841263809448567603825768756633806661888919678718390312260329999654234249830768658559831869197534047039594632611773054479963567303454479349488156268,
  35518171134888245116061293361492406977301272770890516471785729318994060334523260076572843414015219799697716390462721638519349003868869757222171100041508226364461449328607018656485694841412934549182067991705162591826910760668168324630257837522516257477073572667899083423215533660,
  28691350152461059588440945051618632539301026678277146917236472676669762046087630381210814161424812741712474905866449999833824675139523070973274247829733432892619839833865462344545455172233750515948427779867051330859523841199653194327549103834042956371,
  23732929422118615467814684966992030634874645887507407622891640020940742332610447237085941459004616513212132312236454422506160550659937182154735452096018317276838327375556631076704504386232755456518933421133683273205323723973195,
  17436202181760621989143443924104757654898339821216503922483291392135431820938618692229288037427270563586943297457385414169944162273724224925250850988462269478904269669044410811226072501822,
  14084852232892518099571853160228903044341946712400451476808404909793140370542156687385540049156034863515546015998600553395593032272798213236914183784991646460469,
  5429916312417173507914586430654874686979414601954176263044209143699738110372172506442387213168827533561282308142355668401129002,
  8358979120126077319685072016879286119827920993981925181611097029191204292677873088089778933279,
  6439523404108058023839415261372711818845141664055482038369812,
  6065290028459953129262600
]
def atlas25Chunk_24 : List Nat := [
  140555576422117480963107591536904179650438280460771639853777794657210536964295586619984471971127255670042197852054219918436435201006417763270905186649388665780380136711818604714780847795293655759166397991155732495480182077484504613196462888013495125717985746257703223930922422268790005792727785404587857307605957605715801201217953273059181792078801844793522053389000282583204692525445220132977438241677756054629149183503348076778487770199210010530025110,
  75866353083741569648159408317873146468850829665700800202373977067153696252358846193307250441032231835926373622619296861474395763175568562692470144041858863794317601019265597412677154432555170454675534130694268481972089445084284335887363841755784185837918679320111779678324936827538530537883634488214584922957887410268863994135829351521859997865534529986233838093012071091836,
  51909865268638384212376158269251072966261432609001156213720551048605225785062427688597837098444503564524530894409195103589050348438926037614405240287117252935489819482262162674260496172403478532415844857999406966614206906518695370175155538644238561714668366226155695690840329823290555988569127962396012976443868415276481527404,
  133083842523251429807191061403730323721030376335942330221605853146704819389193135086924479860095163326746212015924569287413248795068657315972020382547239320433716939146228888975900341157162387931786237663805935938759365159113561821636245986175005445827879894524823128238259703388,
  28691350152461059147525374046618197134127877426093107937948715535523311893632731384709291479429374510921405677188421180228387867838226914695834875832591849956632527576330362601221719204751820686961413232691807552842218588335902405951106590019317245523,
  895021273605586325881118759018717046729441840137182636296354686991475432154409668794441650383337304942114700619640276454450610242947585646659270215781727351341672451331896310886052736400544102653361340606934610306788910686015051,
  17027541193125607444442486081824631718292102822578255368552504803375467831816239544605439516047787003389628412448948933189621828166018435811276547374635476586863953204350559619948125757,
  14084851954401551591265136695595281835907784675755761331033810107325345812587625611556866161285917060710025319982695865502507584248105129276352801728793190011445,
  5429916312417173507914586430654874688038769505092570657567305039442509368478791080356829905562529636535922614076875631497315882,
  8358979120126077319685072016879286119827920993981925181611095746328899620404386020207759071775,
  194609138449880722084850835110003743255486972534548504900550164,
  6054683175387368083439112
]
def atlas25Chunk_25 : List Nat := [
  526650883213747156255681243904073013454070221689703403131365469259885181007861061983802950544540937377471066596144780257507154460151738523612185501104625642514546329344152404052326863988189056993862120255999229592506979188766632004558352576775566010156909263778465509173261648098531023719757221349751528175135075248826995491421743136199264549462164599177248449579014252921697613400411699940825252133802201500602830978375524018745472979590087625580482198,
  2794031363380212154099838234136590418954867175497242186645243204066205732518056564883508060543863895355390269464260482338796174280136451612811179688433714819289780470297148058979366097391452548658350100124522962724334505585770575353912196918007786005759358786353178103557071227557071382718540545903553676261410530438504558258173614611431362942566951375763771794289136925307,
  51909865268638384526973239898960340618961596094219258011301698660679968088557011303054791353881048595796390409022889557224002168663539702714001811363984349446487011222365868190140523091243804414106765199117640599961169123970867794851691829327975769491795765425549573073368930702009411526829903917477205831666638871083272388204,
  35518172506176791688426595621651194887092696615674427605113886017722255868107687630311959106902033928025074262250448924311105927358938813349116548664588008385042238403277319484101537690362806536796292311678126993620178474945172793501188913802919189161981827372311134146490547804,
  28691350152461059321407833175896618549582934187442945667606387921411200206910875046377216936473264544581222955201370006845460424276844654760276676652323882517805925032452406694714317127753872886492553556442038167960724345142622198670234956608149763667,
  88925449803679504045064691739381028319500998618420138468549355865414157717353214834529035654119076726165139907544808387415945233713364326370587497230712423412775216898237366512877559325370076999644611709245370205963960851393099,
  710131934436219813609474421432678366016209636587686910680414076127033089029504614225458599789188572487394508802365569580844426317912420764554258539491619467117127107619152620523397768765,
  14084851954401551676625661079739253229558082473984114847262133224220069252696213077726914015233212590078329675168683021531537756482433884443778179118126161665589,
  5429916312417173507914586448172127314817309743991145843453027550771963864254527008024621605338828736154719521279317646187169322,
  4085015008437871778905334851538304149912734693825230781965864542312210056408201107554736670,
  25716502706331422277192213509073964457370410328549324843808276,
  6073554169804975008386568
]
def atlas25Chunk_26 : List Nat := [
  134044243261449318038251604549812955101579715442306258174326876336657234230124836200305100135573940285734290479281776590462671961299610730463324831114732889159243529753476052383797303607979317084481228842984835356800616515171704113005449294526935564443619464237692065778847266584270706186651535552204703952134517590475519428384615013971555771363054124082571987495433551841623245392423802313659571083375023463221797338641556832735984413968567373460,
  74088235433341377122681347970540063553460199154854023876818637339327433659581170200969486574183441728398163817348323334143525016245075661005335404582026289839717613388618823832777130207871702199405353557429814399622684173383754758941830942851902880688063780920205150965071678607515117048063541294573205293387215298336856038545561153694647111460225652387917001615000477307,
  51909865268638384515737657806070871819256966501816859185646869636074566432970767099188934896658705839908888338000008038197028704325911763105979274626325634457748732827953257529529948610552771837766413898152213213688151063258773718729050191650561854672811171507510266836629969538508530183166865437969670804103542332778201747052,
  35518171134888244900805235075954947941945196143343676391734060090392097074944945831327271388498470332265676872422644421404692187935342195779561355800777912332576355299228702621988217959150938467200121903658317132410645670473927263576660850581736772644953572188559324577209637468,
  28018896633262753182917099104874422324297485402390104162763465854144200610288401963736362995866496502827129819725928081616374521934866223665210747748337147737553678662652880598737398732987776906827608413578435905556192131295944892870456317596155474,
  1138030120158269802357509207749103433281086199738165858739519732049567379401068628673500343828958846605045763865890440390210449637348256921790025036887883053575948937306305473832252589861684089582669357410680771335447902586440267,
  17027541193125607444442486081824631718292102822578255368552504803375467831816239544605439516047787003389628412448948933189621828166018435811276547374636759449168625477837627570769312317,
  924722833826742439927999319570915058204035727165027468654187785445406489095381728577489197549465650536507527851024501695166456605656150155686924579817608720510517,
  5429916312417173507914586430654874686979414601954176263044209143699738110372172506442387213168827533561282308142355668406380074,
  4085015008437871778905334851538304150709704744484398595881804571852052442967839748506256926,
  24128396094427724416328669866356509496491234585008222184160788,
  6065316580557456194682376
]
def atlas25Chunk_27 : List Nat := [
  134044243261449318850619880234626941347540169201633109906938357026297712221284014856631258630464794085771033485861864754975127435726571477855424778736523165508595937208292113324334755965439545766237386097835868009777795193751175393859079611227341323836754630546885378562955919749391212666742057990363442077261486151234466601981868928631729391368396858891997829352667861330352441174651302587263029245238523126732950972803136959425172400614362058388,
  72351792415372437938643638673186152361111209522084597239301467569958966458029568952529493027376132846644500676703972392275914121118963396847748622070649630308279618752554843098877471744028378216203746586249212670551996045210714515051566362624437566443016855176244994918238740761674875564349141161643594350806935662464973040066221598997880937229204345834635058823040634,
  51909866766003565838421782856798738867440809318364553695685286081316600887274427541416982953749637382455158738557896440197189815136925218733085169220424713799144340331863777030898810258321138773381143883978748149439832351240777067916931862806987866373209915448055406334677356263548250393013987393422710218883575289123751071340,
  35518171134888245116061293361492406977301272770890516471785729318997243096003430983432456440893512065146674976385008972377021828281937876936170272106491968810278086728802373695180424702808469346348225798439983153672184010665626522501423188341616621166198551181871716221451885148,
  28018896633262753182917099104874422324297485402390104162763465854144200610288401963736362995866496502827129819725928081616374521934866223665210749103544204027179920391464622760778467081591134940655168997308418856008491450317877755857932863691296338,
  895021273605586325881118759018717046729441840137182636296354686991475432154409668794441650383337304942114700619640276454450610242947585646659270215781727349595530829636448780494608730460635300294693388507077663375419367260950091,
  17027541193125607444442486081824631718292102822578255368552504803375467831816239544872284129500375499384904226137690913248737963574382506028579272922907443706470846029737276092164329021,
  13754738236720265279433433000806201323928755665261651171876634654959184496667949696997557269318628229333017394820102675960589860970351579158629301152942919220,
  43332221339265712104843042056446014642504401324261012573602329928668123216714419957923011571759393821226845610051529424249044522,
  8163065546998122382504953141483677851394454095685473810167086942569535442068235437587674654,
  6439523404108058023839415261372711818845141664209413670440468,
  6084179494391431710117384
]
def atlas25Chunk_28 : List Nat := [
  134044247128020375743689656398440596694907731086312710113045965493307258332828130243332438900082145419066526408783061330981348685740228644785002748894804012789720016984271431611830923312659878086077332708246712244099267028796313963782327988626372202134846158187752493702846818385689155061389285382269877604622768349802532476931701641153867637503860249621948374616958370409803929545699834085957488874321159644837018302629926307758402602360016735892,
  72351792415372437938643638673186152361111209522084597239301467569958967643399162525641512152060167212164716349584991919985083019782019502077182096648056572597156080830463805428853561331118098163097290640101396522402072888524031704295044412054628662551635631654983200143995096106793111296881372775372448734156773091285311476051412812235457765882805772911531105747734138,
  51909865268638384414617418969202850003288150384620537336811985369060415627051153342440245448650067241481519591783976251089976458535299588698370938983737912665663754554534619174059485261316010035890688242901591608663007736748278195194678903749804334943004071594907335707900473644596676446522949960021825501783248590190739828332,
  1481281841551956264192333259777278311179360912851009927910677386029460293475530936793343340212950495544063169708603234602276789561497584367038970331677459593724186505555712756393919009131715349603733024402553896895449662217423621685549250799626327319281751602590612005769312061020,
  28018896633262753182917099104874422324297485402390104162763465854144200610288401963736362995866496502827129819725928081616374521934866223665210747748337147737553678662652880598737398732987776906827608413578435905556192131295944892870690513577053778,
  23732928594086143183766659993590417894124734921980041077331407973948232152080344623157045886209637072903131617771789589956448124468468677829428099087702541344307628476028190614800565905947006185715243511298931693758217892734539,
  17027541193125607367046772022030678540129890292899411203725521302261642163042335833973953825394803424677127239419879803169881321273148183191949900834099815038290202121173711370005047869,
  13754738236720265205025291867283302121820801214017420779242887772653591702443802351615385516189521140827808756880464042081011199047929763953575084017135390260,
  43332221339265712104843042056446014642504401324261012573602329928668123216714419957921634108848434170570593213256979103715692074,
  8163065708401310791199989138977921082103250257038530729899375972801650645290379769953664542,
  6439523462534557553181233132234306212502829462431981557696020,
  6054683175420353436454408
]
def atlas25Chunk_29 : List Nat := [
  130902581310009100411725390376003571560900154913022505091731956582661882192895995708485556269676354956395381141157250126092010815000985485283853463509667444893653290875579211777067117640846665498116371862871790295997864159498778804697667975224240078201061729041972402309352436054365525298332978372230000318924929495832645570525684145890157605070502965365163352150717454694465743409534919055489545530039796911131598393425923354021338788354759315,
  72351792415372437938643638673186152361111209522084597239301467569958966458029568952529493027376132846644500676703972392275914121118963396847748625570132886194685248076258755641930175884642784731388510506633355584656694706105440571206202012962016640180747432494030263266347120831490687875555310691647451184292763049564563942889501668183263301633554206770982492718513786,
  3834204283854042519892670110483713659516957720630916868011091853433147756770158930082464966483202187959380970850503367093754621925082484654859933519527181296686600947396463137630976206488761563155844258866220144707693476610632370018804585468874316481609448781781152700328664689534985698969439373597706888559719662869535353451,
  1446564298390582289250325449001248350761094641456064382725270884794394817847198180462249355676709468304749189168557846291285927306149984733436494464528769134496275884331750738665936532355190771097395531643119039936962560759202755552294190234010085272736085549404894536884093531,
  28018896633262753073755248092400583138796755298919050720653042515159484271125714242880167460380248545821685231629317558816785027185768471382651245930265478473273952711260119727755585160890449889610755110050593313322479090171779693311627529315739218,
  1111357539217060353864755085692483821563560741931802596425312238329655643946356082688965179520467623637740003775283633193564892223972907150185571325085823294507762634088188939289309169786800868733075544346367940757273342369354,
  17027541193125607444442486081824631718292102822578255368552504803375467831816239544872284129500375499384904226137690913248737963574382506028579272922908726568775518303224344124693749309,
  13754738236720265279433433000806201323928755665261651171876634654959184496667949696997557269318628229333017394820101298497678901319695348170604016935643397684,
  43332221339265712104843042056446014642504401324261012573602329928668123216714419957923011571759393821226845610051715241718320682,
  8163065546998122477914694768719783546191417872282093387072084576897019903907576570307427870,
  194609138449880722084850835110003743255486972534720028718665236,
  6073591108329118697012744
]
def atlas25Chunk_30 : List Nat := [
  121912529049449693795037819422784793713037068874596157196659554338699096993446346100881291519792637584005288231593463605867288909085351518173264399577526969255505380663984516601455839962003111132815522979096217207260868326712609552749279892696319679518937212058178919749454646481073763529680493926851688068096361104811587998238563802543443936854919237420481891259297475829479783439029549300889538603882919229124612220293296302090882704,
  72351794939697799892553990854567612714283335163335426474231106404662219092715449325956761290723183612022361261588098213415582964101515089328344372428219825949416467919209658288010379368230910472809045051916562608463051253051886804291514645442783409685567358604038335974717201935075924265129546765450513987425185073672646724960064727743990991499260472314295385824693882,
  202445503170921793401208281799321010319112083825864178847897272094114145442979410945323511208352494652486370966552341807315723334614968822722887823847710172619501898461586794306206241212816398221738565921617527349694230327203545757703692847549277350282802185918655128575265303424487571062078583126332173677823413042065278571,
  33872767577064747847732850107137643425557992084118924874895320659851317042229168751496427639752456240563232385891770283779678912309988330985581108624756040633535209701961743178202199749873882092602573267916647175309768409741334431751493357810294915734985734547655270338138,
  28018896633262753243562337085836541552327084167424751628521863204503125202061401412477750914524672406817600542188837897310019945582856108164332692043285041521294848664504303412806950320072141490715384332462927898399144868303341990888901324812645970,
  86841259223538458715331772900879962449561636995518133637880983330581021498190491696962997661001863197835876205977773504988619100078708159226664501764372646941909217694034157417732768990259233439981963377450940931297438088778,
  8321322536054269057025530362508793541378747359326388798461412925182231952648546907693849072871932509713858248164426701640564042787145497766252587631878476513037405415360869649352252,
  13754738508684099706613137851786038129240182336328565895320707919719863643107574890024941454253940296401900406248633352925383820578904505114174007602530904628,
  10850575256497212364704144812093234456201136370811909515900521382650583578442323674672277111654573035712867605653883861530792490,
  8163065782465697988802962045914149074909198850908790724239939241590234261131869560982486558,
  24128396152854223945670487726833510173079267104931630815054356,
  6094804818977888411848200
]
def atlas25Chunk_31 : List Nat := [
  121912532566075584094223501232082159453882678541333653004627163221182180070925942566948323383332667998789953716171168099191480619756683740693008757166175212468915576195532986832250502004771877260352387300596740027776165360406879666499960866191370043575122515518180989827951468472917050505021404071104341390229349829438547857582311475791191178008194321264633632752422224667833689808865946503510365718266976850493505136126106328677486224,
  72351792415372438831270241450013277586530367618912123639288611715470328971260175130558541495407273007598911505530494146160460695528488996649431714307281668432449705768451410082135856590794754401283316177831914524325178509513778159395022089212647069708027116061467782919905202704686737167976916976229904068323125797549213387645990676373725283916550194106720858692845178,
  49505105274809250369775445753165122813469854833428248582503194461893621857615248774704900282140174163699352288460985984284256883010639330552373473028703500763465658440062651663734253207248702809461947399805953128357976136558609343123022856164742550810692682689049768693808192548097449818860800236427471988367582503636586,
  33872767577064748155658345039143485653646903327526538953290003950970774542684674659727848816105959750167666525021940001566912575079471744728646491319105653011361059890523623809908538021181251884201613217099431315898603475624408029824888281798236314488437828942632510413402,
  28018896633262753237497813287786900309800630136655997806944856309328317837062009377004630803785600478848019291523006823001087888200774398378789569598230115469492830607760006535451336379480266722486692588288385384940783966836778776521170309961552466,
  86841259223538458715331772900879962449561636995518133637880983330581021498190491696962997661001863197835874691214040877321980789356416732350156528872522901625953997798083934293810330961217051750521673173268865812991553934922,
  8321322536054269057025530362508793541378747359326388798461412925182231952648546907693849072871932509854809941167668929611127354223593914872041121216079562119767315304732560698902076,
  13754738236720265225844860054292267417878695972417735674837705182934908020105103136286002110630778379599634101545601431154792562742290165308938282938274599476,
  43332221339265712104843042056446014642504401324261012573602329928668123216714419957921634108848434170570593213256979103724091946,
  30586375865710158110304836850358007113358565778059604608217646293397782679892509603248750110,
  24128396094427724416328669866356509496491234585187442583670292,
  3634464583833076589185544
]
def atlas25Chunk_32 : List Nat := [
  121912529049449693821425062410186857366661724155740657722106659117617657454419796188974510461825638265831969277905154970563189610095759937763875898697290994944133470718870310071560478060252084644253521206847441518232746657840214453760437497709715545210123133735849234702438823120994177352194830803484458326567006867425002023320328421153058856020188846766896037806907920421787382942078401698187787101719347425509801883581556675886190224,
  72351792415372438831270241450013277586530367618912123639288611715459739453840638089962257171704060790538312533001630105791544484209840676693313165920400207082685362010735401013612164666922181782367504895901709409934885081876595105814031434215012331805283563027782235743634885480282726780825428176751099638490421592273804033586677798228162604893340925168929031657815674,
  49505105274809250369775445753165122813469854833428248582503194461893621857615248774704900282140174163699352288460985984284256883010639330552373473028703500763465658440062651663734253207248702809461947399805953128357976136558609343123020936261711279013626948668792388173341984189947594668806036616015926582881312091147882,
  126918642543078832442465840724691919647878385800172547894568931195738604083931422763503614739681952559873707367221378783038039156100762660364542261596737133174257191939252177161500205386076518581550725968314627776106438265236914651895697280079175617774633981434398710435418,
  28018896633262753182917099104874422324297485402390104162763465854144201069333672381681965890165615937148893238660046677734138520408108740721924527877813975544936218485088383140918672862227549918119592048992029150172516432384906102378360280094621266,
  22633484453283446281451128393412498144363529610561186009867884046915691190061957088708433939122755556873226467716998446788195156333068075123277989610029915988289158372616266599552747085904455477011593755842930974476972617,
  16628458196411726019963365314281866912394631662674077508352055472046355304508046430278749527390416995497683996532176692567990066568377378721949753295543710399578735818200808174579260,
  13754738236720265309204747148182864481990314916000112155529426976777411379586145583717689468001184169998368823406917013214392340314876840277127128045045079604,
  43332221339265712104843042056446014642504401324261012573602329928668123216714419957923011571759393821226845610051715241726720554,
  8163065782465697988802962045914149074909198850908790724239939241590234261132145538405240350,
  6439523404108058023839415261372711818845141664209413678840340,
  6065316580600337152347656
]
def atlas25Chunk_33 : List Nat := [
  119055204149853216622485412509948102897130589995840486056744784294545624644431585096152170083581812416309648927269585477645073027709564308749293891515350811574633188651183572578391598211666206314016960506829981072088424794800522612492462808046998967056046589139223155605760023204420948365640554950186124672520258087539365222694963852738378851413410664374257311325901357249715421807065152385340721182242815758020461835784421366328975,
  72351792415372438831270241450013277586530367618912123639288611715459739453840638089962257171704060790538312533001630105791544485940035712445261514797301601303434162531998492534557684086646749683653574922749706611157940496494961018124586101123134212639222116432230527196163240236295958137965118197466034774394192150026009466498308918017206577849722981507329089532345978,
  49505105274809250841239232915122871774932206653808578583659406322888062198637860482383542176625016512196476658628988157855019353430791567365687293779682188117543918622905077833432525887125185982167206037566297146349191163343663131269055634093425196271066686077320811235199038818563427633721251581401193351629793273056874,
  33872767577064748155658345039143485653646903327526538953290003950970774542684674659727848816105959750167666525021940001566912575079471744728646491319106030315344581312300192000260127023745322199137496036722146665588393182602407459289726732674215101911419959947550510825050,
  28018896633262753522530431796120253672938262245924978105780915398229230643488280883441783659412411876256802742835185748191223580205585209564134841340989739213740337533818331406486575098500091060832414058166724720725788753761611952365765561327156818,
  84805917210486776089191184473512892425813078915681901397075761736620044848348830674496473372677107186982018652648423757226932887175267995023714133157904234841020958789441615925845102741951867887676499244381547561020607049,
  16628458676067648714671297425927503564533933823029713070735551842166810690135378937250041883356185332601569527350508481300344049925183104544989065298304759899385523251918408136015420,
  13754738236720265279433433000806201323928755665261651171876634654959184722017563425454011666352665192997035592656853896175575659117596640623105869937077403188,
  10850575784014121135196531003503240300369725449552620589748386135898098878467250365224748045821814454533532566453754828908399146,
  7971743698240353925399161749055741802513097438073126034435032961655723236821116219157021,
  194609138449880722084850835110003743255486972534720028727065108,
  6084226817090416208264712
]
def atlas25Chunk_34 : List Nat := [
  116264847802591031857895910654246194235479091792812974664789828412644744250156767620884307905110803737117964081209302462794792111152420070675268739640295778806186099375121294188563438190818104751681738428343042702505627547103867643355736147947106715184615758215989430774449567724044555465712064572547297330946076787851181067345001203984300211122273995483692281282229378129104371673494740416839906498390669662702623460346380160654,
  271096575088696472641855454057462925510699767664714316270029781153717244659094937526076957258169342773634825560963867008933935751692666863325385197764945575416756978136080728048241504430481556765615322967998120858021633494206104964205549667218641811436236303560339009173142924007450184041730224452843660979441442931885536994068262095269829978664190901195652929914146426,
  49505105274809250369775445753165122813469854833428248582503194461893621857615248775480712275848309217174717605967811765349946066329707061284097732688796911177306272144425461937018542358498902627092963745682604231557147247886878490822697673716839358500978469906884549003263241882401066744429974714021960400881759842995818,
  33872767577064748258300176682957746610283824945817160104037366221276509800424423789239517586241761095085814964524201563486451303583873161912375436610871517256763515080639169680694459388285802016435545814245934607703631907119577028648583471853134943178925218152129635552858,
  111894623271018374863928363485385650264786103172217187823830399078372236621683069434844205774563790706964409639644475651618345390407934018462743883978025031891311655455801486474890071491730181752438405337322756719606212134601228684741047649424129618,
  22633485327118922879644853350307161287087694756734101646665036837861111328191403804658312398017097992241925923897753969721127960718957890126312661417151484602883132005060245668937199931178667125011301006673571174770500169,
  16628458196411726138734689490222294327063296981474969655531307112251744047807576758283041451526069623547384304657807372378629812158206569874486199137090585751043760236141548910165564,
  13754738236720265279433433000806201323928755665261651171876634654959184722017563425454011666352665192997035592656855273638486618768252871611131154154376924724,
  10596265108436375824646015984940234270823265814680321717525322773776230986951275646113195922140247296662645924472610610638377,
  7971743698240353878812253659305257017339309284025093083944836721659563893739834323949085,
  24128396094427724416328669866356509496491234585187442592070164,
  6103068960322910290972168
]
def atlas25Chunk_35 : List Nat := [
  116264847802591033040643198793492124197095390913137376952469965977549383516696633294049207803085191690994397821669313680256121109077553553123238801576871346209975409183885506576739251678630729978716457616638444082413718752278886693685195468822685975423804920977913387501268863627725206594582871460557204031818272246638116797918555356539031993437109047995252477350934030811372004752845800136056404430145590790367056469848677302926,
  70656047280637146240939694796087004715390971046780698149859748722535723152430971227470681174893794761562174024378781925870790269269089600941687918123005576745928749608074007567975692395197842609008214105221945033353323067183471257463052293526526412496186919464804801397738825217931044368640497826670972218952118257840346333697115731240436681115128527380948943805049,
  49505105274809250369775445753165122813469854833428248582503194461893621857615248775480712275848309217174717605967811765349946066329707061284097732688796911177306272144425461937018542358498902627092963745682604231557147247886878490822699593619870630298044203927141929523729450240550921894484738334433505806368030255484522,
  33872767577064748859488047739584132213442937281519369701268114992228451094729853821316863938908630482039289260338786647646814796293526028726905940992858063510452884750111657119606744292904525765309621452396493884599172821401618764497666155774537007843963499697335825027674,
  111894623271018374863928363485385650264786103172217187823830399078372236621683069434844205774563790706964409639644475651618345390407934018462743883978025031891311655455801486473143929870034734222046961331382847917247544182501330345524143496018005586,
  22103012598438647712817621337166571139525288170703802177648084694575353295856070091841942395554604254333629389949752173829806137760798763562552396582503298170768689841510504950471665145450048290958061561762617243995720,
  16628458196411725944381613302764334511845595989159581253638204396739884924846031087865189282612112719411257069745976370283087227805808772648388575033300600623330275508958702509770300,
  13754738236720265205025291867283302121820801214017420779242885661697896552471252960541711792348941029693699044196307848542408164915565256639448622923895541300,
  39703385734232009447247536908846080405634990170611502803508931957524047161178331751554891206891718738853270879133117075607081,
  7971743698240353927124598335753381885760876366761113757884471778375598412857652236968477,
  191743186492100950322538613020236433358953783288563154450,
  3642737957568340439919112
]
def atlas25Chunk_36 : List Nat := [
  435635400178340412937506431776468496637390035755587722175757895534465136240378748274243816936713824752665851158343233261286770222154990366136618200547833572211573834354692117228087144445973343238980959640441103137565390037077098363972032398282104490170729334976570302357185387361959721933292691412771624315235007577721606611550055668180075974404959402752699593639445592868754238840151567316534637345505911252431498221198474481294,
  69000046172497213932388786199074297727514243828928120319562626387297579701599823498138679726220147431267577984694692617415939472843963337135813575780042874687960305898239052163100866599244717706561069229955260629975317921751679815914276515124746693114299305093048213253095738836689250884985274347894075655314924414817633278265346721851052227615010131889778343544,
  48344829369930908564233833743325315247529155110769774006350775841692990095327391381547754181777513831737648719200181625277594612313382155829565291454861131509213170099404987947824147501217690026110818007220344422923868655792239862017901919122348368258926930331877805520385288447847152688556320442236008266253366631017,
  126918642543078832442465840724691919647878385801115271596503183971500805444344864170889913403495727336536876638124793203214180151497930746948929548898104945657718640868870051919281831761177604659603287394435433694030993736557876529516017477877696579108373748194616667016794,
  28018896633262753182917099104874422324297485402390104162763465854144200610288401963736362995866496502827129819725928081616374521934866223665210747748337147737553678662652880598737398732987776906827608413578435905556192131295944892870690513585453650,
  22103012161409615552286209169633547820768623079971825892662660169215120556814746860581189896626381362969432072456290438487936269977938832841717605449162150613443793776771161212496719051958208200547247431752597404388936,
  16628458196411726019963365314281866912394631662674077508352055472046355304508046430539339970215210448618070533337588782469470667553107916043534446213778053289819842092992523559270972,
  903049642408928163992186835518471736527378639809597137357605259224029774507208719313954294481900049352058132667016114936685992778961084136413012284978133515828,
  10596265108436375824646015985188459350625053629986182529719564408109895525445084805304351750357793862788524034457691569747497,
  3895773895681258944421133866040058435173928481515729207862596800625048202216053147164,
  5997273516010547078996352163490570912924727112249873,
  6054683175420353444854280
]
def atlas25Chunk_37 : List Nat := [
  435635400178340412937506431776468496637390035755587722175757895534465136240378748274243816936713824752665851158343233261286770222154990366136618200547833572211573834354692117228087144445973343238980959640441103137565390037077098363972032398282104490170729334976570302357185387361959721933292691412771624315235007577721606611550055670291031669554931952143773267363286172979888348552835723510073240379638275759745624682291714330254,
  258537840927788231508117155129865939707175712265700588358463762808521530987403577681656079663784571081275904357746189951545286680392060227979041798919827111836828394813910227039390983661353220412233702708156909062680533963157711030589686652954563666446686932701781444514675721205847193254280148307082327252258400249861907429195043486207729847226599967452815167096,
  48344829369930908564233833743325315247529155110769774006350775841692990095327391382305383081883114469897185162077941177099556705398409236622264763779171102616479394420071794623636060906720414862663188008778949761113040793282925098740311885847813142853814031986983594587310532144728702345510029469540580719467003812457,
  1379551218405325211763692330361603117714972154098572142339011082453150575492094212019204478909215420059918584030683370868001868539953217252193922485855836042877460369426489580789505512576285143945117503779524841248476563224032168915075483545312962792144856976229947948633,
  27362203743420657458493958288854394833789677867828125014630015189907626682492743811697698040901477509101627224295016002551157385075955958453044244491600278960410780242255637839746991121416292610393266774367040237060836929795762046735875329159761,
  82818278525865992274600766087417566728173863406673164241612947160815036148085637508302570974711103925563407693102453868755156820118028644717693221166922975171080187128557332692953749216098210316559152041399518732343880,
  16628458196411726138734689490222294327063296981474969655531307112251744047807576758283041451526069623547384304657807372378629812158206569874486199137090585751043760236412028774780476,
  13754738236720265449129923639778775178582470151312476436965314179065989018455658563913017227683049680315582438562954124757796354588781730937386690019223158324,
  39703385734232009447247536909106821034475377068431396946012760811279211921482824423069955482030098623684894929840988833462825,
  7784905955312845615107648895160626326029170356262494274857013803852249734908053831196,
  181243883864843027745234626447785406611382004371583505,
  6073591108379696236072456
]
def atlas25Chunk_38 : List Nat := [
  116264847802591031857895910654246194235479091792812974664789828412652629988364085134243989022526149470228631011408978238619667189946955770826999716331812459749115875739364462727681028207472964529175929262339267475123557955499082990334894660780046397743923537878701085471699235271045321832706841715458451056787845748406679288028159660552912059991009611372378936075984177708686255136166847769521933572868071240821652590406169280142,
  69000046172497213125917670699303715542373995162871775536972410861851292141045870339326837084862244357233524631640957861584098433416635692077015471552916360157906010612923668239017260946617216714756868262633202988324049608841647432381297198740420023761919892021075195166543617785981668419435067438354439105657805605257760041189270561120859742651872420729397972600,
  48344829369930908281706420955482006972899132044055644621812320359614888005948092498442006389093122970801341249057273476933176022431744297607247941463363592452825810278078692661840930741656085972130154127254529825052439148089564750134158449847473354744416071312647029469572314827973540861689604783799511358555284101737,
  33078874586977292891648871229488781632204794111559648506143809593277905362459491408588926369110639800804357960690697306090304041967485560434165562512303013141800639778807736845967716728632024576083906313668964594739945173220646359825634281683868399490318058773965198937,
  27362204532696664198743960887570918182428115127205899784362975353435742438391991844645903721903570414847800970215869055384336986015651934131040053901822571359690560200702918178821252264343616871089139041995712003259730911200627991486367041055313,
  833553516869979282730369604210105768152924105652778070696028589263069845879831974203178333475568615777524840663783509707498001160982610328736966676806777111572839740041546813106213450804859495398925003229579525354121800,
  16628459004829036614859134367040023594753844035351288734054090577583902210438222571454564444256807989355904740327890664987163786372444653910576448512010425914389734932134697334500924,
  53642691787337071196147317282346637364283330333866843565839189814645312499021310576733818459361874725124586191700598975371704747242681001592656070688159283,
  42316622401807169346020788706598669661969960639588818455833080771508719981898310779438042921592225845179826903649610091021865,
  7784905955312845630272618895562247854016696716868287143002961876616917223458121307676,
  187249205558692334299354114277574641952103303992737297,
  6094860221134604412665352
]
def atlas25Chunk_39 : List Nat := [
  113539890432217804524151440172255778417957079480026063692438932451139294536268660892621885537908074989919819153466693689923071217802680580106810107433727913774089310936615352147683352196592009750023039969705247513261501050286562696797102589808702170400821801329198218648745349125074002453759772634926892880440094605844084171800467933102924317917711322587432238514812175025678969397237104643964710276464856443111423608188793485,
  2602144482899654800165293956302656250963795162269139836211915317984489474928059209960985985159747205074308691047374608310680998750158074882636945404516267416848582582662784496351116864108469713579956591616359758109288485650798475641925044461191849968111174169748435696625987116170126572976877192908300246525736672054721316950417177139561497456746934276631139547768,
  48344829369930908574697784985378701816277202306519502784406485651321679436189133024825520211719953078586971768199363311029972665629852286273615259084835973984084102532235782770570854741375711200858247651828118227386073324802208500776152898862935387987453272031200652079068991078072610801858737987910589046465828287081,
  32303588463845012589500850810047638312699994249569969244281064055935454455526847078700123407334609180473005820987009087978812540983872617611489807140920911271289687283991930513640348367804711500081939759442348237050727708223287460767220978206902733877263496598535768,
  27362203743420657653932713499438704865213326631476435171063891047896335709730399113804463814926540502525194510820161745998929836933516624654557523951560465477177178069174680033102289821840204664146485759426449609508038584333682765694156031163985,
  833553516869979282730369604210105768152924105652778070696028589263069845879831974203178333475568615777524840663783509707498001160982610328736966676806777109946618629280895721627966249790634308284794342245047598495538760,
  16238728707433326356564964833111419740763015886287076635617415503242137479726041492059288550141038328404264226336976959658243777658986310494023751998515694031390297904156534045243,
  13117540585251107448299270445585208960488516964850548945082047685055911945253747488847890273287901787136684536646246150671781706099083350504911822392882,
  10347914940354549572124046173677698098821569195933337064866927387149488438200202930859950368215407109539210858314535538216,
  7784905955312845615107648895160626326029170356262494274857013803852249862451406835228,
  22471319972004484772988287607539919667403432154271249,
  6112513693288649581399560
]
def atlas25Chunk_40 : List Nat := [
  110878799250212699754615698484655565506983109036657684327939632505212684791757663884292700257743336624478236958318458196125168710525502152671380914965010057085016156794790037356186698044019992383751395166593986545953387906871276732117696777379364863222292629528929235695764063052583885530285785141187412374483698234204169623001257391566222374875586444673114501393026195728279445786769594358970333688337835629072375584132748,
  67382859941290505130359894460595783511440581794209244171372713897993992169122630102519654939624651905170046968001963769472747076397310094282351781081612991121985454037049467012295852758205412396051962908279674694373320092495425422016079207363336728592931626927143275714216010584566671648183415425429599347920329378612941806167424402892581179271694712633542263,
  47211747431573152894759603264966128171415190537861103707543159058988738885734493311842060426926774770786320157976761398231035144800618917219250701349540395206697424178423571104550469070298529766258811362456117313914442032759401808403492237441863338363379777253332230832380621772729510843639399958724936824248077928,
  32303588463845012589500850810047638312699994249569969244281064055934676011496103525653637383598124688158092240394327417124576644590770008310001776445922793176997810704603597202081523247591516837184888565120820741710222828867852808462210157379118988935327772804065880,
  102524063220118381576172050272580936071843830936350816568423561809071604436304247366832810481044158836049244296177495930152736559621347144049722530039160578878667380018557522999218296728020451178823160094202375801778454741180682864415600852905553,
  82818278525865992274600766087414934009583084878595606833081798570918012547215654955562962278004987487287127590476976325416926647632097651390345833162015854336934530067814078052583108146437370984059081293341355040058952,
  15858133503352857536679852774395308029027553548011380437505919407585923991944557254544932479076984815475236104595816428535933890751654055822261400134383250216506290144309939770,
  6564366028427776334545314261147465728129743823533174021606824383256343664180231448119009899859038556727358793293105956888644772273127815423758472054322,
  10347915144957398266255874985293197530100845522148751677270823021265850573194605123157417892715085250647115160617783799336,
  7784905955312845615107648895160626326029170356262494274857013803852249862451415235100,
  2930854532130723518939779761700052636626492913168,
  3652193078097625049796104
]
def atlas25Chunk_41 : List Nat := [
  110878799250212699754615698484655565506983109036657684327939632505212684791757663884292700257743336624478236958318458196125168710525502152671380914965010057085016156794790037356186698044019992383751395166593986545953387906871276732117696777379364863222292629528929235695764063052583885530285785141187412374483698234204171836498750990617716690766321315541669150428244838741227008013748369332089551514912007293887366039604876,
  2541156721581694140786419879201812745081831213153456871300698552719228002859432822227525376132565629955379581100951765928399412841951245002575141996597917404223863259446396167713252086642980929044233653371086767959318468929384553948262258640282116771207263052256668040891898003261408564181568242651504855067527638805158944446712808864948896614734288500763397751,
  47211747431573152618853926714337897434471808636773090450988594101186414068308684080509771864348752901173184813532493629817554709406000290632078067835316008254712705349686223302579033927398521457158353639897001782277772605556215576302889111179173197992593819641256864716379213699192910997743754671679210311089144424,
  32303588463845012582508930908076215736979506622717136629220233696429390901943883403340210469499905215467273112763765109966631853919786839024328781253517494154703699691507224117791020333825060471109653559530914615222628132660810163717675060140822764014376031054990936,
  26720902093184235805094086728893796498799874720546506622235424776186008178328039760569388572593371897956697044371091400000250855839014831789227430576377260916313579947004320860813469470503343329822547102246619048360969721139911035163869097552,
  82818278525865992274600766087417566728173863407288320160044916052443107947593824278098325305460834100213455625440134139007614859344451256085755436337515884208187060217588092971115838090095146192392389330334892270672456,
  15858133503352857612192627286831304760266092912573804731295993104286384864638990067355637677063042594671235765345169963530524724486467794814167750096186309446476210036480687674,
  13117540585251107632848165493888427623579357989192400117983807814741237955072745547607146247657340183198732470818072533635017206493811344661989776063026,
  38772837631085946725827672762545000396127920088487795706551691364769577305838214601127823444230194080911397342903434644008,
  7784905955312845584777591464165290055995419222680754964789879610995667864980306956828,
  5856712417979049881832375159658760657153053820432,
  6065316580600337160747528
]
def atlas25Chunk_42 : List Nat := [
  110878799250212699754615698484655565486411182205975508370199039852757466591738008163678851325881294784114260690244150255751437371232677776573724166789625992300110256764010328035110867913546903441104878954181405350239171328066926847678075771645777008607295223315167490638886031884789351672402363695695801949629646394373596215992290283255028787777144918616301952744007606081914435417009079981516008311818431449903970838908556,
  65803571865555966668256258956886224369655983102424758944199736624758740124916193010476029510187920865650540396658445745084385745139082607099907019865576903892615172255823238719019602052893222404421746057770220585151173229728907777849723856747156442934295209806969818795572501624054225256778263927033110745740613299780815799862620241976985877472677822729846,
  47211747431573152680166852436535177983764738414494119039947484644262173441006502436144063155475553569471769653452313950724610434171443105610465504971624165758458330745613222764073131045235338366991648078315261045345059239647371992778127477475118221145403905189005616971384879984169913613507181735632413037143527016,
  32303588463845012582508930908076215736979506622717136629220233696429390901943883403340210469499905215467273112763765109966631853919786839024328781253519927921004769839236125039978483887032978291983245359817032099854699280724378783985106921834391259160421877891993176,
  26720902093184235799310506141459369954872732292800903334599624208894166682121820128611033243067849129982057836225601564991364633863238240676801020011328397422276152580327771327877921017008098252337174584342812731504723564253673873765503251024,
  88269293802573182105912974645940055897336575438932190662063156365745868154685527876440838428847110400831868050570650662455500530498984278186581711673390380348384584796838604885876751098153918934061069042634423973985864,
  15858133503352857612192627286831304757323849992302112038584030943568571687842715158939120584712990017862502892280949182791848124155283640446464784423817104017546826027432008250,
  13117540585251107601616814059311569045288100619004705282475781830261677552985302149446720557487279581496374264973387576778974717981959767046239353962034,
  10347914940354549572124046173677698096901666164661539999132907129768967971991844781004800313451786697993805372044123049512,
  7784905955312845631957615562259161997813355826915150154184054471069920325056301012508,
  176995980336760769282455689890415436143927738643984,
  6084226817149789840346632
]
def atlas25Chunk_43 : List Nat := [
  110878799250212700522585544610641267998870135225622039772667786400281121001899693938546411903984087020951751980031738611643473975629960469497132416860768770720646518460494452493548395723627411240727431227249702306616285670734624683379352175143911957364542602597996787140611834491188046859973337346212302517629222091990046958278771444735121738146067947808969706969785319110542898449554968741505848182934921357995068582656652,
  65803571865555966668256258956886224369655983102424758944199736624758740124916193010476029510187920865650540396658445745084385745139082607099907023048338384064377576647765413910683651815491234384706795487212144130041174054081639561633166534158605500288747870257489399540179705183561385866796796706773070580810678000276970651866239678693486051932905117702774,
  47211747431573152904978305649783888492458205377460451937896958643868827574403450219556172081757766678307589617382190733427707681279152623314077401450035130843832131379136506611885600333374717969588132472488396706431712231252156739039211815295835339831497335967969386795965811599680283986190173816318934615689285224,
  32303588463845012393726606274826688551861658327965120762868591637372535001254569425625296742963173830744996732776275549808535459247052309164756803330217986703420008361885157648473759548763588272453180411688803851031547481527978399112311090637313675857256547128196696,
  26720902093184235747258280854105398487374768640890220797313180784362984285629655803428996082178589346720819301343849259964346429762712691941462276499543466354493851545249903082838913639010778889599792758803647818810559974823289962711922773584,
  814017106318339143291376566611431414211839946926541084664090419202216646367023412307791341284734976345239102210726083698728516758772080399157194020319118273020351308634323059674036573051620600975512698466386255228487,
  15858133503352857536679852774395308029027553548011380437505919407585923991944557254544932702483929651705961430710391485376433181945999814448018636680472132930103857940535447098,
  694477128594435000997173963366595456570832349722726512646478276067414187457124980553932040064261488052070154146426473906560270493915758562748846061927986,
  10347915144957398266255874985535604834594778935533381376679262117294819849067465630180031006208783069129418002400089423400,
  7602447441281469528379814742053066450086607458916297856941762605300391336094723611,
  21944648410160629661121374616738202800198664213008,
  6103133594858862401306120
]
def atlas25Chunk_44 : List Nat := [
  110878799250212699514625121568442311527215259371748725447407946685763079093845068060052836548637850369552386562994019927210405331014392393645935093656729425857801527833835763837303394331731471737136511270205696803992605189064821410369283799365761006328537288636878746922773218541273284462804945640811353881206136685978559599300718646122026368128859754379055784042177299171362681480293190183920650818087041730147387319533196,
  65803571865555967480095424843978687555618642017099885960568473561097861394282677002191614060763889035660132781713850041489566734360180236199220165866384810058196407795509388652534389957492746747221392077256304323293757010077404683352651251690254985589548099313809329720180383550144507534835605115098945855318434925349581411255402818295533865545777834638966,
  47211747431573152618853926714337897434471808636773090450988594101186414068308684080509771864348752901173184813532493629817554709406000290632078067835316008252669444952005776601700181700233192362533983502322903048552595375027809118976325370485144599878001069488650843344697971415839362947979595421050406732621155944,
  32303588463845012589500850810047638312699994249569969244281064055937570716199325928239392343033170677833072637790800374547890740615855863267070410171520354821852914910557548896795166462780805039794144313405759531327578341310763862765548854866038238021213289673932376,
  26720902093184235799310506141459369954872732292800903334599624208894166682121820128608989982670168683281178983998436235896740263725664141943075842780799990964949588839633742556208671597073248552796583719370586721915842184898109723082544385616,
  80877225122916008080664810632243717507982288483081509953253886970301178747965480850043704417535907773148153169059915007081459369583714901680745651726026690510948391346292716840033204285669357925636659727851805527623,
  15858133503352857536679852774395308029027553548011380437505916973819622921796828353753270418750870417158836175772909396284583219917833491009944180482351229285440292134496243258,
  52385441198571358589987614533541638051057939779166839419764833803364562987325498610091619589220580786254478702832616186886430417229180665617828194031154,
  501365358512730662244309274391213101179910259611842392756932918540305232388567438313375424319662602752310998760092434697768,
  28485782319409920005411689030339948007239555733333904862606568535228988788922167835,
  5585396101167622907252375696198289795845646,
  6073591108379696244472328
]
def atlas25Chunk_45 : List Nat := [
  108280077392785839604116893051421450670323420123022957392772499856208212906640737895746070803246278070954572485023459850619353457495961404103104713969208094110885727568642510276812536819668584271969030078819992674985553647488232369865976411799999620006061865217973879328416257839691411206230581339958400773765590775619429598883726824060362029003234575953047984542538764075473297083279807508774014654001844732745199893131,
  65803571865555967480095424843978687555618642017099885960568473561088230284295275932856618211830264763683146641598459705884619766698186621009114638621008568933592530860278763532777634292303193930571609258452029331481785980572805961268735613215945522672208227846248906620090586971949226590915388000129428273952631413245458416162157177678226167858285620428406,
  47211747431573152904978305649783888492458205377460451937896958643868827574403450219556172081757766678307589617382190733427707681279152623314077401450035130841788870981456059911006748106209388874963762334914297972706535000723750281712648074601806746771894585906108326924349898132507487243390593792047471244148215400,
  32303589711024680298966446227178671403719542118482811570278396191244842946714641248319784705838204834458405696068847577690672485331505243583812033343372612203022289034631575745244424697705477716950820023774328541203593408631761843481571226041450417289508393307470424,
  26720902621519916699364018579825838790332897272337325625523916564665841059889209203704322655157057723905992836089514812339303356580236720655671598913470960150685344761949556072786657434697833224979713922125631092366546465109506138249493483088,
  78981665159097664141274229133050505378888953596759287063724498994434744871060039892620805095249909934714993329160073249102987665609096583672603175513697939952098038424113981289094926060223982349254550515480278598,
  15858133503352857577868638985914692652748581005915345237510273391274256033930680068487795361012049821652306453133129101498273436425560529919515963839501648672576453227650760250,
  13117540585251107431263790182392375390890785190980659174764352019249096463911632352171617106144212026798780995122704727032024128615618317572218172739122,
  38772837631085946725827672762799629916479860418390036080090586729764855392073070725654253400420018187192280204922840657448,
  7424264865219922623422233070531168038787645122531110392854637251468080237776410,
  22305510482295090015049718419996155815398926,
  6094860221202774137769480
]
def atlas25Chunk_46 : List Nat := [
  108280077392785839369751095281681944850796151722237048512141073025757258979236215321626162180382711119088617338562081139267408094582899073930493785969840574414180307756315863654741804737069567285858965237003190625721834234719384398868296953730631181574952866628311188827232238672547420847649159823759714483536332637636420506727658302462250377210965046368351023189279079170109409859752090969320012456213676807364405779083,
  246560898711956244953267245416513385493446075692844951971496355827828913676646783525138930953774043160701660497423353148976628591517228748269429670472227013680122981879961596113869930162022960635220276016855990197060378224275757351698850636763784841882097289667415039800767072767831244783334377773183310188329624648962957222050446844956756637900650108161654,
  1669529959193063514534487806396031258838249775344131981596517244020875387080346506494936022115604845258048858692191249056264049683858626691764424444766771613791490663677469623095386018988089246469214331445019978723908129226161541278021506020288422230346003075813160875948812764349037624116393598042455291925939815,
  32303589395657652573347129437911729725880992306066738926066507121894125562518719741334025356769331913749538531862084975440294508907137757871527067427014341435013556497743607190125272426427464397623447742310980255417050688986149111736914656617656494241785306775830104,
  26720902093184235799310506141459369954872732292800901228852134999588315808355340363506918720040894011352557460330015967370117080879949949625768251035909762830250578486339085835761510197729174574539893614818834644162133621315756330373433265744,
  20585034987669971887630575429563724616935082628273541237526875955028218712133278863492080197845187278509843894333020188897651642690978305951205276339489032218701260721955118850871440309837150494148460021506629,
  15858133503352857577868638985914692652748581005915345237510273391274256033930680068487795361012049821652306453133129101498273436425560529919515963839501648672576670930957241914,
  13117540585251107510761973522360672456732096591949569850472857453135150845740934614707607584377045263390150016177987455481791515980216103603813895638578,
  501365358512730662244309274391213101179910259611842392756932918540305232388567438313375424319662602752571842746910102273576,
  7424265012015267340029812784430688299929215879309168239978476752004690429467162,
  5585396211604165918191417323329731497561614,
  6112587560203837801250312
]
def atlas25Chunk_47 : List Nat := [
  105742263078892420847549830040973925205278223998672063900311295354756691704526353184459798405866429964824338309818178320946245034583787951832075258316658742683613415517904838905670028477019829852904822430413346894586728062811592172222877886407394876259343671666556479117105974661555659633063303818827240972568364249157366098523567430508882864424621691701681564087421142703579598627716588517515050824987127629903564426,
  246560898711956244953267245416513385493446075692844951971496355827828913676646783525138930953774043160701660497423353148976628591517228748269429670472227013680122981879961596113869930162022960635220276016855990197060378224275757351698850636763784841882097289667415039800768992670862516580400111793440690708795833007112812372105210465368302043386920520650358,
  46105223431073097584961735557128593814227465691115313886404112215351428519308697229939375970644208280862276535698190416305056346777969467554790292102577612419269154494725609844874761890140611846437069382137815593358255590031829731778376961770197647760688971591928093418600295808491387387579144515328387377348199,
  32303588463845012393726606274826688551861658327965120762868591637369640296551346321409969196188813783201102806450247805321169463802338165091362946430703201193350338711768660996418052939962172823146406869263693451832625431484369310500986915444286614383933066456350296,
  100121155245955187575758637162965717690949708013523597542939862286413040881531052498008755211752517747976337087298947980438217402192788128525379152728259778474203750515808902243487884547002459598594558204602415286637704330768730617674618375760,
  82207185963702557707124366095233760678522824718553750461026240480827044839677892510258442190333372355282183783660317456773948418441213926474174216085477155026406594362890911182273878807345329722446453797666373,
  15858133503352857577868638985914692652748581005915345237510273391274256293741095790871589996829829355513428364938178776255184129543616885567259067235994229583376715141731073594,
  13117540585251107874181335670164153001284528577006405665091543475757859325538048597649739193213028034020580679473924280263350416265000436741867462213170,
  41324826564264813814473426471287763341767539687098455523274492940926484357322569120544963790617408051933424710595322354216,
  7424264865219922668416610300311243056543093086469246674265291109272185695374874,
  22305510482295090015049828063506783866469902,
  6084226817149789848746504
]
def atlas25Chunk_48 : List Nat := [
  105742263078892421488395403370528760420237714963889606828879394390835504953760469228876890176730875710044193521215655199393647480926079670850412836745646254697245186342751746818061458548465229374988767308669614053136034402842540422587800524699633779224829669363138778118514845258028164954953288049235518968486565631683491741872463680729188516948181393013970782266874198821390634437423417982850323373710168008775700106,
  64261300649956998532561278621948990544652561808816879556488628370548870545854671242951263752637658600912917993628380691245289923079903882068596288145441897360520447243793035623168278138991740343589301509885134271998725915347972102069304809810474988251290632624812313700380454327194544947848990054885909575677952135747747868289227272995501047466381974133,
  46105222101145657602790349351776358310942732371584187267456717850311573554096912019686293632337136472519245365696141595413193697957845528555338932622686709801524656683876121642441996479007707151944354787225395616611882812713596956512713985269931073619660601892113679755092499878947173377995610757991588309073511,
  32303588463845012589500850810047638312699994249569969244281064055934676011496102819774960853724673840772473059045023611423779803354886333598123447668777097639688117628356710199389567839708101798612152894566657243704862922937120096098664184605684051339719684114103896,
  100121155245955187575758637162968900452429879617082056941980705218251772855481690015575540945310200094931994736849567634891418555686788897420580073142575448943800040093402268533444753356608411244799065049065282267870035207953240703914318879312,
  20102572454024644277784508785438036121166645061722945351444794301068003006991436998362869728008473406754945537823613213829631723319424770112667150814116475719230634099604991994149859276797636481490958159428,
  15858133503352857577868638985914692652748581005915345237510273391274256033930680068487795361012049821652306453133129101498273436425560529919515963839501648672576670930965641786,
  13117541222979918940148093851882788834395409511975205500077027814944569323320258702204006001993560777187516766240748803029534596725647391655003586308658,
  5057003640026947025130117713152314244750341961117625481490240566152835367594074929545062792644675386660995248837727783,
  7424264865219922623422233070531168037410182211571459736623649226183862938254874,
  5585396211604165918190360221536696487919118,
  6103133594935828219432456
]
def atlas25Chunk_49 : List Nat := [
  105742263078892421488395403370528760420237714963889606828879394390835504953760469228876890176730875710044193521215655199393647480926079670850412836745647345877947260068471644197125922989901450390949257109550005657296021995988742665153854123473180514105409691072692190092947598960604702217739797302291163811594570183123439454516106214698977356704781650410943801976618211517958162375598100214860193218831859081917618826,
  64261300649956999283646034262212270617032650698840730189869763690324108769744470248127989215981352544638866544416819342799428359460051485463803238961886363659262360309098671949334631149721955228559018314545230005721737312976039833279992033291476064721267914718821553156710665096197596970539672237089513270743832799648411866570820203999684599894292321909,
  45024630958150055521825720514619729456397827755711641741741746998968739208194765198450402384837897492891173555232999453542085908943331875045136510724575146011792264407521056885020151277684194894237435078874373279497504023785019059367788588720472203651964636569552444396196959901908171486664698079892316622438,
  30807102645726216138117110894330367640256466372672129139837128560403266003672501628650796934476565866286970526763925592210318950564643950864271111021576866743223062569856499793095460786450851490090926472186704071571059992889513703438768884999854640252129499734,
  26720902093184235747258280854105398487374768640890220797313180784362984723409340268785444154897323548458951224002882650121820946128948918077396896526586644729149136257502999226734324299983157631142593314427268085359025990723864846563880734288,
  20102572454024644277784508785438036121166645061722945351444794301068003006991436998677904242684175994384066680791901909474453902738361792597010473725691272834727606425612324608919538101318550915232443665988,
  15486458499368025119169326024337014488003493269416475347738067724045127674758040121088774364000251166100971684472455989922052074371098140137722901196303391597274467569228345,
  694477128594435000997173963366595456570832349722726512646478276067414187457124980553932040064261488052070154146426473906560270493915758563034719089331762,
  40356275941492721536050589807746945547409729402755398837479138680424655989477802028806539353773402208993763861485737511,
  7424264865219922668416610300311243055165630175509596018013052435940954899234330,
  22305510482295090015049828063625531126451726,
  6094860221202774146169352
]
def atlas25Chunk_50 : List Nat := [
  100843680457012578454502218658688919832717338458417492881213005935697190805343269370806691757803484460325262865014991424619273604038172612631261422757041168764092463671985232286761407665113028875607383439424864948172127259360615399187167779691543404700868004153721922792844448668950094443678698784231455374025457246991406721418990161611826312792533619441279594389098691959471029264103741754658754858686378675848,
  2366636620444892105447519458086986788624740404219792104606235914602156731169142594772880315904101012233066913765810212053730537036388409326388632875492719378530851806929703958065483799803052962798842837448312684855720465005733588662242757752800469073659985374898340591128820556459397602995455491031990251566774806757605582891695954711128861284567311988,
  45024630958150055794695192003044022076090054871998264253518065112946565809313583620058824269958145827518632850219445190081637682338811818547760531986670523733862734637954898982963314976745719833871234285761242968215655004237328252121915328873664714188260234981722251154488616569775643370960541237187216150118,
  30807102645726216231469312954648327477374391442769738299864335405142364652805939648932978876693378965761271469568056603281048686388997486494531982871987126833813376907200263013415465453698437756520277988780551803978327821826168266714824853498324322815674682966,
  26720902093184235990168665526795610219934889288551206221742081101461265341533592884574671694264199709497260264472814205077079918880387328764216331983945767067555837958178398469826454904140824867330552499439892196785193930013362075873199248976,
  20102572454024644160304979747152679807234987986778263788688749297364486800283365356101321805995542653846908942759730500215820050230269693763363894350911209862187336842548632515431631813140851099426963328580,
  812285626125991603394452148429637501604102398603793382565479698267409897645507973044043570286946071598455115828797288747725959836746790968149958913321863986335686308460523065,
  13117540585251107431263790182392375390890785190980659174764352019249096463911632352171617106144212026798780995122704727032024128615618317572218181138994,
  40356275941492721536050589807746945547409729402755398837479138680424655989477802028807822216078074482480851570192459303,
  7424264865219922719838627716598951834559027586039604454592412891449403017675290,
  20928047571335439358826994530427460860788238,
  6112587560288500200771080
]
def atlas25Chunk_51 : List Nat := [
  377853477827959025167533390982383061252301160812417364435421667808077432403778057657479586336449562454000141006404729598248605453714748224168946198443245540749401731551851078652863652529726042736624707727752457305173039873071130290889456089837498599940860401706614382491667255623814319695212947444095724240421015369092929503312552616955214725378751466195215657796935001995183971427838559909727051947386886688392,
  62755176415973632112935580334191670524445947948086650576044691103832137470453584226687489468731789594373893109782050139452566757285206528773245350548716373566967655186307685801785616239835433322296984651943840281069531485401675868992494101916915217874974864656040347884387064220108414597221121173692222924105339566101641392620282860526506035616885364,
  168703812855278834673906806865423508477177830474238426447386673035642147316207475243736474886740542695636458758100085362623628567544639187907979686681938572614294464740849152793147816690867567835981331788830216222564872771128117179567675265566160280358020739546105186671846346057769240020853448571769805880934,
  30807102645726216211465269656008764655134836070605964908429467211173552545012104309359114926213308872144793688979270323226370603580518956716924946116926017667903222961802558508435553487544501433355405934286718173498732617021201969044689028200330677179574652502,
  26720902093184235799310506141459369954872732292800903334599624208894166682121820129027742679215626500133253796855742828518057441337023759934826657132134765579155784214653099368855060580966732604517784476230805418437133288061970169871401487952,
  20102572454024644282135591222592990015839596222788231580878309720503245987684500975692592742356071778770263779770076747339225818139166300311696232189309793422377590950388198400120060231184732796554477309508,
  7568198758285024320708116977137973245934287987735286877488227151099847062731484500267332870675689600828949839996094739811005683213002960279776949416136987369776567289400,
  13117540585251107510761973522360672456732096591949569850472857453135150845740934614707607584377045263390150016177987455481791515980216103603813904038450,
  530041102545091203481534164449614416653671115827186647979604645680466813918008897716018974488907338976371849452954818087,
  7424265079376435086308412834036197705162702596597947125919690044238663414154778,
  5585396211604165918190360221667538375806478,
  6103133594935828227832328
]
def atlas25Chunk_52 : List Nat := [
  100843680457012578258059076295869373577457062648817305168820845834273385747878881429690260618952243357446047014485902697934220969740992944612967306654108529853876032424373773971913937504479210235455421998454491407749269627915802093747773869259400277158908728449094948630566449120372712480097966946060618175766773389094450612265717287411486148020103204889033608235128939824210357510576786975362347964698566766216,
  62755176415973632112935580334191670524445947948086650576044691103832137470453584226687489468731789594373893109782050139452566757285206528773245350548717152010998398739354171825522100732150346902889666322798076177462634094703163899687492220011207094454363197967599173004600258883005465791542648669032727803460774218406652213448066605468441759411355252,
  45024630958150055794695192003044022076090054871998264253518065112942531179812861682127965533388718086329201149264143872524261355762991252816873796326609695732349183722540831316665710083001275527483319723958265379720307439348048555493966056987443134368446808028140179036391954813071213791259995942160827420262,
  30807102645726215858060504712864388625856001530445541788954251987753484210979121372926263247566072314442164848416514618307121996693704700761855535162197320090066056779562502943917186942413095888459010414745054847414701119451974363098103014459398115997830041174,
  100121155245955187575758637162968900452429879617082056941980705218251772855481690015575540945310200094931994736849567634891418553253022747721340999580239633492126741283439011571653135591540949313543986256452216968966346142599570605335156218448,
  20102573230146456921514233817933324821225666629173380114772339799832244836067655140128984568208190701669769428059590028220362932315408501905473902675282258026075449923784295752804140927575342279186632949316,
  15123494927316485180187295231324346612350874742683664187131750386371842004153971190407147563605850534958773431574270539650393456034285219064945179828768154108253783998008,
  12810098227784284808793965391608677039465373522893038053964557292932634259067157808610254179391124919350801444205412757357392790344340476149122302513,
  4938480117213815454228630579250306879639005821403931134267813052883628288666088798383850382802732708801234906130982,
  27818146796298750005284852568691355475819878645833891467389227085184559364181530,
  22305510482295090015049828063625531134851598,
  6112587560288500209170952
]
def atlas25Chunk_53 : List Nat := [
  100843680457012579174793740649548697546261005505241009607441616390388954643549090122675272054024469090065169421024382801664136400750031015829456388801891213108499261544754111146604376286692655289231332341559493223906882884805657858338713867268855697924231847642544073630733220106180150886397913915795286342045907068515102889632638571795408557922459369719129786678602722092502930353848038292244616890270640372360,
  62755176415973631678280051038388030022218806760030449698932650119264357976352274207046809273427831095631019261734452241555283147251461212970689047887307869962599841671894346089935855805948041773502414938676382881443065232863774301566966713378740062528428531972150750647413432031021547992858924535518953704874156897815358055190350557213149295710060148,
  45024630958150055794695192003044022076090054871998264253518065112943511984711156004116682056703866220212260079753516093378972810970185126162034159793380476887208547378458744700206389756763710533566558156051860496770610395213249701360349559626647640408764198343620800304671254464470878230703896413281552711270,
  30807102645726215738035780215098084022390039756741638911121932637569937707190102983119800342870155066535858052468250549738661925792088704311398144779300691619968931057539262766017193407326049411738880862088237871645780171246496974051929644785761497430244736598,
  26720902621519916699364018579825838790332897272337325625523916564665841059889209203704322655157057723905992836089514812739552117232807291743438074557859047648387815344250954480541739112114001867032445670911260365380773727015225247091646271056,
  597482940874030875150280723840642075425768223726038967082894606721860975204257912868240364060078547904544458528644298781349308637654535262241067880649104975119732680347616954066849503957992735708626313821764,
  15123494927316485180184432589128508302676329971428624229967886497647747465245044648621119491048174124234869666810993571054365969220072603354512229751735588067054977027640,
  12509861550570590479249797682137979176267213611264788752920717029118517981867580326249987837689903453186177461993885388890411287611364376216992304,
  4938480117213815454228630595182155333295700638088442249784693812027511723462401404267739497058802148860170231350822,
  7250258657441330715182841657810496469986783672368614259042789976906264072729,
  20928047571335439358826994530564899818442254,
  104062153207116947875544584
]
def atlas25Chunk_54 : List Nat := [
  96172028023731782909521946798853180878048369196420610336512999316590786211779688799226542656167700731505660096415263894281888208347576265263456521226992256384482187980993062472038399128536009265642041947255180363203397408460960305958643850721164986714661942889910444039093134165050086020730936715981738932967563654567653878376655257889703858924118200656985460905348257510468775440038530610639245060083334,
  62755176415973632303097374401105689423275147918383999580535032202442842337542079568772956778388918092812422060430094309295999756237831843636421553972626272458770268499260735477741211921005704232006797986763413047738852739534328316654029192680440337078931979380441230280257441001228125855014554214488195443747962809912962685525679920637231089101835892,
  1630400350774476088412585748433624276209228296234503888277848871114136120195650885248960959097270356697313338566593016656507861019393190128676195746842550404093252601247528928804087909168055904755092120551777322972566532447423380154317876972937912335910375182200988249440488247425061339092308846706079898088038,
  30807102645726215924740649042174948036861414193696946377068580680787630764197660377733157505412495199333171652068589318449137162082833060566949761533324459453430646422352706357572362031668884496206659418111761012743766518714644699743068456816995179094649880150,
  26720902621519916699364018580451795022809732957745769944364889757888277317189828806059485148297213720690073794852494177827837788058602319254788661687640724986012513383447976881386463469301077472356728830459248405834758829600329160452879683152,
  80280455042678279010863638764876719412619946014212646934595937969557660976247941904549259951497433940705257601230778766380809002383997975072435757895973784205475189807510655451439334772798173557076615036484,
  15123494628289086922416904885068894975479117113240205251661041807275396860870352789307817088246358001188207606950155028850395390414635449053149793641267474258303695982136,
  12509861550570590479249797682137979176267213611264788752920717029118518186821860058857065875011053497471071380147672149337791469513464690519964208,
  9868540706972646358587751450435802150319290542314300954482263467811673091288937733503599620396040769825123835317798,
  3543185717427385447464197446643136968463230442935142381720459681730669080,
  5585396211604165918190360221667538384206350,
  266205938792488262445317640
]
def atlas25Chunk_55 : List Nat := [
  96172028023731783159312320991391538217026770256821923416920514902375589130286103658380756968452685697027251257406141946729870767346375412571875860001126054621633538495250579660843233951761446593129951311465489623551766876396604796318139357261440561360153099524081357299711108420421314378493796348351161067278428919479168212362370270943936412833617871687991259106787426349752889800557004042629394439618182,
  2555857884624603224614222795664895943002891305969653923355308850637347473966733648495038389252730531928117781973857753133099762472013363475756465071171701128571026979076330962788060255292510221092338330277658317105561018269674766477896021837023354264439032645686179578479061928093154813514483485264032044765505612221368056220029953076549340339487347,
  43969366170068415327610888436175782725431569906513996232550756722520232352762214922729670587713825770136444277282381944804501015109956297438536033774518941803597289388679529083633534422443981148568107277808272159350537632563237266679888452868903100851756778778293316071674501099765704402827045499604606565,
  1254694523964031042636354259558723349723524874296865293526035277366782407163640720699917873306926976565517710724346553313809516603171884755460198435553898928335420686768420255966253091697840449292123142895002130215722502929595219861835615616030702578559482453,
  26720902621519916699364018579829021551813068787131723255525263730174519699472904873502894460302411745840629235571460772593095417953085367879282853839678523619827084231213887256131488666507936591449821189802810504987929439355427312500417236560,
  20102572454024644238624766850709322824609452603977768682419041528781870031315530228794589076758568099481611678060809111692320259454141312297300601732366852320910239710820368005416211404238950728823938577988,
  15123495064533607287259017017211138922479161758955991054549987750003138617226230905771482760752574297477230654613329971926163170724233263667873930260888991960551287094840,
  12509861550570590592972578105269974751747227305416779787517339544545819809899619319100811024051208645763818715150446886928496256246433125972839984,
  293309960067157289392842412331408742721482506960299981022776282654863028864842718660190579016775614502144183306829350,
  3543185717427385447464197435212596285205540560113156178252061878918317592,
  20928047571335439358826994530564899826842126,
  19346946338796095139504648
]
def atlas25Chunk_56 : List Nat := [
  91716793082935126655074086080816180392580866058849772890054369443272414438640809229762083077441064386296136125117719936871861637915342344240861319531898434808712503785693664675910579451249263038192137414145030430973499711735323256241444211671925609718273148583243963546496393029383887852299704732918450859937168256438936660919018415318990805414064080466567098098499964399380922486052254758134091396,
  59847999969457275070855203388113191917385860986952020713433063656342647230566643142385464330024331996543069395188515042214705729502459366048203096841334792553780586462698984224011225736639064946629745655191266932129832994189425476179603769400770404415520712061706989730716868284912737611488368668430683831934426803831717238982182241695594188402,
  160888493399885973619372183671396394285862779601057472420215035485725104391024609498864196687944213362659336253094929424413234075015262051619699022566958645244365871035703958770505811660524612039620715496026887822345968618735744678301597640799485007732225161799955724074233207672994156377651308537056868,
  30085061177467007947379991107744499648687955442062626113122195859768814456711429843429842945668817161569745312014218578048353033575092989897621033239537608781897997461827922369894964315601487884949793389652206634588203931456659985127142019231866960769484373,
  100121155245955187575758637162965717690949708013523597542939862286413040881531052498008755211752517747976337087298947980900440159919444505764887688500720150955819160126011664959178790781394171169051478624499533038375239547136125853862711004752,
  19171307043099064142356482718079557437486011721313382460176243239594668835854764574734112686962900676567196234026892674696029884326995686773594783437083719570152456592642558806603019076985709221920322,
  56666565681797358346655920149552097502816441150712700740711956675731205179897457800562600080116087735841858421019215172094939444945240038674304314227169551416002317651512,
  12509861550570590592972578105269974751747227305416779787517339544545819809899619319100811024051208645763818715150446886928496256246433125981239856,
  39410425724113985875049404109127876511142313869878319177225721367602203114724416043757638882888744611797706611515942,
  3543185717427385447464197435212596285205540560113156178252061878923568664,
  2665596668640067508876909189207191052,
  94532720251131520457223
]
def atlas25Chunk_57 : List Nat := [
  91716793082935126635222530838917846115434566362107489865797930518894266143031039506655263682993540172512448995447275664514577724311662080085800839724221218362919608853982087611803957047312848487375219299407384558242680035097556733289475517292338055306964787653674589834707409653090788567403646559985266180749306898808116355242798497993927107486882711461798476084257940617314276113260284293502996100,
  59847999969457275070855203388113191917385860986952020713433063656342647230566643142385464330024331996543069395188515042214705729502459366048203096841334792553780586462698984224011225736639064946629745655191266932129832994189425476179603769400770404415520712063626892761988665350646757868868889134639041981789576858595337650527587727966006677106,
  41932455225056089269644759598229100998574918948112301764560924016817036252294538158336450521706627908852064090697307275976952549633792702201141210762456271851415448010794770632729355583716583087620271795114047255312348887712337420903748302556606807130426436437193835703034491667945388685753308684899,
  30085061177467007556675566616306722678115273199943006749142512341374196388340877668382571261551989040524794539856023905166582636351080765101465346692784876742726507328235228542627816032583054921726143797173810612254427216466860203539009127248345515117353557,
  100121155245955187575758637162968900452429879617825734814861863180807222560002599852814593383981400463712733040079710495693301287335818588254789860407136194061768160855167334245744694559166643913656883001977762447557907927498890956614100703824,
  19171307422161325024355401269350744567214896311571454225228323861737183844575266044309455600344088226025971400832408215513842414530578509257189679219196063969764673335588403635751503977493915720748610,
  15123494628289086834035130343137810684281693413545239750092911070309152574238599283982184951743018770279501322164403507061921170084394070052946857395784752946106888896056,
  12509861550570590633587856827742848671352903830950232474574762981379525643620271297470951347061645429053517035356848395856828896820644996239376944,
  293309960067157289392842412331408742721482506960299981022776282654863028863465255749230928360523228101886409581792806,
  3543185717427385447464197446643136968463230443017437975309378691675457048,
  2665596668640067508876909197806574092,
  101623196491325144409607
]
def atlas25Chunk_58 : List Nat := [
  91716793082935126635222530838917846115434566362107489865797930518894266143031039508092589948702861210061717186577957305486188746481735358805653814104444656959410024839737389164590231696867728294446759232954885026105726426330866711274006587718450390979677960955633090714347141145999733918369673985337272479374599730630934215410291652011527433898700631965659427463561330235439386682683117580471766660,
  59847999969457275070855203388113191917385860986952020713433063656342647230566643142385464330024331996543069395188515042214705729502459366048203096841339301527936047062701993954101605675644081758221029217235599541142733982616869287411031767346908341932604316459256866952496523879489062984137350143929313398866989834991610498239714079980801494642,
  153435223960767720813152488395120152269717282683121471970832019938499931700978300108305552281981856772869340382476443994731770151288073236999461811757954431063166761978981551504282667056820689900615736213540200171851095338868724120009278763578695616486603048129932346157007801646404223011680595554,
  30085061177467007739004540080248972692247474798532174196356035821078974764324820432602391442027570531491630765651374693423304523671871361879746846546211370862729956981126880458918928950753157770831280289745570387416391561680585235449172728327740031611286101,
  100121155245955187575758637162968900452429879617825734814861863180807222560002599852814593383981400463712733040079710495693301289769584737954028933969472009513441459665130591207536312324234105844911961794590827746461596992852561055193263364688,
  19171307043099064100861327028950999092683270076390074924556970428088008107913301259514406624938122003739451959784661165385858675551157386869268946172033533192633674082691794558039015590328725653163586,
  15123494628289086925690295492965035207103586189558136023124724334305058136796348747971150428607673471850470008288949215217104624170316383042067607497695496070069229731384,
  12216661670479092217296166515343240826288969433848428702693760412977166905916884869496912794321972901745495381879345259659014762021245730642479,
  293309960067157289392842412331408742721482506960299981022776282654863028864842718660190579016775614502310209566805542,
  7080330720157549526545743806455562958971468430047474862346474586822523416,
  21272192461464618146989309079001775628,
  4731014758865235106311
]
def atlas25Chunk_59 : List Nat := [
  91716793082935126456558533660308397500063677079030917565269961264014807420647194660137883484867404616519961734789358860457684256093223571559613844279658801132911543020689027570609971833576709555601774992155878809116547124989653187463209669348001862077140397507775721252725742156249527352114355454650478364160881561222147241278240802826267330763313538730824596461406571109824126950777511365285252740,
  59847999969457275070855203388113191917385860986952020713433063656342647230566643142385464330024331996543069395188515042214705729502459366048203096841339301527936047062701993954101605675644081758221029217235599541142733982616869287411031767346908341932604316461176769983768320945223083241517870610137671548722139889755230909785119566251213983346,
  40949663305718837177387460545145606443920819285265919691954027360173873760174201153713251691795536535087504004515996966296351276922445267013131397374761945016277573280832805702033765778029881752364591100596350972807537207104121606695466942166166374723296177550760439887975214187758903305005174370,
  1254694523964031042636354259558723349723524874296865293526035277366782407163640720699917873306926976565517710724346553313809516603171884755460198435553898928335420686768420255966253092051209882466114504617320270322412552177257653959834988280147723801442515541,
  100121155245955187575758637163623234738835833939975487801078116251628779177648611143520907390311086137686200530994609358365536740183487603975939445464128456471125681246110475633687507354821259914225260284309391376958919583387421899855585349200,
  19171307043099064142356482718079557433929058287418586331251439781668897617039204950342336369323451094047292288360430852721871739361407236607741488203032202550706991325300280165649955554443864200724034,
  15123494927316485180187295231324346612350874742683664187131750386371842004153971190407147563605850534958773431574270539650393456034285219064945179828768154295170764901944,
  12216661670479092291334619300775856205012739255977393920042419296815200565141564807582281142824371590642398238347831606382309939693860806155823,
  293309960067157289392842412331408742721482506960299981022776282654863028863465255749230928360523228101886409590192678,
  3543185717427385447464197446643136968463230443017437975309378691680708120,
  3902462992377677637839664116139531,
  256421500095474528423431
]
def atlas25Chunk_60 : List Nat := [
  91716793082935126456558533660308397500063677079030917565269961264014805918012717874890095680668531128909350640684263178567763106676459705898166524574709886364515645246767605559358021213970775511489220512080860062910502616078760005063432460611311462437656899498161766076911426497699205154882453900832002031341491478573867100921293457125187742331824007157475252841876979023808851884027836642120175236,
  59847999969457275692634925548171565929459249689079921118326159158730535086108536235944133350825622106331259403044759930243724459272306710901326245071224920878095642126814878591053494312147673422954085159443402513758162011248857980904837557920893699615874608873337527385753155759431028725100626183271852267260147959538113503488426465351447543410,
  40949663305718837177387460545145606443920819285265919691954027360173779001989856628021409102715430181171777876219053808544206559390827466051663723004258351363394965463575085505186861843652614455610599321564096041375351337786241584908884360290037548483054886986447673102403545694388302063729403490,
  29379942556120124681530480110992802263122560053296605862573863971475109299133771377526820564753707436948460477848937706351891802405066951916693065963362225593299717525852222308855557658429637884725339318128025231333441398478450953997878076188529442950740,
  794191052013665451825376657120363868174366965324777850612221682573312839698064314977429767191743282971247784607540842245276408411918183501902506715276645023322638208240001512066363167576523837770078092148471473472326257046410688185745039953488,
  19171307043099064142356482718079557437486011721313382460176243239594668833178810439243285378608234669660636787954837433799079458017008524031541600834222072183616505789378898578801363764179497964813890,
  15123494628289086834035130343137810684281693413545239750092911070310507781294888874416640741980542576160328058951336847389662042658308866638859543021163974660548361981496,
  640780374323766093016250350915134386345469136698734113157953151657375685862942781561512313466753491399072564994722169734379773930094279786506799,
  9868540902097128168350100503248624881494852187966972678828261890042679429783429447744306753766882151774546703683110,
  28275593751344371409332839354194451606904908420920310959829793120142233112,
  3902476609718109777022688002320907,
  92317109620245625350
]
def atlas25Chunk_61 : List Nat := [
  91716793082935126099229155815518587176597545272918654471048460203759525489109428574028143999015691759975095453404381580878179158217851165425201795185564958003140702278692780002805642364358777397632244055747064195125223602200721225225600060715819144082003650970692845649504913113210263587541440999447207122449248903304054137671830854750308933605981662884211961952428849993914027602577046701982355076,
  59847999969457274954271505482107590405263165941891892493185638727262576253375475981079971015958945704961061343654769866665797731128880156666043169978673526260879568005989689400561157358871454912065742507558883635321011801426393105427490034943196123383485147065340603387494843830630059935394453093545664389636968557528674664743154384481657306738,
  40949663305718837177387460545145606443920819285265919691954027360173779001989856628021409102715430181171777876219053808544206559390827466051663723004258351363394965463575085505186861843652614455610599321564096041375351337784495443287188912759646104477114978184089005150303688726932936433787211362,
  110084374379293789931373790465143802842060193561301242155825322039011275707926241507176115699740036348590144476114074036290881403340672636872036661128630134150811146766260440914017521259586431119232318470558673555663925982690547359162244260463999734255188,
  26094630950375230221931914896587303210326922500869356247376153109729476841435210745536128986502528658907050098968602792933932060315149113224084254119859214627699627226826623639778605413611770520757519093880835832614630583018013176387819087,
  19171307043099064100861327028950999092683270076727234157170273040699366646686543972192720755680557677056230970698562946415540152957992584683389543967130855717863559037973219882408478815395264877051458,
  15123494628289086925690295492965035207103586189558136023124724334306413343852638340394899164484343846352825737663165915946670099933622049389836200695712702456944484421176,
  646782227414133959447195719337645412023023096586322889334036294433674018324469198057364709735160216737603912266368487762809051660742385837281839,
  293309960067157289392842412331408742721482506960299981022776282654863028864842718660190579016775614502310209575205414,
  7080330924393115125950253328357885079539015385244320076955515762662968856,
  3911336546579275243650141038577163,
  5638863123413509
]
def atlas25Chunk_62 : List Nat := [
  91716793082935126655074086080816180375564167021650025341041908419717860202907260267038247829240193151356915420334875365162243738022623905920689294115294466678773445035569977520983348432528341281295877411890260849061173470739886999166278261122952906742592571006125697407045795503967048009057563434421415438441295035945559477289702328965505056173892579869024122325162628585322821463585908468125535876,
  59847999969457274721103206902333597418068279555095357363861785179472003069758445767327039920108649793114891177535133536915004102395931362374692340579159709954255544829868106355066591729779492567553031379232133132032489297438732449932872587478042870045795696491786526768324296224590751326507625282526998520507395290282335225464006585457540349554,
  153435223960767720813152488395120152269717282683125736733390736205296060084329233488684462844300856193092990527248369590573689150924360145517304217687806285473057832361948402877272874410447554087994849229943450488009686325178095046738025699134103754963352536770262715919869898339235858014921559650,
  29379942556120124681530480110992802263122560053296605862573863971475109299133771377526820564753707436948460477848937706351891802405066951916693065963360012095806118474357906418120686789874988849506696305180463004354666425359233127423706411373538987478612,
  104209988630393869116835634676167415701584986571424815639695524311039817167150852675404591275904132711667948998179729703458347721405265870003722500035562582212790525942855967649392718328195376528470740962198793811022810807918506064940377679,
  780798319167687756113896539085280012217942577926185041320870800564137333476244146477936910514308457781832905614372927689251645209424779821043675249829178899800322132147029229665457105762611686817345,
  15123494628289086922416904885068894975479117113240205251661041807275396860870352789307817088246358001188207606950155028850395390414635449053149793641267474258303704382008,
  5970256123353261804864190945543183012750034621598219453540959148639882144720209741731943011514545864426958229252174212928292031756870092334,
  36976659422956415868594811213060601186528607109608151307376992606630092175352498472698084304585469721491588394257958,
  28275593751344371409332839354194451606904908420920311123721413059684613656,
  3911360067440021665875364117752331,
  5648766253702661
]
def atlas25Chunk_63 : List Nat := [
  89567180745053834430232943027644919433655934647491130434833946546889458904309294799697359063152862430575537735043225760320081158863730181541178245098447478023947718083160537910501690536515271843532054975131051264285824146491107341198380437923074291423105727437959385383605126683061303923366401668965035180820551625899195868859412400931060698659734680958084072085830780071907574125153016339079811,
  59847999969457275083808947599781065008372122535734605502064371222753507069713024024687672028638821387556806045841732028343258936878937507444839004100628280488291701194882185960144319296896819655910425351823716299459203317285032110274191195841639477353800283236784635662973121430721784243278602495000027487464253319614330466026195921307590213234,
  39052642160147511414732095671505555809289503759351403056871698641284912869703039343420796389440924803781862622687604966784265266359207900615721688116780067473581544800539300572472178142744558656897794831116353120104404272718650158844221825386572147397872743602077435559233410786274935049824,
  29379942556120124745121621172118137400223939884452962608524435411555078333109111483246897730049191477270902535616946803411950545311892311908780282734502596043168209600784632644578411349019211842623380809617612016455937882916392380512850886264173023477332,
  26094630950375230221931914896587303210326922500869356247376153109729477268954433856235785307516917527791944554690315088009590767704051677809957906490018568509198928703636287842801467387217609135545410261482027499165866926670918336490838607,
  780798319167687756113896539085280012217942577926185041320870800564137333476244146477936910514308457781832905614372927689251645209424779821043675249829178899800322132147029229665457105982514016554561,
  15123494628289087030438794945641615710940911395914526706775456761762819994880898555750756214843995279395480160617632802658253978878025527478245020699515030856713347235384,
  11930333662577238687122208430998657866814521628332359766554606419926983457391149733601168714381807207933291509593381403501143217706591325742,
  9868540902097128168350100503248624881494852187966972678828261890042679429783429447744306753766882151774546712082982,
  7080330924393115125950253328357885079539015385244319082183541570460991000,
  3921477751381101078862114664220171,
  5656472508217861
]

def atlas25Chunk : Fin 64 → List Nat
  | ⟨0, _⟩ => atlas25Chunk_0
  | ⟨1, _⟩ => atlas25Chunk_1
  | ⟨2, _⟩ => atlas25Chunk_2
  | ⟨3, _⟩ => atlas25Chunk_3
  | ⟨4, _⟩ => atlas25Chunk_4
  | ⟨5, _⟩ => atlas25Chunk_5
  | ⟨6, _⟩ => atlas25Chunk_6
  | ⟨7, _⟩ => atlas25Chunk_7
  | ⟨8, _⟩ => atlas25Chunk_8
  | ⟨9, _⟩ => atlas25Chunk_9
  | ⟨10, _⟩ => atlas25Chunk_10
  | ⟨11, _⟩ => atlas25Chunk_11
  | ⟨12, _⟩ => atlas25Chunk_12
  | ⟨13, _⟩ => atlas25Chunk_13
  | ⟨14, _⟩ => atlas25Chunk_14
  | ⟨15, _⟩ => atlas25Chunk_15
  | ⟨16, _⟩ => atlas25Chunk_16
  | ⟨17, _⟩ => atlas25Chunk_17
  | ⟨18, _⟩ => atlas25Chunk_18
  | ⟨19, _⟩ => atlas25Chunk_19
  | ⟨20, _⟩ => atlas25Chunk_20
  | ⟨21, _⟩ => atlas25Chunk_21
  | ⟨22, _⟩ => atlas25Chunk_22
  | ⟨23, _⟩ => atlas25Chunk_23
  | ⟨24, _⟩ => atlas25Chunk_24
  | ⟨25, _⟩ => atlas25Chunk_25
  | ⟨26, _⟩ => atlas25Chunk_26
  | ⟨27, _⟩ => atlas25Chunk_27
  | ⟨28, _⟩ => atlas25Chunk_28
  | ⟨29, _⟩ => atlas25Chunk_29
  | ⟨30, _⟩ => atlas25Chunk_30
  | ⟨31, _⟩ => atlas25Chunk_31
  | ⟨32, _⟩ => atlas25Chunk_32
  | ⟨33, _⟩ => atlas25Chunk_33
  | ⟨34, _⟩ => atlas25Chunk_34
  | ⟨35, _⟩ => atlas25Chunk_35
  | ⟨36, _⟩ => atlas25Chunk_36
  | ⟨37, _⟩ => atlas25Chunk_37
  | ⟨38, _⟩ => atlas25Chunk_38
  | ⟨39, _⟩ => atlas25Chunk_39
  | ⟨40, _⟩ => atlas25Chunk_40
  | ⟨41, _⟩ => atlas25Chunk_41
  | ⟨42, _⟩ => atlas25Chunk_42
  | ⟨43, _⟩ => atlas25Chunk_43
  | ⟨44, _⟩ => atlas25Chunk_44
  | ⟨45, _⟩ => atlas25Chunk_45
  | ⟨46, _⟩ => atlas25Chunk_46
  | ⟨47, _⟩ => atlas25Chunk_47
  | ⟨48, _⟩ => atlas25Chunk_48
  | ⟨49, _⟩ => atlas25Chunk_49
  | ⟨50, _⟩ => atlas25Chunk_50
  | ⟨51, _⟩ => atlas25Chunk_51
  | ⟨52, _⟩ => atlas25Chunk_52
  | ⟨53, _⟩ => atlas25Chunk_53
  | ⟨54, _⟩ => atlas25Chunk_54
  | ⟨55, _⟩ => atlas25Chunk_55
  | ⟨56, _⟩ => atlas25Chunk_56
  | ⟨57, _⟩ => atlas25Chunk_57
  | ⟨58, _⟩ => atlas25Chunk_58
  | ⟨59, _⟩ => atlas25Chunk_59
  | ⟨60, _⟩ => atlas25Chunk_60
  | ⟨61, _⟩ => atlas25Chunk_61
  | ⟨62, _⟩ => atlas25Chunk_62
  | ⟨63, _⟩ => atlas25Chunk_63
  | ⟨_ + 64, h⟩ => by omega

def W_Atlas25 (w : Word) : Prop := ∃ (c : Fin 64) (v : Nat), v ∈ atlas25Chunk c ∧ w = decWord (unpack55Word v)
def B_Atlas25 (w : Word) : Prop := ∃ (c : Fin 64) (v : Nat), v ∈ atlas25Chunk c ∧ w = invWord (decWord (unpack55Word v))

theorem Atlas25_inv_iff (w : Word) : B_Atlas25 w ↔ W_Atlas25 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, v, hm, rfl⟩
  · rintro ⟨c, v, hm, hw⟩; exact ⟨c, v, hm, by rw [← hw, invWord_invWord]⟩

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas25Chunk_0_ok : (atlas25Chunk_0).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_1_ok : (atlas25Chunk_1).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_2_ok : (atlas25Chunk_2).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_3_ok : (atlas25Chunk_3).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_4_ok : (atlas25Chunk_4).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_5_ok : (atlas25Chunk_5).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_6_ok : (atlas25Chunk_6).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_7_ok : (atlas25Chunk_7).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_8_ok : (atlas25Chunk_8).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_9_ok : (atlas25Chunk_9).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_10_ok : (atlas25Chunk_10).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_11_ok : (atlas25Chunk_11).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_12_ok : (atlas25Chunk_12).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_13_ok : (atlas25Chunk_13).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_14_ok : (atlas25Chunk_14).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_15_ok : (atlas25Chunk_15).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_16_ok : (atlas25Chunk_16).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_17_ok : (atlas25Chunk_17).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_18_ok : (atlas25Chunk_18).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_19_ok : (atlas25Chunk_19).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_20_ok : (atlas25Chunk_20).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_21_ok : (atlas25Chunk_21).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_22_ok : (atlas25Chunk_22).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_23_ok : (atlas25Chunk_23).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_24_ok : (atlas25Chunk_24).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_25_ok : (atlas25Chunk_25).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_26_ok : (atlas25Chunk_26).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_27_ok : (atlas25Chunk_27).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_28_ok : (atlas25Chunk_28).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_29_ok : (atlas25Chunk_29).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_30_ok : (atlas25Chunk_30).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_31_ok : (atlas25Chunk_31).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_32_ok : (atlas25Chunk_32).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_33_ok : (atlas25Chunk_33).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_34_ok : (atlas25Chunk_34).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_35_ok : (atlas25Chunk_35).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_36_ok : (atlas25Chunk_36).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_37_ok : (atlas25Chunk_37).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_38_ok : (atlas25Chunk_38).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_39_ok : (atlas25Chunk_39).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_40_ok : (atlas25Chunk_40).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_41_ok : (atlas25Chunk_41).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_42_ok : (atlas25Chunk_42).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_43_ok : (atlas25Chunk_43).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_44_ok : (atlas25Chunk_44).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_45_ok : (atlas25Chunk_45).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_46_ok : (atlas25Chunk_46).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_47_ok : (atlas25Chunk_47).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_48_ok : (atlas25Chunk_48).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_49_ok : (atlas25Chunk_49).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_50_ok : (atlas25Chunk_50).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_51_ok : (atlas25Chunk_51).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_52_ok : (atlas25Chunk_52).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_53_ok : (atlas25Chunk_53).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_54_ok : (atlas25Chunk_54).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_55_ok : (atlas25Chunk_55).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_56_ok : (atlas25Chunk_56).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_57_ok : (atlas25Chunk_57).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_58_ok : (atlas25Chunk_58).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_59_ok : (atlas25Chunk_59).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_60_ok : (atlas25Chunk_60).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_61_ok : (atlas25Chunk_61).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_62_ok : (atlas25Chunk_62).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_63_ok : (atlas25Chunk_63).all (checkJointKilled m4_15 atlas25EntryNat) = true := Eq.refl true
private theorem atlas25Chunk_all_ok : ∀ c : Fin 64, (atlas25Chunk c).all (checkJointKilled m4_15 atlas25EntryNat) = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas25Chunk_0_ok
    | 1, _ => exact atlas25Chunk_1_ok
    | 2, _ => exact atlas25Chunk_2_ok
    | 3, _ => exact atlas25Chunk_3_ok
    | 4, _ => exact atlas25Chunk_4_ok
    | 5, _ => exact atlas25Chunk_5_ok
    | 6, _ => exact atlas25Chunk_6_ok
    | 7, _ => exact atlas25Chunk_7_ok
    | 8, _ => exact atlas25Chunk_8_ok
    | 9, _ => exact atlas25Chunk_9_ok
    | 10, _ => exact atlas25Chunk_10_ok
    | 11, _ => exact atlas25Chunk_11_ok
    | 12, _ => exact atlas25Chunk_12_ok
    | 13, _ => exact atlas25Chunk_13_ok
    | 14, _ => exact atlas25Chunk_14_ok
    | 15, _ => exact atlas25Chunk_15_ok
    | 16, _ => exact atlas25Chunk_16_ok
    | 17, _ => exact atlas25Chunk_17_ok
    | 18, _ => exact atlas25Chunk_18_ok
    | 19, _ => exact atlas25Chunk_19_ok
    | 20, _ => exact atlas25Chunk_20_ok
    | 21, _ => exact atlas25Chunk_21_ok
    | 22, _ => exact atlas25Chunk_22_ok
    | 23, _ => exact atlas25Chunk_23_ok
    | 24, _ => exact atlas25Chunk_24_ok
    | 25, _ => exact atlas25Chunk_25_ok
    | 26, _ => exact atlas25Chunk_26_ok
    | 27, _ => exact atlas25Chunk_27_ok
    | 28, _ => exact atlas25Chunk_28_ok
    | 29, _ => exact atlas25Chunk_29_ok
    | 30, _ => exact atlas25Chunk_30_ok
    | 31, _ => exact atlas25Chunk_31_ok
    | 32, _ => exact atlas25Chunk_32_ok
    | 33, _ => exact atlas25Chunk_33_ok
    | 34, _ => exact atlas25Chunk_34_ok
    | 35, _ => exact atlas25Chunk_35_ok
    | 36, _ => exact atlas25Chunk_36_ok
    | 37, _ => exact atlas25Chunk_37_ok
    | 38, _ => exact atlas25Chunk_38_ok
    | 39, _ => exact atlas25Chunk_39_ok
    | 40, _ => exact atlas25Chunk_40_ok
    | 41, _ => exact atlas25Chunk_41_ok
    | 42, _ => exact atlas25Chunk_42_ok
    | 43, _ => exact atlas25Chunk_43_ok
    | 44, _ => exact atlas25Chunk_44_ok
    | 45, _ => exact atlas25Chunk_45_ok
    | 46, _ => exact atlas25Chunk_46_ok
    | 47, _ => exact atlas25Chunk_47_ok
    | 48, _ => exact atlas25Chunk_48_ok
    | 49, _ => exact atlas25Chunk_49_ok
    | 50, _ => exact atlas25Chunk_50_ok
    | 51, _ => exact atlas25Chunk_51_ok
    | 52, _ => exact atlas25Chunk_52_ok
    | 53, _ => exact atlas25Chunk_53_ok
    | 54, _ => exact atlas25Chunk_54_ok
    | 55, _ => exact atlas25Chunk_55_ok
    | 56, _ => exact atlas25Chunk_56_ok
    | 57, _ => exact atlas25Chunk_57_ok
    | 58, _ => exact atlas25Chunk_58_ok
    | 59, _ => exact atlas25Chunk_59_ok
    | 60, _ => exact atlas25Chunk_60_ok
    | 61, _ => exact atlas25Chunk_61_ok
    | 62, _ => exact atlas25Chunk_62_ok
    | 63, _ => exact atlas25Chunk_63_ok
    | _ + 64, h => omega

private theorem h7_W_in_Atlas25 : ∀ i : Fin 7, W_Atlas25 (atlas25H7U i ++ atlas25H7V i)
  | ⟨0, _⟩ => ⟨⟨17, by decide⟩, atlas25Chunk_17[12]'(by decide), List.getElem_mem (l := atlas25Chunk_17) (n := 12) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨45, by decide⟩, atlas25Chunk_45[9]'(by decide), List.getElem_mem (l := atlas25Chunk_45) (n := 9) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨39, by decide⟩, atlas25Chunk_39[7]'(by decide), List.getElem_mem (l := atlas25Chunk_39) (n := 7) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨39, by decide⟩, atlas25Chunk_39[8]'(by decide), List.getElem_mem (l := atlas25Chunk_39) (n := 8) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨10, by decide⟩, atlas25Chunk_10[5]'(by decide), List.getElem_mem (l := atlas25Chunk_10) (n := 5) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨59, by decide⟩, atlas25Chunk_59[11]'(by decide), List.getElem_mem (l := atlas25Chunk_59) (n := 11) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨38, by decide⟩, atlas25Chunk_38[1]'(by decide), List.getElem_mem (l := atlas25Chunk_38) (n := 1) (by decide), by rfl⟩
  | ⟨_ + 7, h⟩ => by omega

private theorem h7_B_in_Atlas25 : ∀ i j : Fin 7, Atlas25H7Edge i j → B_Atlas25 (atlas25H7U i ++ atlas25H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨18, by decide⟩, atlas25Chunk_18[12]'(by decide), List.getElem_mem (l := atlas25Chunk_18) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨37, by decide⟩, atlas25Chunk_37[9]'(by decide), List.getElem_mem (l := atlas25Chunk_37) (n := 9) (by decide), by rfl⟩
  · exact ⟨⟨18, by decide⟩, atlas25Chunk_18[12]'(by decide), List.getElem_mem (l := atlas25Chunk_18) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨52, by decide⟩, atlas25Chunk_52[5]'(by decide), List.getElem_mem (l := atlas25Chunk_52) (n := 5) (by decide), by rfl⟩
  · exact ⟨⟨44, by decide⟩, atlas25Chunk_44[10]'(by decide), List.getElem_mem (l := atlas25Chunk_44) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨39, by decide⟩, atlas25Chunk_39[7]'(by decide), List.getElem_mem (l := atlas25Chunk_39) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨44, by decide⟩, atlas25Chunk_44[10]'(by decide), List.getElem_mem (l := atlas25Chunk_44) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨10, by decide⟩, atlas25Chunk_10[5]'(by decide), List.getElem_mem (l := atlas25Chunk_10) (n := 5) (by decide), by rfl⟩
  · exact ⟨⟨39, by decide⟩, atlas25Chunk_39[8]'(by decide), List.getElem_mem (l := atlas25Chunk_39) (n := 8) (by decide), by rfl⟩
  · exact ⟨⟨39, by decide⟩, atlas25Chunk_39[8]'(by decide), List.getElem_mem (l := atlas25Chunk_39) (n := 8) (by decide), by rfl⟩
  · exact ⟨⟨34, by decide⟩, atlas25Chunk_34[5]'(by decide), List.getElem_mem (l := atlas25Chunk_34) (n := 5) (by decide), by rfl⟩
  · exact ⟨⟨43, by decide⟩, atlas25Chunk_43[4]'(by decide), List.getElem_mem (l := atlas25Chunk_43) (n := 4) (by decide), by rfl⟩
end

/-- `[机证]` 25TH ATLAS FAMILY CROWN JEWEL (`Asym_L8R4_zc4e1_zc7e5(2237)`, `72`c / `86` AST, `1,574` UNFILTERED WORDS):
    FIRST `e5`-CONTAINING DORMANT-`e5` SIDE-A SHARP ONSET: over EVERY `[OrderedFieldK K]`,
    `(W_Atlas25, B_Atlas25)` is `P_d`-sound and satisfies EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`! -/
theorem theorem_Atlas25_AsymL8R4Zc4E1Zc7E5_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymL8R4Zc4E1Zc7E5.isClosed 0 = true ∧
    utAsymL8R4Zc4E1Zc7E5.astSize = 86 ∧
    (∀ w, B_Atlas25 w ↔ W_Atlas25 (invWord w)) ∧
    (∀ w, W_Atlas25 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas25 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas25 B_Atlas25) ∧
    SignedPromiseCertifies (atlas25Rep3 K) W_Atlas25 B_Atlas25 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas25 B_Atlas25) ∧
    NonNegPromiseCertifies (nfaToNonNeg K atlas25NFA4) W_Atlas25 B_Atlas25 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas25 B_Atlas25) ∧
    NFAPromiseCertifies atlas25NFA4 W_Atlas25 B_Atlas25 := by
  have hlb := theorem_Atlas25H7_universal_lower_bounds K W_Atlas25 B_Atlas25 atlas25H7U atlas25H7V h7_W_in_Atlas25 h7_B_in_Atlas25
  have hnfa : NFAPromiseCertifies atlas25NFA4 W_Atlas25 B_Atlas25 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_15 atlas25EntryNat atlas25EntryNat_invKill_sound (List.all_eq_true.mp (atlas25Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 (fun k => (atlas25EntryNat k).nfaOp) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_15 atlas25EntryNat atlas25EntryNat_invKill_sound (List.all_eq_true.mp (atlas25Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 (fun k => (atlas25EntryNat k).nfaOp) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utAsymL8R4Zc4E1Zc7E5_isClosed, utAsymL8R4Zc4E1Zc7E5_astSize, Atlas25_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K atlas25NFA4 W_Atlas25 B_Atlas25 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointKilled_sound m4_15 atlas25EntryNat atlas25EntryNat_invKill_sound (List.all_eq_true.mp (atlas25Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointKilled_sound m4_15 atlas25EntryNat atlas25EntryNat_invKill_sound (List.all_eq_true.mp (atlas25Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_15 atlas25EntryNat atlas25EntryNat_invKill_sound (List.all_eq_true.mp (atlas25Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas25Rep3 atlas25MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (atlas25EntryNat k).matOp.toMat3Op) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_15 atlas25EntryNat atlas25EntryNat_invKill_sound (List.all_eq_true.mp (atlas25Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas25Rep3 atlas25MatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (atlas25EntryNat k).matOp.toMat3Op) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

end Track66EAtlas25SideA
