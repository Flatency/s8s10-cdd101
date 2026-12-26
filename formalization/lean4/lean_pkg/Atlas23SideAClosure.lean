/-!
# Sprint 64E Pillar 2A (21st Atlas Family — First `e3`-Containing Side-A Onset Family!):
# `Asym_L6R4_zc4e1_zc5e3(2513)` (`62`c / `76` AST, `1,720` Unfiltered Words)
# Exact Side-A Closure `r_K = 3 < 4 = r_+ = r_NFA` Over Every `[OrderedFieldK K]` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard Lean foundations.
* **HISTORIC FIRST `e3`-CONTAINING DORMANT-`e3` SIDE-A SHARP ONSET**:
  `utAsymL6R4Zc4E1Zc5E3 = ((L_6 x)(R_4 y))[x := zc4_e1, y := zc5_e3]` (`62`c / `76` AST,
  zero Church numerals!) places `zc5_e3` in the dormant `R_4` slot while `L_6(zc4_e1)` drives
  the sharp `K_4`-free `chi = 4` onset at step `2,513` (`860` pos + `860` neg = `1,720` unfiltered words)!
* Exact `M_3(Z)` WFA3 with order-4 finite-group generator `M[-1]^4 = I_3, M[-1]^2 != I_3`,
  `7v / 12e` `H_7` conflict core (`tri = [0, 3, 2]`), and exact 4-state NFA (`init = 1`, `acc = 12`).
-/

namespace Track65EAtlas23SideA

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
-- SECTION 6: 23RD ATLAS FAMILY `Asym_L7R4_zc4e1_zc6e4(2203)` (`67`c / `81` AST, `1,564` WORDS)
--   FIRST `e4`-CONTAINING DORMANT-`e4` SIDE-A SHARP ONSET (`r_K = 3 < 4 = r_+ = r_NFA`)
-- ============================================================================

def utZc4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))
def utZc6E4Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 5)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.var 0))))))) (.app (.var 1) (.var 0)))))))))))
def utLeftChain7 (idx : Nat) : UTerm := .app (.app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)
def utRightChain4 (idx : Nat) : UTerm := .app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx)))

/-- `67`-cell / `81`-AST zero-Church closed UTLC term `utAsymL7R4Zc4E1Zc6E4` (dormant-`e4` Side-A onset). -/
def utAsymL7R4Zc4E1Zc6E4 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain7 1) (utRightChain4 0))) utZc6E4Body)) utZc4E1Body

theorem utAsymL7R4Zc4E1Zc6E4_isClosed : utAsymL7R4Zc4E1Zc6E4.isClosed 0 = true := rfl
theorem utAsymL7R4Zc4E1Zc6E4_astSize : utAsymL7R4Zc4E1Zc6E4.astSize = 81 := rfl

/-- 7-vertex, 12-edge `H_7` conflict graph inside `Asym_L7R4_zc4e1_zc6e4(2203)` (`chi = 4`, directed `K_3` on `(0, 2, 6)`). -/
def Atlas23H7Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 2) ∨
  (i = 0 ∧ j = 4) ∨
  (i = 0 ∧ j = 5) ∨
  (i = 0 ∧ j = 6) ∨
  (i = 1 ∧ j = 2) ∨
  (i = 1 ∧ j = 3) ∨
  (i = 1 ∧ j = 4) ∨
  (i = 2 ∧ j = 6) ∨
  (i = 3 ∧ j = 2) ∨
  (i = 3 ∧ j = 4) ∨
  (i = 4 ∧ j = 5) ∨
  (i = 5 ∧ j = 6)

theorem atlas23H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, Atlas23H7Edge i j → c i ≠ c j) : False := by
  have n02 : (c 0).val ≠ (c 2).val := fun h => hc 0 2 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n04 : (c 0).val ≠ (c 4).val := fun h => hc 0 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => hc 1 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n13 : (c 1).val ≠ (c 3).val := fun h => hc 1 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n14 : (c 1).val ≠ (c 4).val := fun h => hc 1 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n26 : (c 2).val ≠ (c 6).val := fun h => hc 2 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n32 : (c 3).val ≠ (c 2).val := fun h => hc 3 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n34 : (c 3).val ≠ (c 4).val := fun h => hc 3 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n45 : (c 4).val ≠ (c 5).val := fun h => hc 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have n56 : (c 5).val ≠ (c 6).val := fun h => hc 5 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩)))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_Atlas23H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, Atlas23H7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨6, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
    exact (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge 0 2 (Or.inl ⟨rfl, rfl⟩)
        · exact hedge 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact hedge 2 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v Atlas23H7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact atlas23H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def atlas23H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .neg 57, .neg 64, .pos 1, .pos 57, .neg 63, .neg 74, .pos 1, .pos 63, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 76, .pos 70, .pos 64, .pos 57, .neg 90, .neg 98, .neg 117, .neg 125, .pos 1, .pos 117, .pos 98, .pos 90, .neg 57, .neg 64, .neg 70, .neg 76, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 81, .neg 57, .neg 64, .neg 70, .pos 1, .pos 64, .pos 57, .neg 69, .neg 88, .pos 1, .pos 69, .neg 57, .neg 64, .pos 1, .pos 57, .neg 63, .neg 74, .neg 101, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 63, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 206, .pos 192, .neg 193, .neg 226, .neg 1]
  | ⟨5, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .neg 57, .neg 64, .pos 1, .pos 57, .neg 63, .neg 74, .pos 1, .pos 63, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 76, .pos 70, .pos 64, .pos 57, .neg 90, .neg 98, .neg 117, .neg 125, .pos 1, .pos 117, .pos 98, .pos 90, .neg 57, .neg 64, .neg 70, .neg 76, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨6, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 90, .neg 57, .neg 64, .neg 70, .neg 76, .pos 1, .pos 70, .pos 64, .pos 57, .neg 81, .neg 97, .pos 1, .pos 81, .neg 57, .neg 64, .neg 70, .pos 1, .pos 64, .pos 57, .neg 69, .neg 88, .neg 108, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 69, .neg 57, .neg 64, .pos 1, .pos 57, .neg 63, .neg 74, .pos 1, .pos 63, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 76, .pos 70, .pos 64, .pos 57, .neg 90, .neg 98, .neg 117, .neg 158, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 117, .pos 98, .pos 90, .neg 57, .neg 64, .neg 70, .neg 76, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 63, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨_ + 7, h⟩ => by omega
def atlas23H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 70, .pos 64, .pos 57, .neg 87, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨2, _⟩ => [.pos 8, .neg 4]
  | ⟨3, _⟩ => [.pos 15, .neg 16, .pos 1, .pos 76, .pos 70, .pos 64, .pos 57, .neg 90, .neg 98, .neg 117, .neg 1, .pos 125, .pos 117, .pos 98, .pos 90, .neg 57, .neg 64, .neg 70, .neg 76, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 63, .neg 1, .pos 74, .pos 63, .neg 57, .neg 1, .pos 64, .pos 57, .neg 69, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨4, _⟩ => [.pos 8, .neg 4]
  | ⟨5, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 193, .pos 74, .pos 63, .neg 57, .neg 1, .pos 64, .pos 57, .neg 69, .neg 1, .pos 88, .pos 69, .neg 57, .neg 64, .neg 1, .pos 70, .pos 64, .pos 57, .neg 81, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 109, .pos 97, .pos 81, .neg 57, .neg 64, .neg 70, .neg 1, .pos 76, .pos 70, .pos 64, .pos 57, .neg 90, .neg 1, .pos 98, .pos 90, .neg 91, .neg 103, .pos 1, .pos 91, .neg 57, .neg 64, .neg 70, .neg 76, .neg 1, .pos 15, .neg 16, .pos 1, .pos 76, .pos 70, .pos 64, .pos 57, .neg 90, .neg 98, .neg 118, .neg 157, .neg 1, .pos 8, .neg 4]
  | ⟨6, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 192, .pos 74, .pos 63, .neg 57, .neg 1, .pos 64, .pos 57, .neg 69, .neg 1, .pos 88, .pos 69, .neg 57, .neg 64, .neg 1, .pos 70, .pos 64, .pos 57, .neg 81, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 109, .pos 97, .pos 81, .neg 57, .neg 64, .neg 70, .neg 1, .pos 76, .pos 70, .pos 64, .pos 57, .neg 90, .neg 1, .pos 98, .pos 90, .neg 91, .neg 103, .pos 1, .pos 91, .neg 57, .neg 64, .neg 70, .neg 76, .neg 1, .pos 15, .neg 16, .pos 1, .pos 76, .pos 70, .pos 64, .pos 57, .neg 90, .neg 98, .neg 118, .neg 157, .pos 1, .pos 118, .pos 98, .pos 90, .neg 57, .neg 64, .neg 70, .neg 76, .neg 1, .pos 16, .neg 15, .pos 1, .pos 76, .pos 70, .pos 64, .pos 57, .neg 91, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨_ + 7, h⟩ => by omega

structure PairEntry where
  matOp : FastMat3Op
  nfaOp : Nfa4Op
  invKill : Bool

private def a23_d8 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩
private def a23_d64 : T64 PairEntry := T64.mk a23_d8 a23_d8 a23_d8 a23_d8 a23_d8 a23_d8 a23_d8 a23_d8
private def a23_8_0_0_0 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.s2, .id, false⟩ ⟨.s1, .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), (.mat m4_10 m4_5 m4_14 m4_11), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)), (.mat m4_4 m4_1 m4_14 m4_3), false⟩ ⟨.id, .full, false⟩ ⟨.s17, .full, false⟩ ⟨.s15, .id, false⟩
private def a23_8_0_0_1 : T8 PairEntry := T8.mk ⟨.s9, .id, false⟩ ⟨.id, .full, false⟩ ⟨.s11, .full, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)), (.mat m4_13 m4_9 m4_4 m4_6), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_5 m4_0 m4_3), false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), .id, false⟩
private def a23_8_0_0_2 : T8 PairEntry := T8.mk ⟨.s12, (.mat m4_0 m4_8 m4_1 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_7 m4_7 m4_0), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_7 m4_6 m4_2 m4_11), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2)), (.mat m4_2 m4_4 m4_2 m4_2), false⟩ ⟨.s7, .full, true⟩
private def a23_8_0_0_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)), (.mat m4_9 m4_0 m4_4 m4_5), false⟩ ⟨.id, .full, false⟩ ⟨.s7, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.s13, .id, false⟩
private def a23_8_0_0_4 : T8 PairEntry := T8.mk ⟨.s16, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s7, .full, true⟩
private def a23_8_0_0_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_12 m4_1 m4_5 m4_2), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_0 m4_6 m4_15 m4_15), false⟩ ⟨.s18, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_0_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s7, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩
private def a23_8_0_0_7 : T8 PairEntry := T8.mk ⟨.s9, (.mat m4_2 m4_11 m4_0 m4_5), false⟩ ⟨.s7, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s17, (.mat m4_12 m4_0 m4_9 m4_5), false⟩ ⟨.s18, (.mat m4_12 m4_14 m4_1 m4_15), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_64_0_0 : T64 PairEntry := T64.mk a23_8_0_0_0 a23_8_0_0_1 a23_8_0_0_2 a23_8_0_0_3 a23_8_0_0_4 a23_8_0_0_5 a23_8_0_0_6 a23_8_0_0_7
private def a23_8_0_1_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s7, .full, true⟩
private def a23_8_0_1_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0)), (.mat m4_9 m4_8 m4_8 m4_11), false⟩ ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0)), (.mat m4_8 m4_2 m4_0 m4_9), false⟩ ⟨.id, .full, false⟩ ⟨.s14, (.mat m4_0 m4_0 m4_0 m4_4), false⟩ ⟨.id, .full, true⟩
private def a23_8_0_1_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_1_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s7, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s18, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_1_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s18, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_1_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s5, .id, false⟩ ⟨.s4, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩
private def a23_8_0_1_7 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 8) (Int.ofNat 2) (Int.negSucc 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_2 m4_13 m4_0 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)), (.mat m4_3 m4_15 m4_10 m4_5), false⟩ ⟨(.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)), (.mat m4_1 m4_6 m4_1 m4_8), false⟩ ⟨.s3, .id, false⟩
private def a23_64_0_1 : T64 PairEntry := T64.mk a23_8_0_1_0 a23_8_0_1_1 a23_8_0_1_2 a23_8_0_1_3 a23_8_0_1_4 a23_8_0_1_2 a23_8_0_1_6 a23_8_0_1_7
private def a23_8_0_2_0 : T8 PairEntry := T8.mk ⟨.s7, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.s3, (.mat m4_6 m4_11 m4_2 m4_7), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_2_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.s6, .id, false⟩ ⟨.s6, .id, false⟩ ⟨.s8, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩
private def a23_8_0_2_2 : T8 PairEntry := T8.mk ⟨.s9, (.mat m4_0 m4_7 m4_9 m4_14), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s17, (.mat m4_1 m4_4 m4_10 m4_12), false⟩ ⟨.s17, (.mat m4_15 m4_1 m4_2 m4_2), false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s3, .id, false⟩
private def a23_8_0_2_3 : T8 PairEntry := T8.mk ⟨.s10, .id, false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_3 m4_1 m4_1 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s11, .full, true⟩
private def a23_8_0_2_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s18, .id, false⟩ ⟨(.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)), .id, false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)), (.mat m4_4 m4_3 m4_14 m4_9), false⟩ ⟨.id, .full, true⟩
private def a23_8_0_2_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)), (.mat m4_12 m4_12 m4_3 m4_15), false⟩ ⟨(.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_8 m4_0 m4_2), false⟩ ⟨(.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_6 m4_8 m4_2 m4_10), false⟩
private def a23_8_0_2_6 : T8 PairEntry := T8.mk ⟨.s6, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s9, .id, false⟩ ⟨.s11, .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_6 m4_9 m4_9 m4_2), false⟩ ⟨(.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)), .id, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_2_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)), (.mat m4_4 m4_0 m4_0 m4_2), false⟩ ⟨(.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_2 m4_13 m4_0 m4_0), false⟩ ⟨.id, .full, true⟩
private def a23_64_0_2 : T64 PairEntry := T64.mk a23_8_0_2_0 a23_8_0_2_1 a23_8_0_2_2 a23_8_0_2_3 a23_8_0_2_4 a23_8_0_2_5 a23_8_0_2_6 a23_8_0_2_7
private def a23_8_0_3_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)), .id, false⟩ ⟨.s17, .id, false⟩ ⟨.s14, .id, false⟩ ⟨.s10, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)), (.mat m4_5 m4_2 m4_9 m4_11), false⟩
private def a23_8_0_3_1 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_0 m4_1 m4_8 m4_4), false⟩ ⟨(.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)), (.mat m4_0 m4_8 m4_8 m4_8), false⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_3 m4_0 m4_3), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s12, .id, false⟩ ⟨.s12, .id, false⟩ ⟨.s11, .full, true⟩
private def a23_8_0_3_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_2 m4_11 m4_15 m4_6), false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_0 m4_1 m4_8), false⟩ ⟨(.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)), (.mat m4_9 m4_2 m4_13 m4_8), false⟩ ⟨.id, (.mat m4_5 m4_14 m4_5 m4_13), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)), (.mat m4_0 m4_10 m4_13 m4_12), false⟩ ⟨.id, (.mat m4_0 m4_6 m4_0 m4_8), false⟩ ⟨(.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)), (.mat m4_3 m4_5 m4_1 m4_9), false⟩
private def a23_8_0_3_3 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_0 m4_1 m4_0 m4_2), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.s3, (.mat m4_4 m4_0 m4_2 m4_15), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)), .id, false⟩ ⟨.s8, .id, false⟩ ⟨.s11, .full, true⟩
private def a23_8_0_3_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)), (.mat m4_0 m4_9 m4_4 m4_1), false⟩ ⟨.id, (.mat m4_0 m4_6 m4_4 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s12, (.mat m4_8 m4_0 m4_6 m4_12), false⟩ ⟨.s12, .id, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_3_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)), .id, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_0 m4_8 m4_1 m4_0), false⟩ ⟨.s4, (.mat m4_11 m4_15 m4_4 m4_10), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_0 m4_0 m4_2 m4_8), false⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_8 m4_2 m4_1 m4_9), false⟩ ⟨(.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_13 m4_15 m4_9), false⟩ ⟨.id, .full, true⟩
private def a23_8_0_3_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s4, (.mat m4_11 m4_9 m4_8 m4_5), false⟩ ⟨.s11, (.mat m4_1 m4_0 m4_4 m4_12), false⟩ ⟨.id, .full, true⟩
private def a23_8_0_3_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)), (.mat m4_11 m4_10 m4_15 m4_1), false⟩ ⟨(.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_0 m4_0 m4_13), false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_3 m4_0 m4_1 m4_1), false⟩ ⟨(.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_3 m4_5 m4_9), false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_2 m4_6 m4_1), false⟩ ⟨.s10, (.mat m4_1 m4_8 m4_8 m4_4), false⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_2 m4_1), false⟩
private def a23_64_0_3 : T64 PairEntry := T64.mk a23_8_0_3_0 a23_8_0_3_1 a23_8_0_3_2 a23_8_0_3_3 a23_8_0_3_4 a23_8_0_3_5 a23_8_0_3_6 a23_8_0_3_7
private def a23_8_0_4_0 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)), (.mat m4_2 m4_8 m4_5 m4_7), false⟩ ⟨(.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)), (.mat m4_1 m4_2 m4_8 m4_12), false⟩ ⟨(.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)), (.mat m4_1 m4_0 m4_4 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_4_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s11, (.mat m4_14 m4_7 m4_1 m4_15), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_9 m4_12 m4_10 m4_6), false⟩ ⟨(.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_10 m4_5), false⟩ ⟨(.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_2 m4_7 m4_9 m4_8), false⟩ ⟨.id, .full, true⟩
private def a23_8_0_4_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_8 m4_11 m4_1 m4_13), false⟩ ⟨.s18, (.mat m4_4 m4_14 m4_9 m4_4), false⟩ ⟨.s14, (.mat m4_12 m4_11 m4_2 m4_14), false⟩ ⟨.s4, (.mat m4_3 m4_1 m4_12 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_2 m4_1 m4_0 m4_0), false⟩
private def a23_8_0_4_3 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_9 m4_12 m4_0), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_7 m4_9 m4_13 m4_3), false⟩ ⟨(.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)), (.mat m4_5 m4_0 m4_1 m4_3), false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_3 m4_2 m4_12 m4_10), false⟩ ⟨.id, (.mat m4_1 m4_9 m4_11 m4_13), false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_9 m4_3 m4_4 m4_13), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_1 m4_5 m4_0 m4_12), false⟩ ⟨.s8, (.mat m4_15 m4_3 m4_1 m4_11), false⟩
private def a23_8_0_4_4 : T8 PairEntry := T8.mk ⟨.s9, (.mat m4_7 m4_8 m4_8 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_4_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)), (.mat m4_9 m4_1 m4_1 m4_0), false⟩ ⟨(.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), (.mat m4_4 m4_9 m4_2 m4_3), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)), (.mat m4_10 m4_12 m4_2 m4_4), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_2 m4_2 m4_14 m4_0), false⟩ ⟨(.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_7 m4_7), false⟩
private def a23_8_0_4_6 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_9 m4_2 m4_6 m4_7), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)), (.mat m4_4 m4_9 m4_0 m4_0), false⟩ ⟨(.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_9 m4_9 m4_3 m4_0), false⟩ ⟨.id, .full, true⟩
private def a23_8_0_4_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s17, (.mat m4_0 m4_3 m4_8 m4_0), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_8 m4_13 m4_12 m4_11), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_1 m4_2 m4_11 m4_9), false⟩
private def a23_64_0_4 : T64 PairEntry := T64.mk a23_8_0_4_0 a23_8_0_4_1 a23_8_0_4_2 a23_8_0_4_3 a23_8_0_4_4 a23_8_0_4_5 a23_8_0_4_6 a23_8_0_4_7
private def a23_8_0_5_0 : T8 PairEntry := T8.mk ⟨.id, (.mat m4_5 m4_14 m4_8 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)), (.mat m4_8 m4_0 m4_13 m4_8), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)), (.mat m4_0 m4_13 m4_0 m4_1), false⟩ ⟨(.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_8 m4_12 m4_12), false⟩ ⟨(.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)), (.mat m4_0 m4_0 m4_8 m4_14), false⟩ ⟨.id, .full, true⟩
private def a23_8_0_5_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s6, (.mat m4_2 m4_10 m4_0 m4_1), false⟩ ⟨.s3, (.mat m4_12 m4_2 m4_9 m4_12), false⟩ ⟨.id, .full, true⟩
private def a23_8_0_5_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)), (.mat m4_12 m4_0 m4_3 m4_4), false⟩ ⟨(.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)), (.mat m4_0 m4_4 m4_2 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_5_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)), (.mat m4_0 m4_0 m4_5 m4_2), false⟩
private def a23_8_0_5_4 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_12 m4_4 m4_5), false⟩ ⟨(.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)), (.mat m4_0 m4_0 m4_7 m4_10), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_11 m4_12 m4_1 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)), (.mat m4_3 m4_0 m4_12 m4_10), false⟩
private def a23_8_0_5_5 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_0 m4_13 m4_13 m4_4), false⟩ ⟨(.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_15 m4_7 m4_8 m4_4), false⟩ ⟨(.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_2 m4_2 m4_8 m4_2), false⟩ ⟨.s7, (.mat m4_14 m4_4 m4_10 m4_3), false⟩ ⟨(.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_4 m4_0 m4_13 m4_9), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩
private def a23_8_0_5_6 : T8 PairEntry := T8.mk ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_5_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)), (.mat m4_6 m4_6 m4_6 m4_12), false⟩
private def a23_64_0_5 : T64 PairEntry := T64.mk a23_8_0_5_0 a23_8_0_5_1 a23_8_0_5_2 a23_8_0_5_3 a23_8_0_5_4 a23_8_0_5_5 a23_8_0_5_6 a23_8_0_5_7
private def a23_8_0_6_0 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_6 m4_7 m4_2 m4_13), false⟩ ⟨.s14, (.mat m4_0 m4_2 m4_8 m4_0), false⟩ ⟨(.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_4 m4_5), false⟩ ⟨.s7, (.mat m4_5 m4_1 m4_0 m4_2), false⟩ ⟨(.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)), (.mat m4_8 m4_1 m4_13 m4_12), false⟩ ⟨.s17, (.mat m4_14 m4_12 m4_14 m4_9), false⟩ ⟨(.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)), (.mat m4_4 m4_2 m4_11 m4_4), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_14 m4_14 m4_2 m4_14), false⟩
private def a23_8_0_6_1 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_7 m4_4 m4_12 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_6_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)), (.mat m4_4 m4_15 m4_9 m4_6), false⟩ ⟨(.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)), (.mat m4_5 m4_14 m4_6 m4_15), false⟩ ⟨(.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)), (.mat m4_5 m4_0 m4_0 m4_1), false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)), (.mat m4_0 m4_0 m4_6 m4_15), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_6_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)), (.mat m4_13 m4_6 m4_14 m4_13), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_14 m4_8 m4_15 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_6_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_6 m4_12 m4_11 m4_7), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_8 m4_8 m4_1 m4_4), false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)), (.mat m4_5 m4_15 m4_12 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)), (.mat m4_3 m4_9 m4_4 m4_15), false⟩
private def a23_8_0_6_5 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_8 m4_4 m4_6 m4_4), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)), (.mat m4_9 m4_4 m4_8 m4_4), false⟩ ⟨(.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)), (.mat m4_10 m4_9 m4_10 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_6_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_5 m4_0 m4_2 m4_1), false⟩ ⟨(.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)), (.mat m4_0 m4_15 m4_12 m4_0), false⟩ ⟨.id, .full, true⟩
private def a23_8_0_6_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s18, (.mat m4_3 m4_1 m4_1 m4_0), false⟩ ⟨(.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)), (.mat m4_2 m4_11 m4_14 m4_15), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_64_0_6 : T64 PairEntry := T64.mk a23_8_0_6_0 a23_8_0_6_1 a23_8_0_6_2 a23_8_0_6_3 a23_8_0_6_4 a23_8_0_6_5 a23_8_0_6_6 a23_8_0_6_7
private def a23_8_0_7_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)), (.mat m4_12 m4_2 m4_2 m4_3), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_0 m4_15 m4_14 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_15 m4_8 m4_6 m4_7), false⟩
private def a23_8_0_7_1 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_14 m4_14 m4_5), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_7_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_5 m4_13 m4_1 m4_1), false⟩
private def a23_8_0_7_3 : T8 PairEntry := T8.mk ⟨.s9, (.mat m4_10 m4_5 m4_5 m4_5), false⟩ ⟨(.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_11 m4_14 m4_8 m4_12), false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_0_7_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.id, .full, true⟩
private def a23_8_0_7_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)), (.mat m4_1 m4_8 m4_9 m4_8), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_0 m4_11 m4_3 m4_3), false⟩ ⟨.id, .full, false⟩
private def a23_8_0_7_6 : T8 PairEntry := T8.mk ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)), (.mat m4_1 m4_0 m4_2 m4_1), false⟩ ⟨.s10, (.mat m4_3 m4_1 m4_6 m4_5), false⟩ ⟨.id, .full, true⟩
private def a23_64_0_7 : T64 PairEntry := T64.mk a23_8_0_7_0 a23_8_0_7_1 a23_8_0_7_2 a23_8_0_7_3 a23_8_0_7_4 a23_8_0_7_5 a23_8_0_7_6 a23_8_0_1_2
private def a23_512_0 : T512 PairEntry := T512.mk a23_64_0_0 a23_64_0_1 a23_64_0_2 a23_64_0_3 a23_64_0_4 a23_64_0_5 a23_64_0_6 a23_64_0_7
private def a23_8_1_0_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_2 m4_4 m4_9 m4_1), false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_1_0_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_64_1_0 : T64 PairEntry := T64.mk a23_8_0_1_2 a23_8_0_1_2 a23_8_0_1_2 a23_8_0_1_2 a23_8_0_1_2 a23_8_1_0_5 a23_8_1_0_6 a23_8_1_0_6
private def a23_8_1_1_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_1_1_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩
private def a23_8_1_1_6 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_8_1_1_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩
private def a23_64_1_1 : T64 PairEntry := T64.mk a23_8_1_1_0 a23_8_0_1_2 a23_8_0_1_2 a23_8_0_1_2 a23_8_0_1_2 a23_8_1_1_5 a23_8_1_1_6 a23_8_1_1_7
private def a23_8_1_2_0 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩
private def a23_8_1_2_1 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩
private def a23_8_1_2_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩
private def a23_8_1_2_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a23_64_1_2 : T64 PairEntry := T64.mk a23_8_1_2_0 a23_8_1_2_1 a23_8_1_2_2 a23_8_1_1_6 a23_8_0_1_2 a23_8_1_2_5 a23_8_0_1_2 a23_8_1_0_6
private def a23_8_1_3_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩
private def a23_64_1_3 : T64 PairEntry := T64.mk a23_8_1_0_6 a23_8_1_3_1 a23_d8 a23_d8 a23_d8 a23_d8 a23_d8 a23_d8
private def a23_512_1 : T512 PairEntry := T512.mk a23_64_1_0 a23_64_1_1 a23_64_1_2 a23_64_1_3 a23_d64 a23_d64 a23_d64 a23_d64
private def atlas23EntryTbl : T1024 PairEntry := T1024.mk a23_512_0 a23_512_1
def atlas23EntryNat (k : Nat) : PairEntry :=
  match k with
  | 0 => ⟨.id, .id, false⟩
  | 1 => ⟨.s2, .id, false⟩
  | 2 => ⟨.s1, .id, false⟩
  | _ => getT1024 atlas23EntryTbl ⟨.id, .id, false⟩ k
def atlas23MatOp (l : SignedLetter) : Mat3Op := (atlas23EntryNat (encLetter l)).matOp.toMat3Op
def atlas23Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K atlas23MatOp
def atlas23NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_15 (fun l => (atlas23EntryNat (encLetter l)).nfaOp)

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

/-- `[机证]` Exact order-4 finite-group certification of `M[-1]` in Atlas #21 (`M[-1]^4 = I_3` and `M[-1]^2 ≠ I_3`). -/
theorem theorem_Atlas23_Mneg1_order4 :
    let M := mat3OpInt (atlas23MatOp (.neg 1))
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

theorem atlas23EntryNat_invKill_sound : ∀ k : Nat, (atlas23EntryNat k).invKill = true →
    (atlas23EntryNat (invNat k)).matOp.toMat3Op = .zero ∧ (atlas23EntryNat (invNat k)).nfaOp = .zero := by
  have hlo : checkInvKillPow2 atlas23EntryNat 10 0 = true := Eq.refl true
  intro k hk
  by_cases hlt : k < 1024
  · have hc := checkInvKillPow2_sound atlas23EntryNat 10 0 hlo k (Nat.zero_le k) (by omega)
    unfold checkInvKillEntry at hc
    rw [hk] at hc; simp only [ite_true, Bool.and_eq_true] at hc
    exact ⟨FastMat3Op.toMat3Op_eq_zero hc.1, Nfa4Op.eq_zero_of_isZeroOp hc.2⟩
  · have hge : 1024 ≤ k := by omega
    have heq : atlas23EntryNat k = getT1024 atlas23EntryTbl ⟨.id, .id, false⟩ k := by
      cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
    rw [heq, getT1024_ge atlas23EntryTbl ⟨.id, .id, false⟩ hge] at hk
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


def atlas23Chunk_0 : List Nat := [
  852402638160516934921388968924347375979439639737177423668191509734223861248835458730547753073249626597720861160399719973145936442247302703209288982431422479220528800341051858054703068039785531587519139201371002642223059221348405250973209622952303922406373706149290765112746450424426348633644112152584256658466618927957012682300631566030646369688662040898336104676336708614550272397312855784809864259359013193141356710869430163433439149204307811013819376948814136105930786236569171361088473043624406967761318077411041013630527953334777198321554356756273623301131309007628223259222611328598994397242841976728694448728261639438855553160566466669737065926310664387407627003349444857570,
  14422888401307189019854912062546677814267025931947755161914717160285922761773552053176918465595239010219124295202624590544333087632731502746796924420991340899221046,
  100843680457012578039596870748684967740565030413144072106699006744347775346116813141273368845036045748180354948552048032193071707686323522768267415554405953481837523325597898429211680586358379472480847244233055912234998123560018936133131585261310702714284250256410616990136902407237783594518946662024214086306304881107765844885711983249619106336565263496529855344189708806581615195525602024949168267121122772616,
  65803571865555966525703018362300779061825808251186864533927419371537706426315145654079268364909432833097518253000309052172998045608466104118391361651654758399569129311017257229681905610586418439212917113846245427719278842960791911046823709795792626962753171556944385011797636782567703979246042545452959848227301786551831470664906716216070911563168087019126,
  1359923912657630423996315098776479997472510241074778630511454119515102853594775729917316494825006240466262236096880256889977172318155589233163415271880441324505370072051034249203783218491751543704419696225892355745896083685850024225063124972574508915038230143244767763901499995,
  29379942556120124884966180149677192915104670980008985038899925820573431119178368355576119722016035379182913540006108454755105664064181923620786087453407572569553186876017248745546038587639492794539755570191238558194167879176882689979937043961801135373908,
  23732928594086143132352948184720581498545047857375075323265346473088831640100817647176162110359346702637325708770796092009354130595844796953181819353248903535065026050036847426195720056449924796811660542768786709056162032840267,
  662774826998093600785313137162525449033674386128392733271798789735347353884418305583342362416697088571862636276102871642980084777999145949802608389843310671739514422,
  34437197633086713375076937733952893331114318550634911379267212616999096029028510960756537473519756319057443,
  7424265062105202781535941742086896386666711578173258558841137950556722312206874,
  6073591108379696244472328
]
def atlas23Chunk_1 : List Nat := [
  775255683184256608839304107208906658324339914304052784853585317008968432900324349912396203829530010441631803733252781942743182700948912227622066877694508074655940436369793913449669224100749062552057820722776343829739798112630892547688935904218218567990674006204508955409206874196048691950312888504944800532454445536092873846701542393958012662268321983809379257469424108980593039084226671352380312109161434994476946222557153458417915709125786421426263054349750872608919254751232945067420104430786157211745226390736635131942652535153074959503397102147708452525225643700704904836287761039988351648230597143885762459027004282068654014401950718873391764266681811009716358878,
  15123494628289086889654197523466663901773845075725684157343565760347660099656470760490137386425541471422479489929103730900280185835457886966348988540861143160151903058488,
  12509861550570590452149121337896858708620242155457547713406787970912330862068668156858920747570518937954738640277391767050450431110265966524224048,
  59847999969457274941203786346658516480176182504646506425209943596121680583393363135989749070443178990015273569345466788978794578401989345592835536194861348438326468724191880981375037425554239421645317843768803210603815633866598063226512162226322793939861610909521967860978400546109213710090707399350420182151406272947379518646543325301600947826,
  40949663305718837088676361132193040827368696166328909192757426525593570003533008260283773483273508672194733106155708292825739462725079876187074896219992831548008459248216757402170338592530998038714696322897992486418454607459365616031349675448884079165808781741212541233019915089823889684480928354,
  100121155183793759369775807209202558960325090692503500547830603876878661807299354706345545783958234199538011323093765963123697861897589012317961985558741282841950428396970170828150938634375929996285063578628480674254440066121364732811351274064,
  968646494839419717792571168223293801278053438504884019883848523893374194158468886927739474333977119378975621524701904632431069849636914519266943720822779436803546901957939248424411077528072885356152470028299049542,
  15123494892134363623005613378813217388660287876909094031434180694552703736787913638463982372387802519178790909634309950078029008948683965195703935164598331453396398127672,
  11377652998651945476042437551926836000458144430305208232467802028877830855116045695717206586751549107066037185371636559494743515479596,
  3146981091208709677666113243740328972130561357450209466899,
  6103132439685557980773896
]
def atlas23Chunk_2 : List Nat := [
  6821999164909874306123565037857559734041680521171285577661462235321012365837654782819965267454718879434770198304735533884628496399583989898951702906264863391659739163546395147808688043668726786064758588921421375201278113728931887244684330260494920750389504359658209352947614810354468806861607816106316707301415187647089010116124500422453055715880767493208748509031331038296369466685198298312557365896468160344243151031097175242918854914145285351200297346053689375712978596811247263,
  1158297234502753368394814755738760966444884925392647858914149872619225031447079892000681100247024275210349478583671799411460850206138478417242786718079050112691418435232127593529900336585545510862910748227432659939121035338346224613854798,
  178175360816921992325576622504106194436323497142539123487764576566321837588583068341397364229537425754208746248123834104351898033868875409997676574888378305584933021158098423953306322264988105016012783544752792713670445831147163361384075142546728708533470019382268805750743272864817666958694890023916350313345699429000128245632506653826487819439907728773160169376070209835611563120946877330268266328782050820731646938661464646740247104349434670986137472839172580598107943893544734368,
  43332221339241061778388158168283893826150304407792560638068268345636639264735285092066773923921284181057101094765226514666503722,
  47211747431573152802701371439275037044778604620936191450792809662059318508537288854207443114569190377219838882225045443783127298559183585720026057874955869199099778720119129713079737391708825629318075707665211199135266571145024374637046910392403868154601679855256305602726594392971368581100706394146446922194096744,
  30807102645726215671297030290698058187385741848233230480233994492912040007369002233186113084931329956022845415631579696630086778006648775640399512565170501050080188714772988917344426021649743544043275334161519446199777460888693540250956579324410493908620951126,
  28018896633262753122218501753397976413736056671475890896042880170102299676753588185760857166842919950712277971836482588186184920343125348456822520964081712638742126658791129332252525293251702102113364511153663077164597429411708359087379027354204754,
  835739516048899197324546889711056100819641086446991088195988225555527313910470473511634169083804611606838273871622028046914951959268795252672047520383509994885195661152416340426492528346412601819409254295806092310903285534953035,
  14422888401307188854402238895587705524177730257939776802319849677489976687663149387440539199443136754294088721324090261987709949914958511522283212117197313951898166,
  9190794899258504313673448332564002005750657461057032899841668030419396265401655139450858734476256445369891,
  26529452113177793217193967320196203381847274424943163776694205928530000408,
  19033948372763923831548800515594
]
def atlas23Chunk_3 : List Nat := [
  140555576422117480658615717698078840877658143487460722480948400651994437819181282855148210118307828703182769508675005321958008061837910779780994077403613475188111088652934595969806702922811081383193561501019048552563993332530668163785180446126918414730916693183142921809344490086258046768256421433990488659642140610246457378673519226771936501314622241619741974724592493768120025235835004623658217747980463977419880264537410746928541891796896928860475030,
  25483038867287150560078824573871533459693234376805548984323625610069849432183038053865223944141356859784221712593681342896383073366787070013455500583820635732025745625145779734056441984077784707806521719031508941553828513864837271077454,
  14422888401307188885619724398958973087906021516878747472041727455787881497774078005813170057425398902295666144376428346293897580926500708234056942616232981464461878,
  87467949946341635185607783887713601915053128081950898833244727350132183806367310900333766799333660168443445156267126833396816106126217266022893852940180956698867997760013078515467551652048327235524577842048547725337744396928799720174900701756583322868652341487309755334178248644136211096559731307094461378104570900558310967082657004749558871892767682875260375804835305669842160720735314644610,
  64261300649956999144433885243936043920396265650780074508062440273662857599546066207370054885875497242603165609640366127737450854863174023978577615623567223058484233738322600826358435815477729737109094760712873860366295901503156762623805822015010407663529929816165671895604956288754780314106731535175853670267336176978330690631886467591339970695852202613,
  36370607242125562920055480315711307805920334749253538924269536747851873991625873104616687278992528421382299117017434975609799057367064347400058617579162878642132620990312188523889677734853182890966991298630958284873681965476212587100953542392268984191154886033541333312556562652765,
  7784905955312845567912815256180249329949140057025869690263038786272972111715945310748,
  78981665110060943616871678006485468372619922863940270068864252122840241288733829056961625975935094875663893876416033919935372494810787326650120143483563340455707744950599134121644035126316405871981046700639517254,
  15123494628289086892927588131362804161818202885949175508389005130786724452019168889693822193514084068863288424143787213999694637319552659260865696452712474988992595496504,
  11377652998651945476042437551682703797931005265143292548897920016912877323921931331768388454102647907060901819408391892837960628845100,
  176403250677374385263209845155551890677046195959677752850,
  3829568116583106522326289614346
]
def atlas23Chunk_4 : List Nat := [
  134044246816190274512873103546644021663913007367835720623545176415535621080776826820153474375338221632238520812449035187986472740024086852695970941068076212978578848978477321647670393872532653097198246391067534373306775453777031297083802982654812760129137902073255895062333349985247471363218892442728828453498231144876903368631901559931274795123012653660148195279991562820876844333771423855023942652780492041345215770265880823384316418513845620372,
  104209988630334587359284457813494832798558796647792846847712025424194418113983609462084511490225241377543565350473101329156367757330319870944522234131437141244557725950188539713293374515218897651096007103217200071754485840019675852339669583,
  14422888401307188816941256092800980147035656673804315395746020883675736179287460600241309732964870562860712059633028696552767189585482152028680456697556052788383286,
  11377652998651945476044614649713077597504543382125500735245700358531696785798181391551570144656704128084203474656433940237964466458156,
  67382859784536266437462092485859058717361141400729237557176491169568635040254792538277942935796108060994181893321247828392547868134185269287533713324492882939417850346263469425006387741010390836107556458613612711243426730498743479086407727433964171399765522093372221593891435205726846305964361238647147343253010344659879028304893045927191064578990294497465975,
  126918642464279860666107717188470298058312136225897376226033645381286504635716439055788627846180959487893966774857099239301755173948570897494116719224843012014678535022476439923148925958408544507981073677079501339707070286019378383705446997608732788716222082690994013212250,
  29379943335251570737480794254280135429542432396170808537808589294579453077016168703212817063584492294058196283043754355277186617362011538176775560055596783655814680556677218096850412901587402185624504415116631035974294225261583515080078325598589105999444,
  7424264865219922652333091038880919827874503141784673464878480292273130154495514,
  13754738236720265196047379713069567332918617120168517355878276906037648974478806358213239484727434898651535471805870851249776313130492114810706985001229658676,
  4599318017450920729179545341632578005358845626769496629696722707033856198446127997327195799272904925474339,
  7080330907921984464202825300299545656840049341367014464227053675749587480,
  88814839175306715798032005205514
]
def atlas23Chunk_5 : List Nat := [
  121912529049449693557320461513997605291404396465425252136506248944870128332590849796295872259275218290454677248671297893100821994395297261597368024789803694896930017510633562751078392170585204346688856705450833752480543682494378846478313675501697911927630501351618621747233090460464748334426946280686748182542985447473916053695803745105860201108421715307444005121942993941078107904188237619226265270772300725562515302311319357217574544,
  26720902093184235689371587518117882169471794768787279983561401529409694363359058557282311598627967787468221637569887722192940636008382175881216546284328428916446861285064525787923727364418743864614540228230953922588427085558677595693399412304,
  57598401723969087634332116888428984747707521522521148747897404941512191744448874663176728169157068502725431052053520616392416660037136301988753107555774038846488118,
  12509861550570590452149121337896858708620242155457547713406787970912330674782859072035686006082343901099029880398443975359259830424227665147449904,
  59847999969457274941203786346658516480176182504646506425209943596121680583393363135989749070443178990015273569345466788978794578401989345592835536194861348438326468724191880981375037425554239421645317843768803210603815633866598063226512162226322793939861610907602064811614089537044537917777220525534576430222821114177420975935890337794761952882,
  153435223865505609273628712071192003333643493955862184063322977082926789280106655273032554903428492065293528351259189713774472757171226716038244207828126629396253469936111378528773201343700807820557970599232668096650498320534380740505919537955139133227517784467002519836160464685645727919981102690,
  100121155183793759369775807209202558960325090692503500547830603876878661807299354706345545783958234199538011323093765963123697859463822839683736752095690351282068176566137505900709429186497230689141590916786654490502670300582163532975323066960,
  82207185963655792646199452163306923241144310802354166494965207784059254706214901757571560271316946904198102925270971551430187472662094441480952170620154678291135962271399805518796409619580466139615938874279493,
  15123494892134363623002719519486183693423420307112432306093267131010754210250244548463482064531687522122713093177561578157406162052498806155891283719252007182894240894520,
  11377652998651945476042437551926836000458144430305208232467802028877830855116045695717206586751549107066037185371636559725640961494572,
  178524049914513115576203237984542749205541010913819661248237076,
  6084226817148690328718856
]
def atlas23Chunk_6 : List Nat := [
  121912532282467759171479977837083444377561142908085203656396676174641125799805037622857957444774203060877444670449254033871032097544309047130783202254020773560640781377949062196121661938862101212360581840646349858895314768030431238988788193323501000240083801020672479567033965016846957620411939601574879475130696129045863743529581992952273094199573122086790976490743707564887832201105682377765334978432481981638144492183484501879426704,
  26720902093184235741423812805419303641452486471193846855773459135622514854803906503586949884284869328547356937491531587946229155286384966989982392919443999384271566314890883330445517951919180274708949423496177127924928232705907218226790173264,
  186830407143964795388728822447048797234140209530162327830522999976777152169225370344659664190228385447467148663155935371286770996353115881564331392199261694997461641969557838493955180361814092688312425865545256231258120732751956274715663650341175757512627830350306788673425618397691020151694307460973971209821662289838611767963949155259273568420348631255553173962904402106593749648622214168575040365465841978531873000670646194793289144421666138967572055383577423544930935418184452687269538,
  119055204149853216364570763197263286417387105923266847789556883735222038089503650493502518426289373319592451876259466218091005040418260573731961649598469127401560184138876504989082703436574973824203538429167885166509554614216240779342414467537413624469535340930931538005873439322866979409889799720244162901550040416006083351791203934731746130090180401602486561001763207811372154975488429999884824966154795413267625447248290476995215,
  59847999969457274824620088440770613544214764489140056442854456119255434192669004600319811620383400471016573877023173783684795167217513248141032240512683993352722231237577410158988045747628404376477564524682080478242666063241847928456959487891659551556421620507236630402197666899758409056708612921663969598232350611066419042645045259745951235698,
  8975385487222089351759898645657258194624794345599024196318880363342149251557499412173518053119946145314,
  25483038867287150560078824573871533459693234376805548984323625610069849432183038053865223944141356859784221712593681342896383073366787070013455500583820635732025745625145779734056441984077784707806521719031508941553827595130852931014222,
  74767000081925688636488555178723861410568885254556917746098814035756865573059196356559977984965025965262513464397337025030563682632825090120845197681570804344342539690769786879820354301442144610881,
  16628458196411725983940387612777859585111659773033590282704602781343008524904561075533312359578586007815147382758629540611523495133689997346007572939129096018217058069289176134336060,
  42631185790781770573210322253691532230987096071666064146636261375973408618853192344575690674803892240082574013925481405297248956321324,
  22471319958052894425254495927187524675987657168938513,
  5079888249939117372885872254474
]
def atlas23Chunk_7 : List Nat := [
  121912529049449693530933218526595541408683186716409457496796055023162740260884805994100665258044125780434793291216207353413166599604728782059206996139122938065508288192104195687468040955462102686705771590997249838393687069499156693199548578638387979017355344507811002288223789062193760465611679206901309741405727139375933106571436098283572018911522459478202497357187041911710016606171474765830157468364092180010482315687792496166833808,
  26720902093184235747207393392853730235593225936488155070137485954711537808273684678545715535351725443323497244573053423162362534585658534822578505498648435325305722570842315181830982204516954430357882074952655334539549071385658447434218112592,
  14422888401307188985515678009070763269069456404222925798680138924284408394045495391706078760745098227526294501791288724539130573081471873749281672690106061132152374,
  116264847802591031606026135934827428141979595628190281044489144272688021679735100293318922472949963412710749150772832688377478359979300180219498089690688485261557315530095049667431578413775894051245626559798659838240402615233013720439155903615065947670137135780482114340260275136719676974922429011232809545055934402898932565521887046318450994339212489947456410094823949519254150759847470122273706952756657214126020702920568225422,
  40356275941469764130551515303816547455406099937663004396546881967817097217529346320840319547728900034965110099655949863,
  136277854659199712438092355234419987444062694012532205076640457124215469498464368913526642307700717327181258165965993218292530738478745209996081575495798488793198766015227992587315534121168331450101300801780630054695586433514541673017388329488863454541482819797787067505298513851997,
  7784905955312845598242856602102373692668866455691690654325568069461450090597165578780,
  20102572454024644195075659007998614402191921298632298166175078155286390215675839021903539356869952222972973160808478731201295913343866322504542286527175800054007813762871507985161018537519499825103619571268,
  936267254790469641293589649410695203050751439897977704779523572559313452751623436856386306243084485422265748021206380031290317396232876860266099359813903032418961520082488,
  12810098227784284781042872815080577044527223452448457039407050450092661268996880185618260517032511122011397706730593474498407485356088102953499314737,
  5585396198610734875558466169179857819287054,
  20286743603976357115930116453898
]
def atlas23Chunk_8 : List Nat := [
  116264847802591032788773424074073358103382532138543914687299794556469074128974011863085132724484163936299114929598230280063042805961190900336381588172958007694465556379502589059304921213644680513628375539292366345402637652140746438871107636944505995841594357571794703801674116902503139297415500266799772934006231771371902557695245468776293676330796620030294472624438373737819365572312511502363788072112933345775911042701599578766,
  26720902093184235741423812805419303641452486471193844750021720826386818311713219816790989126696146339243111286804690244251647137711202129793981764211421831131259239775878639106164626131315102604569639246777490641835175187348621140948900908624,
  15123494628289086801272454229536679799745383618731387917390231723076857739437581222588290813799130976813037836290084709043181136065003370846186921646635001966080783552056,
  435635399907870914401985831267457450157339716867726633787921829187644006007580622299370388179433392612109482223764973892190207528748037156517839054332624580743558247875856631485857998054392104554453621222823295012470739125407131844251079180086449792776080768838197082717712255553065316979307299635291568567880074971735169857456625963785769029712112423873188310401728160488536526845895883721896988360378567509623192128799159357070,
  40356275941469764130551515303816547455406099937663004396546881967817097217529346320839036685412138503281876099202166311,
  8358979120126077301576639195584932523430133560298964564054160365722351997312807332720975409695,
  7784905955312845598242856602102373692668866455691690654325568069461450090597157178908,
  80280455042632610006054152503229417227679991017923990717739460726620365924037989997628476827457955961130959887959933155693542453771576603008742354121244803018687463155663872576949618769121548964468690306628,
  562644974733137047421675745892856582849976239076750102370279148834996660674800702513024005163627327563153495935771424525793749396330719375724477240249051236738712005825080,
  51157657420398408016024911472497969564853417112123304584793957197143265659516948876445410191626957900326139673105666918848603390962800526257163348529,
  22305510482282401118755003082476186020888078,
  88814839175306715696876931268106
]
def atlas23Chunk_9 : List Nat := [
  113539890432217804278184863297823389441411184814208613239970109447057117019672697404493266025599209387260296653226211064879937655855648947934812862555610889629934251487352136231463440652435741095529656476338626666361174610908289154246029051615286598929534987088116819307416481023834795193385034060945091528264551553294000315080802979211855697363170291742498518300416918389229119388546305490499509003352459687749373089231357581,
  26720902093184235689371587518117882169471794768787279983561401529409694763399118774423346148931156179323664651059708908186010868612555399560909542389883086429834894220729946517135387717752673608451494484606647863522550587132292043051404103248,
  789477525702628466877922423103863073987006644995740399222603943127408796973830339510081098423301284355920783478400119528391882287095488503342854803466320849502660422423096,
  6564366028427776334545346773220130431335556972563388249258809290700514227919369013939506891873568355365201857586923806891616438144762129805981360588338,
  51909865268638384302162740551569488446823391344531938402773234390217624815181029878097099615113542834234581603763241684505731737152214561159737013951758621618031425248883162813239989575729078754683338928662988229939016208795886723026267580264551563981424935201741374322418232777435687790194274512754951397176574962411861014124,
  47211747431573152516577090052231180686140988874573587503495558515054337621322748927485999764074532613684863914763352307685582789394174309933945894896682265933641340375891893632179522012731198147783993757423719305527509241694716483891401889145436131798811814139744089078882033212831166203585852483065090195175769704,
  101767567021811120468051228333491047654842574851360201999718774828314861439437118615316905752173087282757388037571388016754265388017890498969259994268981583246638404248230995815351167618461429835188616101381733916378621423038708543410766,
  18721980030767631554263402882507904050951532147911618487638118332194117879234932336777548350118799268440427494051034663317711397061010062901989362743495652517029927643646573374036411128113704798785,
  16628458196411725908358635634783088433352340606054732324426224812881554841422780988545342880234089615620886304253839771815857578032816665691462756424081771240827572962461132808522300,
  42631185790781770573210322253692865544155387802293130337442269817740563219739666073258805841832646427283613299217833379225741226413612,
  172268799489623423108603364409718643239302925741872657,
  3829602009059294156044131902986
]
def atlas23Chunk_10 : List Nat := [
  110878799250212700282383809381703388347120659007786172591681390517935208509328793297824332740670074960248096607037638789855177572788012542303949639871151113039898044552090652556093523478298279830970701424793325245416827546622466234439407584937968906007757651494132781946016814924318363317944815138453270384191965249493975566083955272184197996045187677651986202575998674548954102720802292999023468607137064046486448781251212,
  28691350152461059526285581363650326852712002746265136883353690909937912206936769491324563246392822854109072562434207563866293247999682015298921434068617270556054398549350910747986707312553372850378913695278366600007396226594506725572987618829984812627,
  7407419630573705714276094166319306387488035888292154508917135656173121118427651696240794675740637441358186010059075147028544891394252291069088687852182619603878689963176834366939310692452277385940348331444626609965943172265328111872729323399730034516977149096333105130797047669211843327530109046285146238224354542357728332161973871561204693142759803876499545872284536717911411172646415888002234658798839925284130851824776792390380107149126414595604816615184174105175010058646200272768213671640904784416423,
  598845721431161708071665368408486223062270723051638644300683394946780587907770454576995052207094645731354798800291792440367592628193444194862,
  258537840767271891101509871555278549895784884107271075290373895397898795723703756953144687654413018311322556231017486787254691835214689495824285020291801469106042450883124202159899870017309019748111101621389239545695870957179741983276165424469428344281242688514326919162604891418394667469958256610752422985333591409715171354335528734641138998199465875901125758584,
  126918642464279860666107717188470298058312136225012488329973736899861821024391348427043764910481905018936313575497752788771411523829475108811711742261439187816621942342778530285180489029914850237180724907218398125736080840847744010929777368057994378104608847112666307628634,
  29379942556120124884966180149677192915104670980008985038899925820573431119178368355576119722016035379182913540006108454755105664064181923620786087453408905882721478753851992913648893107399792846885197968609374361237846428755259135647500042588097578274388,
  7424264994744035036862725786261924959271530076633305918174227884300683885261338,
  13754738476686146553225274491354154987366462480085005182840341780822840279859441251086520762680995648387389255398656996547314528423779816144546143882142433844,
  2603121746718815926637628122241547,
  7602447423595727648292804343896981899946712656049416764253325261370083647700057627,
  3819687565859396158081411852810
]
def atlas23Chunk_11 : List Nat := [
  110878799250212699514413963255717685834865184429350167316903251907997517566937722036796796837075106205206500134110045012767679504027271160882599383321397631240806747437667184159252785476005741972302400159106431376567837726265114585183540544223158496540809666250078063737631137392295157346258698708594918737201610790611008318315807208778410291187718783834395171104883153643087169678717104349857099552345909446050060175412876,
  111894623270954721561445437067512993583699546883846176948414960405708888236327400729922282209663408847563900498880187084105182696970647028731415906484844371781277042735047575775648064999086254923157142266125392673218592506044898945579951401327398482,
  15123495029351485726807110009833917346811388928434748403028595024101440543161898139021938820926548464798632491273810672460990570072712524058734182405134147472476802307640,
  435635399907870914401985831267457450157339716867726633787921829187644006007580622299370388179433392612109482223764973892190207528748037156517839054332624580743558247875856631485857998054392104554453621222823295012470739125407131844251079180086449792776080768838197082717712255553065316979307299635291568567880074971735169857456625961674813314669210418090648950462597654504568813114965695634449687707687127275929185166370898185870,
  62755176415973632167148010125445311789841178144887265516269970570388557384241084075818920858654708377548276488875716990003353844871262020517623000682609913795110895030467867558939405234357808509178181519894130821422680818757396702207151663084506307771393144539468724896448175277420701341635625484331618437333163441882158155494281265022725607567396468,
  146327232232575997613552772589862064900244975039370208737733984224748912788297496676218995184066137468996008921739220280181052120710234867012455663725652373693252801815740116536562660870797521222268335707676596162798058741871558706509702128621685233366312846594339197026750355927833212096096,
  28018896633262753182863739734304993030318909163043148484855747026575326499161639699462550160341577186071397456630490117268070245022948822717437900553064885417078239631011786831360578730790064356519098400779307170561461733380281191476453436906323538,
  547269339057042662840146459278350764636243787966511623931808724368105847919112420270923414253034789654082483957903073840512451707091668527294782962722051339569138005468589005492406397418380557901470780898884,
  15123494628289086892927588131362804161818202885949175508389005130786724452019168889693822193514084068863288424143787213999694637319552659260865696452712474988992603896376,
  12509861550570590606487180483477126020046116652781696327545947705168614520504765806267832536164561642589255572979095189939851059918054788040526384,
  20928047558342008316195100478197066033532430,
  19490763133710258003505971728076299
]
def atlas23Chunk_12 : List Nat := [
  110878799250212699514413963255717685855437111453895187433807534285873999228676738053412286227834194866500811256376970800192085195203609895546880781656843361592447384680100888639992876958498992336889568407722739425574998458323407571062575872525461352474618558243607530586944179591032579725797201208833673583467290229697945015997529694958456255785172011850665639841991058859072067480292938149338621392961460306398220189175436,
  28018896633262753461831834444588705150878668562319499557067217818289251267472323511681177292819135377717513297632031939724782230368865455147353371390348642987756815678396617736972260846114170850882638289423564270388955248400219907288968276563580498,
  15123494628289086889654197523466663901773845075725684157343565760347660099656470760490137386425541471422479489929103730900280185835457886966348988540861143160151894658616,
  116264847802591031606026135934827428141979595628190281044489144272680135941527782795102830737456365741801180148300426923527855221789643623220331878690314756880065862779741705755720006300276570430958828133341367392981834402975845309019774508912032000728530554209773028293685086205300727248096854823833230037359542077028609185693372850760453682619458289682451773052901636904307854286654352935840516643158868867652293265027042905742,
  2209882381751994303472782733292907348231260397605595881877810557473288893604900882769051772059925147158386197824730012845467412211393591258631512767310151774840065809342414493048288778243108556349176775465182791493723783062803917182313385195607302968826214320778016015749980731117178548808673039027322932532821743979743051534730564596436156866431236724,
  39052642160147511837293937556848666636379725513816629284843243919137103316109029820627021113866789481924535427854013785930296413352998785761803632280565509683522591586403687082275437769436202566472200551616909276174230793750157904059762618556824336528817196147755398090187348760043089563232,
  28018896633262753013056708633210344657878287624256000053932434177942959656656059663133522085382837718518972374687636781009211315910441749693199665275797543517983457345301748243713906069069474637256712716554392906072987408050442845934373125896318546,
  20102572454024644238586483379842747408564151245955051972854948451637748896223319463124608548402311141919434825460812695928038728706804813934592150450295715482374869418843185576525046842321542324044269882948,
  15123494628289086801272454229536679799745383618731387917390231723075524426269289460132537492766777437101419354007077213930872318005995267455453115192075239520342508583480,
  680580822988029234517303742778111000453821731849689180747714653662738733316797733927115106455034113011625614608612857160882082433092401182283939376,
  22305510482282401118755003082583938172992014,
  98742455151345307340832324787899915
]
def atlas23Chunk_13 : List Nat := [
  110878799250212699514413963255717685855437111453895187433807534285873999228676738053412286227834194866500811256376970800192085195203609895546880781656843361592447384680100888639992876958498992336889568407722739425574998458323407571062575872525461352474618558243607530586944179591032579725797201208833673583467290229697942802500015236658564274756913752098261678774403248809773366066107649098018014701877712073711911744573068,
  4451628499949601465967397344175659756989637649409435282689500355016555857498953536629557454999968745810041839450232551961671013547387494859487065098600913203328686879816093365880309109722911546238821479034432127965553066446380198290448502489808874942135548302116622135428088880284387721843850118549230093158070454492724813429045760416497526273883600443522317652374284036823774972489614181484652921604946270547286560600340943862030838001845604048135245267863336798683532218832674424197124328006911031858454409151147786328026778842970614481771171501793613362396501944307949060054956296113819947162333102106467510002614022832511661797081543328833963169715455835633151083176268941886748661152321284678898603552921671968267177712,
  225864103085452510125400345915853939728301113469163310394788307190825775148444377690939876612473982514994738611329618590165226675435813821691545751234710431350212503329236489445652402153756148124599969249930448529386601110341002161535670811926548633104515451431671831362003652072714331242594977523245739659049564647626806560841226319815464589207384183850521359448902858813084911759134482696847190878709779979780305183639790978658818663211634253399600307975536900880596328140876651680595915515687588822584691527338,
  13117540585251107573199695260946794650471434946869454323568915173640933420797860336921147573543838213960311351721692266927794274198706146989281180767794,
  54431438883927762458024597836602527917616284402483921842626347023956836158203263585455544326017298290950360639747644912572282162016120535682632396551293232786344110452612318792985172753304649108207091330118593797613875999081482137796224109941836300387535011479684238382116042223656044942696509979843537622624218317824204831698282094,
  168703812750537035349706146199646739982008776464282047496986772392071178219607415754142918157708751793927987432731397181470966070193502263701948814818107151924126944845342100529806718661739065650707845170133461035503733101772311174165807848940736842839545807755303069144550521352450898446958832786639469690470,
  26720902093184235741423812805419303641452486471193846855773459135622514854803906503969368884414525837732826758507036692871138294556314623593418005446261944580958455818368136082408046775268996501375757586968668511689509624799649394548734430800,
  18283183138941825958895970818673771169519285051765261561261993823881948306614858582943404763647891549912760814520946271848445135025587680815160111242074029154864590836387801294899435905507921472,
  16628458196411726102711711788718287030997807617865801515961223134316349346875043389306366735659464185883340022749435069291366272798940849160358153211318925792719871560205020354854460,
  11377652998651945476042437551682703797931005265143292548897920016912877323921931331768388454102647907060901819408391892837960620445228,
  166263477797166551999937033266334560891185897322203665,
  88814839175216693243925426605578
]
def atlas23Chunk_14 : List Nat := [
  108280077392785839135179088222385242863135454538438455321001966786140594182694324747578363465012366353373907716014909358470780331162104240459211342633451055025397513922762777859032457685522002398308311990417985645285830338762733124312561069206861544959925392629462488733126692505938668400755767525216050212135237470844297213905348647946261022040670987118401471511206449884777818907662173251365715898040604130620074504843,
  29379942556120124617883387694571036516009699360349503772209059117245188985851570485472376564579481630238077586596414508632865037423346880127428259765470382876090627896252829416684473133448155286698623151162693410747246812391674928703062899140464352431700,
  195905881001390028907907731967302075088646803124110076359796303999907908468118472065442468430454651090522803070170769622098138452734341180989084755233505196278574457913474246765719983410729102559433846180515890460129704183428250827868010462508299980713231501997816586188369659040581451255303118435016474927914025421305387032963769819669608457528792123980641910812674318934272994763452629821987174090100298901477954036565448583124008900236946492521905747881994088475797250086370485895066791448228,
  12509861550570590565871901761004252100440440127248243640488543676033910198972569844578406078008395364638222731407390581064839471773678384552360496,
  59847999969457274941203786346658516480176182504646506425209943596121680583393363135989749070443178990015273569345466788978794578401989345592835536194865857412524420363620232079360620412393810068994062587510688707929495638337710602024433406644772035314717788197910698284797591131399741506640935583013175890569439283443154876852828875079054003826,
  4491521501416914774589414585378184701541414108543253703845320132685981323677293032111506654009613092386,
  25483038037475810708400332944982416314574999588763504012643243340882963908576124929831834935122638873408951426562985332666407459843211555062207739000277609371096784054624944054745693629146608888901885309212105064010335731107045559776846,
  734033258238426990813324105476885119244046336458429330881806210845615678054664451552439375776459362546797629590351239229956946738681481606281657788325790417470434059980283813754998314054812329589313,
  16628458196411725983940387612777859585111659773033590282704602781343008524904561075294081787113001655518711063014912971856069939372525987723893296099116950385782357294727081621112380,
  42631185790781770573210322253691532230987096071666064146636261375973408618853192344575690674803892240082574013925481405111431487045164,
  5997273502058956731262560483138175921508952126917137,
  3819687596595180143966837286410
]
def atlas23Chunk_15 : List Nat := [
  105742263078892420618475822880442323524302578374354266219719578760312687549158951325615977250399481687656207508820609002807670349531839538052376417324301025926497532516230546322929174093026681595200615505698070428612206797145784823100183615079933102853549545695831766293177275491997413548813468648740295711898225856877615164528381101634056563337617303055735971126517579921021108526534190057686111214605483023504772746,
  29379942556120124617883387694571036516009699360349503772209059117245188985851570485472376564579481630238077586596414508632865037423346880127428259765468169378576169596360848388426213381044194219110813101863991996561957761071068237619314666454155907829332,
  210352337998759478087229183996217665061661348279426103460541318068883078648518872652035741940923651559524309024544079382506384684244656764669413444959943783388671753460266483337604371520926064301373609124111641903722021277095061127408521827055786131869838655228689868890308602919570242753278787613630422204307551963396976459274265665494690288500353091723531060428352645800067921668659416242946898150968269904860385182241546562928288916826772642685939193367234989209415608704629638902142547977368360514215,
  12509861550570590565871901761004252100440440127248243640488543676033910198972569844578406078008395364638222731407390581064839471773678384543960624,
  59847999969457274941203786346658516480176182504646506425209943596121680583393363135989749070443178990015273569345466788978794578401989345592835536194865857412524420363620232079360620412393810068994062587510688707929495638337710602024433406644772035314717788195990795235433280122335065714327448709197332138640854124673196334142175887572215008882,
  4491521501416914774589399747688064458358247682392086552438205768587750193795046871765490922041129314850,
  25483038037475810708400332944982416314574999588763504012643243340882963527068193967134772871616332805126401555604827615921917568214780975228516145729446827898520611287304863555848465051214318102314213784805963839212015436179816205446734,
  509684289858716226034002806319250506010133575616880901094347913161018721683986876412223479014853750964703489055766792819381180877882678552805243956597569714830385526147288275409868357161414398100033,
  15858133503352857543514450351546458605061603519836412340096822091892632656363833819949652015347502477288587717209018223590041920219382119765547274656174378844203538350321187386,
  613218018745509589065385337250289892415765220404877971763899796425503322017556945486842933460064917228907313971498795458936414851270086855743023,
  5856712404354449932873594221814624923348586061328,
  3829602009059294156044126651914
]
def atlas23Chunk_16 : List Nat := [
  100843680457012578956331535102165970190181414189088329832594709403506575208056159042666270343643259330063389467830019193438763589063466990686674434865519657073253457457781994506288062354067728547389638084738346442805712872783615486049582712031660091643411492833268111141415590479201792304169009789459373509833758960420597831329628433407204078954019638442302367851475280712623497013117937750453674808379782582920,
  29379942556120124675115414649574891701025827668904964690426735557706529255080183533042600050020991517118560571843800178478080519290042610505731567924437488603875971610918804918480655542598087607040827825263138494837958426270450966603366119649691081653844,
  225864110440328868230541980509999613166143814618745510441475947867335695210939925248007490646217312490345471394838663909863912298107852137012061108241675964801486343632724443392730001606279817265129273165833932550767328615665569065773910559307445413601607749844632450738531357361024980778892561072378540983510367191586187675044711941743364605142135044289728533858494534263093430570615674577397979401919861224910106251958127039094912122951034518872044518857476299697009961668817024679531151086316957523401060126378,
  13117540585251107604431046695523653228762692317057149159076941178032868958119754145788573137538368437362009258506645519941533245976399032539845324591666,
  54431438883927762575838215123736872268298688049502976539194742178842629346846346406096835687521258971791263728239619756237216844927110926343865616547006767428972621105583387614271124783932250589453303821136250926221360559985942668042295992900421185022975544938324370803157841655176797687686123604825358634046267497917209642748511854,
  45024630958150055697156306685709988636759380932747069788735208189071160103786011593288313707305185986035617359212199690219266575483365455137520942388903574049373310290242526184266933999204432530552584136760850954947111321663662439729648771864536610523412913014483517454046411845733295908181971473829841604198,
  26720902093184235932281972190755543956679203784014121118980188676299286379779340091387093454628516500800209123559496633565782452991863395819369622998608585994182419086443813962929233264403131028793500782004447099274482642774167006773438555728,
  18283183138941825958895970818673771169519285051765261561261993823881948306614858582943404763647891549912760814520946271848445135025587680815160111242072651691940650443585233043901426509914585664,
  63330112436756030952724311431786229875626444320305154222377193898476007944713298549206228604936681916491644527933694805525025253654518169666527955021751047756594167802812198458,
  12216661670479092264869115058328861428368374222224122788333936439828494007009941833770885832188726533214036081470985218892601809872988580557359,
  20928047558342008316195100478197066041932302,
  230007515090436
]
def atlas23Chunk_17 : List Nat := [
  100843680457012578236040013111306192287318581447948954636839232711739660796362210575110062334996432953907061460937529652882959000075596433380135204505404500721420559925736789823770124137188393734174718969212922067161152801523100519207463493329123567671114845212226193830544304224948770226698188405648804320930395479136525085524874616940572856208794267069500916619837455892052708801205688347593975184229786455688,
  29379942556120124681474528755638592377210695822427033374109974630181220352103166441413150992705226914878853686729568751447858171940114513327680471938368307692482355108714697440995420663797325505512809750463046505013069434928274543399962087570441729228372,
  225864103085452510125400345915853939728301113469163310394788307190825775148444377690939876612473982514994738611329618590165226675435813821691545751234727448049410062662968090798588791624102502317961196307384199300003969980496869185157451168345756167299878474901904324391159219523979407632740422744494626343384149261832870045694870492643264017977045992004061502816779108628073224130010533192649496933671949664637763661371027187860440221353390563711543488399222893745849305048649104660232509936499315746352612249258,
  13117540585251107419882151673665230325273711672529603125209198967398436448395428279568439697137115929876141355200942982938701555505428383986097709911602,
  54431438883927762564056853395103204529892702798539636592258778906508887833654956135423844053041811084781578364841577048517860547146473750756591049316613269582673154877003872553700637061100330316045717000779442676963640923172552607394722916672812094000651920220989941133419416787290372634954576677789521605145762386169499880832110190,
  8975385487222089351759898645657258194624794345599024196318878985879225311164696843996395019432324250146,
  100121155183793759369775807209202558960325090691805447081125667866509623818835447782355425630359519430063064945042615853993901901679852299897686838729631145368044952898348735201273134046732762009369388974985455142406480930722873123454872826448,
  18283183138941825958895970818673771169519285051765261561261993823881948306614858582943404763647891549912760814520946271848445135025587680815160111242074029154864590836387801294899220401224695360,
  15858133503352857543514450351546458605061603519836412340096822091892632893776802120555404545590859205465266847797612926000457264337547465775371666251057505946226409040318053946,
  12216661670479092190830687514830514690905453818608810006798994246358757479012854745537022238150327530134854752727886685561849055465476809502255,
  5585396198610734875558466169299704599296526,
  226705755833860
]
def atlas23Chunk_18 : List Nat := [
  96172028023731782701180152456732872788050973411434212786094391494752269652837277877305423470307900954790957575114287772750734879443445724227127962629030493973001817146140270132732364458364917131107619726325239486789251662081468190896622440233215330577629377469800080009238207102482966811549130090804312236419873710221664296759903271856363659800343507485524036605010551056756181751182775633865583368343174,
  29379942556120124617883387694571036516009699360349503772209059117245188985851570485472376564579481630238077586596411566389917039033713005383461131742432945912140555372634285463369270416662544097696986974423322797930002742511020346522016855663237088153172,
  15858133503352857577838438652431883739724926857335432291804644826752453101035816457098691780389033787043521836372656487957024739740763859382276210337698118645276424094659657274,
  147383204102398260866498725173090979177651412749617017195198214785521105938308968532954905844512366189119071668525978100201545815904126974516869916282782651182510223303673352306110502805062217252797856589488113534993884656526638769466223363472178422782708618650666425400970936886287769051428268276786055786165736090243759350789391867003719570252596330674010638144571227757388614533865790103692507538340510136319300627516362030663439799308907616454779659619992,
  54431438883927762458024597836602527917616284402483921842626347023956836158203263585455544326017298290950360639747644912572282162016120535682632399141479248421748917496713520594301413209567185164339720836034830861756441721119561342161719330259816983496595791918685882008415661884118283640664430393392768767422348170025515240496149102,
  8975385487222089351759898645657258194624794345599024196318878985879225311164696843996395019432315850274,
  100121155183793759369775807209199427617573184468196501830104023565281128129253442208345887507704774161560759479977715987250499997192083895064876119950640240515144869031665353949843797549573542149779296997562132588310440297275663058233890704976,
  18283183138941825958895970818673771169519285051765261561261993823881948306614858582943404763647891549912760814520946271848445135025587680815160111242072651691940650443585233043901426509906185792,
  15858133503352857543514450351546458605061603519836412340096822091892632656363833819949652015347502477288587717209018223590041920219382119765547274656174378844203538350312787514,
  5970256123353261804864220515101016410656854876439138205380375774897343910894075015167216421089748414100859964335224941995783571779356722734,
  21944648396536029712162593678894067066394196453904,
  5201805567937656189835133188683275
]
def atlas23Chunk_19 : List Nat := [
  91716793082935126257868315177515767336958588578585542660856851165906641968937777293170592060992972390686513743778094096517699388356344136598879606409788898364510211906606624402728738336903723402088133062672041471718959396722672802492415959644124862752956860171071609214269357582535589793500406785490841818602466438520651682107096129762597380147698911309639298296744578479506806593503864688083996292,
  29379942556120124617883387694571036516009699360349503772209059117245189425700268270430175479947996453289843475244214527251276539929852328786160854349435213073974092502065016048375878721781987687835615429532384281945305341590696647209493299503745598492244,
  17436202181760622162712509848068645473197321254547015163237759660959263280244482988922480695664969646734009729347383955514833226007934770077787809908908360899088815314055674114229892288062,
  110878799250212699274423386339722488691850705455538984508041742459560224758253259017603109628204827757976185859507919066135141924427681627331896303715485511401520510123284514150347248429979479953884920550490291134768323381071781996501123292355063061056673097446185782865873907302868468283899955396035165353161753831158533774184945107387497949740107308975927894576871839473671994065827611194334221765039670880922777193299596,
  10347914940354549551944470986829630082640960599164165597175483382018319573851287929524100277275977501353302920511707156008,
  8163065546998122460230678325217879559017212266905567612017845308324750940235857876198899230,
  110084374310946576819732649680774661369371654668681833064471911002321133560617184519867463406221906092645740328059410539313899428017722150415075350626412960701848548165360215090803088756263340726305919912868547394673504468426174067031752866325145040469588,
  7424264865219922607338729149036645251649393672904578221901563573333555098422810,
  53642691787303506987478692911964826982195974814259585689657744897075176001013139880426906206791352948849490892191902377076835054938808364783183771703475763,
  5585396101167622896360237403459453110455822,
  6439523447554151484112321941483556344646830749631603306831380,
  6065316580600337160747528
]
def atlas23Chunk_20 : List Nat := [
  91716793082935126257868315177515767336958588578585542660856851165906643342034811961739584119594823978190048326166933929356664789356238864704909602597715802278260540760768369494250855793750034156723095615839235023036427943560919635121041631378343989133619403241027105996632359018529068111047518947505991035835708905706815764345607307554064455085803089135467021317024565032078073143320585111412412036,
  29379942556120124617883387694571036516009699360349503772209059117245189425700268270430175479947996453289843475244214527251276539929852328786160854349432999576459634202173035020117618969378026620247805380233682867760016290270089956125745066817437153889876,
  17436202181760621989110238306277696388391910310325254977784546459409829515771153852121880264027379307401712285073987559417497081723917085522925742298588874334760945886035056914691189128766,
  108280077392785839369544885991911802573110531669287272770413331941403575187109208474962814466521484536864962566923747699268027415303181505967240667613516335263909644242135533835478132870305860816462736700979403586109945925861452993955253166064649821006255740495187256758739320752490989163608155049228323658331802186582804830459293770380740689690651641862887677785848860539782656623659984148890261205992539290014927522443,
  2429791374753639095345638672795271027049304794259453700929913705582413873047826646224539464173625615168833549259520446771441263944111747338192339212954511293927362757242058517384254822304600248296531343881245146204920777064942952258681914314010533232947540753900123685222451393638003882896781812668476347170826255978277392945491242228076258234928041643605697053304,
  8358979120126077301576639195584932523430133560298964564054161648584668758844490546894742332959,
  7784905955312845613407826602488685229562999939014171453712212073953481433375514930716,
  20102572454024644116755913440120311851478271719946134539499037318722853385789925546012975717805041063548770201452845693886435221070792434260798488217031751666244892614429530268183968574419205274398651059780,
  56666565646615236789474207079927635682051820321338648998739992908530487014982909229054440556734664524874376714749447654950054121045421305928398771888001953284491187326520,
  633840284299132632573418079668759368782696995744192209791126338450926107649503027952383371493810893047252311006759160348104389787737942573,
  6439523389127651956162939516075106257993903089084668470890004,
  6094860220008704505822728
]
def atlas23Chunk_21 : List Nat := [
  91716793082935126436532312355944843409196056607423963745411282701241909567240169048233868025037521335343558745483586168807071700888853332558297226488074841660106245893341894148573972137915203244179444967495687474257234378712931211550953020965016467134630769599779528711351709020718047303067921857212773920142254396646841657834165201937184582331907509310634816435262788086301278964921370715791298180,
  29379942556120124617883387694571036516009699360349503772209059117245189425700268270430175479947996453289843475244211585008328541540218454042193726326397776110024019978446472095060676004996376498833979252793013669128061271710042065028447256026518334213716,
  17436202181760621989110238306277696388391910310325254977784546459409477453721924554738490614512856410016506534549696365611662369636553286975376417866833245343846519513037484945186870637118,
  105742263078892421259321177726476369700303253583288352314856769474034100930780460015120227101715466608503219641327480247471138100062762696524712818873639194190725279922930939999270393321945352046209906402326541718357841650898093321701849985051981955321150176842349641756536834815705949017612901126297228570416245109937681805666682379795494185292448617930012981609806472850654196548148510029537537566459177769240212106,
  75866353083741569483806711684832637106063187097975286336506920695007308930970733390846221642706466316027507094893150122993891408259013226534946492261317878405115856432144902861590604416913667727038404479537343714880746042668609469552381736706343668062511564186158635308293548218975334279036378761501984457583346103679734392511051856092274012765585539905240843041168108293756,
  32303588463845012512528212722023285800613821309255357306218903937123805162556577313814070274919627625287450260775733359650663951539227427094754445696607054766551427962158833415308873111957756103165520069801841749938422887490148402088553869710875283365811048387972696,
  29379942556120124675115414649574891701025827668904964690426735557706529255080183533463074187346020500584830390635881569728905041257622051486791765567804490483115697926000356504662205973502313531948246871692055364730601674354656963713537695792696246931028,
  3715299506837138122960248964456101592326486452559241804488729188419503512356378,
  36876385093049301873752047921536060342061855185226813903899576151722874653855241095900494817707581097009414632894761647251344640765886072645826641943883315,
  39703385709581682992363648725626154711439555568705615106867210989452052882901127082979221588055208503561830469929623734713897,
  189411548141853207963397659232079850822220177382005820778598108693,
  6073591108379696236072456
]
def atlas23Chunk_22 : List Nat := [
  91716793082935126436532312355944843409196056607423963745411282701241909567240169046914355376614537033123238299336454052777848418010743057389159390095383089479508941106238420293800700295161601269420421384823451469284404065196533725710307712691118098096837440728498450469584617769933874395580323812526538052696918038826767493790708586066957646602340065221305692154201465345713067519681068959388405380,
  29379942556120124503418951311777170359979383323891859512552256100570716864937784417327630994811658689011650184251143494167550337901422928085872630554628116685805278235308362294726775147485179100559261172426129294647279678097976793678835252954276817384020,
  17436202181760621989110238306277696391626940643391421285202758920651596691710485631745863405892808763386582268567051099551215718788884591359562005417003114499973245554165961554176714060350,
  105742263078892421259321177726476369700303253583288352314856769474034100930780460015120227101715466608503219641327480247471138100062762696524712818873638181808987482369995189724889602445886937428583277506373997824206389937803117747949635501274267450938416198538245753138937336837167471441109116984136852462974208973918745257071970602161300363091296801493933441113941034670210725816810875981589933363796491377987030666,
  74088235433341376962180667664836441128726929460576560806935969022493932871859397946887808814224433358137465183997717233339170588865238083161445818598608247225707036735836284110043737392778038783916351068111889424581507508920589488207271671813677397542688004574940976827568397414602224169156891940273265650695479824732590843951979203305709872462532533628420612733698564731,
  32303588463845012323745954834099007061896191644253007884041841009396887323124665046420412465718287823915551992423395154044149189708572588110503137639416565026225761167698770709071451607229985317154887292992783593574281913777777977047175605693924269704931869185818200,
  30085061177467007673829917445773918588681912826416263644831846189194915198125342894480867049094332854804918016288953952809756966017873898797210494523464053596180276051470394850162376283705496638282841307009151685376877903972310615358725966802198486016948821,
  24302518880344210283482079921879918650931026419381002876985852136087685904725971421569422650690372510284506822153504986297781527732463076354832796378929587524543714806368682910613706587544532383204318114410522245137167933813821004,
  14422888401307188854402238895587705524177730257939776802319849677489976471737312585855444936303231295176908786023903506784374185571670859431421626737732712030450230,
  2603121746718815926637619522858507,
  27818146779027517700512381476742054157323887627409202900310674991502618262229530,
  3811012335457352117528137049610
]
def atlas23Chunk_23 : List Nat := [
  91716793082935126456383867597843177858695448029219079426830048473999247478559711187596577953062783008004415143890576365040809198668113817758438997348714516745080265259466026891839073021764517826238443140948377288603654948729506980929962262916345715999615960508418619621435533952225432343673907953323105015129337297521951299684163913852018414938501498123838303942046625471226460186928600805539843716,
  29379942556120124681474528755638592371759680494547132465656099794136324831315725585505049584007844079959014234636026637355839542245458344512045061721092059365973284216730519762634953795795862788189219317390787875138351327433355796312021311545421474758228,
  667599359292968975581356158251660526042584330260460165738373881000021063350381565717215722339878414047050345825801959317647694423323156667067139813594431341216872224304355598865184505405,
  134044243261449318560233800600127068402917998778782579880665207530967001174608311829963855089130817716478533022321553692505658236196229726247492686456605868845877497779003583562870150436593659810057675893404759095160585487740788849093040511808225693157171127415308639008271496697054779188926696947819008408658897800647191168647808599126888183861333383460110119333049574526386754314936338773610164264476951637004301793364462583428972329956420882068,
  4938480117213815454228671352828084993041488660433403377142149777467551496055014796717535241561453771565179661714982,
  1392562086561413554172226661147115517411850486860573317643729018383465322081050347435332090700806390237452529763205383055336624453791323374759337238405571916293498953780259071184674015735553580753325768935313772283797589694310424806464639971916297128999147666682642190235136265820,
  29379942556120124675115414649574891701025827668904964690426735557706529255080183533042600050020991517118560571843800178478080519290042610505731567924437488603875971610918804918480655542598087607040827825263138494837958426270450966603366119845404163979860,
  1078748362607092939684926304722913509649117407754666971894120678882324166080988842994609009704575198898417389563910476315264450578147991017664584068655083060908521001206961676180729121145838814184545889645447639624008910746963531,
  7217596777234100647648004971509654735728791244570757585284424228725674378059873291198732977268640456503685909379628543980346470126382396659978301811906409842869814,
  8559594619009103197573294066037748204945971280313689228113718550058072883551144364369210171734560,
  7971743698240353909855051027646053773300695494109475266294291755238615799277223985986077,
  6054683175420353444854280
]
def atlas23Chunk_24 : List Nat := [
  87467949946341635791429171885099829410003235791421236291170578615583055405495598591073562417776195267573616811398687359429031722375206910318162114846492276058823634053893826960588801260419514751693538703775191110117568549493334321231519912952205817481105900611707614700219080307307168612653368053395124340891120266363806873835806520164587553706094023842232725826644151751279706859766967963266,
  1179545968414712230062503429594139567921250028969727191671205724777997785735948509386776263487868338502315004257745224220171504773756525717330798853806455888959337362276025848107314385967071427873207198540582044595216654613934283341947846662582749621554631253,
  17436202181760621989110238306277696391626940643391421285202758920651596689276719459111638172429757831826700016736218434623774209341005892052418532755161288316221475788626760354340685853246,
  134044243261449317747865801876079350359030297763071939906335983501810174143372582813506193476836814449854876015366870476618141059812321260855217673093622860865428261487710386801096683908420243236548336951563200531730507299254390184691493519403850855070642213942290748196451749814276649398536415990343249022013476879576907461673258497783746701778639910949240282488831823414347608858037373937718032707104351129621383357657173805268940597431441034900,
  58445312470173120654325941694383799834028983623615713339550393233437610216663297336379923726110447549771775015514080403375768889553157631789914332965956920567071898868743206894900095867326304790729825869104015474601351487224359719275638147335971060927392118181538511902511283082348016408864059936564060335357825683320088456845172927736049265,
  39052642160147511566807137615387955500954338232354077523000170255276057663754520407347054038274177302881102826642191203614153951591413684669915880311264567097558654823156885886647427024767261908580298102697593995148572681438212822624436781032294845236454259388980670566723756523415096278624,
  28018896633262753122218501753397976413736056671475890896042880170102299676753588185760857166842919950712277971836482588186184920343125348456822520964081712638742126658791129332252525293251702102113364511153663077164597429411708359087379027345804882,
  19171307377562687515091513413626065053374594439330775692781547663024710595182515986677323455123036267563659762021927636213460369017305573853342542005808443709165249304730530216454621332675142715706946,
  15858133503352857543514450351546458605061603519836412340096822091892632656363833819949652015347502477288587717209018223590041920219382119765547274656174378844203331642122583610,
  535385241583017586981381692400028018873201140453378235474034049612052561434052634993475906279522189048245174401506492702039209899416627757,
  24128396079447318348652194121058903935639996009894472100888084,
  6103068960322910290972168
]
def atlas23Chunk_25 : List Nat := [
  87467949946341635999680274009201264268274701575558164204753710272976202584020660875327962324864561645344060388045270486881124458682142682328470902191292196165463350029498140356696981530030299876600943170366589898475856559217921182375632195404936872034807859151822229863019821060088798414995832024338523684390794827738346912299322185981143100451660773542040042416731632306424108005108123438722,
  29379943335251570737480794254280135429542432396170812714296266231866001641872787401864149531819407024641248547804634027663442267745611922862930642257091405087987026563030382507408188704739072011838685815390572133680818607331429741177677716219209328499284,
  20102572454024644234235400942687793476114688342690167161473577974099699645868389908840147680962125789754895193968073253007922514785774567135929173549811233865724965543346270076219209277066219776719984791108,
  87467949946341635185607783887713601915053128081950898833244727350132183806367310900333766799333660168443445156267126833396816106126217266022893852940180956698867997760013078515467551652048327235524577842048547725337744396928799720174900701756583322868652341487309755334178248644136211096559731307094461378102650997508946656073592328957245385018951839123331790646065347127131507733228475649666,
  2402777573401070214873268962858177739493633487010477924597080962816187476345403851616299576904902538691124895377827596632289053296112837555275701012591069794104525339248594869459655263416415001327263183243551179422029489026338614411920905372025213280443674780102797701338658758451153961145009554231684493285559416701203254712855023726481528382655091,
  160888493299996409749704500388757194213780907566702427895106791268627582524747243454215497023883663546976786501988908683240469821204115399183069970135725749885536946471334452500497117544174959851272476780322654196144756282441660787447211019587386969872615521080622645063232002596779045951717519411646052,
  26720902559358488493381188626632903590417725677346264332700249750100861166883986777801634635218782812731525379310125519277344498545628256105723846732890992704451793860673150440035857663372607786830183177437049069928651568934548668494794198608,
  734033258238426990813324105476885119244046336458429330881806210845615678054664451552439375776459362546797629590351239229956946738681481606281657788325790417470434059980283813754998314054812321189441,
  7935831581167477662110873772103522567987810026318993637387354240553779152711790596891579430434984921274894900974362692211187830325298570309998778640696176573020204441786123834,
  2862162629033909686464652295177546688961768975,
  25716502706316792974391748200728947276529149737025695833017876,
  6084226817090416208264712
]
def atlas23Chunk_26 : List Nat := [
  83415937372533450285602441323085116354555845289200045722656143608439296774340772615900157711655557555189769796455572003476001283060072884312361343321308722088156062588742083557731661854043919689126704734672421846140118114990610924290700728219867005917235732849907677123461811388762041203872462382527782444961356908844717772133307091448543910103676374048738839328746433370853624669802112,
  30807102645726216164730499376945872075266720547631510656176687668034766044702765585357447795567616535115091645382321004325218027559991077499401623315683704747621184445392262885712373137880720478949203567549264547041739395469443536147457357926345367561139392086,
  19171307043099064059329661376951803590957566546086183326096546984127902283932016682906059874744301386135364464835058173760983548467450182613574561357199813745796273549893328658257637229549852018359874,
  377853477593364130844912274962077978884562161022063805119881144831923174109781405641346257029503663589552439817819941101086545994964204048143500834601627851631779342241686113743299717575343355261405713391205520598081037256148815251137742863661612706383726670935841241134810923556572023498377591067902954117203896006417750764431895524666906727413126535002002878780353505445259147082021492580454581459621498588808,
  59847999969457274954157530558326389683628083899474256202367150037315983560976660537276575646850271777652869523211939412738689251820385801058516509165882454084092093337606994389120850577875632255249790109393784219750802281268818393548608001202449222995572615787181163706280129834922344600083734596017831791534331850265214813801523913221798204018,
  8975385487222089351759898645657258194624794345599024196318880363342149251557499412173518168568679643682,
  26720902559358488493381188626059548716956373727010229912688077843533928307611598914041454951109314137490415228768282819151585951579532487195168566135851422191626463277806007779142570437268915776164452715085348394039282431616438578808765812304,
  683621743916000230995308706049700378667606354186711209716094854144021568870790723294428899676035495984179554125621206341271239089482912427076751169120697693406077157687660133237948933667390,
  782466407176381213576084544112533130893650953390643927589954129278384245590219957301903130712746711730136845112001005101961706604295063075752289093797405452584768918461282998762912885309,
  42631185790781770573210322253949102901967302062091324483889554053607092023030714605733908742058576191314790345561011340264972935511596,
  178524049914513115576203237984542749205541010913659132546399764,
  6065316580600337152347656
]
def atlas23Chunk_27 : List Nat := [
  83415937372533450285602441323085116354555845289200045722656143608439296774340772614700067948992488739462022112399112350229050587596007059123026846137525705698115028426552517785259690711063589597713958417496873812717998569199911688413440922550577107777373344732798784501546326563991055236422285583310634492734354631867504508785852627910977088152810737358698279885358347568902339926429312,
  30807102645726216071378297316627912238148795477533901496149528617233606109223576776816585313632686313762102748125445179053289676801763624742589392437544586904279648247488124820792696118250659283917019800416549013731468732000418702259100310584307971564520452694,
  19171307043099064100824817066042659199041259083750234354407459403051741898400098342019666350485458174098020859858852701654868292198247519856072375956167805556649216262145935917191437928108360625831490,
  11650716467360584592327384055596079770885817825094092302479356225611558369335317839475726781420777891425623308315305580445415779737456173,
  246560898558875933743963119082716512580666431529303622522710700414561076854423291161675155310071008979151302557961928164721286428238808984158745099089857456220152944109738562516606448906498256405161420873989680553441340300617099732063248108891128683789205596114685127297950044060668033410853232944427750085837982567042473098692673433868434029707031593619062,
  35518171134888245039116679995811824029219076903567909105731969480326422548163937251362816858340172350727791878527742668315253423853767967257150194483314923761607726325749062878459303070810332190989104692528408177332803585645192809672827908796416819156021082500014003146325602908,
  110084374310946576819732649681436330255342781840376772795035995619576723357312191265826221291686735366664033590275826044992791604983494284652789717268877521757580559472915571440698217806134561099611713687303113854543137178733061306281343582828361326530132,
  88925449748469064969640236114774689703356205594319073285312581714790719362819939017996070572554477730408136280501193526774875143911536616547867213600200983636524725317930672574329006655733376171521823691835437980102453636116043,
  7217596777234100647648004971509654735728791244570757585284424228725674378059873291198732977144279140795010465273158199396120146709625174922699368536028432014771766,
  8559594619009103145698326657173512384833912291391919448483174713503218930826251149312908100385312,
  7971743698240353861542722822328575313867919418394490562829351717143523442397127998352925,
  6094804818977888411848200
]
def atlas23Chunk_28 : List Nat := [
  2868591337125585677679843090929217802206999403947320058258569160552055110285729319460857307521018011852597077052713747072992285294104967036230405370814220091576698129213494112395545271916988502735766888881248744961216086807310701203525861236768556672721672782259391137905037911953893536526073973199058622693044023278789433978016659700969673131507672758916289171128524592081585882283647,
  30807102645726215791321691135222519185811386516477841267447886372924491288516391719287962038818817885077851231559562796720961744868686830896730087385006658214630224651345100613353659148948324403442572554107507500785012535989604620992265634585802688936088904278,
  22633485274466145135900522348447173440575097649704124627129233853028883283172944659557752131937577770763460245641132764264690757972520839293353447075027297410229219586525387691137712910230519552983374702610403684815418953,
  83415937372533450123108482491730471644549278224608808760291914191754260144932938868051307564194732904694786833513802863779073403162641749621688731403238312204093671510070104087430286950229998022428565678867790010812255054641107854513944873621913639515514762168413113205432060263458947329696847369478116411642809670341207837372955978449015091690797728791950510220753329446773210321260160,
  49505105274809250262530307186446593304838372931535228956144036516442509158564422374371987791230160170860969214387922690447567620190139423903262454865755260031011068381509213866659795906074499121484514006247139578241939623726792214093783085270995900900980597206919055059077046264652267480182365186250908156114810223726186,
  146327232232575997613552772589862064900244975039370208737733984224748912788297496676218995184066137468996008921739220280181052120710234867012455663725652373693252801815740116536562660870797521222268335707676596162798058741871558706509702128621685233366312846594339197026750355649656766086752,
  28018896633262753122218501753397976413736056671475890896042880170102299676753588185760857166842919950712277971836482588186184920343125348456822522297394880930540389685133666324027424433600556210095709662829131120923701569554470402615569278065184338,
  6752329559476422812015781381779488425761010346690710013980752598550,
  7935831581167477662110873772103522567987810026318993637387354240553779152711790596891579430434984921274894902644549689095050374567182146262337227435996120938735638386743182906,
  42631185790781770573210322253949102901967302062091324483889554053607092023030714605733908742058576191314790345561011340545348404776492,
  6594072010295451119731017668079161696918354687622761786195499541,
  6073591108329118697012744
]
def atlas23Chunk_29 : List Nat := [
  81460876340364698320329444491491899144160283334141750079350276173070261798818279872953856666446255189687069866848430118412826637441425288401982655926879678075633337748700883571707626367016043399088890858810479120497721861396566291733746426664584918428201240374723395505153828807657768854129534876479103011198382566509829093067961561991994087779173158016837908427480149830014164693631,
  30807102645726216144726456078306309253027165175467737264741867314768953579828152326282388716185191031879961468136459909620390204226062918527059805849532849244759344141603000922604451437535196661717933882306773540832620037834302959897007170971924638513837903446,
  22103012161409615504403458717258660689488574355734195664704342373880804713397727475553556694805940774911895041193087662597320458885506532736803464604462537153798766493839732269269694744931635581421737501045986332511816,
  87467949946341634655512930714408777283707580683195566311061843292087787802857939932009822233008276676822074666412358867474941443897701842308870430350811332691997547966855706350785705478873009472556319073724589880872496131095314060468867588210424614267861953711051865833347417428431151272827950822797804621139799089094519103103204422014239108167044761920119748723550305195265375727987936202370,
  3656978654931294681768671442023037935975500643074291008763414907557090289198382255244545932154012907017079555396175364190478015722576043244403802564285480274841944361189417573798699679032169265834240795155774257891548491630074444303602424018335330042736366681959807724502373638302999898354279082900771964007367516965997195883,
  39052642841461945236857778129084495350877504418237954089964420095499313555144829107342452682153025403368603924703900097403444169583268290093398311631172227821285648730200905143019151559991144518175342074025743908439744819846235735499293876252526507677679986754696166748253160681235854397024,
  28018896633262753122218501753397976413736056671475890896042880170102299676753588185760857166842919950712277971836482588186184920343125348456822520964081712638742126658791129332252525293251702102113364511153663077164597429411708359087156925992812114,
  6752329559476422771093647633312362131866330627384909730002159391254,
  15486458499368025085620313686056329897602840902158805649691469161134538563783320960874079480450101369883250466314549622397279620914664910324251421924046171636059760638011961,
  13117540585251107482344854723995898061939503481285510939545646834001513402259923730727055751550081140010435684520468272010781527438723966818779668680242,
  22305510482282401118754904979439603106713102,
  3819687596595180143966832035338
]
def atlas23Chunk_30 : List Nat := [
  79551637051137400514043449115979300959227872036918812492486339229420132510763868223033170959548620219332967109402204513961834638735314829608034519739242837995757957840063700454780685661814221919282027817050953104368076110259557702593405968609629964802316656092089615017439533838390652223498997145348273051393656290700781783568593485561501396730920281621493134774327186843724942974,
  32303588463845012519520132623994708437038822834045194309266634700473597336360427723491427144626342176767937975119958558162911624603241592831379284239522018623226776508635315611260051414973182471611703346320348694557393931239388734340225274187352186924273280220856920,
  19171307043099064100824817066042659195484305616335918400626133395803212066863365012144179381533782654858624700560355403471676508265452316554130275043252498451866167322074556303071924433392210276269634,
  96172028023731782950970526455578773251118688977378913981150633568141723009220898762963646740947767017536501835395858795350143153845141909378306780582081937086663354028916279251226086091630877042685931125126175124961988670149075820121953677634208182321838076802240570878527305979905088318169413922617886260829203735602782692173435247552892998648090443169937375668638310548581481904528915577204339921403526,
  10347914940354549551944470986829630084560863648528476606240159174331806447667131681452685436045936044063955908018546150952,
  8163065689411390047847311793513178570259802537733228211947919563039413534113677722534297118,
  29379942556120124681474528755638592371759680494547132465656099794135659373169280170391471727631184428520427750282181594540778287126829979294150873558070364840019800831514057470861695589556149060823087213876124692750857328097959585311255826955271959000660,
  91059660175045573277908085591846028328586808759158430391681216748910321082166187540083725056281977412743809803117770844012037187993058000751125700300317997232425652960791312296215284888386455284272909952113316888100463531146624588,
  3073223721883505544595823866949724761302252557569108498,
  8559594619009103197573294066037748204945971280313689228113718550058072883551144364369210163334688,
  7784905955312845615092823269185599387988960443466284439740519292225210741481664048668,
  3819664596268823480127096620554
]
def atlas23Chunk_31 : List Nat := [
  79551637051137399945833627055249325136714787759017981671360690323068732222266028695352286703960237106586370107737063733760231474441778603654533532842377741043668178977797264362897276494303650461911707175107957736572170481886727419250373931783036126379465722276589706788796398176818668964404148785993021858739200961044026266201029666179407966185755968511936184852013788044468424318,
  32303588463845012519520132623994708437038822834045194309266634700474329015330242058305187739180056302308140840489012446932014783633370622517640862251620318305829312235666062956953295190890058999648274439159008761700492909231219395761195249854108787871313955649502808,
  19171307043099064059329661376951803590957566545765391046522725080866609693642911965988828954232081036766001910761637061713325443835031351716129057559917346190896014523163039443976268847148533962247746,
  91716793082935126456383867597843177841678748831659745694968423225892204766945409394628379855378092044785753948177958786455899845297404395937221944740603186855376407056955600268479622709653323871856777095614877210130496917482717135194676245269747259662041007693872268136295787242310181002681108541380728689965092494107126058695603228066633887389497302975576455791043581795911347183901147468230823556,
  271096574920382890483656815075956239426098815070940255522758993765996382632370752560335722333911463146100070158397177270321335877203395419984047729445694934725200194183435368821449745923441367521578451437085390044866370400404783991293416875052501858914764821546765832445229998969921125263827247552343045674820924685713571672868118727183299472887746792563878234062589562,
  8163065546998122364820936714438410667412239804979457582084142234945965584809072799701896734,
  29379942556120124503418951311777170359979383323891859512552256100568126678922149082082262307920507577287527958490859558918736356380188761350385118602768275219410280594910337376014878470623430364098464718147427987400334963038201728565741728465513251380820,
  24302518880344210346603711075766006769728660191310409557955973950274432684963411299834034797302563481451417499165370574876706665243893599728122851316536035789478065574543655445212497789377573049793921958808245079381849903531560524,
  3073223721883505544595835285662707948504552318456301074,
  8559594619009103145698326657173512384833912291391919448483174713503218930826251149312908091985440,
  3895773895681258944421153148508830742618615108149574822553365894808059726790796510748,
  3811012314177841579123720333834
]
def atlas23Chunk_32 : List Nat := [
  75866353083741569024022718537727369151220710340173854136521863846753364827280588219929376993868764544372476471068626149311792926564987645879858081492048060938205000720553440208729242627384761210098530605688895526416722096888511472958697672625544449524905548511182158119544302187712659277184230090450401342779309259215440018341581428519341543264344436009319135075586568883836,
  33872767577064747774352748554545621397962867792048049498206172507144895990173389515332354396983374153162049908096421193492418300808065141909915269358471453335001217061314478379480582006496681255009629991416459094770071334212855560513280489717415487055099519771629043322458,
  19171307043099064100824817066042659199041259083750234354407459403051741901076052502727777624532590876863165970022820777802851851606120550085033337276291386701399958370539999271339103357156485679300162,
  91716793082935125900539126836791898049040960122462474140187983391844244183169567222147131357798886724675383765408005611821404199476476607000866120375532343992748218294645815593526191176769841873234572189360814789412504751888104076082762867199970355452430449729420485434641688052268488842877871217473245984250111411912111569496084543379263353495622234776384000227704191271209805692589053161819344516,
  72351794771384217718710529116622999914102452434340926464771989918332519481313494364792148266849627961512996119522530061214253335937711567798727629806534092002389004128955969244974589984683736659315012732054761023800102325616077252942345286862639528949432864864849787525157176895774959198333835315379887280741241420965967167471443487258777904877546830892006152144424570,
  33078874586977292819988615806970581439527754582062278972689033933285712911698167867704512244920377653563536220660748745658383138440571517458064242945659205945169215729322048467920174275471420415639833025698824971981304739052768661259463935850607398780225716736779623001,
  30085061177467007491501006143259822448618888523665264140853510246981761719216280660052236603310599759142428629494640188332786028933313291622794361449234713824676127329188185473039235553918392692836827871382966259097943002151118570051319529948685569414226517,
  91059660175045573277908085591843180388944514987266758753416091681429978170175165549468044908012210873094554226534197357296307015705755379772086707772032460084251278233298589073459920191089951238986376950921864850707012707751575116,
  3073223721883505544595813714590164397882857188929579538,
  8559594619009103197573294066037748204945971280313689228113718550058072883551144364177895135919648,
  28485782301724178125324678632183863457099660930467023769918131191298681100523305499,
  3811012335457352117528131798538
]
def atlas23Chunk_33 : List Nat := [
  75866353083741569122548634884258866536775270147265010274760297156621885755425389014999799689653482299968531735208314445805754620342574074632308182636810135780155045895143901437212269948794729629172014924371712781096464103639287608547459199456834692607400801856342545549816623680201280402536894404760192248930459557814066820036647116533208651374803506978461863094825479310972,
  1296924507768278526302638148094635007355222931933191900741056556239226201624656419675175185036665192095052944275741822137810871427684392197764792701607171368127222129870447396472724169246436637596530624605076175447364886937952064728797078106474408068693380491789281017433,
  22103012547019919452221737511440176293260892468802925895942640568000921756468974123825733715161717505161327295483936705398274025417874637052676183971551857765097380633632175516807869617013750092003052558573947479658056,
  87467949946341634996288600137248771035154903963647406254631854215532915085733201306505767880433056250273240798738569351690005672794670235251311879057613566225575918023347439203667896519283091986549999205750441546990249362487771413836484205270797412887839597535494768525065688645468151951872108768491567626214604147756092690700311548019174550652760847851766243974123709038923590837411134614146,
  135908292680095004029653248939700116127678875592921293519986929941637348187911432578520690804371089549410786700260810965324747074114110875814729730646020015520717768323194281666484813151074747866401956595348564517440234069447371988366544610091340623220216402991789527415652701073556835712224036400960868834234240045227626,
  41932455225056089178804593799365673807225544874320803013383604762206962942394463422182314501567815703861843265979427199925431834667803430429445691338062157888345305559644169959226779417322503749731264404015690308356290779917400035718338887524216992164903175754640070858135260251772540572226770691683,
  100121155183793759369775807209199427617573184468196501830104023565281128129253442208345887507704774161560759479977715987686900256137871186407825464003070494253463220713575881537228110218558777500067805471162796807246597199284026574694508400208,
  3379045216967950293983675659961683406733287971590064649521306019350,
  3146981091208709677666123639756518794906593832736895093267,
  13117540585251107402846698487348143895071618194740788799169804483450757613888904373919978117520095068404413908169110025420494269628178238464601895210546,
  21272192461451308145511237439295864332,
  98742455151345307340832324796299787,
  5666377783891461
]
def atlas23Chunk_34 : List Nat := [
  75866353083741570009273003688792515715816375767630398266302432279033787260784023497613116225765819758732764348413662446939310682998003797157320518244974050981972405896285995356384437985173257854807577274435360064260216501419512946143134726995331174293994174311729126371215570751061069774701454421280400917064788029637766383914017136686652118302650355718882363691732614254204,
  32303589320509097024028316864060899761237928802776206396836724510918049307168237077342036908548624524530388133229669310992190421696378587188214220597883701487511624079487686534064293941619434113084436583608729799907342341375169682247646800995705045217839849410674264,
  1158297234502753368394814755738760966444884925392647858914149872619225031447079892000681100247024275210349478583671799411460850206138478417242786718079050112691418436978269231680393440189049938352511376159605661866378002017395378550226510,
  43332221339241061778388158168283893826150304407792560638068268345636639264735285092066773923921284181057101094765401337019502122,
  47211747431573152802701371439275037044778604620936191450792809662059318508537288854207443114569190377219838882225045443783127298559183585720026057874955869197090070604970870621384249545314304019257213866951776857792382042555910874106021299463098184332670963980313715674647913879726457362091434491833665015347416680,
  7971743698240353908129614440948413675072511937550511568601305163728364987776527289139741,
  111894623270954721561445437067512993583699546883846176948414960405708888236327400729922282209663408847563900498880187084105182696970647028731415906484844371781277042735047575777394206637236748026760646693614993301150765507972155938822324072052964946,
  835739516048899197324546889711056100819641086446991088195988225555527313910470473511634169083804611606838273871622028046914951959268795252672047520383509996631337299302909444029996955836013229751582256223021695579198461864578635,
  871966830259626397205134527208931001881837323212975361179116715266661208822972548060478927793991272731000322868308406352335882742174786385396587997501625709966901,
  10596265083786049369762127801707793027589232130260400690574014586282736486863387465213617856382903742665459574546326473099817,
  189411548141853207963397659232079850822220177382005639359175343637,
  6054683175420353436454408
]
def atlas23Chunk_35 : List Nat := [
  75866353083741569467385890059708905350413120039957035007915823015027214545935542097049763207592657231716448037746496996511269829224923285010179329782894261213682911901863317871984137348242992953067146812019301744109130897258253551960845695420234813415904104621671061604868003622653147836794687958797646479978404624050754348357999656242410858498155418492629286200781341462140,
  32303589635876124749647633653327841439135760316207966243140294336415290357930019820627573392696595015399767632866141111089343391693493414168452995213973030455579249658548251252850016838766771986181798604858384186783507788125913527820634706153681463841555436302619224,
  25483038037475810642212505436165157579316909184656500670382060449915526254583686552764270837596666550528076682193762888267225993835214795915313087798479705378605329073542929519763726115498243625345832573861618863725345359124888761142862,
  43332221339241061778388158168283893826150304407792560638068268345636639264735285092065396460997343788254511628899338958193823274,
  47211747431573152516577090052231180686140988874573587503495558515054337621322748927485999764074532613684863914763352307685582789394174309933945894896682265931631632260743634540484034166336676537723131916710284964184624713105602983360376278216130442921891098174056537650738023883405503677612001354394968081402170984,
  30807102645726215858001835464472492634810278734250253972307810497738309169771881965293291959149217332028507852094856552990097041255493622541592993737296382830678619926642363348791591125088387751164111879872774454041541658322887487660872055188341417284426808918,
  7784905955312845598242856602102373692668866455691690654325568069461449974048920452636,
  3379045216967950293983675659961683406733287971590064649521300768278,
  15123494628289086892927588131362804161818202885949175508389005130788057765187460654476892869663132917706798726573506184296924407830653621403858431537219172498769652485688,
  13117540585251107482344854723995898061939503481285510939545646834001513402259923730727055751550081140010435684520468272010781527438723966818779677080114,
  5585396198610734875558466169299704590896654,
  98742455151345307340721274109312523
]
def atlas23Chunk_36 : List Nat := [
  75866353083741569467385890059708905350413120039957035007915823015027214545935542095958287926798665229818672844338936875127774862990724716238158142401039885442064047007937710830826672554064752388512906187257397967891144422572668684088187948436621072621348482100242527820670974291708117997072189377532085153481466463327157697727998212293436864204539988523015162432204289609340,
  32303588463845012323745954834099007061896191644253007884041841009399735262766958885662871255007237055697733658713865102861515634104412351486306003930526255911715470669523510413432959214112616039981179582722096066266262843474207216261504417785458730411079857923440216,
  24302518880344210346603711075766006769728660191310409557955973950274433048797726564246973929522169946106864382327068218856205386972889078893840260591251500767590576729207066138224974009081702722061069254571440706490262185956085324,
  43332221339241061778388158168283893826150304407792560638068268345636639264735285092066773923921284181057101094765401337027901994,
  48344829369930908176974940213484729022608372607563353603579451919415641724234494901745663758412321396413300648717672763070036776339634493372360596374202640316048732544913299079351830541036746903330809607601888568860169463495389679504795534484926598961983297679097947216775202009939114192471912942658652359859988374121,
  1757429747189126405765495373235806001688035056863264330620033547388076567763628902336811905382653055349437112592610678698199673145298399046225697618982802142812908507006615386976579031058458260805597702612487765683992287404232814565017348455071988536330055538620180056,
  30085061177467007882205368473269445545067183083529200679833524040267193466038651628198948272282182803962822443686091067671350202289820927659583424021823811000515213916113645906965852106205880915661587426822829771288503753325858115797017219542329976346659413,
  91059660175045573277908085591846028328586808758523554462158852280944869397749651200097492283347964466941507403173651429281046540282073885986006009782141005156106182036817603203392561758044574108540354637102934912940229302287351372,
  14084851954401551646113012108358372153544987445649854380999696562799368474650354021875022159436795924662880994513432694598748010880828517732085377399541879993909,
  39703385709581682992363648725386273330996833808409109848212694168066055158947773598670671391118217483239782987093069968090665,
  26333698771268396005777150157546442011165849330714312533010453013,
  6084179494391431710117384
]
def atlas23Chunk_37 : List Nat := [
  2608968622667439992874135978972133491158273867720090546080036038394660054369277822352939717821771420724505403134311333881662253856215981646737787169344501391221181738013450842477637044718893323748276897168806267437699795488979999575827479235857532942392638489999982209978987077150935453142732488412601581051643755271279072965641407518860135616257751061235730204433388819067,
  33872767577064748082278243486484848656283453480397007272255410006229616699202832949394515177586250412604166663011971161465534311187964068708310491872195196405850331417374358377445052430922262571766864121301202218519900966896185005103409069191469570008815195025591637750362,
  760100661908744948345471939056602514774241250458536422407622217684117744202440438595325912577941027490704322073381288689156419385898330122174272692412623652336458052834959238707594482399156940802260811527068377089607,
  87467949946341634655512930714408777283707580683195566311061843292087787802857939932009822233008276676822074666412358867474941443897701842308870430350811332691997547966855706350785705478873009472556319073724589880872496131095314060468867588210424614267861953711051865833347417428431151272827950822797804621141718992143883414112269097806552595040860605672048333882320263737976028715494775197314,
  202445503170806628574926427810277391210325865347300255149185202723159170724447932308589447272296879461263610081371056207169086845483543030143299646236613041612854665131860621797763843898511380111355434854777954640437407188664919156190787833337323506478193047409145498035490654551156700012456656948771998470599114418596695659,
  46105222101145657502910530786826308068983512586796639942866719400048030020530380738777506639894196545681858164759591954660910261532397250937716739372432414545898577259419101678072676564037675830989154338829886285633550420412869197380221700683796583248424415863421787075552767360251587046879926374617162730784359,
  26720902093184235741423812805419303641452486471193846855773459135622514854803906503584940176169721069455661449645137066336168293445671532648639508390854885883740540703961577476438923899655823980945338006171513589371444793516230649353403895376,
  17027541193125607407554956915484528215154339607586396449489513248095240729502270541346111856208472072002710919944836649586200059016898557282311754689668194322654267462952116361560385085,
  17027541193125607330159242890017882555752796780600045900212454208390712157616927732270431109359707766395787575555931926339438159905604265668057862578259733750607434713560199995927081533,
  42631185790781770573210322253692865544155387802590358700183078247761617347255800291002411647475253486327728259670625339631335374851628,
  189411548141853207963397659232079850822220177226193477151135632917,
  6065316580557456194682376
]
def atlas23Chunk_38 : List Nat := [
  72351792415372438674531295838974583812376783933094288610106206191310831924378609022418261202941450608963138632848322332443985870608000604715830439389857714666359548374455687032910290828101837671803561387718251837265792278416224646077476892933444510091427826036369586233137209348255516680986469514974320948130895816487823830924102779359436587492943109210309217184923258,
  35518172423550081051379910160597012620124586255925205439733644419767729654183313762874166762872740055474846297384809169369557197167941701080291494235458224136377563653039079928059353373581463206947785963091247819171512673833496507421084727524513750323427103920834649705823616604,
  734033258238426990813324105476885119244046336458429330881806210845615678054664451552439375776459362546797629590351239229956946738681481606281657788325790417470434059980283813754998313845905107729985,
  11930333662577238661276989444234014530225865032941528632684657769365735514372950647091328319953080156380930117813839020808377384996859547182,
  246560898558875933743963119082716512580666431529303622522710700414561076854423291161675155310071008979151302557961928164721286428238808984158745099089857456220152944109738562516606448906498256405161420873989680553441340300617099732063248108891128683789205596114685127297948124157618669099844168268635436598964166723290544513533903475325723376719524754624118,
  133083842440624719177824565658613268988342474621613481520156696410366669432094110267115861628613981764825447427701165252236789841180501360045102925723721190102047308096032652169707441761614335181208525953309590789936854576121332500293803778331600456218439540772604008582722096732,
  110084374310946576819732649680774661369371654668681833064471911002321133560617184519867463406221906092645740328059410539313899430693676311123186624673545663466993658329328291238786648164136370955266881232992128539424246576820237421179418295373270093938260,
  23732929366908176392390229342385692018729852863406342439654865870317303978077171420552976377440017517455128685192839561865090460858109472332015168465506877500587835795249921813200543057707471044925873900631914859952594672674379,
  14084851954401551560752516826183236948908663931052561772419355551782552549866297710810357232360893336219172323129211751679770944645623925566163952641259170622005,
  10596265083786049369762127801480427196185109452477928762229084984318238984720717493228976106366746041049158032432563503121961,
  24128396079447318348652194121058903935639996010062697392519700,
  3810999015993825818202802750986
]
def atlas23Chunk_39 : List Nat := [
  72351792415372438674531295838974583812376783933094288610106206191310831924378609022418261202941450608963138632848322332443985868975551574049538438663413586037859142058796698544086042271152596697576574026747185762794815475422193287580095616467660291623472196637040124021488185936187963589518794848522643258555392603167500107052987948455604740882544317210863476629231226,
  35518171134888245039116679995811824029219076903567909105731969480323291205412031677687657093769421258066878613631151023151364932559142813900216849505442636968617459480598973988096043565718615918748854856524712853104716833193484124421657520616271518636501137181497280688067460700,
  18283183802287927385126266487860349309658680481586214816176497480016819388352814456583737085302942399558263962739432831038970537538907620875921282198091645589272018327297904385030710743300506176,
  11930333662577238661276989444234014530225865032941528632684657769363989372734800153987724815525590555752997944811911764087534960909723123246,
  72351792415372437781904693062289747298781032572829321307648140451438418516959381599679228574436712453135991622502241601785800791081031254505733586911175793565052162112085941479194719150166632498668924862856256459083897093973864479423960256898551982081711207830310615303162697050088965065200275690970017104464202861047477201166886133424453991931432038879523075356900986,
  32303588463845012519520132623994708437038822834045194309266634700473597336360427060145325718396046507581359834980563128341958369688737936696508202501566303706796369040329339648413556607040281439215686252890550515349243008036525645629840833910356049585492202178494040,
  1179545968414712230062503429594139567921250028969727191671205724777997785735948509386776263487868338502315004257745224220171504773756525717330798853806455888959337362276025848107314386302772390399414716967067209694477518703321878471191029745483708831511466581,
  7424264865219922703755108455168628605876813041418761360562571379273095717722650,
  37761418335282485118722097071652925790271339709672257437593165979364223645547766882202106693332563043337640584084235926785376912144267338389326481350536799796,
  38772837607013362297230125708619291710390190985064077252800010731886770393458131916971896082085164554259600068290648178216,
  3379045216967950293983664497324297412895514118092503902150341953046,
  6073554169804975008386568
]
def atlas23Chunk_40 : List Nat := [
  72351792415372438674531295838974583812376783933094288610106206191321421441897938078491281517227481461675579533680558935904669264903613475559107426656417050000723116739100955125859700649941224358903875469463378789402400700769451852235643201386805510361193500597544582790319769323515035789482229176693659750996161962564502891663997397253238745642883841081193747370923642,
  35518171134888244823860695097535575284970800859907874614167006062336893835428366050124450642358927205770520710526585865867746730360615244526628167354894440245266490893905866813086895878908289827995229560554189431163171484275155943946331924246002305229745332581543206217327424092,
  362949620080448027847498792618222966541924526662108301992675115062407536133977449311212412885831608788179808155243501692929221381176755893823166580101097370402332827443464718018542335223347570445256075011169971862451292484897546863077779695721468011531171765065396030159422539775258713137907229650792764812134551319179988527992398340349362135815095514020064361848258630259333828371686354267666421711738024425702227818549919004745462178405326763546381394816416597865379941935039325866531941196146119280883477190062936230678357259862071888282030148115428475218645495238889150,
  130902581310009100128145234482937289142427014343010061623460270276575122976560687441981936228241137856899650248784306027146858546908063035707340717155194458753177263300934880127898892658518002042045837622695058117682202415495595214092700628516314862279035411806426481834908543194963525465616190280049248435938173616169089657870071294821430659215618541337497028911752894047818862750941600383612805007242295081753191015805738575495933736286581395,
  57075500459153437966039033252428719507417534418518622725768843183458452017072618473898564138369502212280762174181672932371479283076331178373565947147100798728136841052775062330488738739474500969229724490485007240802570125568697092174368477503357772899964684477137811882912553768728780041177697658736725794919903377195945250807563627901552,
  2542873019907774133258205305243057278278569378174645518345891002379985768870661892870363331898009368638039563687865136571773741272816642241569744371537082907817193653942500065811595995703997008436353366383819299145145489659433541288736641533040412878691550527526592741672380020204266055721520017991267,
  26720902559358488493381188626062680059708279861855068796032713005511990072582293306186703155128367332260242010267089686798351351701509579952203688962095652367891822633349703825688919866851671691534574569333320741311273504327306977278041263696,
  6752329559476422762333201395609345680258230414286606820092130889238,
  15123494628289086801272454229536679799745383618731387917390231723076857739437581222920487216600002530110642278129042267106350264810548941272834505474727239505368684957240,
  13117540585251107402846698487348143895071618194740788799169804483450757613888904373919978117520095068404413908169110025420494269628178238464601903610418,
  20928047558342008316195100478070622192156174,
  20773625450471789686712439248882187
]
def atlas23Chunk_41 : List Nat := [
  72351792415372437781904693062289747298781032572829321307648140451438419600141951324613593342314463911170072712729756595199543564813668546949918194354674801390914890840756684422677267505023423571521574850448804627642865986518262945421526609538024283584872927266683287705372303273667895677561797518833315809103247207890292032292803170705692561952510000311275351705652858,
  33872767577064748184920075130299109612920375098687628423002719726544851136770470970845320896509492934396967478517733921318575609968585819113403246517804184517415147773374378748304436874364404681605208351148195852248383661402319561419008800974631804618501658653992947813978,
  24302518880344210393944934190057486959133244882826915954885153793281295576628708492345130368172382385858428539727074389021842887551612993587679524545293889906370511642758090896277064001673681067563839945442651835679561776755641932,
  43332221339241061778388158168283893826150304407792560638068268345636639264735285092065396460997343788254511628899338958202223146,
  250208781671033614529968794414132671666360061081348357714053551364436897457209481692016999094775970295068195,
  32303588463845012519520132623994708437038822834045194309266634700476445276002720903636888450219132528880247153690782095796069755900833085667864174395904466264381206174238421398124956228194199953917196419033854876465017306062989562899730141069217635499810315804098136,
  29379942556120124681474528755638592371759680494547132465656099794138249559184915510158047442644599731442630766873510601684360062528810164049059838601831478072994725258440081199005950489566478931723043548810832092820232061996757378362657375017002154439252,
  7424264865219922652333091038880919826497040217844280662289161007141613398408730,
  851530107675416403520639186727471681525231760950171251151481167252598836741184128965311452923819602276367502801082428078453010490405064829488855466310181357108,
  10347915120884813837658327931355266628505109502207422549388686119416734850452526821497673687873929436196737865767896946216,
  243423451780343727656455,
  19811273050914805518008372745
]
def atlas23Chunk_42 : List Nat := [
  72351792415372437781904693062289747298781032572829321307648140451438418516959381599679228574436712453135991622502241601785800791081031254505733583468228027291886261985795617867034456340589460116016855802348616205638385215388314476562339015203419825174185488739330026231467813249198568403567061207293025336862799523609814460672202389506825065387663529027992613088661114,
  33872767577064748082278243486484848656283453480397007272255410006229616699202832949394515177586250412604166663011971161465534311187964068708310491872195548467899560714757748026959575328307468322291155315107036930607264765443734329535164698182383996381812766995095956242010,
  24302518880344210346603711075766006769728660191310409557955973950274432684963411299834034797302563481451417499165373008643030670377782401043411113566304542728711017434201191028650438088049473502063976507449495110941326968168123980,
  10850575256497212341198055077469702637450486720755660492327167748375349558714151638912630747223002395688124984018860926960346666,
  250208781671033614529968794414132671666360061081348357714053551364436897455926619375255467411541979521742371,
  32303588463845012512528212722023285800613821309255357306218903937123805162556577313814070274919627625287450260775733359650663951539227427094754445696609488532875433096047635052612464300807617050737803581020422823358883051466471294383941207500191260109606086743428696,
  29379942556120124503418951311777170359979383323891859512552256100570716864937784417972978612642199911457654420407236415090640038414484626162930213294273380237400508278419987464210260458409835137912245020655054249848766893155404143523534110238845518328404,
  7424264865219922607338729149036645250271930748964185419333494936249051838955034,
  13754738236720265279407238387068722806196276802392435918945016174608758276025736349487326327574996020178594721204524115819089854375809099347739626366740117044,
  38772837607013362297230125708385032549801595516024521336145209148502006991159935154951827530388884260976350573333076140584,
  189411548141853207963397659232079850822220177382005820778606508565,
  19346946338783989763679752,
  5656472508217861
]
def atlas23Chunk_43 : List Nat := [
  70656047280637146087874318365248727180785751107395636173673250858319816883118254146538488277842739876330394051231736732465917822292609209783662280660877130720908796317078081366803676250674044761670099594122186187788789084884025513221173876136569683374425633196506598062835846437518525387415795866247183215758014633663088572019908427160241052010412684152191927874169,
  35518171134888244823860695097535575284970800859907874614167006062336893835428366050124450642358927205770520710526585865867746730360615244526628167354894440245266488460139694178861662415857358268112977729721524503721662036396456636802859262404176121477975567042342006381299216988,
  20585034939782549496067551761777552601938712223003789974545028465426078840367103711794472594135711706952370373656897540299442660373207071910067904423183151639231454816149732952124134417527347571427718148601413,
  87467949946341634996288600137248771035154903963647406254631854215532915085733201306505767880433056250273240798738569351690005672794670235251311879057613566225575918023347439203667896519283091986549999205750441546990249362487771413836482195562682264628747902047648374003455627783627438517530765883962978512714073122145163385080519490637782377575166930002924621912792917770555137698125362237058,
  59847999969457274954157530558326389683628083899474256202367150037319904300890854029125899337469307542679056448332850817155670621957694702697258924361797251276317545095137283277871601618975765135712937582318600009771635830211550714616997282370344236620606713374177666467671086959342298922654802635709067039923187469932073863982259582797189496434,
  244344513350618764189422650795051437174179747149754255580130421254332907673056134464860350678492158491170,
  104209988630334587359284457813494832798558796647792846847712025424194418113983609462084511490225241377543565350473101329156367757330319870944522234131437141244557725950188539714919595641304504151233142887814895530371708337191637548452869711,
  18283183138941825958895970818673771169519285051765261561261993823881948306614858583206441559793310526845250156126286883508735296597712303719277906417124880926793237667054057846721747155213631040,
  17027541193125607407554956915484528215154339607586396449489513248095240729502270541346111856208472072002710919944836649586200059016898557282311754689666911460337505931268902039436631613,
  11377652998651945476042437551682703797931005265143292548897920016912877323921931331768388454102647907060901819408391892678531430235692,
  162366677536295460937438509049154844620298727853584,
  98742455151345205776668377560911371
]
def atlas23Chunk_44 : List Nat := [
  69000046172497212976439764028563210137486085065816050950852784041327946174920170064978992458835742880727265584283306720836164433140158151981526497194389222800355925723042900108215727196588592350032313698285284616502809823616802045519472060158046135858779727452398459478870951309554188953628370715182794912071523276138334421492088831722871751714796320868349775480,
  37243501815936576430136811843288379200172405635475858938825490308224970490842199613711812811569411680859144520843791232132813538425143633525706885041629398583608143363922149899536178759389774827724552645231179165687113215185826415488922198391768889130894620546993156643181861604953694,
  17436202181760621951370614057806782139739485997774434862617868031309201771747069784982153485048088961802779801044713556131366804884890934798431085216157031564057062097740750209571020808766,
  143928910256248300163269936958071584482718697643558692063156870961462023186305619743383120261901639346486150597725915685030770085915702440209794203471551067357521224183883856992001546532654191002723203843365475800729123703213543134184208016842398211341691863516005091922311963361814864158688324155472760789338560102353373963805877663981379422693399982412054986262922779984163520730498158004205471739587386485330999050771013332629320074357417987803543401111,
  213857489494009093397543160612193413523000480484962246495902345651336065647043622048228266870320355573772449380824644984729815165634972304646321413754753029487777187564862379777626329494595675577939243915413941690139117370206598220446861807324205210044357762537758863700685685531111654695762817231075752088488554069331750059825528985095792,
  153435223865505609273628712071192003333643493955866380478668575411568756841578600793140840340218793941400565146220970983440388899511388216114183285652117637532015806603180305908370481184089340781331317910137198780361994416282030582995159110197691343508538918449171013375799342837339273287207751266,
  727445726709328400335917075531999780688201302213863169798315684048396499853635462247768871471755800293332582562037197513318920092470487363231999673229389393312189445006896836181815227319863490166228808161670689197635724271763301158337269206608,
  23732929366908176392390229342385692018729852863406342439654865870317303978077171420552976377440017517455128685192839561865090460858109472332015168465506877500587837421471047898807043194843255642621332517854412031875762711401035,
  14084852200126614070502681079146654707063257579607045307228509983562588446576067841112597260985339543948686597528224764464450077105950531732015251335313852367413,
  10347915120884813837658327931133229683774520949685477306864340804998280258516325676981421978873775430712068391047425295912,
  24707477645182789505640014372948746552548626833542402625730453013,
  91961077555404330921203208,
  5648766253702661
]
def atlas23Chunk_45 : List Nat := [
  69000046172497213782910879389230572738430397082657144225142867325333815879988854701526284976140068246179693549869318710024627474011143746936177665925219162983896609783389271534596294371858712091471372075139105259710746906546070989833411677446876452298369432502136743380148457850716730919643672502290803069453064384120782181108082827034768467699911093638976781944,
  36370607242125562920055480315711307805920334749253538924269536747851050194341920437952160864019887368260483700358298647706997690940562241433822053893573260255864278508133349363810348611295862700798827373081305961579230037190127743407777301111062035083777164473853215672724073690717,
  20102573183381395992253468517360891212830773655277138647016629360767655117545999718549289642710655963820674193024314004198674473020710031162175687913264796522686967593896223586058725017116550362480053861956,
  11377652800156820809678073211729403895403424624509073281237690800677722082309983497959908071463447704438621663441798054041802183282220,
  65803571865555966525703018362300779061825808251186864533927419371537706426315145654079268364909432833097518253000309052172998045608466104118391364782997510305951584188811413222715345136900061787554409295677266035530826315129037975042556587958235451953143441805828640990788144136363954604226047792880472951510752072180946778241389862688833786002376663609974,
  35518171134888245039116679995811824029219076903567909105731969480326422548163937251362816858340172350727791878527742668315253423853767967257150194483314923761607728759515235512684536533861263750871356523361073104774313033523892116816300570638243002907790848039215202982353810012,
  29379942556120124675115414649574891701025827668904964690426735557706529255080183533042600050020991517118560571843800178478080519290042610505731567924437488603875971610918804918480655542598087607040827825263138494837958426270450966603366119845404155579988,
  7250258657441330699476279879084204968687953851829926161398708885034034113049,
  13754738236720265419332414878664633502763190127487583527478566228742515079986864780815209615265671559448804722414324513910417538421499329169989769701454003764,
  498616361602225887571816977486040460759029854511263068275557877134580688023988748894516291357131850950648239256354744365674730026,
  178524049914513115576203237984542749205541010913819661256636948,
  6103132439759225272416776,
  5638863123413509
]
def atlas23Chunk_46 : List Nat := [
  65803571865555967337542184249263831418262983727885774542397672295292824787228354600682233652097648345227879538332056047187494068941895074547167913537054625280755043467006858517207928290638594346800376057244477344203308592575383531282752454459528093050975567235437949779558960019699707276497428940865280019950568347590112648679410833441019162874542394365558,
  37243502803603021679721491527023839527644833877088022364923458522233524063162259078111685308663483859585981321937606578208469848092197349117043206072219998946091575098590283476678733902138570921875521425446283105837008741369891350609674263387619730042599490129951624452614340191719006,
  1078748362607092939684926304722913509649117407754666971894120678882324166080988842994609009704575198898417389563910476315264450578147991017664584068655083060908520999580740550095122621008703029586850431028225142452047239372829259,
  298073836375208529516865444669120461891133496216066169019123362495077422035927662628953710594448544796579272596468157478313133896365625567986219205178086312313273339994087359877650647677397609261362844167202762884517091238358479286026451807653810921132055766737530849522515819548250527466956337106975721111688920514952719943743925227291936740381555674383291571396457386709755104894,
  49505105274809250262530307186446593304838372931535228956144036516442509158564422373659766938582662155369306096728521014045200488132171586363793766683208896639204451941259183225240363592308261215971180878481609005146907595202023374898107046528425774870974328340777966455610003191895430094346299439177396703823238814240362,
  35518171134888245039116679995811824029219076903567909105731969480323291205412030948330905335751353683393780876915065710564393447016091427232261377827833001778251258357698923227958365161032379426833199191831139974140154912868807853654953320017874093632185161211141301094590713436,
  29379942556120124681474528755638592371759680494547132465656099794138249559184915509501377937539593884939901866974452874088519598354499144686873636961449342034223048659070075853989488876017417769277768165882595383728970469041645725763660429601485267513940,
  86841259169622014310749135581823376015269097097898526116653985467160937207772336396417204401568080770466202794615305859489001978581141868625104133025370796806591661645858308769669282032668952303281320308232975131732809178698,
  14769037722938561386907892629081810456757995784130331445575526069749736128167064972739112140229772036397146850635868428275414988712917515798818009208010049486743943735,
  4183055368640380701599083605863213966002918484054586433282313652883982466342902623480036526623,
  8163065763475777243685146222291068613343768750110385390585543464208790354913770469591105054,
  6054683175387368083439112
]
def atlas23Chunk_47 : List Nat := [
  65803571865555967337542184249263831418262983727885774542397672295302455897306515979372562939922755923976710195057020369773713557053544750431728253244149655801404895383194094654982946708537115104974246597686012707082696976122685638508462896022338886116680485975884742401599312824699724041490609806227746952845085244011405529650320214550237547726161710169718,
  37243501815936576688093125874375025402431226266686085972636455458771804157361059017779370416514195901798758914808286462717338956215857301484874374657216558154604522661450551579517645176523022646928942759742343152807598980044011555569858880135014426961145750128635573762994526918557278,
  835739516048899197324546889711056100819641086446991088195988225555527313910470473511634169083804611606838273871622028046914951959268795252672047520383509996631337299302909444029996955836013229751582256223021695578970862953446987,
  79551637051137400514043449115979300959227872036918812492486339229420132510763868223033170959548620219332967109402204513961834638735314829608034519739242743237573613314371857865700579307898495790985084659298808386836458309298090028222902374956747356985058935895217469151175024524711876413847405694119915318216057517201722898134301022595029348700659227319448902579682676578623171198,
  49505105274809250262530307186446593304838372931535228956144036516442509158564422373659766938582662155369306096728521014045200488132171586363793766683208896639204451941259183225240363592308261215971180878481609005146907595202023374898108966431475139181983393016570279942483819035647358679505069397720107356810745653235306,
  35518171134888244823860695097535575284970800859907874614167006062333762492676459751764478312215236442325069433151007224807552744945464073414832489028270281550924038791161085894365341486156652566461549743794858519431918580961302036444382100125150665915632783543788176909786943068,
  29379942556120124675115414649574891701025827668904964690426735557706529255080183533040390352579950217921077874758096513369913692749130338683930354542651052512657250155970208120660457200841498020969940708534539926724505990809985438900466906224546216414804,
  86841259169622014310749135581823376015269097097898526116653985467160937207772336396417204401568080770466204284728712032294171468490306886649225024187579407565255296280763498664544977054977073195115765327640429719720860597834,
  14769037722938561386907892629081810456757995784130331445575526069749735907059008087915975614774508846261154596888477190947199166025390960057775745779438297119181173303,
  8163065763475777243685146222291068613343768750110385390585543464208790354914033252874325534,
  30586375846720237365187021026734926651793135677261199274563250516016338773669906912229998110,
  6094860220074675216071176,
  5550766618116
]
def atlas23Chunk_48 : List Nat := [
  64261300649956998393349129733222732448471789309583651787464305796965906559415319995003745387155323178253383919860522002760474042166171736998042554775615430251095374788125360959876468291386675492613957026751804847158104465153958436767742393832186814665961274560543844180772110863405358073624468161649454819132786275542394053462711090462978228520031515253,
  39052642160147511330130679271358163467646840322107647754423272785909055319725269540579510437239223765169552234576085570562086945096951380471653624570126268406857455166303596456362484035711730524030619808484400206786201345126039857243160653007904525327418816068811714067967801756914951392864,
  20102572454024644234235400942687793476114688342690167161473577974099699645868389909129359696856959291487457145216331829909447636276419354491965902895979554761053525923057149158187509787228102490733995363908,
  89567180745053834236199526540542741539998621658774944004743018716705705047790798137861906309563449600279798577908295016130565808941742320897343364154996291814989740055907777744555926035745886194227199186688452144118015347187477927768559826197296550797147747876346642969667265172959387598717039378935365249243754647302238915277119025171634739868427108200208633829502678055857757017509001845107331,
  2372843139407850679048475266401631862352836713143997754814368853107826047898268209203651820482056264813314012948750436300235609320421628259953456262650889940433609570403360378329704912829486896724371851786423819031882659378035384589682114759545982277468074503807108015852597038194612852731497615944820911414820959247670323206227595778327182973312000366594756215,
  133083842440624719177824565658613268988342474621613481520156696410366669432094110267115861628613981764825447427701165252238799549295649619136798413570115711712108169936746086511050326290203448681739551564238896537788658626479044602556043290516468217325666816208776433110643079772,
  110084374310946576819732649680771218421605381677434656630246637949669316188449073966149529164194847200787719852213404988337919407304353615939271578338875479574902242441529966037456277130060328160664275141498924000177139708523896588413811165741216574738004,
  84805917157833998350340952716621738289431217114689535231717016251226866776286778551962268453102755242115402805185129267439532108330871332224539208944917153645540846728997853653002456008540421015570291272291787760990982729,
  40546014200153259126629521058821671232982589754787120143238852208617287857514388691222483177541514880748349248611032853672861062173273363065780638216827004997460835895,
  36976659399999010369520307262789006415428124353075766102452732658772422776560230307006716966741454850060227780295206,
  252895937317794322459934216,
  6065290028459953129262600
]
def atlas23Chunk_49 : List Nat := [
  62755176415973631542330686762727652388900001702975117671653336717527223368460908723062889766085798566345726341746507851600533044947133564135004143146692009403726297658562632671904451639679611330732985364769593526216628570832428216702245705890829897534642133169736397788379024340123972112325402017687857807429503990722076825951771835431573088223903348,
  40949663305718837088676361132193040827368696166328909192757426525593664761717352785975616072353615026110459234452651450577884180256697677148542570590496425200891067065474477599042484458795507352393472132549583937646812340636964389530408560883176542132280829771473595535064147284468399949582700130,
  17436202181760622162712509848068645473197321254547015163237759660959263280244482988922480695664969646734009729347383955514833226007934770077787809908908360899088815314055674114229900687934,
  526650882886769596057869256674264712259471088127024447958290689740305243035145536088700018922846689059207698247229121244139039132809573371660059090322295690965481463134429996189610072420162608167248358062801299474568395692839833839797220871184503988845185702881029545479668659965906608175224301982791773638054810381649301518430713252001934944981189037472758048057977750843727757436067097701093422071110228402267128348802316452365451244723310538344369814,
  268659633612273401230721595977311826253030571426238397991292330675728163008605070822080938847031099215996304876386854,
  39052642841461945236857778129084495350877504418237954089964420095499313555144829107342452682153025403368603924703900097403444169583268290093398311631172227821285648730200905143019151559991144520286297789068645914222284179785366241483261589983456695765127287407387606981947167643664115568224,
  102524063156465079087329029458924969934296136147666449999300779329578949714514201636947559934167225265756542152999358391201521785078768590151262072529772827731228029058892064954622395176649902017560423804975499816192833006956273240930588973364817,
  22633484453283446232419191930225125299513954847408840021077519236388087910565930697912382704487595224242114926842386438396486141946067660793776485432438585711157010471954620857920961258353267842711808121584584079107129929,
  678681422846047847204160652454426059810482571395474158870321960688995690377644344917342579114697818697587339546729341328997798557484033298232073067036690660177450370615,
  9868540879139722669275596552977030110394369431434587473904001942185010030991161282052939415922867280343186089720358,
  26529452113177793217193967320196203381847274424943163776694205928521600536,
  6054664703873496427531784
]
def atlas23Chunk_50 : List Nat := [
  62755176415973631976986216058531292891011978174589916511779726829748884374556705280634819224487790275979653915664420046618604350452318382791579702757389866268051009510080664869490659976052470446395600352258665879263960841311676525999810373061533601233915947086099288960551715125737090150494855014820169599870445485330401065070201628507167719281409652,
  39052642160147511330130679271358163467646840322107647754423272785912498267491542614016310333157832868461836526746206523504080606236101826990313210865071730274725324081665920977597080791990802793906687462211354317238507740574188443281405025051478925956472531109898763776117388752925528964704,
  23732928594086142854962968673710858057548135168073699896282836375756402825593169189877479907197734996914185951013043840184486837421937287413996505438552195461169860666210452222561236303537905540042214365631486046333977906278987,
  298073836375208529516865444669120461891133496216066169019123362495077422035927662628953710594448544796579272596468156347848366604601929592578288638407310058593052297611671508850023722439545332612258018793471102581590989329259560041847036638340790960058308169909134688666635972741296629954228836481687778375983910541689880315412395779832880048891444011417494057079446952737549323902,
  48344829369930908469966204353817637933853291131838660045611837093948742152742183786708421749318850946273115015398446534433922353724603991777306683263954810059878173409401988826193651089109837444421709524649176267914512968852504959628336036241821560990312120171782456937192032658402681427047123347605961648326755269225,
  8559594619009103145698326657173512384833912291391919448483174713503218930826251149124891599453728,
  27362203743420657594656739523333677011639504674830460025835713204530469252894044253580383697539600896819414142524924552771361231863668117319034493950575192058042797144518465498039534862748806173484544800772553829657070226200747014936001081262673,
  88269293802522968504095986433629921632774284128142666226303629022594782272331772749155692936249793451024824292320188687884759305558147421256018844938444095430457531161288010210997723149579475827521456865953168347905608,
  15123494628289086997676087584039384665627774318514458642276825352670447816194649375853593242627052119026611783510302365622343379799477451488526779222701339488339609997880,
  36976659399999010369520307262789006415428124353075766102452732658772422776560230307006716966741454850060227771895334,
  28275593751328286320797471747685804009779447426870365162100704007250000408,
  4731014746759859281415,
  5543243078148
]
def atlas23Chunk_51 : List Nat := [
  62755176415973631976986216058531292891011978174589916511779726829748884374556705280634819224487790275979653915664420046618604350452318382791579702757389134589081195175266904274936945850512267581026546463489562720233831811625414947987712073378931065506885199740406045184634838597700519057656194947677070621878614823909431089403445027560127043852763764,
  39052642160147511566807137615387955500954338232354077523000170255272614715988247328773402675999734696423789351971944600720656576757757515984966349613260360798947795562417084531830358367137634115092689713600100577876145325904307624621465016454322328271028866426346982299665265942157202558560,
  1053465197858489198911060844455970224266716218510416964740352225471019693438465666986922861039624217674235731996006324526625440017722647478188070379545979551668477540241173511895243282368983216977095595356882460570321201901130,
  81460876340364698126380491894762804182249340965804863992306011370926215691022201060385967062577787104596958320027857422296918670064962385518627348212983716334052042997568512909173136034822496255244708599193854412957854945935125186509041530338893936842170560736107041109373986871392376817147889433042586547732252542516801067554083942236425036321113477410638543441387938351828427335295,
  49505105274809250262530307186446593304838372931535228956144036516442509158564422374371987791230160170860969214387922690447567620190139423903262454865755260031011068381509213866659795906074499121484514006247139578241939623726792214093785005174045265211989661882711368545950862108404196065341135144793618809102317062721130,
  40949663305718837088676361132193040827368696166328909192757426525593570003533008260283773483273508672194733106155708292825739462725079876187074896219992831548008459248216757402170338592530998038714696322897992486418454607457619474393199182345280574738319181113280368231092699466020336134778785378,
  100121155183793759369775807209804343306443826659575982189413476243841363027342769115263056877232655229727652115452240694526595700348524749211552166247210405562327498009085894915146539353646460338207948029773508523330533541991945207710633430608,
  82818278474447264014004836637328506484288308237554183862522419757542885310764347687003214610996999374714332410001380433066395876402940277804802936125077351733248435468081319284303109495838798309743192467670585550942792,
  15123494628289086892927588131362804161818202885949175508389005130788057765187460654138868460185584177196435899014078069513828058567951632413455410479910222103866125585976,
  453488939094518980320405696589696581903835844524349402741388873559645333465585962489527711438433335343368743684872742,
  7080330907921984464202825300299545656840049341367014464227053675741187608,
  89805739800199541915143,
  5533572054532
]
def atlas23Chunk_52 : List Nat := [
  59847999969457274591451913518169439449647978917717090542729493049151948884596765605924814080184729756062548796183255987873174808902702630676586655868784194775966776479191870387433714777790032025859177893180494976105992584768532501678635050180057966226097196382965753057896737774469499486666120592256292214937966170206936264529347260423002406514,
  45024630958150055697156306685709988636759380932747069788735208189067190655267038177193504777980769136149539538768783034251442785301625834180301737727233329710778380327102554450803425481398394518349551860307759012123257695354120041423053692255520806717474740685575195043054298768637976680924674061863365906022,
  16628458637384496969125715966082793829407233363958714588414987003224068843358420208737917097572435475064098246539269688196024917562034338007520383126361545187105005063611587166748220,
  52385441198538581042459661046840651349800756654550376650056391501049976563489394414479400592569680614110830949406154665114096733338680043733577902053938,
  268659633612273401230721595977311826253030571426238397991292330675728163007227607898140546044441643744246264068323878,
  8559594619009103195720620638240689989378902300087260383803066535282313262512906115826650307377696,
  27362204469043361709900940073914952044880420338521533215240192873943087716601946114760653175026636844555098827037731516433122211473073380232579596392434820212251209241037460134225350712973067709826402752768836017674109176976218368001355161516625,
  82818278474447264014004836637325916298272672963563999249723648682838737086217557179650652786233159416128323051938602800233918074541866535375526571235270657856973483133786966458010210945840254898017862570597448985342536,
  15123494892134363623005613378813217388660287876909094031434180694552703736787913638463982372387802519178790909634309950078029008948683965195703935164598331453396389727800,
  9868540879139722669275596552977030110394369431434587473904001942185010030991161282052939415922867280343186081320486,
  26529452113177793217193967320196203381847274424943163776693987125703491096,
  82715264684806313177607,
  5523898933764
]
def atlas23Chunk_53 : List Nat := [
  59847999969457275562983508506716890604605381420593198110871228250564359675360279633762332141416441958405548753086823462375442182191412107576702098532415316700572713552555213542980849452795808626730922627888114123807519263347094936111104141025290210338991458276606743286079585377495199448909890284009745797963640313434990579230087223027253827186,
  45024630958150055424286928226691418348446835398267352584357794299181461229107838592064257730726002880442038141957843919035214510938882537025444836238774824710616007331635473206431755822411745549155190190293734370006065955154103483477862046044777637931065727126728064596418166051609997656442628974149046898278,
  16238728707433326321386275671486412615699061429637498374318480175881891772378685873860940985069581909788781524959377903039411852143644141105737360109489747229114934163219923259963,
  13754738236720265249635924239719110035112123735370423128433084180345512840020477853637165962508422179390820299171355730804800210544272288733884454776193695284,
  51909866645244492955111319538673756883180701808227883996233382725033871975595488767643789318527313749852612361006303089014394312657922641051065349524064574964964645690695585247140399285005800966890909832323813644263863667109557966634525011485732548942447742896798329440731190962823132652875189176028548907871206130675431247468,
  46105223323817495067010802801620312226287891562240065624188268426994315216517613118815926629609193582694024277660192521594256507436559107379924501236119332510351728296790531116899342277519612366985739395660090286514196677782432279892662694483379134307824428463287858461266624309144202140587655159597824849282663,
  26094630950375230165401940935661994306124799578893828108946681181064155042381951928147798973565582206370766260800496980650401238879448632383700724736284271996003106871935942712059590276246127502235530556633195585546583788653614653211730511,
  18283183138941825958895970818673771169519285051765261561261993823881948306614858583206441559793310526845250156126286883508735296597712303719277906417123503463869297274251489510302008695605694016,
  17027541193125607407554956915484528215154339607586396449489513248095240729502270541101139750003713695251160128527270883180615617917466611429266735205495757195041133869800531580019216957,
  43332221339425891083870403747373577926762689163443365911166379350386735807619202262523754815588730953648503320498446044656001578,
  6439523389127651956162939516075106257993903089084668479289876,
  6103132439759225264016904,
  5516373294596
]
def atlas23Chunk_54 : List Nat := [
  57075501972747860778574211445250455814839297721514715436183355242959887009252646580751029924816018233428148146590169468756764471785718747003276325664421827611703150592460393338164690100763866067459513968956681577103832939366922249512636761139319685209099419290396624576549785007058522281518926596028920517790920683752453025599831171677808,
  49505105274809250733994094348404342359239272668473910066867898211717238644401430077176633820923765187760700939829466429155816280426769453264562947669387390700597636872210609303054707424473386320370804702619591092795641941698622044412713232417677646900715956149264429340355247301481473650104860653321403414694238269476458,
  15858133503352857502325664171965683396675434690527660679270007481451522637777379581903566670851017200696384046358379282179377969889656792374643368419018211061409098571456712250,
  658437833957469657972557307281981413611267514113295691899190264767148617101190954670911299374920735383775964830697800649881303182423431776854508117704242,
  268659633612273401230721595977311826253030571426238397991292330675728163008605070822080938847031099215996304867986982,
  8559594619009103195720620638240689989378902300087260383803066535282313262512906115826650298977824,
  27362203743420657399217984312749366928847346146502499180312022154877455211319200259673036681507706192432493503991328346056938655013258206197741970349510655369494083906448264530376210382765240601301964209660085378995126510290848991464233137523281,
  778343077794554827105763265593960975128823040469541296545405150908536570063299009121613734479811612150481225803142439617696173451159890045106455237030526618366311920017391760299440965379041248764292573831794869444243016,
  15123494628289086892927588131362804161818202885949175508389005130786724452019168889693822193514084068863288424143787213999694637319552659260865696452712474781184893664824,
  4938480117213815454228655038615267445296288677821902538732411606272750384273251441587570342316426808457363790505510,
  28275593751328286320797471747685804009779447426870365162100704007241600536,
  3566594802829710912007,
  5506702268932
]
def atlas23Chunk_55 : List Nat := [
  227933373160382451346200941405554396167184670217665302976210907588844681780053384499204772591248864574395634839699813434753380748511286627624642663543930430910307878108775418538717786864299281384228494175935941402578309711227327367433901665422553466142184405999129876469047170772499511534622558882615299675467358683256013065853566483172976,
  48344829369930908459502253111764251274256223565952372027484410660588387850160568724972644327373203291856415248425705752390202754090237711552469015306175627911955673465993698574117527254378901546709284428689295109103882725136706647367091423972264452959780590492693267031494763867179774030033858352938038568239196959337,
  15858133503352857502325664171965683396675434690527660679270007481451522637777379581903566874831273114669818663278335270784688194659934160479005392446982996385963814315597237818,
  13754738236720265178202035558124427841258642308728472895862690735723200399488212224475915534237073730598211265326036175509788260144794754826285666055099518516,
  51909865268638384403282979388335423021214201735057484237917689234265220483450847754886567974829005678679570228951760747915999504403990932573488158942341156042163006965782425785503811901745031138257360836414282427377665320622413446925545204646933619403181332486876284853978322836669893148864302589575849937605616837088772099692,
  1554365132911209525490868697609812780274326076632062610641542525489396750346282570439320830892843960076763258545554759924838257104270449080667293438119538284065318155235072308790367908604958179629641622188196840185281527713256527066067662215679283720836372536038512002617941714727111446556218390818156668457356903,
  26094630950375230165401940935661994306124799578893828108946681181064154651717830622346007420535124792449435192939343478704043589851935718634000533226953551768085105958200180281188828212443461736769754915641306971353103806648131794377583183,
  18283183138941825958895970818673771169519285051765261561261993823881948306614858582943404763647891549912760814520946271848445135025587680815160111242074029154864590836387801294899435905516321344,
  17027541193125607407554956915484528215154339607586396449489513248095240729502270541101139750003713695251160128527270883180615617917466611429266735205494474332724372338117317337450968637,
  5585396198610734875559534811446937965825550,
  24128396079447318348652194121058903935639996010062697384119828,
  6084226817148690337118728,
  3243799043
]
def atlas23Chunk_56 : List Nat := [
  57075500459153437570722132261587514575603565120195633127562665974917057036201102821963004104041645920320412498537287184809004470432349593588700502684052489170177339163785866432503509385860171578981849383826187046194380464687518012126243507637654963704919403580548894559232416522831019494629255875850374475184711619223959883994913830457968,
  48344829369930908459502253111764251274256223565952372027484410660588387850160568724277116150959631011102837985086446302778516101689878495205331624502907694912144524598562028251451472966895685938042157355377552972679303163303792901646328702814977877405727485059598089389833457963308744340828808075669179989178202092137,
  15858133503352857577838438652431883736782683909337042657884509444020108468588297803461051500569237376770382010024696885354644655356448203161761267254297351566671358342883553850,
  13754738236720265249635924239719110035112123735370423128433084180345512840020477853637165962508422179390820299171357108267724150937074856802521539279453163060,
  51909865268638384414518561481224891918467224168303467311091177157247381761591079020883527725274893772635420518795716068649558595562629483808646279895229111207267139134399590231464789897640383393916865010194979486008041831247343862320375897639223587980264982242556888642942026584900864081968501157211411293548416418614549167724,
  1517934700108603052237176462509582793236646559210998643204631372548239014010041572694649248918792929762464119673393320239099860453389110430339153748163611605532537260971750301553093660747029472294571896668160976743438991907477077212956701382499300510217376623168084475346755370434381743333438367177850008435302,
  26720902559358488493381188626059548716956373727010229912688077843533928307611598914041454951109314137490415228768282819526012213451233972386375850060209390946031875931815171058591058549278608198048772517574524134252131379163125967923443666512,
  18283183138941825875792955671186832608031789708302821099377842569233919376778575476524236360630236089196778857293964160607541972952247192040601027902321949263131588057299046677431207177794633280,
  116271582883934697284938679870259927285444790905234509583321810093467186097289141575151695985181641096388668600640896406408720547887608413022239961402351157090486258826713002310183484,
  42631185790781770573210322253691532230987096071666064146636261375973408618853192344575690674803892240082574013925481405297248964721196,
  6439523389127651956162939516075106257993903088941731955097108,
  3557361286687832459783,
  3235401219
]
def atlas23Chunk_57 : List Nat := [
  57075500459153437570722132261587514575603565120195633127562665974918349801041279351498199126100799348500127337657870686281861545391450692232624539533503011783687680566412920369263506486774093871354856595414909572363664895314043420361145020677994940753529182231122173029213075480387062645038351627366859237226802683129515470314824659910256,
  47211747431573152577889918321204611685398685364141953906253623877911734821010542644682390383225042589988500370282416908122482860536997537533375473503953229449605488644731669641486046174105602408342565708258849284148612348662639628434783982573409701800919547668689368889172704179045934706232292280081813998338575976,
  248340207639652153433524056221614038795726952445553029792950432826316373887083045749160643981529861261511227378618666731753798606700448489295350886717653228205879251059036631761645116569628843317734430246296143242964229694473138089176713215217903571296341265821041842593058409838655266597829698422033260565768741722697047688498320049066058978385236298293419870339127112068884584771440149750462666822278597405221901056878995403025346312980848690276023961706072008219872423532795408201193911793867300338509649252044082377658030,
  14084851954401551643064429539690412489486713964236606058984590471114646736212513186494016448432152598558440329440965997893624180774630873432707962152418813817397,
  51909865268638384099921587107118042336881251241316711493864373632873652159110051559519089788048341320259044496414497213653941127973999184406954377936564129558570102555663367675320755262871703471008775183463176097772667960682641130062254573944899986875556452707489596519195928804120490601969078871819508794257967975879833304684,
  45024630958150055697156306685709988636759380932747069788735208189068106279183583983210665674273721029183683388003139430759050859371732251446071259434870587610402146919024568156540806061098830449285059220843093420344572597734014200258954282699051837366329261815836108795103244960637570200155480472932329733734,
  100121155183793759369775807209202558960325090691805447081125667866509623818835447782355425630359519430063064945042615853993901899246086127263461605266580213808162701067516070273831624598854062702225916313143628958654711165183671923618844619344,
  497738564315152564486330865546143072275521069938360254974949133946307345394518433996311991225443116176468251031022258612676934451057303274223871051364814174639048365378211206454949567540443747904,
  16628458196411726102711711788718287030997807617865801515961223134316349346875043389306366735659464185883340022749435069291366272798940849160358153211318925792719871560462306079936060,
  618984652635871711497478593426522821076852534906437704874146814893482527001467800734749386224424700241457334967538242527445693152087596,
  178524049914513115576203237984542749205540872415585691932560916,
  3549281820149488856583,
  3228052995
]
def atlas23Chunk_58 : List Nat := [
  57075500459153437966039033252428719507417534418518622725768843183458452017072618473898564138369502212280762174181672932371479283076331178373565947147098874000267650908500095164973263286858555553768019628713469391426734401931459184197420084330163809894580433216196332942264884992016132082876406470695810275965819060120703457023593390210672,
  47211747431573152792482669054457276635015843326125359587548966802077277896069952839121462683414979105507433354227695337288043698414008607302328804861323646273807395963616217740267676639457794104775610570364298615653519695690790458318453351132339008229589482452671626622733509592404916990657968361903838273166380648,
  930511566591433499639582149007767696223000982515960673073525928977642780740365343110015021323136867193942331988523398753543490739550192983295463523933903623988882269757067432240919450737309030867325905373997959771994424219049148229431297347652266746180706197387236869015491272276218350073608959663128319162726176551329533914712322640174449024807929708594954089263252680573769170499734940460508045377236213605734099241748541082365844556600393290473827823769453041954272523491142385960950420553101587942000670934669530482347694,
  162049546649470352790755493540894129868961226713037446496882171069797581906633833828488811224304607705559696349747002487495129673716188678907233712824527199924494626886383135954286282370523772504579522188991883523464623656903195255721756857022496596922520276838898674099812828302201051931458865041178732340104285210222898015321649930310451459130339612408321599286690755118355135255787048530181171685586782509553460663993544053662359243704927568611356422468561797245832860,
  268659633612273401230721595977311826253030571426238397991292330675728163007227607898140546044441643744246264059924006,
  8559594619009103195720620638240689989378902300087260383803066535282313262512906115703504992484896,
  3804466695001229437911282371590654262038623059247207887239995809872182204656294427,
  778343077794554827105763265593960975128823040469541296545405150908536570063299009121613734479811612150481225803142439617696173451159890045106455237030526619992533046102998260436576749976736707381515071003718018139897416,
  15123494628289086801272454229536679799745383618731387917390231723075524426269289460132537492766777437101419354007077213930872318005995267455453115192075239315833333235256,
  4938480117213815454228655038615268431897424498470880232721920840847199751607042152118899198292247662459882970285606,
  7080330907921984464202825300299545656840049341367014464226853564620750360,
  80776625668756165126,
  235527695452873221
]
def atlas23Chunk_59 : List Nat := [
  54431438883927763082436769454984980535633960844780056055409355768725100538145668013338725958716183549597570562714629665370657744030038969523993163769184835433943392773383244334298450249462165572701794506484262213747246937835909214468419292124255361460319702462652547508064554866141224050959245225471314799392732403389057413159063150,
  51909865268638384414518561481224891928098334600430052487343913969215009056448966368840905645777146738892010490401396217082137469134077424661879916585472728196860096629161456076103897885364478369141504050915795031873456745164067690594822627284675006998738248399070336382253899537459658520652630141886975518486069642909769010796,
  231284841559503372020397563013253493539153232457574651907004771216022194699055215841096268661596837755150413971818107458122955962886678340352076543387045151276509629836966981384398618683254917211348370249178438292819076590950038810706752378956505708063953888664209068264555000489974802036655352686290728268301305681110479727624893669218654888814126238864833780662712472113627670785907912220326347594229994579260744901297794828908836077066280610371874154867925877715900723866113344980069960193376139520091485870287531,
  158251510399873390917685765619939050197436518817485775964397553632386277693077595911047375193828820909173902957264889267121616332998149727714768885711927292038256101625312444972277421854587401847217587602067450865007764819895714491580668891578131819994411179678537695261748148098834026863954235245720974121504132554571491068290244102524658744763898124903706873662059876490387598344116060566118425260711864275960825014035069354899058359053920552015490354876517895128731,
  54431438883927762564056853395103204529892702798539636592258778906508887833654956135423844053041811084781578364841577048517860547146473750756591049316613269582673154877003872553700637061100330316045717000779442676963640923172552607394722916672812095920554969585300950198095209100777246450798328606374680375104305096822487387671105134,
  8975385487222089351759898645657258194624794345599024196318880363342149251557499412173518168568671243810,
  25483038867287150560078824573871533459693234376805548984323625610069849432183038053865223944141356859784221712593681342896383073366787070013455500583820635732025743879004141583563338380573357218205893786858507014338203557369990680153678,
  3379045216967950293983675659961683406733287894769666217509602208278,
  60396301686273718032753062497843718046499122826765519385546577391673683806811344407230886639182348228584284308088661670557063342779303308118751010905988615939687942273592,
  658437833957469657972557307281981413611267514113295691899190264767148617101190954670911299374920735383775964830697800649881303182423431777123888470691378,
  22305510482282401118755003082583938164592142,
  88814839175306715798032013605386
]
def atlas23Chunk_60 : List Nat := [
  54431438883927762245959378122433408361437594901614912071390329446468921455195200547609432833437249206383556880776501191460897470190232189158074703181031686450266330647711465996902656823103854572636171627146263723358054071257840861725194418049848505894348997010607266072744767165631400973021409838344236245518883306619442250420749934,
  51909865268638384403282979388335423021214201735057484237917689234265220483450847754886567974829005678679570228951760747915999504403990932573488158942341156042163006965782425785503811901745031138257360836414282427377665320622413446925545204301138534356729675692835609667256132427003916529953755514165579241341049301364411207276,
  8144544015631991746648101058293198240682244539261212904749577732418318263780788986222883653979382371539590844182644424830461923073583470723791050457261269355076466724650994654928179978461605225813546570343126969532178841260564089651917250115084296570718211109905059855079199271070180656030114511131764066240263134754685419389005504809440926568926417106910793804781221921449686176980510931754711176861132836043918875883594492160018359986940166404285650155104544556612223783529947289193179362208390228907660001054559915,
  565487079602050371538919745214931480089037881484166823878232344874335655671683634110709423343779616040698691832612869846117703826263839608645589233522405834414550075443767812337274759487377734307958556247786669856547530330440759263422864319306203150985523264237269913221889740917190093036646759896261137963699873657308927621779122719951418462845299040266985260056822017318612414492946155900545986965823322555524783729259982385518785459778407026100099285048449689,
  39410425724091566533741714163883347124420019470374027731002814421696384001493502266445624558329003940395615331695142,
  1495252154857698077675209465281533748004504100976960027772508978360791586372054475891047201114817291724418072421358436088455840075016899275787926327396721641164156885974107070286377718501298003447807305202806347864325469605172477953908189514948713654617508110069164254482429812525244628575,
  28018896633262753122218501753397976413736056671475890896042880170102300096225994368009734611461636021890490985149585328110054532566278890649980284048459793195500496682339433538806371259909180817186942657487062726973536914197762701932347845165203026,
  82818278474447264014004836637328506484288308236976767568338666279437229057066043606116629492451433604348046540666156404437859325697378933688517308629899126446449200828048264852440268548167476776424282139171705965883976,
  56666565646615236789474207079585265535291825119951843332632452172102478324321252584796789154192933587589589747938156485872662362816150966587635264546783466405823458053688,
  4938480117213815454228655038615267445296288677821902538732411606272750384273251441587570342316426808457363785254438,
  28275593751328286320797471747685804009779447426870365162100523687330463256,
  4201986,
  5683985017015813
]
def atlas23Chunk_61 : List Nat := [
  51909866645244492955111319538673756883180701808227891375448375804771682859839208122822155860209039231838822294403298172944018435178548995284724083525745143207771571353496613790561868973567348864398367340033184134066535024764491253802258835220818296155902698310816617392037901488091413085857244910611298580798502993050035934828,
  1413186184060751457579137948050824082004899655623003497325237633332966072761898862055832873333677035228967003243976760439729341267706614367458697455581688675168875835194820235150643263520500142538070346879625803011086699189792116353699495944308487092746923437410428075215768530423162409599258747119340806827888531398773771865708,
  930511568844651385618978002381557930007028542923060320147260825908456433565007040896136077752621885267420312831542679297020299185599726541663501008996699823528049874236542668368383090238863418031923247428237342515388994487072223187242259224753376293773218244892125144763991708126673776578043200917730620431265858426032322282803354707274529705118033974980578762981653357990061621898587432494582125186927053670921231738606261446361967826862578953646970341405877061210236457527549914766204150231867469578710616697298826605629102,
  13754738236720265178202035558124427841258642308728472895862688624767485356586206441936555595106567746630497534395848088062487607453354521132278703626838347316,
  268659633612273401230721595977311826253030571426238397991292330675728163008605070822080938847031099215841273724288550,
  38137345859519054264460095327527300293900720930033278831054853764915438372206881884749767820605550587358635949115928535187374300067387405957165077533566236075021754250132252836758586198586037418539353015737601077573797299952823179208859039792120991962327790552080020523716415712628826719,
  28018896633262753176799215936255351735139682454018556952598775937249384398023001182611428214514538343818184660672514877556415149072661484450854222389755858000291288628100233163203279086306884497804710411848548373012783093941146692889290213785655890,
  7080330907921984464202825300299545656840049341367015470539301801959624216,
  15123494892134363623002719519161676335151713940667766821888381994019020609668839432855308565125019975982600993729934884832088887090983531267843180071349503056876117429816,
  4938480117213815454228655038615268431897424498470880232721920828874578338592285495521112159780651785013525420705318,
  28275593751328286320797471747685804009779447426870365009749377792924978712,
  2102786,
  5676280912081413
]
def atlas23Chunk_62 : List Nat := [
  51909865268638384403282979388335423021214201735057484237917689234265220483450847755629481470176956431320711654946030423058748664906752862486433529517053837095825501187047660764102378423306360006684335938038189175294082560562773358693102462413487664055678717855684909660886548443630181944116669759105449795394912672569758846572,
  51909865268638384414518561481224891918467224168303467311091177157248557524363858966806400645601387940132669734937617873840155466852093643167449535697872317344888579615519957196068850395726343659912214748524010767472341190399714305714173879712684484505670463687349340970479784555561366364634842855018049919842089987586874004076,
  248340207639652152949758186683413769767657148533712097660509278487006916733639294044874878992804523076156750110762347269130884407626448863965140943387595854847733627574124414502841239493736767053532888239029535679008422375990625236281302494572144716012807839892492474545311905477164595929879585778784915524706753350068629084729967779949578093995570548242788784334268665440681691971148792973012662763702260079156206766744603935241827642591105220032019712110293051289833774513482544848373413570483100890050819605042157741674158,
  13754738236720265249635924239719110035112123735370423128433084180345513045943402659836329650347840074819649430584041315424225696216852051865980540228802186804,
  4938480117213815454228671352828084993041488772706541465939582119230865625976974577658704046532871482124147286345254,
  139548523171020505536606571760050431597522669067863153467140887561589585713207817019011454558693725576995859695142347027375921129842178590550135636784705957173179068766856708311886122362080386808557727953986653033896463581233645050377153667721364696626188720554229770396902379936026206,
  28691350152461059259252469487928312863046562982956184048492284955213134335141519052249651364189775038537110995589621880082503930903499594462656410166338442667088117382156069715313232620329025901075556762398010542654936814981407940071888319392075578963,
  7080330720157549511207304569418168914734329933427662266990926645541048856,
  15123494892134363623005613378813217388660287876909094031434180694552703736787913638463982372387802519178790909634309950078029008948683965195703935164598331277474525101624,
  4938480117213815454228655038615267445296288677821902538732411606272750384273251441587570342231335343260107613940262,
  3379045216967950293983664497324297412895514118092503902150347204118,
  3829601966506055731943177202186
]
def atlas23Chunk_63 : List Nat := [
  51909865268638384403282979388335423021214201735057484237917689234265220483450847754882663777391253552228525509683205650823460147041937179270647610337352101555898486546596044876476260749781111709648824705500657453111897663407179770128218503526859385529555925835088983654325119452185733864871485964379079846315911836607793073772,
  51909865268638384403282979388335423021214201735057480147139292470658973037650978399305992088819644634797506493774728911642582276225805833376258304388646624260471396730155520682411603128005464992315810174359188379247588474740485818764850611347006160052675724685705233844575874696369703481834004839543606832534593467424647941740,
  15858133503352857502325664171965683396675434690527660679270005047685198632643490780396788482889260859253285425824539786339238910039923473290298193290890442648745351370124561978,
  13754738236720265249635924239719110035112123735370423128433084180345513045943402659836329650347840074819649430584039937961301755824049483797343455725542719028,
  9868540706972646337209087377416090913277623439992391389148510038010218223960163801845376958472122581425783450897958,
  37243501815936576349525463708028087307327569456439833972578488725381543577437836101144813210511124114738415985986364606221305952298572048845698493689315438250145384438107901542328161327617152057644162130910439302263883158915341722325320885370736279743696225385110300216334097957523038,
  28691350152461059085370069640407392929667366527238144055226812598213590688415805095048726615432025823763427711680140063753432387492292351685836457242416684562415060321588990201563039814727142028550873821751698335818739105843653474236798080917830463059,
  80877225072702406263676598278641119613562801012674836550516994173788407079663440954328704999357537152679827329450018734013821434686246222489723026927168860626644730829413513340563491969347999612908591821454865897031,
  15123494628289086801272454229536679799745383618731387917390231723075524426269289460132537492766777437101419354007077213930872318005995267455453115192075239520342500183608,
  5429916312417173507914613324011056845783303398763558890586900772902986587244812203316088048636373529127127182759856784208299562,
  24128396137873817876601576536082760305223268392131252564189716,
  6094860220074675207671304
]

def atlas23Chunk : Fin 64 → List Nat
  | ⟨0, _⟩ => atlas23Chunk_0
  | ⟨1, _⟩ => atlas23Chunk_1
  | ⟨2, _⟩ => atlas23Chunk_2
  | ⟨3, _⟩ => atlas23Chunk_3
  | ⟨4, _⟩ => atlas23Chunk_4
  | ⟨5, _⟩ => atlas23Chunk_5
  | ⟨6, _⟩ => atlas23Chunk_6
  | ⟨7, _⟩ => atlas23Chunk_7
  | ⟨8, _⟩ => atlas23Chunk_8
  | ⟨9, _⟩ => atlas23Chunk_9
  | ⟨10, _⟩ => atlas23Chunk_10
  | ⟨11, _⟩ => atlas23Chunk_11
  | ⟨12, _⟩ => atlas23Chunk_12
  | ⟨13, _⟩ => atlas23Chunk_13
  | ⟨14, _⟩ => atlas23Chunk_14
  | ⟨15, _⟩ => atlas23Chunk_15
  | ⟨16, _⟩ => atlas23Chunk_16
  | ⟨17, _⟩ => atlas23Chunk_17
  | ⟨18, _⟩ => atlas23Chunk_18
  | ⟨19, _⟩ => atlas23Chunk_19
  | ⟨20, _⟩ => atlas23Chunk_20
  | ⟨21, _⟩ => atlas23Chunk_21
  | ⟨22, _⟩ => atlas23Chunk_22
  | ⟨23, _⟩ => atlas23Chunk_23
  | ⟨24, _⟩ => atlas23Chunk_24
  | ⟨25, _⟩ => atlas23Chunk_25
  | ⟨26, _⟩ => atlas23Chunk_26
  | ⟨27, _⟩ => atlas23Chunk_27
  | ⟨28, _⟩ => atlas23Chunk_28
  | ⟨29, _⟩ => atlas23Chunk_29
  | ⟨30, _⟩ => atlas23Chunk_30
  | ⟨31, _⟩ => atlas23Chunk_31
  | ⟨32, _⟩ => atlas23Chunk_32
  | ⟨33, _⟩ => atlas23Chunk_33
  | ⟨34, _⟩ => atlas23Chunk_34
  | ⟨35, _⟩ => atlas23Chunk_35
  | ⟨36, _⟩ => atlas23Chunk_36
  | ⟨37, _⟩ => atlas23Chunk_37
  | ⟨38, _⟩ => atlas23Chunk_38
  | ⟨39, _⟩ => atlas23Chunk_39
  | ⟨40, _⟩ => atlas23Chunk_40
  | ⟨41, _⟩ => atlas23Chunk_41
  | ⟨42, _⟩ => atlas23Chunk_42
  | ⟨43, _⟩ => atlas23Chunk_43
  | ⟨44, _⟩ => atlas23Chunk_44
  | ⟨45, _⟩ => atlas23Chunk_45
  | ⟨46, _⟩ => atlas23Chunk_46
  | ⟨47, _⟩ => atlas23Chunk_47
  | ⟨48, _⟩ => atlas23Chunk_48
  | ⟨49, _⟩ => atlas23Chunk_49
  | ⟨50, _⟩ => atlas23Chunk_50
  | ⟨51, _⟩ => atlas23Chunk_51
  | ⟨52, _⟩ => atlas23Chunk_52
  | ⟨53, _⟩ => atlas23Chunk_53
  | ⟨54, _⟩ => atlas23Chunk_54
  | ⟨55, _⟩ => atlas23Chunk_55
  | ⟨56, _⟩ => atlas23Chunk_56
  | ⟨57, _⟩ => atlas23Chunk_57
  | ⟨58, _⟩ => atlas23Chunk_58
  | ⟨59, _⟩ => atlas23Chunk_59
  | ⟨60, _⟩ => atlas23Chunk_60
  | ⟨61, _⟩ => atlas23Chunk_61
  | ⟨62, _⟩ => atlas23Chunk_62
  | ⟨63, _⟩ => atlas23Chunk_63
  | ⟨_ + 64, h⟩ => by omega

def W_Atlas23 (w : Word) : Prop := ∃ (c : Fin 64) (v : Nat), v ∈ atlas23Chunk c ∧ w = decWord (unpack55Word v)
def B_Atlas23 (w : Word) : Prop := ∃ (c : Fin 64) (v : Nat), v ∈ atlas23Chunk c ∧ w = invWord (decWord (unpack55Word v))

theorem Atlas23_inv_iff (w : Word) : B_Atlas23 w ↔ W_Atlas23 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, v, hm, rfl⟩
  · rintro ⟨c, v, hm, hw⟩; exact ⟨c, v, hm, by rw [← hw, invWord_invWord]⟩

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas23Chunk_0_ok : (atlas23Chunk_0).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_1_ok : (atlas23Chunk_1).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_2_ok : (atlas23Chunk_2).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_3_ok : (atlas23Chunk_3).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_4_ok : (atlas23Chunk_4).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_5_ok : (atlas23Chunk_5).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_6_ok : (atlas23Chunk_6).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_7_ok : (atlas23Chunk_7).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_8_ok : (atlas23Chunk_8).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_9_ok : (atlas23Chunk_9).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_10_ok : (atlas23Chunk_10).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_11_ok : (atlas23Chunk_11).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_12_ok : (atlas23Chunk_12).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_13_ok : (atlas23Chunk_13).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_14_ok : (atlas23Chunk_14).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_15_ok : (atlas23Chunk_15).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_16_ok : (atlas23Chunk_16).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_17_ok : (atlas23Chunk_17).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_18_ok : (atlas23Chunk_18).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_19_ok : (atlas23Chunk_19).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_20_ok : (atlas23Chunk_20).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_21_ok : (atlas23Chunk_21).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_22_ok : (atlas23Chunk_22).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_23_ok : (atlas23Chunk_23).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_24_ok : (atlas23Chunk_24).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_25_ok : (atlas23Chunk_25).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_26_ok : (atlas23Chunk_26).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_27_ok : (atlas23Chunk_27).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_28_ok : (atlas23Chunk_28).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_29_ok : (atlas23Chunk_29).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_30_ok : (atlas23Chunk_30).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_31_ok : (atlas23Chunk_31).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_32_ok : (atlas23Chunk_32).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_33_ok : (atlas23Chunk_33).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_34_ok : (atlas23Chunk_34).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_35_ok : (atlas23Chunk_35).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_36_ok : (atlas23Chunk_36).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_37_ok : (atlas23Chunk_37).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_38_ok : (atlas23Chunk_38).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_39_ok : (atlas23Chunk_39).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_40_ok : (atlas23Chunk_40).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_41_ok : (atlas23Chunk_41).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_42_ok : (atlas23Chunk_42).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_43_ok : (atlas23Chunk_43).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_44_ok : (atlas23Chunk_44).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_45_ok : (atlas23Chunk_45).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_46_ok : (atlas23Chunk_46).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_47_ok : (atlas23Chunk_47).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_48_ok : (atlas23Chunk_48).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_49_ok : (atlas23Chunk_49).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_50_ok : (atlas23Chunk_50).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_51_ok : (atlas23Chunk_51).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_52_ok : (atlas23Chunk_52).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_53_ok : (atlas23Chunk_53).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_54_ok : (atlas23Chunk_54).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_55_ok : (atlas23Chunk_55).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_56_ok : (atlas23Chunk_56).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_57_ok : (atlas23Chunk_57).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_58_ok : (atlas23Chunk_58).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_59_ok : (atlas23Chunk_59).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_60_ok : (atlas23Chunk_60).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_61_ok : (atlas23Chunk_61).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_62_ok : (atlas23Chunk_62).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_63_ok : (atlas23Chunk_63).all (checkJointKilled m4_15 atlas23EntryNat) = true := Eq.refl true
private theorem atlas23Chunk_all_ok : ∀ c : Fin 64, (atlas23Chunk c).all (checkJointKilled m4_15 atlas23EntryNat) = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas23Chunk_0_ok
    | 1, _ => exact atlas23Chunk_1_ok
    | 2, _ => exact atlas23Chunk_2_ok
    | 3, _ => exact atlas23Chunk_3_ok
    | 4, _ => exact atlas23Chunk_4_ok
    | 5, _ => exact atlas23Chunk_5_ok
    | 6, _ => exact atlas23Chunk_6_ok
    | 7, _ => exact atlas23Chunk_7_ok
    | 8, _ => exact atlas23Chunk_8_ok
    | 9, _ => exact atlas23Chunk_9_ok
    | 10, _ => exact atlas23Chunk_10_ok
    | 11, _ => exact atlas23Chunk_11_ok
    | 12, _ => exact atlas23Chunk_12_ok
    | 13, _ => exact atlas23Chunk_13_ok
    | 14, _ => exact atlas23Chunk_14_ok
    | 15, _ => exact atlas23Chunk_15_ok
    | 16, _ => exact atlas23Chunk_16_ok
    | 17, _ => exact atlas23Chunk_17_ok
    | 18, _ => exact atlas23Chunk_18_ok
    | 19, _ => exact atlas23Chunk_19_ok
    | 20, _ => exact atlas23Chunk_20_ok
    | 21, _ => exact atlas23Chunk_21_ok
    | 22, _ => exact atlas23Chunk_22_ok
    | 23, _ => exact atlas23Chunk_23_ok
    | 24, _ => exact atlas23Chunk_24_ok
    | 25, _ => exact atlas23Chunk_25_ok
    | 26, _ => exact atlas23Chunk_26_ok
    | 27, _ => exact atlas23Chunk_27_ok
    | 28, _ => exact atlas23Chunk_28_ok
    | 29, _ => exact atlas23Chunk_29_ok
    | 30, _ => exact atlas23Chunk_30_ok
    | 31, _ => exact atlas23Chunk_31_ok
    | 32, _ => exact atlas23Chunk_32_ok
    | 33, _ => exact atlas23Chunk_33_ok
    | 34, _ => exact atlas23Chunk_34_ok
    | 35, _ => exact atlas23Chunk_35_ok
    | 36, _ => exact atlas23Chunk_36_ok
    | 37, _ => exact atlas23Chunk_37_ok
    | 38, _ => exact atlas23Chunk_38_ok
    | 39, _ => exact atlas23Chunk_39_ok
    | 40, _ => exact atlas23Chunk_40_ok
    | 41, _ => exact atlas23Chunk_41_ok
    | 42, _ => exact atlas23Chunk_42_ok
    | 43, _ => exact atlas23Chunk_43_ok
    | 44, _ => exact atlas23Chunk_44_ok
    | 45, _ => exact atlas23Chunk_45_ok
    | 46, _ => exact atlas23Chunk_46_ok
    | 47, _ => exact atlas23Chunk_47_ok
    | 48, _ => exact atlas23Chunk_48_ok
    | 49, _ => exact atlas23Chunk_49_ok
    | 50, _ => exact atlas23Chunk_50_ok
    | 51, _ => exact atlas23Chunk_51_ok
    | 52, _ => exact atlas23Chunk_52_ok
    | 53, _ => exact atlas23Chunk_53_ok
    | 54, _ => exact atlas23Chunk_54_ok
    | 55, _ => exact atlas23Chunk_55_ok
    | 56, _ => exact atlas23Chunk_56_ok
    | 57, _ => exact atlas23Chunk_57_ok
    | 58, _ => exact atlas23Chunk_58_ok
    | 59, _ => exact atlas23Chunk_59_ok
    | 60, _ => exact atlas23Chunk_60_ok
    | 61, _ => exact atlas23Chunk_61_ok
    | 62, _ => exact atlas23Chunk_62_ok
    | 63, _ => exact atlas23Chunk_63_ok
    | _ + 64, h => omega

private theorem h7_W_in_Atlas23 : ∀ i : Fin 7, W_Atlas23 (atlas23H7U i ++ atlas23H7V i)
  | ⟨0, _⟩ => ⟨⟨61, by decide⟩, atlas23Chunk_61[11]'(by decide), List.getElem_mem (l := atlas23Chunk_61) (n := 11) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨19, by decide⟩, atlas23Chunk_19[7]'(by decide), List.getElem_mem (l := atlas23Chunk_19) (n := 7) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨4, by decide⟩, atlas23Chunk_4[2]'(by decide), List.getElem_mem (l := atlas23Chunk_4) (n := 2) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨5, by decide⟩, atlas23Chunk_5[1]'(by decide), List.getElem_mem (l := atlas23Chunk_5) (n := 1) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨41, by decide⟩, atlas23Chunk_41[10]'(by decide), List.getElem_mem (l := atlas23Chunk_41) (n := 10) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨44, by decide⟩, atlas23Chunk_44[0]'(by decide), List.getElem_mem (l := atlas23Chunk_44) (n := 0) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨57, by decide⟩, atlas23Chunk_57[2]'(by decide), List.getElem_mem (l := atlas23Chunk_57) (n := 2) (by decide), by rfl⟩
  | ⟨_ + 7, h⟩ => by omega

private theorem h7_B_in_Atlas23 : ∀ i j : Fin 7, Atlas23H7Edge i j → B_Atlas23 (atlas23H7U i ++ atlas23H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨60, by decide⟩, atlas23Chunk_60[11]'(by decide), List.getElem_mem (l := atlas23Chunk_60) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨60, by decide⟩, atlas23Chunk_60[11]'(by decide), List.getElem_mem (l := atlas23Chunk_60) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨45, by decide⟩, atlas23Chunk_45[2]'(by decide), List.getElem_mem (l := atlas23Chunk_45) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨31, by decide⟩, atlas23Chunk_31[1]'(by decide), List.getElem_mem (l := atlas23Chunk_31) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, atlas23Chunk_19[9]'(by decide), List.getElem_mem (l := atlas23Chunk_19) (n := 9) (by decide), by rfl⟩
  · exact ⟨⟨4, by decide⟩, atlas23Chunk_4[2]'(by decide), List.getElem_mem (l := atlas23Chunk_4) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, atlas23Chunk_19[9]'(by decide), List.getElem_mem (l := atlas23Chunk_19) (n := 9) (by decide), by rfl⟩
  · exact ⟨⟨11, by decide⟩, atlas23Chunk_11[0]'(by decide), List.getElem_mem (l := atlas23Chunk_11) (n := 0) (by decide), by rfl⟩
  · exact ⟨⟨30, by decide⟩, atlas23Chunk_30[4]'(by decide), List.getElem_mem (l := atlas23Chunk_30) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨30, by decide⟩, atlas23Chunk_30[4]'(by decide), List.getElem_mem (l := atlas23Chunk_30) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨28, by decide⟩, atlas23Chunk_28[2]'(by decide), List.getElem_mem (l := atlas23Chunk_28) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨11, by decide⟩, atlas23Chunk_11[0]'(by decide), List.getElem_mem (l := atlas23Chunk_11) (n := 0) (by decide), by rfl⟩
end

/-- `[机证]` 23RD ATLAS FAMILY CROWN JEWEL (`Asym_L7R4_zc4e1_zc6e4(2203)`, `67`c / `81` AST, `1,564` UNFILTERED WORDS):
    FIRST `e4`-CONTAINING DORMANT-`e4` SIDE-A SHARP ONSET: over EVERY `[OrderedFieldK K]`,
    `(W_Atlas23, B_Atlas23)` is `P_d`-sound and satisfies EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`! -/
theorem theorem_Atlas23_AsymL7R4Zc4E1Zc6E4_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymL7R4Zc4E1Zc6E4.isClosed 0 = true ∧
    utAsymL7R4Zc4E1Zc6E4.astSize = 81 ∧
    (∀ w, B_Atlas23 w ↔ W_Atlas23 (invWord w)) ∧
    (∀ w, W_Atlas23 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas23 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas23 B_Atlas23) ∧
    SignedPromiseCertifies (atlas23Rep3 K) W_Atlas23 B_Atlas23 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas23 B_Atlas23) ∧
    NonNegPromiseCertifies (nfaToNonNeg K atlas23NFA4) W_Atlas23 B_Atlas23 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas23 B_Atlas23) ∧
    NFAPromiseCertifies atlas23NFA4 W_Atlas23 B_Atlas23 := by
  have hlb := theorem_Atlas23H7_universal_lower_bounds K W_Atlas23 B_Atlas23 atlas23H7U atlas23H7V h7_W_in_Atlas23 h7_B_in_Atlas23
  have hnfa : NFAPromiseCertifies atlas23NFA4 W_Atlas23 B_Atlas23 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_15 atlas23EntryNat atlas23EntryNat_invKill_sound (List.all_eq_true.mp (atlas23Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 (fun k => (atlas23EntryNat k).nfaOp) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_15 atlas23EntryNat atlas23EntryNat_invKill_sound (List.all_eq_true.mp (atlas23Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 (fun k => (atlas23EntryNat k).nfaOp) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utAsymL7R4Zc4E1Zc6E4_isClosed, utAsymL7R4Zc4E1Zc6E4_astSize, Atlas23_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K atlas23NFA4 W_Atlas23 B_Atlas23 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointKilled_sound m4_15 atlas23EntryNat atlas23EntryNat_invKill_sound (List.all_eq_true.mp (atlas23Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointKilled_sound m4_15 atlas23EntryNat atlas23EntryNat_invKill_sound (List.all_eq_true.mp (atlas23Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_15 atlas23EntryNat atlas23EntryNat_invKill_sound (List.all_eq_true.mp (atlas23Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas23Rep3 atlas23MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (atlas23EntryNat k).matOp.toMat3Op) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_15 atlas23EntryNat atlas23EntryNat_invKill_sound (List.all_eq_true.mp (atlas23Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas23Rep3 atlas23MatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (atlas23EntryNat k).matOp.toMat3Op) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

end Track65EAtlas23SideA
