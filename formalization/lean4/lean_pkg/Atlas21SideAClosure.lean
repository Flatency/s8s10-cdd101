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

namespace Track64EAtlas21SideA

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
-- FAST ZERO-MUL `FastMat3Op` (TOP-18 ATLAS #21 MATRICES = 92.1% ZERO-MUL!)
--   + O(1) `T1024 PairEntry` LOOKUP + `invKill` SHORT-CIRCUIT (70.0% REV SKIP!)
-- ============================================================================

inductive FastMat3Op where
  | id | zero | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12 | s13 | s14 | s15 | s16 | s17 | s18
  | mat (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Int)

def FastMat3Op.toMat3Op : FastMat3Op → Mat3Op
  | .id => .id
  | .zero => .zero
  | .s1 => .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0)
  | .s2 => .mat (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s3 => .mat (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s4 => .mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s5 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s6 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)
  | .s7 => .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s8 => .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s9 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s10 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)
  | .s11 => .mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1)
  | .s12 => .mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0)
  | .s13 => .mat (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)
  | .s14 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1)
  | .s15 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s16 => .mat (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0)
  | .s17 => .mat (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s18 => .mat (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3)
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
      | .s3 => withStrictInt (Int.add (Int.add v0 v0) v1) fun u1 => withStrictInt (Int.add (Int.add v0 v1) v2) fun u2 => some (v0, u1, u2)
      | .s4 => some (v1, v0, v2)
      | .s5 => withStrictInt (Int.add v0 v1) fun u0 => some (u0, v1, v2)
      | .s6 => some (v0, v2, v1)
      | .s7 => withStrictInt (Int.add v0 v1) fun u1 => withStrictInt (Int.add (Int.add v0 v1) v2) fun u2 => some (v0, u1, u2)
      | .s8 => withStrictInt (Int.add v0 v1) fun u1 => some (v0, u1, v2)
      | .s9 => withStrictInt (Int.sub v2 v0) fun u2 => some (v0, v1, u2)
      | .s10 => withStrictInt (Int.sub (Int.add v0 v2) v1) fun u0 => withStrictInt (Int.sub v1 v2) fun u1 => withStrictInt (Int.sub v1 v0) fun u2 => some (u0, u1, u2)
      | .s11 => withStrictInt (Int.sub (Int.sub v1 v0) v2) fun u1 => withStrictInt (Int.add v0 v2) fun u2 => some (v0, u1, u2)
      | .s12 => withStrictInt (Int.sub (Int.sub v1 v0) v2) fun u1 => some (v0, u1, v1)
      | .s13 => withStrictInt (Int.sub (Int.sub v1 v0) v2) fun u0 => withStrictInt (Int.sub (Int.add v0 v2) (Int.add v1 v1)) fun u1 => withStrictInt (Int.sub (Int.sub (Int.add v1 v1) (Int.add v0 v0)) v2) fun u2 => some (u0, u1, u2)
      | .s14 => withStrictInt (Int.add v0 v2) fun u0 => some (u0, v1, v2)
      | .s15 => withStrictInt (Int.add v1 v2) fun u2 => some (v0, v1, u2)
      | .s16 => withStrictInt (Int.sub v1 v2) fun u1 => withStrictInt (Int.sub v1 v0) fun u2 => some (v1, u1, u2)
      | .s17 => withStrictInt (Int.sub v1 v0) fun u0 => withStrictInt (Int.neg v0) fun u1 => withStrictInt (Int.sub (Int.sub v2 v0) v1) fun u2 => some (u0, u1, u2)
      | .s18 => withStrictInt (Int.add (Int.add v1 v1) v1) fun u0 => withStrictInt (Int.sub (Int.neg v0) v1) fun u1 => withStrictInt (Int.add (Int.add v2 v2) v2) fun u2 => some (u0, u1, u2)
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
-- SECTION 6: 21ST ATLAS FAMILY `Asym_L6R4_zc4e1_zc5e3(2513)` (`62`c / `76` AST, `1,720` WORDS)
--   HISTORIC FIRST `e3`-CONTAINING DORMANT-`e3` SIDE-A SHARP ONSET (`r_K = 3 < 4 = r_+ = r_NFA`)
-- ============================================================================

def utZc4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))
def utZc5E3Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 4)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.var 0)))))) (.app (.var 1) (.var 0))))))))))
def utLeftChain6 (idx : Nat) : UTerm := .app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)
def utRightChain4 (idx : Nat) : UTerm := .app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx)))

/-- `62`-cell / `76`-AST zero-Church closed UTLC term `utAsymL6R4Zc4E1Zc5E3` (dormant-`e3` Side-A onset). -/
def utAsymL6R4Zc4E1Zc5E3 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain6 1) (utRightChain4 0))) utZc5E3Body)) utZc4E1Body

theorem utAsymL6R4Zc4E1Zc5E3_isClosed : utAsymL6R4Zc4E1Zc5E3.isClosed 0 = true := rfl
theorem utAsymL6R4Zc4E1Zc5E3_astSize : utAsymL6R4Zc4E1Zc5E3.astSize = 76 := rfl

/-- 7-vertex, 12-edge `H_7` conflict graph inside `Asym_L6R4_zc4e1_zc5e3(2513)` (`chi = 4`, directed `K_3` on `(0, 3, 2)`). -/
def Atlas21H7Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 2) ∨
  (i = 0 ∧ j = 3) ∨
  (i = 0 ∧ j = 5) ∨
  (i = 0 ∧ j = 6) ∨
  (i = 1 ∧ j = 3) ∨
  (i = 1 ∧ j = 4) ∨
  (i = 1 ∧ j = 5) ∨
  (i = 3 ∧ j = 2) ∨
  (i = 4 ∧ j = 3) ∨
  (i = 4 ∧ j = 5) ∨
  (i = 5 ∧ j = 6) ∨
  (i = 6 ∧ j = 2)

theorem atlas21H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, Atlas21H7Edge i j → c i ≠ c j) : False := by
  have n02 : (c 0).val ≠ (c 2).val := fun h => hc 0 2 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n03 : (c 0).val ≠ (c 3).val := fun h => hc 0 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n13 : (c 1).val ≠ (c 3).val := fun h => hc 1 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n14 : (c 1).val ≠ (c 4).val := fun h => hc 1 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n15 : (c 1).val ≠ (c 5).val := fun h => hc 1 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n32 : (c 3).val ≠ (c 2).val := fun h => hc 3 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n43 : (c 4).val ≠ (c 3).val := fun h => hc 4 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n45 : (c 4).val ≠ (c 5).val := fun h => hc 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n56 : (c 5).val ≠ (c 6).val := fun h => hc 5 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have n62 : (c 6).val ≠ (c 2).val := fun h => hc 6 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_Atlas21H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, Atlas21H7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
    exact (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge 0 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact hedge 0 2 (Or.inl ⟨rfl, rfl⟩)
        · exact hedge 3 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v Atlas21H7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact atlas21H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def atlas21H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 54, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 54, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 49, .neg 55, .pos 1, .pos 49, .neg 54, .neg 64, .pos 1, .pos 54, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 80, .neg 88, .neg 107, .neg 115, .pos 1, .pos 107, .pos 88, .pos 80, .neg 49, .neg 55, .neg 60, .neg 66, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 54, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 71, .neg 49, .neg 55, .neg 60, .pos 1, .pos 55, .pos 49, .neg 59, .neg 78, .pos 1, .pos 59, .neg 49, .neg 55, .pos 1, .pos 49, .neg 54, .neg 64, .neg 91, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 54, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 221, .pos 194, .neg 195, .neg 254, .neg 1]
  | ⟨6, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 49, .neg 55, .pos 1, .pos 49, .neg 54, .neg 64, .pos 1, .pos 54, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 80, .neg 88, .neg 107, .neg 115, .pos 1, .pos 107, .pos 88, .pos 80, .neg 49, .neg 55, .neg 60, .neg 66, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 54, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨_ + 7, h⟩ => by omega
def atlas21H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 60, .pos 55, .pos 49, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨2, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 91, .pos 64, .pos 54, .neg 49, .neg 1, .pos 55, .pos 49, .neg 59, .neg 1, .pos 78, .pos 59, .neg 49, .neg 55, .neg 1, .pos 60, .pos 55, .pos 49, .neg 71, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨3, _⟩ => [.pos 8, .neg 4]
  | ⟨4, _⟩ => [.pos 15, .neg 16, .pos 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 80, .neg 88, .neg 107, .neg 1, .pos 115, .pos 107, .pos 88, .pos 80, .neg 49, .neg 55, .neg 60, .neg 66, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 54, .neg 1, .pos 64, .pos 54, .neg 49, .neg 1, .pos 55, .pos 49, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨5, _⟩ => [.pos 8, .neg 4]
  | ⟨6, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 195, .pos 64, .pos 54, .neg 49, .neg 1, .pos 55, .pos 49, .neg 59, .neg 1, .pos 78, .pos 59, .neg 49, .neg 55, .neg 1, .pos 60, .pos 55, .pos 49, .neg 71, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 99, .pos 87, .pos 71, .neg 49, .neg 55, .neg 60, .neg 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 80, .neg 1, .pos 88, .pos 80, .neg 81, .neg 93, .pos 1, .pos 81, .neg 49, .neg 55, .neg 60, .neg 66, .neg 1, .pos 15, .neg 16, .pos 1, .pos 66, .pos 60, .pos 55, .pos 49, .neg 80, .neg 88, .neg 108, .neg 147, .neg 1, .pos 8, .neg 4]
  | ⟨_ + 7, h⟩ => by omega

structure PairEntry where
  matOp : FastMat3Op
  nfaOp : Nfa4Op
  invKill : Bool

private def a21_d8 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩
private def a21_d64 : T64 PairEntry := T64.mk a21_d8 a21_d8 a21_d8 a21_d8 a21_d8 a21_d8 a21_d8 a21_d8
private def a21_8_0_0_0 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.s2, .id, false⟩ ⟨.s1, .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, false⟩ ⟨.s10, .id, false⟩ ⟨.s14, .id, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.s12, .id, false⟩
private def a21_8_0_0_1 : T8 PairEntry := T8.mk ⟨.s5, .id, false⟩ ⟨.s4, .id, false⟩ ⟨.s7, .id, false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)), (.mat m4_4 m4_5 m4_13 m4_4), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)), .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_4 m4_4 m4_2 m4_5), false⟩
private def a21_8_0_0_2 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_0 m4_12 m4_0), false⟩ ⟨.s7, (.mat m4_3 m4_5 m4_7 m4_3), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2)), .id, false⟩ ⟨.s10, .full, true⟩
private def a21_8_0_0_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s10, .id, false⟩ ⟨.s11, .id, false⟩ ⟨.s11, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s7, .id, false⟩ ⟨.s17, .id, false⟩ ⟨.s13, .id, false⟩
private def a21_8_0_0_4 : T8 PairEntry := T8.mk ⟨.s16, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_0_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s15, .id, false⟩ ⟨.s9, .id, false⟩ ⟨.s12, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_0_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_3 m4_9 m4_15 m4_1), false⟩
private def a21_8_0_0_7 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_1 m4_13 m4_10 m4_1), false⟩ ⟨.s10, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s4, (.mat m4_14 m4_1 m4_11 m4_13), false⟩ ⟨.s12, (.mat m4_10 m4_14 m4_12 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_64_0_0 : T64 PairEntry := T64.mk a21_8_0_0_0 a21_8_0_0_1 a21_8_0_0_2 a21_8_0_0_3 a21_8_0_0_4 a21_8_0_0_5 a21_8_0_0_6 a21_8_0_0_7
private def a21_8_0_1_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s9, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_1_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 2) (Int.negSucc 4) (Int.ofNat 5) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 0)), (.mat m4_15 m4_4 m4_10 m4_2), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 2)), (.mat m4_2 m4_4 m4_0 m4_7), false⟩ ⟨.s6, (.mat m4_4 m4_2 m4_2 m4_2), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_8 m4_5 m4_0 m4_0), false⟩ ⟨.id, .full, true⟩
private def a21_8_0_1_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_1_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s9, .full, true⟩
private def a21_8_0_1_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s4, .id, false⟩ ⟨.s3, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_1_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s12, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s15, (.mat m4_14 m4_13 m4_10 m4_9), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 3)), (.mat m4_3 m4_2 m4_1 m4_12), false⟩ ⟨.s8, .id, false⟩ ⟨.s3, .id, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_1_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s8, .full, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_1 m4_4 m4_12 m4_4), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s7, .id, false⟩ ⟨.s12, .id, false⟩ ⟨.s9, .id, false⟩
private def a21_8_0_1_7 : T8 PairEntry := T8.mk ⟨.s5, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, (.mat m4_3 m4_0 m4_7 m4_10), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 10) (Int.negSucc 0) (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 4) (Int.ofNat 0)), (.mat m4_9 m4_5 m4_6 m4_4), false⟩
private def a21_64_0_1 : T64 PairEntry := T64.mk a21_8_0_1_0 a21_8_0_1_1 a21_8_0_1_2 a21_8_0_1_3 a21_8_0_1_4 a21_8_0_1_5 a21_8_0_1_6 a21_8_0_1_7
private def a21_8_0_2_0 : T8 PairEntry := T8.mk ⟨.s4, (.mat m4_0 m4_10 m4_8 m4_4), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s6, .id, false⟩ ⟨.s6, .id, false⟩ ⟨.id, .full, false⟩ ⟨.id, (.mat m4_11 m4_0 m4_7 m4_15), false⟩ ⟨.id, .full, true⟩
private def a21_8_0_2_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s15, .id, false⟩ ⟨.s10, .id, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_2_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, (.mat m4_1 m4_5 m4_2 m4_2), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_2_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 18941) (Int.negSucc 935) (Int.ofNat 4) (Int.ofNat 75753) (Int.negSucc 3724) (Int.ofNat 40734) (Int.ofNat 75753) (Int.negSucc 3728) (Int.negSucc 0)), (.mat m4_13 m4_15 m4_11 m4_14), false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_8 m4_6 m4_0 m4_0), false⟩ ⟨(.mat (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 1)), .id, false⟩ ⟨.s6, (.mat m4_4 m4_0 m4_0 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s10, .id, false⟩
private def a21_8_0_2_4 : T8 PairEntry := T8.mk ⟨.s11, .id, false⟩ ⟨.s7, .id, false⟩ ⟨.s18, (.mat m4_1 m4_4 m4_3 m4_10), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_2_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 200650) (Int.negSucc 248027) (Int.negSucc 153174) (Int.ofNat 1477189) (Int.ofNat 0) (Int.negSucc 2321296) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2321297)), (.mat m4_0 m4_4 m4_0 m4_1), false⟩ ⟨.s5, (.mat m4_1 m4_2 m4_12 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 110) (Int.ofNat 7) (Int.ofNat 110) (Int.negSucc 109) (Int.ofNat 8) (Int.negSucc 54) (Int.ofNat 0)), .id, false⟩ ⟨.s9, .id, false⟩ ⟨.s7, .id, false⟩
private def a21_8_0_2_6 : T8 PairEntry := T8.mk ⟨.s14, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 73438) (Int.ofNat 22722) (Int.negSucc 22721) (Int.ofNat 136496) (Int.negSucc 238867) (Int.ofNat 59717) (Int.ofNat 119434) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_5 m4_4 m4_1), false⟩ ⟨(.mat (Int.ofNat 71) (Int.ofNat 0) (Int.ofNat 11) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_1 m4_2 m4_4 m4_0), false⟩ ⟨(.mat (Int.ofNat 291) (Int.negSucc 42) (Int.negSucc 117) (Int.negSucc 105) (Int.negSucc 211) (Int.ofNat 0) (Int.negSucc 158) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_5 m4_0 m4_0 m4_0), false⟩ ⟨(.mat (Int.ofNat 25) (Int.ofNat 95) (Int.ofNat 95) (Int.negSucc 16) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 8) (Int.ofNat 95) (Int.negSucc 94)), (.mat m4_0 m4_13 m4_5 m4_4), false⟩ ⟨.id, .full, true⟩
private def a21_8_0_2_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s12, .id, false⟩ ⟨.s11, .id, false⟩ ⟨.s14, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s11, (.mat m4_8 m4_8 m4_7 m4_2), false⟩ ⟨(.mat (Int.ofNat 7) (Int.ofNat 0) (Int.negSucc 10) (Int.ofNat 3) (Int.negSucc 5) (Int.ofNat 11) (Int.ofNat 0) (Int.negSucc 5) (Int.ofNat 0)), (.mat m4_2 m4_10 m4_1 m4_4), false⟩ ⟨(.mat (Int.negSucc 12551) (Int.ofNat 2397) (Int.negSucc 12551) (Int.negSucc 72448) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 144897) (Int.ofNat 0) (Int.negSucc 144897)), (.mat m4_8 m4_0 m4_5 m4_4), false⟩
private def a21_64_0_2 : T64 PairEntry := T64.mk a21_8_0_2_0 a21_8_0_2_1 a21_8_0_2_2 a21_8_0_2_3 a21_8_0_2_4 a21_8_0_2_5 a21_8_0_2_6 a21_8_0_2_7
private def a21_8_0_3_0 : T8 PairEntry := T8.mk ⟨.id, (.mat m4_0 m4_11 m4_5 m4_8), false⟩ ⟨(.mat (Int.ofNat 5) (Int.ofNat 2) (Int.ofNat 5) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 6) (Int.negSucc 6) (Int.ofNat 2) (Int.ofNat 0)), (.mat m4_1 m4_6 m4_4 m4_0), false⟩ ⟨.id, (.mat m4_0 m4_6 m4_0 m4_0), false⟩ ⟨(.mat (Int.negSucc 1142) (Int.negSucc 2099) (Int.negSucc 1302) (Int.ofNat 4325) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4325) (Int.ofNat 4325) (Int.ofNat 0)), (.mat m4_1 m4_10 m4_5 m4_8), false⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_0 m4_13 m4_0 m4_0), false⟩ ⟨.s4, (.mat m4_2 m4_12 m4_4 m4_6), false⟩ ⟨(.mat (Int.negSucc 37) (Int.ofNat 43) (Int.negSucc 42) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0)), .id, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_3_1 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s12, .id, false⟩ ⟨.s8, .id, false⟩ ⟨.s9, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 88) (Int.ofNat 11) (Int.ofNat 90) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 197) (Int.negSucc 2) (Int.ofNat 11) (Int.ofNat 0)), .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_3_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s7, .id, false⟩ ⟨.s6, .id, false⟩ ⟨.s12, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_4 m4_15 m4_0 m4_9), false⟩ ⟨(.mat (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 7) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_0 m4_10 m4_4 m4_0), false⟩ ⟨.s3, (.mat m4_2 m4_7 m4_12 m4_4), false⟩
private def a21_8_0_3_3 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 66) (Int.negSucc 20) (Int.negSucc 37) (Int.ofNat 25) (Int.negSucc 108) (Int.negSucc 108) (Int.negSucc 57) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_0 m4_8 m4_1), false⟩ ⟨(.mat (Int.ofNat 146) (Int.negSucc 145) (Int.negSucc 146) (Int.negSucc 144) (Int.ofNat 146) (Int.ofNat 145) (Int.negSucc 164) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_4 m4_4 m4_0 m4_4), false⟩ ⟨.s10, (.mat m4_6 m4_15 m4_6 m4_3), false⟩ ⟨.s7, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_3_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s5, .id, false⟩ ⟨.s7, .id, false⟩ ⟨.s9, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 2329) (Int.negSucc 2681) (Int.ofNat 5) (Int.negSucc 5821) (Int.negSucc 6688) (Int.negSucc 2421)), (.mat m4_3 m4_1 m4_11 m4_11), false⟩ ⟨(.mat (Int.ofNat 13) (Int.ofNat 10) (Int.ofNat 18) (Int.ofNat 38) (Int.negSucc 13) (Int.negSucc 26) (Int.ofNat 40) (Int.negSucc 9) (Int.negSucc 14)), (.mat m4_0 m4_10 m4_1 m4_0), false⟩ ⟨(.mat (Int.negSucc 13) (Int.negSucc 5) (Int.ofNat 11) (Int.negSucc 31) (Int.negSucc 11) (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 87) (Int.ofNat 0)), (.mat m4_13 m4_11 m4_4 m4_5), false⟩
private def a21_8_0_3_5 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 85) (Int.ofNat 3) (Int.negSucc 5) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_2 m4_3 m4_10 m4_2), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_14 m4_10 m4_4 m4_2), false⟩ ⟨(.mat (Int.negSucc 125) (Int.negSucc 240) (Int.negSucc 240) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0)), (.mat m4_0 m4_3 m4_12 m4_8), false⟩ ⟨(.mat (Int.ofNat 146) (Int.negSucc 144) (Int.negSucc 145) (Int.negSucc 146) (Int.ofNat 146) (Int.ofNat 145) (Int.negSucc 164) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_6 m4_8 m4_0 m4_4), false⟩ ⟨.s4, (.mat m4_0 m4_12 m4_4 m4_3), false⟩ ⟨(.mat (Int.ofNat 2107) (Int.ofNat 0) (Int.negSucc 12657) (Int.negSucc 2105) (Int.negSucc 12657) (Int.ofNat 0) (Int.negSucc 6157) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_15 m4_11 m4_12), false⟩ ⟨(.mat (Int.ofNat 19890) (Int.negSucc 2112) (Int.ofNat 671717) (Int.ofNat 19890) (Int.negSucc 2112) (Int.ofNat 0) (Int.negSucc 106721) (Int.ofNat 11374) (Int.ofNat 0)), (.mat m4_2 m4_1 m4_3 m4_0), false⟩ ⟨.id, .full, true⟩
private def a21_8_0_3_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s11, (.mat m4_2 m4_11 m4_15 m4_4), false⟩
private def a21_8_0_3_7 : T8 PairEntry := T8.mk ⟨.s10, (.mat m4_11 m4_8 m4_2 m4_1), false⟩ ⟨(.mat (Int.negSucc 59) (Int.negSucc 5) (Int.ofNat 5) (Int.negSucc 34) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 56) (Int.ofNat 0) (Int.ofNat 21)), .id, false⟩ ⟨(.mat (Int.negSucc 82) (Int.ofNat 33) (Int.ofNat 99) (Int.ofNat 13) (Int.negSucc 31) (Int.ofNat 0) (Int.negSucc 13) (Int.ofNat 23) (Int.ofNat 99)), (.mat m4_1 m4_1 m4_12 m4_9), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s11, (.mat m4_15 m4_9 m4_10 m4_10), false⟩ ⟨.s10, .id, false⟩ ⟨.s14, (.mat m4_1 m4_1 m4_5 m4_5), false⟩
private def a21_64_0_3 : T64 PairEntry := T64.mk a21_8_0_3_0 a21_8_0_3_1 a21_8_0_3_2 a21_8_0_3_3 a21_8_0_3_4 a21_8_0_3_5 a21_8_0_3_6 a21_8_0_3_7
private def a21_8_0_4_0 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0)), (.mat m4_2 m4_7 m4_0 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 14) (Int.negSucc 7) (Int.ofNat 9) (Int.negSucc 30) (Int.negSucc 13) (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 87) (Int.ofNat 0)), (.mat m4_1 m4_10 m4_4 m4_1), false⟩ ⟨(.mat (Int.negSucc 2440) (Int.ofNat 234) (Int.negSucc 467) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_0 m4_3 m4_8 m4_1), false⟩ ⟨.s6, (.mat m4_7 m4_7 m4_5 m4_15), false⟩ ⟨(.mat (Int.ofNat 662) (Int.ofNat 17) (Int.negSucc 33) (Int.negSucc 11329) (Int.ofNat 21964) (Int.negSucc 43636) (Int.ofNat 7557) (Int.negSucc 14738) (Int.ofNat 30059)), (.mat m4_10 m4_2 m4_10 m4_3), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0)), (.mat m4_8 m4_2 m4_4 m4_14), false⟩
private def a21_8_0_4_1 : T8 PairEntry := T8.mk ⟨.id, (.mat m4_1 m4_9 m4_0 m4_3), false⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_10 m4_0 m4_4 m4_3), false⟩ ⟨(.mat (Int.ofNat 162) (Int.ofNat 0) (Int.negSucc 276) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0)), (.mat m4_5 m4_7 m4_11 m4_9), false⟩ ⟨(.mat (Int.ofNat 145) (Int.negSucc 145) (Int.negSucc 144) (Int.negSucc 147) (Int.ofNat 145) (Int.ofNat 146) (Int.negSucc 164) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_15 m4_0 m4_2 m4_7), false⟩ ⟨.s11, (.mat m4_1 m4_5 m4_1 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_4_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 535) (Int.ofNat 4499) (Int.negSucc 1861) (Int.negSucc 1444) (Int.negSucc 2889) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 13004) (Int.ofNat 0)), (.mat m4_1 m4_4 m4_5 m4_2), false⟩ ⟨(.mat (Int.negSucc 705) (Int.ofNat 0) (Int.ofNat 827) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_8 m4_14 m4_3 m4_8), false⟩ ⟨.id, .full, true⟩
private def a21_8_0_4_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.s9, (.mat m4_1 m4_4 m4_9 m4_5), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_4_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 136190397) (Int.ofNat 14250241217) (Int.ofNat 0) (Int.ofNat 340475988) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 136190399) (Int.negSucc 14250241216) (Int.ofNat 14250241217)), (.mat m4_3 m4_1 m4_12 m4_10), false⟩ ⟨(.mat (Int.negSucc 158) (Int.ofNat 201) (Int.ofNat 201) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_1 m4_6 m4_1 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s9, (.mat m4_3 m4_8 m4_5 m4_3), false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_6 m4_0 m4_3 m4_6), false⟩ ⟨.id, .full, true⟩
private def a21_8_0_4_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_6 m4_1 m4_4 m4_4), false⟩ ⟨.id, (.mat m4_0 m4_0 m4_0 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 5430483671) (Int.ofNat 6585905691) (Int.ofNat 924337626) (Int.negSucc 1716039066) (Int.ofNat 80653836149) (Int.ofNat 0) (Int.ofNat 10296234402) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_12 m4_10 m4_4 m4_4), false⟩
private def a21_8_0_4_6 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 5) (Int.ofNat 87) (Int.ofNat 287) (Int.negSucc 0) (Int.negSucc 33) (Int.negSucc 286) (Int.ofNat 3) (Int.ofNat 19) (Int.negSucc 286)), (.mat m4_0 m4_15 m4_0 m4_0), false⟩ ⟨(.mat (Int.negSucc 85220603815) (Int.negSucc 44794071752) (Int.ofNat 44794036175) (Int.negSucc 42630283462) (Int.ofNat 332755643933) (Int.ofNat 332755643933) (Int.negSucc 42630283462) (Int.ofNat 332755643933) (Int.negSucc 332755643932)), (.mat m4_8 m4_0 m4_8 m4_10), false⟩ ⟨(.mat (Int.ofNat 2676) (Int.ofNat 1765) (Int.negSucc 1764) (Int.ofNat 227) (Int.ofNat 0) (Int.negSucc 2470) (Int.negSucc 1311) (Int.ofNat 0) (Int.ofNat 2471)), (.mat m4_1 m4_11 m4_0 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_4_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s4, (.mat m4_12 m4_5 m4_7 m4_8), false⟩
private def a21_64_0_4 : T64 PairEntry := T64.mk a21_8_0_4_0 a21_8_0_4_1 a21_8_0_4_2 a21_8_0_4_3 a21_8_0_4_4 a21_8_0_4_5 a21_8_0_4_6 a21_8_0_4_7
private def a21_8_0_5_0 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_14 m4_3 m4_6 m4_1), false⟩ ⟨.s14, (.mat m4_13 m4_6 m4_8 m4_8), false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_5_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 31629457) (Int.negSucc 156924305) (Int.negSucc 100235899) (Int.ofNat 127076255) (Int.ofNat 127076255) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 127076255) (Int.ofNat 0)), (.mat m4_0 m4_8 m4_0 m4_0), false⟩ ⟨(.mat (Int.ofNat 3946) (Int.ofNat 0) (Int.negSucc 44992) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_14 m4_9 m4_14), false⟩ ⟨.s6, (.mat m4_0 m4_4 m4_9 m4_12), false⟩ ⟨(.mat (Int.ofNat 50224) (Int.ofNat 0) (Int.negSucc 101930) (Int.ofNat 93907) (Int.ofNat 101931) (Int.ofNat 101931) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_6 m4_5 m4_0 m4_4), false⟩ ⟨.id, .full, true⟩
private def a21_8_0_5_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 277) (Int.ofNat 201) (Int.ofNat 804) (Int.negSucc 1374) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 275) (Int.negSucc 5024) (Int.ofNat 0)), (.mat m4_11 m4_13 m4_4 m4_9), false⟩ ⟨(.mat (Int.ofNat 2) (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_3 m4_8 m4_3 m4_1), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_5_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_9 m4_0 m4_11 m4_1), false⟩
private def a21_8_0_5_5 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 825128622897396792) (Int.ofNat 1156777509472122507) (Int.negSucc 17110660732873506872) (Int.ofNat 1100171497196529056) (Int.ofNat 1542370012629496676) (Int.ofNat 0) (Int.negSucc 1375214371495661321) (Int.negSucc 1927962515786870846) (Int.ofNat 0)), (.mat m4_2 m4_9 m4_8 m4_8), false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.ofNat 1619) (Int.ofNat 0) (Int.negSucc 3678) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_10 m4_14 m4_15 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_5_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.negSucc 25) (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 7) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_10 m4_10 m4_4 m4_4), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_64_0_5 : T64 PairEntry := T64.mk a21_8_0_5_0 a21_8_0_1_2 a21_8_0_5_2 a21_8_0_5_3 a21_8_0_5_4 a21_8_0_5_5 a21_8_0_5_6 a21_8_0_1_2
private def a21_8_0_6_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 453952619) (Int.negSucc 550538259) (Int.negSucc 77268516) (Int.ofNat 204506578) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3169851959)), (.mat m4_1 m4_4 m4_1 m4_8), false⟩ ⟨(.mat (Int.negSucc 1978) (Int.negSucc 5328) (Int.ofNat 0) (Int.ofNat 1183) (Int.ofNat 5329) (Int.ofNat 5329) (Int.negSucc 588) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_4 m4_14 m4_4 m4_4), false⟩ ⟨(.mat (Int.ofNat 17592120752) (Int.ofNat 17163334522) (Int.negSucc 343028997) (Int.ofNat 29752737096) (Int.ofNat 39419054301) (Int.ofNat 5972583985) (Int.negSucc 3702361061) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_8 m4_0 m4_0 m4_12), false⟩ ⟨(.mat (Int.ofNat 2231) (Int.ofNat 131424) (Int.ofNat 494912) (Int.ofNat 677763) (Int.ofNat 1720352) (Int.negSucc 989823) (Int.negSucc 1880) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_13 m4_4 m4_0), false⟩ ⟨(.mat (Int.ofNat 1109952) (Int.ofNat 145057) (Int.negSucc 145056) (Int.ofNat 7824828) (Int.negSucc 71064742) (Int.ofNat 0) (Int.negSucc 2425049) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_6 m4_14 m4_4 m4_2), false⟩
private def a21_8_0_6_1 : T8 PairEntry := T8.mk ⟨.s15, (.mat m4_0 m4_4 m4_13 m4_8), false⟩ ⟨.id, (.mat m4_11 m4_12 m4_6 m4_7), false⟩ ⟨.s7, (.mat m4_10 m4_11 m4_6 m4_12), false⟩ ⟨.s10, (.mat m4_3 m4_5 m4_12 m4_1), false⟩ ⟨.s7, (.mat m4_1 m4_0 m4_0 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_6_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s12, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_6_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.ofNat 752760) (Int.ofNat 862240) (Int.ofNat 598400) (Int.negSucc 918210) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 730820) (Int.ofNat 3640720) (Int.ofNat 0)), (.mat m4_0 m4_3 m4_11 m4_2), false⟩ ⟨.s9, (.mat m4_1 m4_2 m4_12 m4_12), false⟩
private def a21_8_0_6_4 : T8 PairEntry := T8.mk ⟨(.mat (Int.ofNat 169) (Int.ofNat 975) (Int.negSucc 994) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_1 m4_6 m4_3 m4_0), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_6_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.s5, (.mat m4_0 m4_0 m4_9 m4_9), false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_6_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 307062714514) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 6466076052962) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_10 m4_6 m4_1 m4_6), false⟩ ⟨.s7, (.mat m4_14 m4_6 m4_11 m4_8), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, (.mat m4_9 m4_6 m4_4 m4_11), false⟩
private def a21_64_0_6 : T64 PairEntry := T64.mk a21_8_0_6_0 a21_8_0_6_1 a21_8_0_6_2 a21_8_0_6_3 a21_8_0_6_4 a21_8_0_1_2 a21_8_0_6_6 a21_8_0_6_7
private def a21_8_0_7_0 : T8 PairEntry := T8.mk ⟨.s10, (.mat m4_5 m4_3 m4_13 m4_3), false⟩ ⟨.id, .full, false⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 1877721323) (Int.ofNat 721556640) (Int.negSucc 400864799) (Int.negSucc 29232832712) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_12 m4_14 m4_5 m4_9), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 3) (Int.ofNat 197) (Int.ofNat 3) (Int.ofNat 11) (Int.ofNat 0) (Int.negSucc 10) (Int.negSucc 43) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_10 m4_10 m4_10), false⟩ ⟨(.mat (Int.negSucc 11776) (Int.negSucc 10234) (Int.negSucc 18422) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_1 m4_3 m4_0 m4_8), false⟩ ⟨.id, .full, true⟩
private def a21_8_0_7_2 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, (.mat m4_7 m4_1 m4_12 m4_15), false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_7_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_0_7_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.negSucc 5824030787684) (Int.ofNat 12123156737600) (Int.ofNat 5824030787685) (Int.ofNat 22047484670459) (Int.negSucc 22047484670458) (Int.ofNat 0) (Int.ofNat 22047484670459) (Int.ofNat 22047484670459) (Int.ofNat 0)), (.mat m4_2 m4_8 m4_8 m4_1), false⟩ ⟨.id, (.mat m4_1 m4_8 m4_0 m4_11), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1956646) (Int.ofNat 0) (Int.negSucc 1788936) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_10 m4_0 m4_10 m4_4), false⟩
private def a21_64_0_7 : T64 PairEntry := T64.mk a21_8_0_7_0 a21_8_0_1_2 a21_8_0_7_2 a21_8_0_7_3 a21_8_0_1_2 a21_8_0_1_2 a21_8_0_1_2 a21_8_0_7_7
private def a21_512_0 : T512 PairEntry := T512.mk a21_64_0_0 a21_64_0_1 a21_64_0_2 a21_64_0_3 a21_64_0_4 a21_64_0_5 a21_64_0_6 a21_64_0_7
private def a21_8_1_0_0 : T8 PairEntry := T8.mk ⟨(.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_6 m4_6 m4_5 m4_2), false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_1_0_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, false⟩ ⟨.s3, (.mat m4_8 m4_6 m4_10 m4_2), false⟩ ⟨.id, .full, true⟩
private def a21_8_1_0_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩
private def a21_8_1_0_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_64_1_0 : T64 PairEntry := T64.mk a21_8_1_0_0 a21_8_0_1_2 a21_8_0_1_2 a21_8_1_0_3 a21_8_1_0_4 a21_8_0_1_2 a21_8_0_1_2 a21_8_1_0_7
private def a21_8_1_1_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.zero, .zero, false⟩
private def a21_8_1_1_1 : T8 PairEntry := T8.mk ⟨.id, .full, true⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_1_1_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.s15, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_1_1_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩
private def a21_8_1_1_7 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_64_1_1 : T64 PairEntry := T64.mk a21_8_1_1_0 a21_8_1_1_1 a21_8_0_1_2 a21_8_0_1_2 a21_8_1_1_4 a21_8_0_1_2 a21_8_1_1_6 a21_8_1_1_7
private def a21_8_1_2_0 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_1_2_5 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩
private def a21_8_1_2_7 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_64_1_2 : T64 PairEntry := T64.mk a21_8_1_2_0 a21_8_0_1_2 a21_8_1_0_4 a21_8_1_1_6 a21_8_1_1_7 a21_8_1_2_5 a21_8_1_1_7 a21_8_1_2_7
private def a21_8_1_3_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩
private def a21_8_1_3_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_64_1_3 : T64 PairEntry := T64.mk a21_8_0_1_2 a21_8_0_1_2 a21_8_0_1_2 a21_8_0_1_2 a21_8_1_3_4 a21_8_1_1_7 a21_8_1_3_6 a21_8_1_1_6
private def a21_8_1_4_0 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩
private def a21_8_1_4_4 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩
private def a21_8_1_4_6 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .full, true⟩
private def a21_64_1_4 : T64 PairEntry := T64.mk a21_8_1_4_0 a21_8_1_2_5 a21_8_1_4_0 a21_8_1_0_7 a21_8_1_4_4 a21_8_1_4_0 a21_8_1_4_6 a21_8_0_1_2
private def a21_8_1_5_1 : T8 PairEntry := T8.mk ⟨.id, .id, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .full, true⟩ ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩
private def a21_8_1_5_3 : T8 PairEntry := T8.mk ⟨.zero, .zero, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩ ⟨.id, .id, false⟩
private def a21_64_1_5 : T64 PairEntry := T64.mk a21_8_1_1_6 a21_8_1_5_1 a21_8_1_1_7 a21_8_1_5_3 a21_d8 a21_d8 a21_d8 a21_d8
private def a21_512_1 : T512 PairEntry := T512.mk a21_64_1_0 a21_64_1_1 a21_64_1_2 a21_64_1_3 a21_64_1_4 a21_64_1_5 a21_d64 a21_d64
private def atlas21EntryTbl : T1024 PairEntry := T1024.mk a21_512_0 a21_512_1
def atlas21EntryNat (k : Nat) : PairEntry :=
  match k with
  | 0 => ⟨.id, .id, false⟩
  | 1 => ⟨.s2, .id, false⟩
  | 2 => ⟨.s1, .id, false⟩
  | _ => getT1024 atlas21EntryTbl ⟨.id, .id, false⟩ k
def atlas21MatOp (l : SignedLetter) : Mat3Op := (atlas21EntryNat (encLetter l)).matOp.toMat3Op
def atlas21Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K atlas21MatOp
def atlas21NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_12 (fun l => (atlas21EntryNat (encLetter l)).nfaOp)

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
theorem theorem_Atlas21_Mneg1_order4 :
    let M := mat3OpInt (atlas21MatOp (.neg 1))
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

theorem atlas21EntryNat_invKill_sound : ∀ k : Nat, (atlas21EntryNat k).invKill = true →
    (atlas21EntryNat (invNat k)).matOp.toMat3Op = .zero ∧ (atlas21EntryNat (invNat k)).nfaOp = .zero := by
  have hlo : checkInvKillPow2 atlas21EntryNat 10 0 = true := Eq.refl true
  intro k hk
  by_cases hlt : k < 1024
  · have hc := checkInvKillPow2_sound atlas21EntryNat 10 0 hlo k (Nat.zero_le k) (by omega)
    unfold checkInvKillEntry at hc
    rw [hk] at hc; simp only [ite_true, Bool.and_eq_true] at hc
    exact ⟨FastMat3Op.toMat3Op_eq_zero hc.1, Nfa4Op.eq_zero_of_isZeroOp hc.2⟩
  · have hge : 1024 ≤ k := by omega
    have heq : atlas21EntryNat k = getT1024 atlas21EntryTbl ⟨.id, .id, false⟩ k := by
      cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
    rw [heq, getT1024_ge atlas21EntryTbl ⟨.id, .id, false⟩ hge] at hk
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

def atlas21Chunk_0 : List Nat := [
  852402638160516933074971102996072214204361240582810421746738374213727209079689791392270415879350866601252191181996763421256591725930115903800728305759897731538798400466845340818899386451341500559111633690028214231968014802320981143783872898240405291706537058080398331056405843868760815030715873893087022103354700245733003443975173703738321317650169095068452022424428097098867854925910865707326292899217973738055924494302495599653389965848106564970933236122211239036437553360257716167984812099678591842800308277056864187652074496059696850633958187183265961036899921012628019347867274846405205971682993216734586253489629593644979785265985404018918304405779799873473341037673132855010,
  89567180745053834042185060460017037200059845513255413065505860488772484998388015745025426103199816232307460821450759192230166348529604449640627314376288109858535025711064226393370670666116710254862648389273498591975717545030010764297179458112274262336922331920736053791732335532340557200020504331500857593270727972239450437620837473790314590034371546435730865207779119262014358120374643970705027,
  13117540585251107391467808279127205441383231930110308986123834646118949105345221607812998335735120640414330264307347159117900831646783393401690744950322,
  13117540585251107544785351839961389235372608998259186511327913407062524864464118578972341289539839149251051169980483006556227931007369658265883284975154,
  4491521501416914774627373101120661494345218653949836661236127777264082444076209791722601073177668879906,
  8975385487222089332318015948604453481233987491623995355818577992361300360028553571427182240565685140002,
  3543185717427385447494170677909437689881325162002072673702636081622550040,
  80877225022488809235426058181294623204917030885293937755712742585364141672079000730353116338792244286751897561718789506480205571694546675300690514107689807218419426865585419284701832758475105737321171802333475866183,
  36876385093049302242404051924431892363309359621985255514269063343718752447346527989725302978360454038953533314187992190167761096634790607289290264779975219,
  12216661670479092238406195587488350129560334693501423116716336093863162819246953669972253452771509961927425536888834543372449311222209043983919,
  194713599930177287480183133199914443949999963876638677632425540309271492814382618,
  85749025347862288369780488103005707,
  77988284236073357891079
]
def atlas21Chunk_1 : List Nat := [
  775255683184256607159996840888263445053199794149632381728896120160904692129124479281263498596082050972883908963919351136843571772196915757195464089600043490953611035790204678795725509600144051145536317280883135237643741495340674322309380748484186635056664325093514281485482428132637155641274033671913477613411214629862118676078511001595253508321701788252950811897269974996441173903723088830998943102911629228452442925392911642488501450673470232427208459743569732895060091263227741064764070229634426308750688932752976383554881606574409666206495502609810596579060462025701720893709298516947528551156587488444804048288061370910802320451692051247031222600681363420072644318,
  18283183759755352241879296771227528208526888101406424516122642464903520395060949428323933519497584673132317575548947886193308937967064034460916613592449416092370449240096786435399879177598077504,
  2204529557234022525327054132177185558042680649495097340892663662120556833223959569856723207750661223553111748055504529461850126526986095451788918141875655833551512213533521535604262652184001567972446259698889041385454129450591104363538925314431305398854825564608702973676817658331659722342250317407763749714409343024545525423060187051951806659295232913368419959,
  51909865268638383998713570286012073508175739188566054441691011745713399455259752137647894019361871746968132066415236571032131424460638073262154633857966894787134549845271137334109169306465228891456817003683504856603003785339961113238797883261902364070987350093907236878166061614384419454312490653699523054564415306465804303980,
  29379942556120124611474538369988347508192415274589791408865844452796427328364987331233848039111063197410974219549690359802701240588891930589097341086907728115599736885548258996944668251436167023539375922319341798510928719545561461263892450792146324175444,
  59258066140766028461488976816286634937590460147348116719725182543841596431489185165201237554299189797708562370025710394615915017171009503663673597286597585249108608683553099609446536101332342091134397383526435385927,
  776457758492217460407274107486240076924470289141935187296937440348003241691252328840135775760286120825507790992320983027280090725489204555676752079319504396314352597354142601327537127666068002236211202217215810918503406085606987,
  8163065670421471115512875845892373881296293081348045906448325497030389414529862563100900894,
  13754738569486438942802490414324683718569560585565832024300353507468764852274643355135149011007184328058562992900601700232159120905726811686785287158474212916,
  8559594826090001463843548058355082188176946108977085148965427354242010106620673681687054525662752,
  7971743698240353846000313568716231472242385206776084462269816276746068226564806067000861,
  6073591108378596724444680
]
def atlas21Chunk_2 : List Nat := [
  225864108549746490775849945663557187582477146218406444946619585358727722222006685510781527755829487321418276601627612640252124216793057090824167185083476168445663315586220167426321227807869848746482377075073024944913913995354038862256540061389402636223087420642227259919042732396660332846570127939032401388797880391918566410657692952943030389277274839548248516447005154588717012580245692753599304158220698360698342535138859192595177898982876673937597728008052929902266125045865963431122001810560814966727063373482,
  12161626511201855658237444111098167848498087541557021000402033311700146300259790798897127141974348535684194566239917549180678820445915128405887796991664818536029342360521328411019052132025562954124953912267151147069138730081062476,
  91716793082935125721720039384379469469415441379918138166261926738011096985545388769454458792635045783888055081781827161043936096813198934094376610847122761493066859102271345041476669752262216978371456969641000969969502628826715466475609897220598788864712762032039818589816405556165306888470665971778792957476611136629790477592272173371383954623763137578244970645300991267620071070268536619538583172,
  2404594025389549155064212744920097012989669712599837266831852360907420153490290282557440075727029409947870695099562902324085660834667863172061440811848415949829043817964027527416159087746076424778849377481240419042814413413761741528575119065129868730134787943908755825366490768700831646731864915275119880286487883008527375831712724104175161306789748236575105608537292097030780,
  10347914940354549534006827792884149290862069816462353096391700473758258045643525442914650731396677720192035667289864932904,
  1426099436159414109650991559323641722787240085896844415278624292634788478069448349856259498533279526726431266781250863824436457651343843755621708321842314509890289513358983315268734014351904299005496782254620133352939239157527784217223295291264574608577965519042135,
  110084374242599370226183467611698413742902713906056778115814550283276895210106017113302495667017368098561170434880901453691514388681335194966316639358288167471308475285305530507683595002385920336164164519365433797815743754829052317461781446650776652889684,
  17027541193125607370671030394956461255998123691266780105782200077753409204347868539956549578496166994152237006313159388055718749195195017099886016503421092529809532070694542139120569917,
  15123494628289086771786365394347214361267198276308445963392302942905685954148051131353530840051259565408785735241407205670307786707831099172975464541828377126899919359544,
  369398489724259090273745665278186714841202236368214368116595150123205362562052973861417002351917349202853239267947641446642172948676834824583927930072161314679349,
  338494231575818167852905642813981996886342044644744953747696305339095399318629949898533630118079765357120094335314545936681513,
  5585396185617305072075537221926774879817230,
  3739845711970838788060481033,
  3228052995
]
def atlas21Chunk_3 : List Nat := [
  205422210046659975683587568404215915127203649006702512403189380491974336311620104889499569031458565697374321281702225533310524239635066888535372695590445954117661418046027545120815582602399307458183445373900235558643465988419883490002157542575698822677702465300378444152595632111069478132782202236769330635822441986359671387235241388113209600871459372242897776826630683847844514144103955530206986897115995191426808888286966750929081806037165245253991012588569779862255851837904857568201347184839362214,
  25483038037475810587012844430576510591025394636641301075275254773694475355906735057786004960149629819861476059605740928594447937826924614018884868488077589884672862497203942944319444312904531429178463016837519721411935084108771074510414,
  105742263078892421030269324773637331435078836326330203002658952378940769787991370957096405164258720701437504926086975592338609402555288095905690159056966609416080731542130356423635806660798690659961178331259535454511194939821184325923888342257353546658045545477047430167041763787627752573273962929604376376847977208675965176287795958177563118301185426940144832839065699113400328200535449786062481812068767468089870986,
  13754738236720265219841325672742970600378230348088178358700174763495603596949912209556541021463482309104337550002560268535409285476144160152649057160338095668,
  314826849755607607027437672592188679485019162039702540890336490882926889840308436634828168509723308482308536274071997662825517302614795187887752852310226766948873200187190654156703906988655467673632911591029931794780711907739716387448112857777651720070820277534467868751927738411550974871360799598847440039526,
  126918642385480896404597981860078496508234790846130048730762901381564261690292352478640172835983016091097357623873939591809685988986398153508625681917381731068223643573637979355083887128190144416959895544421342638210781071371556509795740138007652653733291478114849339215450,
  25483038808005393003397087656598751234877210481634751679267724711019064224658965834647079272642963536265730931263198463595338053731925836233864803588525194668020145308161077785289599281617956537861294203660454935747952172458826446933582,
  6883236672624683997807131110282499947112571111212804506151299908450367359237175776499033369883929489692996855804700001844948013369847413316762902009888114228,
  15123494628289086771786365394347214361267198276308445963392302942904374534867757196555939598778370131235685681002131991088377826932582585368260876090230315016209955830328,
  6752329559476422757928714915792588188984700833365311027881520507414,
  265030418623749622873354444229365225788006026726083909194000060997502881987252356261847529840709170572710565178553412135,
  24128396064466913709617207656629343379420709276473611161439764,
  3739812613850689963215029769,
  6065316580557456194682376
]
def atlas21Chunk_4 : List Nat := [
  6387371437861135685336797004995139568252269465464082060515758131115078887618064948909320462316316823945767843794355745685788631947010251410858591670223160692929619981074181209254879551698350567049004788113209652299304044477271837981585747976973016283992930073573281602912111271577412425941340405169200130624107314114955973903482770236459983946323014499114866845291905314089012233147413318555637425725079397894018514479030882750824315357033133039519386978646015488026325280092065439,
  30807102645726216004646001830884172132434454063271674122277002029240223583778990003247920563002318451942547810269414506969212336913389584339121774220005560318386318455487632400655767073325815987796487466123706716362757980939560463560194348489884028664719968854,
  105742263078892421030269324773637331435078836326330203002658952378940769787991370957096405164258720701437504926086975592338609402555288095905690159056965675833299695313590545424118649867430017127879228220459735750556992648754643303284696482409132975615186031901912977347577932808891464526608659938401454962974044174712451445594883418063638316778952636608666673917972894233220714484651178491686215846898667661614386826,
  15858133503352857543487605243405556264600524321536310788250443646397022171897375255830531430183115005255067226755096121647070191860263776508776052417168910563731062245078089274,
  29379942556120124611474538369988347508192415274589791408865844452796427328364987331616619443309141124403295773960109772606649179597385095314053092266913327272525992335657704007267217619377833516447271775255967974227692598600272309316184343903551197548116,
  25483038037475810653200671888065386324327412327807981621526149882270765345809188871766060434536421399537775238049453117489309384102117938683644108190255975450050718454718624416548108364548541759569337966536799202826923402061194381162062,
  27362203743420657535386554775844001003934428396099742039983661738169672247326316141922504743712990251174364262593576408528062004522309522104636569235230054873934312361448268615612688229755984022581372324368453712428944561281500877596538047357521,
  8559594619009103177179396430220635341993737260995804401569876904209095550946298301855792084565536,
  15123494628289086771786365394347214361267198276308445963392302942904374534867757196555939598778370131235685681002131991088377826932582585368260876090230314809501757226552,
  110885222324309060368479457739450895731190258510357315549559808218794592656266805586011046414447285343137652316133843347326295044612289319882386881376904810739695533884390260282,
  42631185764313686607538864403893988307883318237694086860991914880685539335270304694525521001384114288280576787828504127225231652687404,
  209072135946634833302344201296111091690818726012836124709988601195862696805718058311091741,
  6084226816020591398620680
]
def atlas21Chunk_5 : List Nat := [
  121912529049449693266854411587222091801325877912336027945595351575092868461158429594577033805801645630333413699327119388423354812005367738585961892842431744612010219640162788553271639862010956582649176358441367058942558804216412818014852189049593901195304015635014978860738336481055690599792061280043241469026730519144467133953577008435324700620568307715550449606284108905641264809421476137532479069355053100531663651353928760305913488,
  186830407143964794984029228375275038659081975685356979900892580763519756515820969652131265504872644936261464260296719620366888753354955891828945579211720936923561570924949992915865158545704957050924487969224692327608283439300390311107162252995320771206522696157070138690493992678050669914779610826430690702734200521863801033799004719357271234702990346919198668388589152780888585472955597856092763380646715747519477826180573840356770303655974911988720731782580166385325662171045419299114658,
  19171307043099064017802051943536770692699766781906463287049683749975680878045411964209571185851763649974665127734065223201186745008955464730350410588216135644983223706041269138219277302197703153815106,
  13754738236720265154358818018580252141423275226058002977419894264880525053146273389584166127686839356614520853062259374912389772938518235164250134689230097972,
  45024630958150055599626947570445890995174757081374655639264080358689401108898242202984182104183158625847923437764536968563514692307550453377548007129869656384916269898621710031377913157576658368903781414748579016279722571365213928333569514319177707763968417581098816558543548306211769112504571340192776994406,
  28018896633262753061525832572023656184983522596926083182649309018405679968547992796293726036247930580963659305989380088397268335192191710971183292103740201069195959629905958080302388898918408361431194012325553908905089730598371547594158568466562642,
  125982145916951331708318170544565178206999129122411592362254185112056419418071282822142462648971272694198263685068593291679239553375924754084880832545833495130366298076932642620867672963553052740315326993292593248353043667270946554075597385716353175323533165595223,
  50193534411803312193785804373658044663805160034095359193758221917885947957861467844202962616174624164730510891420327363163980355205839767444869069066272274659475250145212676604385037255746522688,
  497055737244730952163074944819222873326721065173592081345378029652034620982110725031746533406737520796585493825583783295726790375806557818269270877041149045063528156680344279310560752410390609984400690003524,
  527041166541856310414922890976667746811414140431594189986253377732138931290417575398194260273789522391884796199559819506435835699798267649657559740968236675143444789706952748465928764,
  11377652972183861510370979701883848455546933528245149867835995224956600029446419649511615422397022427111424399036280230930220186614316,
  7784905955312845598229678087607402243196995571162069716306434605384265054683996505628,
  147737374737192611288100866977620656460456488723984
]
def atlas21Chunk_6 : List Nat := [
  121912529049449693293241654574624155913121269438009784592683308245414488753117922074891744416518997911158420400422210129909647631611288097675871464400108159317347466532074737672439375641774951785145020767782395573435848969553720917995381343593087587724774425012428892957015926734550530252336718845555521211002996551551296425144765001218197030714336933362584378938125441017595006587068744736825238581671974087898589507658631015640862352,
  29379942556120124617833652476052048234131310224807670288222268763435224448596885084546052763831159766818936417641116531417117237119174119414536414098842155202738533020600811601569586493848169880012902070127814011502232070154566947190719152602065000924756,
  87467949946341634996140531855778185441836995671947915794817967790716518762296020349202821669058147728230252959496771651913503017345753478928045477942039694805603700260653902727036743595327000178498767910345952158878832118748362668652771757372730017406821660601483656324295417025996287739307223257845373326994762831297329849864485067947595426742654596851016083080570075863303112722648412458626,
  258537840606755566002919111459266894662812894373126225153010120087906708579516687248468362329092626400622758998150427830600732756970900800123816201665900413568174760041889530771753890951937745066542078035524168935795361335129974187666730350685019045009884409473908598541336868278830166414130950003957293826505367448518690858058399394019888472903120332141811994232,
  41932455225056089087973299967540326523757313453941285274237469172747247953804435397483578048817029805712330562774592049944693867403595199228774762833369575799364847967980159475820058172174411238081549680557641215882937024685828038752625417449927796483662293689103308772854620038859846970715505712739,
  26720902093184235683542773012948916865018341263375797469839967064032341412134871762856778543929327729767427448580026434826165353381891497333484716586297822162657147036926707073510545405814756918263357858521055090632650219575043603253870726736,
  8975385487222089332318015948604453481233987491623995355818577992361300360028553571427182136112067919394,
  221925172045016780820636112312993212741905757479747944716081812800533626183972564801403588419222191591970,
  80280455042586941001248919495040218060526200349007143362096675882647424784968917740314910807692846510852657068847012576727538557873560202938036795084752687530250685874109331382177950602815717668375752455748,
  14084851954401551615603343175747103065783144644927937084164191220780785101743066760478885241202444730392475764389340942177850275461698050040165826130364396666421,
  2930854532130723518975724124396138865444989699600,
  6439523374147247317127953051645545701774616355495582248209940,
  22305510482269713461609056643877954471857678,
  6073591108329118697012744
]
def atlas21Chunk_7 : List Nat := [
  140555576422117480354153582266755341385933502647289636699049924376480130811041447774354612192428386142835062759255860814912393672119561035418636822786250383138725144959407805203965025876249256293196070965063971823634546421270057006737887332342324455969663734189253130946033638642321175225791582884630837397999818230670246727299594139703521690735066543382679213527828576285738039639299358225708370678323165068826196202623858456059166147078791788341759638,
  29379942556120124446137243778250213488722636066160641876865636553350266377898051811880451569743840806652380532275418691189612894090938524575277107225981848296429034865874963542431996002850150706809576383151106993966646784772686132297166352158035704121940,
  19171307043099064059297207632589919874955098687531811662347515794526112006609091602836829468909420169736890774947858261191119977359708785873996232234542875123703426466991587340432482282373225029582402,
  59847999969457274694981333893918511077067897635940510991064786880895628619359135972162464003743479151620197401315555062234107967874696337632188714127928915749313005824316742990946046645521071864505797978700474741560603058251743979780131326675589668668219856668148384615526365081533913158458274779533232442720876138097124893836759731660514147954,
  11650716467360584567090377419128612177854450669531149130733561320616442515486816608686211920523753796109446577215650753720981971148650029,
  29379942556120124446137243778250213488722636066160641876865636553347718724457559731299871972772338897027606874015559106373960117084043999612708734498757934387459447778746735444209999168139437252822743101331119313444215726473852511446820397685935883259476,
  100121155121632337091963079375723307139765942478824216864434569856438858210159329513021717359101813768784144631021339422139336945926906118497285996882333293474933966331599869046421278991272811713729005666060174239460134049036944057503032806992,
  20102572454024644077562178674185434104976178746844251389637361998988298505051366917457069842534032314000516378155168008066536127183251488120569798235536552231244470367522378713641161009407501012989246443076,
  20102572940362951895978229140396563999436378218663278583983529004070589988653967676970676521788176350426863213644480162154969848333124002181627451695332237907349310271584483415573615620842760540111431934532,
  36012094817430959221097706957453019886044296505844976088153382171600344186861845486107770795343807712980408916429164628888755950722691755144842586361394,
  4938480117213815454253701428334886678353936314742879930131280855302330573648487566961697791168633338148714115499558,
  243200579859972,
  5585396185617305072075537221817923224485390,
  6084226815964516301422088
]
def atlas21Chunk_8 : List Nat := [
  110878799250212699274235687493841538467441153098125883219784085752990693945633620638820621287881877858578684110353966170495699365907392839350008511621274275942522779285281821508731036499047912555606677733359967524293462302915912239495132467687755315192472125711466489505782867759823885425021340141639523328859367978086339790746117475250275765922174274994723910894906277157521263122066089188435810983358794856789452064296588,
  29379942556120124617833652476052048239582325604056085860234524255493085694323659531929707672174626675069872953504781227526330852664773858418521776723963267001869517439290179802478100609264199677959332526472620139371955039641491826886795971207400213462612,
  87467949946341634996140531855778185441836995671947915794817967790716518762296020349202821669058147728230252959496771651913503017345753478928045477942039694805603700260653902727036743595327000178498767910345952158878832118748362668652771757372730017406821660601483656324295417025996287739307223257845373326992842928229873024912089736620348973461231267497014062817793779189427212233905146957442,
  49505105274809250155295642789672502005787548567887220484257770521963543710372711140773306474472313699209070218920231585687989423750598752984185586494900289363648806811174829890297395151351613620480321843329085508800365235140337439388501139730626645298401592878253749340958241179780983574517873406286717932487865167515242,
  10850575519003437213854950395323520080120534583887531488645647373330577998000203024637775147453276876093666281662588641387489834,
  69959576345706520050747936692058968970898832804070780730306378727199401854291767846768540116961623049054702877707735209211994166621761429001080528066244062379779595338315099038174223361127849638108225217047009580865459806841136337653326,
  1392675230624427841456046444651993869909414146383637124295531535776160623114695654156503416536405787818780533966065296703551228175140472417599324533049135263564735852889632143817123060890533288139210056959204289542328765032226732452683879099605295352654552120918,
  687268197309170478766209774886272701488210381786078781293675086388435957432783626693170717770294791743896513133265164263520053092325054102832428656353766411694917036295598246561916345007824835710529,
  86841259115705575048034421128713411401440338511439847501961466643651369183172516116306687301698986337510560057918005899520676720620065352881894267771129602132424359817535308796158699367621464276103259886555291071390040357450,
  12216661670479092167012014639356869859919255354672280521117445797515534989827467863996739906416162652145243447116944650190002816555702630967855,
  6752329722834447672325988112849684152252428126985787207180700220950,
  177090987499629852645906006000508972601892277340665421099922850738710,
  3721691733845070381108430345,
  6054683175420353444854280
]
def atlas21Chunk_9 : List Nat := [
  110878799250212699274235687493841538467441153098125883219784085752990693945633620638820621287881877858578684110353966170495699365907392839350008511621274275942522779285281821508731036499047912555606677733359967524293462302915912239495132467687755315192472125711466489505782867759823885425021340141639523328859367978086342004243652792798565412087955923630977183994863254243171103723457892317957806538952119657347078498029196,
  28691350152461059464136288121866592343256644682218795540620890235100530072719360162942868885288080502674289174070157809241654201209987552942824051774682814646593414886492366669856795853232860229190410127358491022883647332605265041634117672808533953107,
  87467949946341634806821348105485387890683442884038489321783066883566879881238296626001392678906070539362754708448007023662271824735941845352175111695593857283725611045961158587276045572379599858264305067649900968726286665068369887008964314562767834313400714766343802530988608918301325390645023761231306243428445285390088317989099095498354091830440963316143423054471796154310896601928363252354,
  49505105274809250155295642789672502005787548567887220484257770521963543710372711140773306474472313699209070218920231585687989423750598752984185586494900289363648806811174829890297395151351613620480321843329085508800365235140337439388503059633694102123353988209580995794239664509134985594780649702960593832976608433016426,
  1273283526924686438631968261965073021911043053425631404121392128668566641447274362840878444842226900667652063244436819495286181439757330923713438561132833222200411470197069041379721223152417287808665702349926824306735507069500004747084663555147782878404179884318380050986416731,
  1104397412865400252203446301480186717967060678323470462280739390917092200428898491859004732421600543264664977993434763748550696826689526446497873064395174263867617737812598864375232217020374370932391493188706263283790928084899454553849497471205249091659999829,
  123029439372022784871404463422426931842772587033605070666263852648492597087960237130998498680636008490427991879949798136405507376343676517661016438033040522588248337965754533809441086878469778066714186516887298094094769206319283744214450571988626147776887856726,
  195788868469417128689646041865257125066451065581329224719416643028748600422597483544491890142192309483344887354866635193348483677891514888038639701166203354088394143035653184783292998079693745440606727978564,
  7971743698240353890861753775012339783826598209325041995914538301722235559435839114680861,
  56666565611433118587517867103476449163899495480630022309549900189463387408707278443564093025737786396417478028312580293571966246739005335542993634662427620500110424673848,
  4491521501416914774612179306436598088433980878783477173902866393566301279541664886934122992733464307234,
  36976659377041607059832515131450246099224890420334298365300608126483844002127099439958614797834920698708763449757222,
  3466095527489735174
]
def atlas21Chunk_10 : List Nat := [
  110878799250212699274235687493841538446869225879718018943716113649692932770556510217731324170489640811100271458073812145730378353265485291263641069599642068458113014032346416272447982593598637127020102314220271703957995641352427735905968205400392969499784544507227922583311671346155462972398453389865172731336312200757034975272315785025221539324641725984891552641465040458411068901668127781429280485092455146456351516921484,
  11771883327791785150349264664460754655308326830277409511078667678768779562124308988260696577189083424396733668563594758733119500507785912793914207951650803201739158613132850596981151679876960422054018852876286867522886467585255446561450722633888982422698710486650974124075773512686245945291786379067174201295397306129288536043875130712281145198881200253843712817660511799581740384070087550462873180591394271965488928188326269875163004924900498256722167477147671582750679149318434445378221024256739787986581469186532355842273288654512,
  108280077392785839134995788568204627389520728398162127874722767236028004096893181307906688815559115987933098625482114040051913010262374992667476689369614418483935295213501971445953572242869063710795776666418394365805940134856519048565449468691120880319809446518355090445882498410676425089010284859002512524475342258350176885667875364724920773108536286344041407648587581551274487261176601700380916915686547222267186379403,
  15123494628289086856894689954128506720108514552751070038207321750041138080538084259589644881022087553686589841098812502285259652837936850265523139620042576155821899517496,
  32303588463845012442554329250764057714884996013981187562634384992303019806967878077208157318177730882591851769757774928485784038930447190559351549276584068987590935951649647031767561988572405090874960559079704392943390500233358402966596543411873304596517470427156056,
  40949663305718836999973925749551100120856751419864536400622528489010984329887143942855056688297880669640947815209562548774115104886323436746850354329462476366567234343730624488105525558764073474689013359919571499885680688171500085748966297905260678602615751134270628025245558370635780295292144226,
  8975385487222089332318015948604453481233987491623995355818576614898363438893604666180987765188498296354,
  19171307332964054259081083660919168014752352853885502321185704932483773391536025269599884633003556433148333388567706165676867575304616145917652400908948849261578003683426116750394710169819854124617282,
  57869205215591825070841781312501653420936012566967376066054352963832716598029348125257621601133752489223470806813387136526335206959720607542037877124647076194458701993242772496521448546041476533333171673095598662,
  15123494628289086860168080562024647008569985719500755513307700196885946899297626082750369352375392958070805163131205189411923487173146106387370927411684329061206049438264,
  38772837582940780164370939386474380524853608526216632040427008709245575414004343349296430135926372495426309427378664389160,
  9868540856182319359587804421638269794191135498693119736751877409896431256558030415004837247016333128978527628048934,
  3473985631531085318
]
def atlas21Chunk_11 : List Nat := [
  113539890432217804032242308917662214302761366509214069643612347147513989788627652073816427780130548058388208690404071834332640107726089412892201815585076571080843191258760903545908294489617419040435158050098798292635529119722929613678578463429206890235938146370477023404779226035862872935637888759414890286537567637063997922421970412540551927518628824237315402930867028334775254884195957460936605063597721141326859268689461901,
  1104397412865400252203446301480186717967060678323470462280739390917092200428898491859004732421600543264664977993434763748550696826689526446497873064395174263867617737812598864375232216681139714276627206103054503183044226963856891630855076472061077479117924949,
  20102572940362951895978229140396563999436378218663278583983529006699395422621465838747860923807044806221578267753069852422564142302976488736737294828697475305502441321966658514708872080390779908005946211908,
  2643879090996507463983417988971060941808107161973253170166996843826626161400856836385485917882202813172808115274088993120458318435186313048628917552519330768363653117211257736882213545933463704765891099850722932045369223528839781427516207581193953328307702756091696301276116739473923084087819995913873912440010533110328752886572488308574230402564429387181126210202602347316819582798891648,
  32303588463845012442554329250764057714884996013981187562634384992303019806967878077208157318177730882591851769757774928485784038930447190559351549276586502753937876071698349384195237984846765751420421897201098188593846978535193130768986780927227314890262234309594712,
  26720902093184235683542773012948916865018341263375797469839967064032341412134871763206883263873479449469683253446519095274788177991818061231290896345777164942886781890720467540202268841024217394070533980804222922840349835329451849614700318288,
  26720902497197066215568460792583428239149131737637944947018624134691658388517486218717284802506353744713800379811906254040422900314354710627578443067544475151415560577740522875720051878968185340114161383583390045188976183377719578077907914320,
  723132638719135392836550350753814053651383415928050118775048703279349246706117250807709783092407622212085678234995326984003270720587302516844824030361608039880499800065665134533808685528177770074653627553224387502766664,
  15858133503352857509163616942551321154351089635872699660901595391718039727266603950585957070669305602292794725409951769288870446766908218685622145243137080539078448657811377722,
  13117540585251107377271593228777747630320325737247581408984316768845465208313166789589243437168879789195111211831395690002055570813657540576973600864818,
  38772837582940780164370939386688269325678859134393503500197716511019824132365880748810137283129108975711925555274402491944,
  8559594619009103129009791795845315719411744062034370090095651709138212082420140120587740114860576,
  3483002737137338886
]
def atlas21Chunk_12 : List Nat := [
  105742263078892420412311451522383635466412115360558140340635091906480972708726150544949286135413685693118779867007094813135594046814674124371882649777390283942151133444192520453283014278203611984432843290592555825057364800319899315045331285859660846129124523197436329537472672503553751693528600115727226193244693498335930429934680688862435038461263291980462171635501032928553912934613227034072517587064881081057545866,
  24302518880344210293961212051453958820655262306030255910421514398833051057633580085531292376076146506822371709870773000219622033296049238667714359792651284677087371443327965776377664563469455350590063695841279980726118630912167500,
  19171307043099064059297207632589919874955098687531811662347515794526112003933137416911434229169820771113160000691977349792103284853949888158127492197157360220737893053467120859938806737083186179751490,
  54431438883927762340118837431799430375638528526852051974005723314708692323037335856645280731521305962469521001653952282353300659337670674751451507587948376007848542892633479197204127643855343668779903724555684909985925109241639754903270085189322803605016122491787626664792973695337661892969872586179807244687070253322017947462304366,
  54431438883927762457932454718826718123012992374292401664524781541706242349048606283737638234067966518540075629216091541441240710646771730441723294285757120394038273445526131922758578074171004260621796449239409049572944998601553492618093132023286512202576779787388723920069023531161488586251034866175332886636225309259196001047699054,
  28018896633262753061525832572023656184983522596926083182649309018405679968547992796293726036247930580963659305989380088397268335192191710971183292103740201069195959629905958080302388898918408361431194012325553908905089730598371547594397162502371922,
  28691350152461059197103176246144578353643857641413740515842059339294090992642651368017125773932949629941891765083265488352030895353668382451092521564641313869731887317289992602761063509239595348301273304199335468643516292288041360171084896862115633747,
  8358979120126077283469974946793591120498243245877321209589556432234461828035865599458094467615,
  452069559509919556297131698392352403358673714295575411002007994877235088080952414231202540947140297063547672065018362714660534380351744237731755562928036893084507170606543040149118271447505876544,
  6260267284801269850329054961804187608247828989115606903768912893421053880621974159391625164158309818854941006443525941343841174823602951225869872,
  11377652972183861510370979702105583210652294651301491128600192794140337105668187518111433664036285708404758155545716136176081000480300,
  7250258832845674293715860798893537699463415885498622777914070951869026063897,
  21944648382911431062545677974985067866710514205200
]
def atlas21Chunk_13 : List Nat := [
  96172028023731782492858705958754460907431132592168053791818516140732437117170754163617177503840180311207565461020369936665733068142943524706359645834904611933818641529169198772214055363721021168603372430734733747860023450237984090703386897547502953851479284688103640094544811270671579295809047146983546860292457503864939361426034492403914057477173073616578840010288259668858348689397785565011560938606214,
  29379942556120124611474538369988347508192415274589791408865844452796427328364987331233848039111063197410974219549690359802701240588891930589097341086907728115599736885548258996944668251436167023539375922319341798510928719545561461263892450603030311616084,
  116264847802591031354180960249542385018464345396051201431926067586348033372284874698478919500712118654840899544417909099685006218775823668165900987765429705831954534008116614914134863621813591455783402895970191171911187950697644740564711786278653004391914422554214254389321777288708681401393027694327589569801515925001811270161459533039095771322288196051754505116291027946072439040810630849773697517394501525303690772771701276302,
  15123494628289086771786365394347214361267198276308445963392302942905685954148051131032990450603742386536698064843390761046993098996598365873838755172169565298843268943416,
  5693679927209150128263950102158730813469291196375349412636672144272828408873090484848333610218789089453585009426073535516222903289388,
  35518171134888244962179581478519448910956920525149503945468277146304549175117450511649874446143968997191860798662851123017611798622612767091518007101594276920067001837964971554052218571541782425027622283463272344560332757587149872544109741225100121956936697831825445928645003868,
  931201138121854440247961001537750039488366253247614119656153866930972317303614732124950388011192449898235772687939192355142721042500433462254536030928925002766320797824501192102555306877377602347400665639156557288873301367284154329255865490889964087414356,
  100121155121632337091963079375726387063789583322483647967432762273599014597590227925413724430670634409180975521740857815249468686813351615321415218871198015436431869591490628928637537635321343539686652328702244713812079067360437959997786786384,
  14769037722938561354916186018429064335628496143848355543708051919674538022169959572529110587517022643969423207251440267407140174773691739009253517758483769215983344183,
  527041166541856310414922890976667746811414140431594189986253377732138931290417575398194260273789522391884796199559819506435835699798267649657559740968236675143444789706952748457528892,
  42631185764313686607538864404127850112161452283087607380021944818869598273582856428128135819343312792653511315735090946544063932796460,
  190149999931813757304866341015541449169921839723279958625559248011439148901913,
  4731014763254683319815
]
def atlas21Chunk_14 : List Nat := [
  91716793082935126059197501911057446092861281805573542979078001140503025881908920674796232642681441509279297951838161396631699993477340546982615044214622515248266646432315546181316178649096424358244671473485491969204980852989963240223826326335718240787511332515942150911438699433507663007981817555601583288919404203551478091129509869689683940255736241911862022749150318425228659649828183256323853956,
  225864103085452509636148557454927126351981822654546121247948019743764626384472608587336423332469506892164108760557052286911479627286519735294837743145389593880455177532708301176115445960948718308044141430261433449917566896756244597925214072192728079106959207964097834815440663885727065207740594624463043857363506391643901307598769883791283402093185625619183641065097878746541928596230296566450984109141556779572312083329141309203205342305608571434125057746376346945851905394875784280832519352381145298075717209770,
  15858133503352857467974830794912277106872966854662170739821186567483573227440446359386069260667902580217589717667368166895881087241926244907809642137147839063838102752055004730,
  81460876340364697949925362927060958870338822910003325997935365920835099647162506052357819563103324246923883909016947649691357648422548877945462638172138068476592062025904164670223979210913499123255385519585387880864389618998468055589138979720339281147051913610923955928175956505313718488980224078854381310849254925267014946908637129555759838205416071699052533342614430403167223832191,
  47211747431573153773398176581493368283406678917887126672331815130586995563325598153527077141784461940695598253217380690349639027092204994324937453428733713650553378563529437779634753061839102830672584530384670629298791371333488385595205742024888446550239115666295562036172319427620009238454405866752086607033954920,
  2491218043640780754549479417735620401935142981003674731076537230476700928582680171731756674883726638867843764813438760246466810645064580723981366468965962176409945998238689917924351164335304981917959273857348031753044607001700754105786989692682098266098638649105372336457758228763954333508698872097379,
  660700401411207485739458379333901176156099538819504519893837219199820831399010581014433439177854672553604426432648440793584583837802049376688893984556970169119250571222632596088925666615036296484520622269847412443923469351651241502798600212048,
  100121155121632337091963079375726387063789583322483647967432762273599014597590227925413724430670634409180975521740857815249468684379585419752203825507431967768340664739788556035546136504631406856654785797631657645212228601635705658904893033040,
  15858133503352857509163616942551321154351089635872699660901595391718039727266603950585957070669305602292794725409951769288870446766908218685622145243137080539078448657819777594,
  16628458196411726066692252296015096672411246481326356701364197018585781617641405337979408964988807124244945731488249684180251074621958661952999245927281278153503142582624345808453180,
  4491521501416914774612179306437516932343906280242099459370962558178472304406777071047652838405065147938,
  2542111080780093678369943088650,
  20928047545348578512712171530708687597354510
]
def atlas21Chunk_15 : List Nat := [
  91716793082935126257713054331204466594876368931627377667177834866777908842776183416474822805306588812000720569204863957609861541207152112196214135357347352690164083442517219366840480796884117957660218664007424488058297383984617388051044710404338768097109880027525459159277936551761522266343036341188234771141077288360208210548765043194483919978980222584540639367174646858577246640509597417755119236,
  930511566013714212251237934821778450703142469279774446780676733999007225368824993632127754207380797752002826620826251991552199069858281364474549691208761650983063996107766684066240793755937389667272357871166636405981165668472249561651485354443391260937774278584202963181436844642191949872010162314129624493516807217481639207387401951663643053217402564181981625422807098056634375004953529671974242027694317719396838553256405875705213484041209668591206810385292456869962196140260591302894035508967759017580027576659788829822638,
  377853477358769258894982372294227606560946804319263129169382987163864167668529918955715739309349218799931629428243857604199526655348156489900906333253414322307203539562148990566055737984068470123523467114396280018449741688347795744411820767402916193177333390028517042621718928540264268021400969031369578488391334247972793258786071934157638926226178353121950816042129971218226560091518676527686616105572267724424,
  246560898405795637133521186312930006659329313634039139893541450584322651462094008682697641686527849579451331136846950369450467815878363596308132683735351118312288502414435303975402999640553576276845393752257354631424384060425543739152678161818810238468115007121662925562846656502081616046783065128868835728418302876913893873623841492291746094915113420066422,
  14084851954401551612554760607079143375259371989174811205088460585140751749778244886165154055712826134345112220476206859839390639996097283685135785136411503102517,
  32303588463845012449546249152735480412008583266605914055133577809375737389103787416904630910338348452502204144549324452677213114721654033175676672537059711564212373664500179145637835860672354024207177498980643169386631399657021209457340979467252269031454842265026136,
  244009307159685251429333028941027523736692663574943950048969572157103640526963569966916901672346534565072242412109350,
  29379942556120124821325303870090648777422384322425531503941537884941314300326337817428513110163038684790180025357641703576290451920880874957200788707739515599238612710755576564844460188249440127907157591300560474026484374364896737378999648150060143742548,
  637153674232263915076480289116689341323123416222925949282460895944213863749999804055899297647606943599244006204222848242199512424531155977861858033905179710776362553690805786559315152577908737106826363944516,
  15123494856952245421049304619847504928489140262070461022833789503568030201830844872067285271193782744476767143977285392967338454370748792995743301506456840428280688425528,
  32752809436197784833219423663352522880664765017429507111805351638773125172418376086342191839243634288724331776198771093778077596505048366638,
  8559594619009103179032069858017693573644322422681070117685282443388949484253034651169902196440608,
  22305510482269713461609143206537249284962830
]
def atlas21Chunk_16 : List Nat := [
  91716793082935126059197501911057446092861281805573542979078001140503024638349328122906036329676611821882839881165577412843690340894314956432002371543717622189161886497913478009523894355009736893087300847226123612776088268224362757366352191603970387665669744385645112522527012220071028570119494785389761187272309351827430067009434859807829378811017417833555920328119937406101401616944417132832099972,
  24302518880344210293961212051453958820655262306030255910421514398833051387143907049291182933386248976070852506685291709716269702918838620590427589829317982103168727431061065999470643527097394384977216444380006513404912393124843084,
  706184217499155657066943701908021536768929117117236444116258499296239498736442627741904085051179318566489920151362624007815694063073537614106273467150007851445800586001626107943172544461111103588528933157445690920519,
  59847999969457274811565031799688703920407376373405648095769334984250393879891845696047195946799699173841745594367366146213126774887363270687153367059941009745472040716281775610148053958637021723073219978398638166429768407260646674715071301697357722898087208011437475462915875840323280576545290783794882171368357475224316927052028671743506779762,
  37243501815936576268851068693232968875814483603212886049325835977444829227631446556295007822925912813797849868710626997221736461273876633828135141994396256298457935744977692064684877274298049233534532462928589134462948865439456113442660347179402536529735480718326705719449363350031966,
  28018896633262753061525832572023656184983522596926083182649309018405680348447534742845878031186243288998321913681466972127243561165256278300785038143019534375330159854567063951228806702993592780286366669578759963906644399081519023825050140307111506,
  26720902497197066215568460792583428239149131737637944947018624134691658388517486218717284802506353744713800379811906254389026663405187109922226535271872325162523915303457451026861946425571401541830069239776112252600446816565375247465110834768,
  88925449693258625894220801845561774863209284116879448743821403944434271733632615660814312258650526343004146342105645958627762510218633885975279685338569776967606145205897426536995880752965311722962886384973994529608831602576971,
  78981665061024227768970759942670530473551787973919861089563225181019669601639649150735465174601801061281149962616005377422075753607955737598330580183290827361737721548423261020216633553198345446602706838216284742,
  7424264977472804380807134153558194049124988924948453046861982781620453728946714,
  11110989331459519706987469204811284562043427413900832244373142910290511869952207897229081750992155521119914273036454163126573431339,
  8559594619009103179032069858017693573644322422681070117685282443388949484253034651354620162488864,
  20928047545348578512712171530824136330852878
]
def atlas21Chunk_17 : List Nat := [
  110878799250212700042205533619827240958921222036348695918838492067760131191269261614413344231032494877573809390646220893218517056369431102960062492852595304248136967779056812369587676232869686123869543185399784590782228011159000335389933585586067198280357243906865654649591482451191369697173086979951454959267812519086700311805792816260037288707194599867856581190093023956696336649463701625272200006650637905872099948997260,
  33872767577064748008905308651725732370647183632733735710297402564739173381135021607900352665113821522757271172102028353664187152876221913406351819170923501673637445796054491102701270793312340838191947622333072910361730165894298568663750247449592572711025059342545173102170,
  96172028023731782742649079763888972594268111430561083402829694123904099563181785085804319950426982917742620711233076501249985442893597199755643317042617017429015780474884999428766765429139451465935724950969188413009438720509325892796087549408804963229901487222904553820896794074275360877126349158305631489762761578720208877648596249515164581437318326963602357981298890505508830802360281779996781789068934,
  59847999969457274811565031799688703920407376373405648095769334984250393879891845696047195946799699173841745594367366146213126774887363270687153367059941009745472040716281775610148053958637021723073219978398638166429768407260646674715071301697357722898087208013357378530372700792718611903791744065218211525370377738000613600927929160486772280946,
  160888493200106855406238887041915740191786914305147846710891048646819515835145211170499241873080442569513551875683115760886007086155083198705352007946618364212804421865959693046816809181252578717450830784427501795445078190708021365629925161786070781939429924696618696137828667558865958808527490789674596,
  30085061177467007432844537628928218612451979331748497281910411830628063973844541164851068900118875030556269438991932524926935159894061055603413744126728124812758474525436657094871039148174783746890488935763066176966876903909224971721544087230398344458042965,
  26720902497197066215568460793104181753594999952901569468201994754603087849761642343882481677585135098411939722132612320534092064700113399541506727060463763105163835407474913052048993468050304457013207009035275189833174777901293936367777091152,
  16628458196411725947920928120074669195310667667252714947052929763431063676120965371269188649856538331699280054159715762507589351548530115809251298753413361843513434786611675513282108,
  15858133503352857509163616942551321154351089635872699660901595391718039942282124829413667495338239524785031074782091499352790441885182555057527825036410753832364665029554880058,
  7424264865219922687673160001667692913274415803800089198679874211231147395510810,
  32752809436197784833219423663352522880664765017429507111805351638773125172418376086342191839243634288724331776198771093778077819705921387054,
  190149999931813757304866341015541449169921839723279958625559248011439143650841,
  22305510482269713461609143206440492249136654
]
def atlas21Chunk_18 : List Nat := [
  100843680457012578017599143824922526760056277436573833391280713674797935546223082768336897659716028697245389080272311639271359768150704149234479522245398674123867925260532531499775726316388504074935965247557579949816798870883795889923658041848037516770338699914435867816055214044695862629469185104860667006698075797290855551877388150406707979746853333757835259185225662750366404542729987640939323337390270975624,
  33872767577064748008905308651725732370647183632733735710297402564739173381135021607900352665113821522757271172102028353664187152876221913406351819170923174853522508620768541633293652647160364162733206807858655617000026743134987615825025015473331476483882208065783627090522,
  15858133503352857467974830794912277106872966854662170739821186567483573227440446359386069445221469571933733625392705087266002245588135222490776453646988526999349966444110548538,
  298073836190145806470236390774010662232288593236236945649153810730590601146457185814654325837410906644137076387303421446294526008579799063155017507779076685404956010480474276369624251171568553938495585865912456237069984559453661907272716874319417133233823654377427206298315195057323438816560787662011341993689954315453118414492991021225559057520916844711377723388868464881036168830,
  39052642750612924799016892200875087270188152521373425052162842343274565550146329919740021335224288518866893157033762367527808318785051962186633094015456380529052583633436689889229247942611149481818649871539728855119991675341520229478009438306343447313877504230231886239447004968959124442720,
  153435223770243506818999182741089524687646799089992498188366335656049090323556530206328507437909674775373733024900716475659979581235064288095482399149488129805344687459087555297255964600874506463637654642726322954454366091577650039978242545233861832701393193005360308750315218758580306922941603426,
  63627864024698756157475087722613324304710506843612875609602614283357435719419088715556918138610511095113782779609169206010652369966191064385167570891152741939373371861980543975500811303926437827126622075728501865613287767626,
  51398179237686591686436663678625837735736483874913647814408419243915210708850143072463833718962815144684043152814415219878127834676463850258486788318446573778912841823700801852665302628961231980097,
  84805917310537302398135026299776971864980567598441898005339815498930950052807600015122562008325216028668734231115474543131657926271849687555204745946846454133211267753937682919862454490415396496596887524018931295010501193,
  13754738444688196451397111213598241127773817663246937648031043412236640689871678543629318729648532775606115268580911463657083417611601174026639729624054635060,
  372178343552714131294942278261736982568860905169651587739491394505440847840107932435983632270372709505400923877261507488905047722472226349,
  298294729095844578254579798921009825753561651418344372706455918251692344910669245077696705852834691744927479332,
  246502339116548
]
def atlas21Chunk_19 : List Nat := [
  91716793082935126237861499089306131973040717126945165853922606041485366936059689219716856811975573758610633371464387718920596475198096002554626296585140941000454566845252408246184573431066419564024512068067204119900761532600546996454522339325560421425734106075752287302064213326519176983223337287428886768706776334921769676307231949391310935698283819244023860947764332443157258058421838002463444612,
  225864103085452509636148557454927126351981822654546121247948019743764626384472608587336423332469506892164108760557052286911479627286519735294837743145406610579813096452622751550904371767218779012021384012051914591811029773107506032030297404195185731573826086339107270849281983385215970300984687270155319503059379502765595969889274235406048211600062798847582425137708276045436259732362873535827628427123728258005576085382446897508786729594930076600973499416884505949071422968603479094837788077268246214640905752234,
  119055204149853216106681303295531402258907489685556430266292293208410062415782765358843971872205652415075742207494967610485543149343913158319540793485236176699282860698944327879309181371699316563839736265612064776522987243174437604281241015886005091596064733171935423842235661891271553362250031104488688403938369655233007821929865206313578379139750850126427569863629928102241511427486743832078757373500575415570556415135347144184463,
  625066784149722005864723337150528733662404539960406310723260582006729198322121762151410364613452467659859860880956297718075850836908151998461497584097529772129671106354724767299482068541,
  12509861550570590538773872222863568530438050268420397292449868590414547790969962713364227431193718436361481271450089681647341968772266809511393840,
  9868540706972646315832511266272124423464644986486708030105485405251110707942889357458332027452110517089648871738918,
  80657900022149542317141405437971211581541436582621430856271097903521287682812116771588736072776117369771109556469005350776218737500267412561521179821964031538720630061836608840325675622032267015285684162435328671915317129436595914457725493469381132939860,
  23732928594086143080944257731244168878963232343585114079972648563005073677727101972708641887150641951154086495447117021354075873144145252418288149737240416207585364874582490256548614662433210555235794942153306712504360105795147,
  446575371954306093754312112890593856543484868230185593788571466754118956272258236704088955250123251100043380128493393770157346362798824985872217649573858951751577626964238824745373533757,
  335965969247135117506100564494942513957723564424863405398896384325057954412889533943068274631439043517901994106070310149412463218923920662477469124145,
  2930854532130723518964573037498495113199125277200,
  8559594619009103179032069858017693573644322422681070117685282443388949484253034651354620154088992,
  3739845670416070050727340553
]
def atlas21Chunk_20 : List Nat := [
  91716793082935126237861499089306131973040717126945165853922606041485366936059689218515157780838926191719260670300805127833760931611948730936203598179980875235750373256800762089424304395114095421578004836270232577818147296801062002757762793203876019022860621635148631698169762317859776519214168623408421332441396451104439208387811871668457390650966851569226563764945076580105945737364067776626429572,
  32303588463845012260764051342122020618004937400081932580737527803612557651445890497059861440962984796672571808427518910301826743045246108927310711212307815544404223537093867228477239181408539033341484995779408749506199658216228315697414023463507001466115895827906136,
  87467949946341634484977759727839917630591813449781549612295080888758751855416668672041376869807287010086112100393130456012664887250136312574745760771868478287914126046983271865899090830651605268118787417860396861579692295057370374682395420897901436728634775701054070824394666648509197876648504476089595762084444744038776663617666872745842850736441613617823993079580648339795484779145987100290,
  69000049493883908468431379346096702012341278424887570870254487856383380471434808777168046773809950229992630938596444902914763639237961518353115939640495956876180231989932043561690684379457912335862472845179534565611035318052561321600217683896064621706934838902253645132532036809079459291752937504962484158085462793664296315853499263323239176830000034456727993976,
  48344829369930908365244852403842939490464118867312139173475299662020818639988003122681199669879984738320084005498603901850980425130624415021143628302013109988410866663093044287973569941405155556317579943710567596957193224193587382857310404910100340666179544964237313249598409934561834598515205139924757724157273025129,
  11377652972183861510373180285317630652163833922307797074410381451794057923343724578811137639327725218809239559525824574853388198481452,
  29379942556120124617833652476052048234131310224807670288222268763434601523025582916402191504256141754469539723276579436676195759647866028149725636955790570540750535350980661992832970882475232451003810182538148337140802504706717817914378410448309540726356,
  88269293802472754902283674722952850118315156236833143503510709480008351577615701522218691241010616570178527023462691697752440015013361759924733734229418583344776628866782400362209478423397630182513466940554096393862728,
  46746371697451278747791242202425417177197672458454369747786058036504264881705369655231910400255233202809943716433204117383789601927473924537067365894347685072082327814039473363026336317,
  291404026991153653538148067272033169305380278742894679075857284265242015837375897132121547513871883002361206136744508281024824739371,
  10596265059135725265714321007843919522638370774914650123413647734519653049713391484237849174437133993125915898975245869653545,
  7971743891099469236883845234620461415664242682025847163950491095187151903864623682282013,
  21272192461469444396339577317226462732
]
def atlas21Chunk_21 : List Nat := [
  100843680457012578737890665815782304852219769633255687875897358087750154655868083513645018893869287128449113325265189717555146722924683765959400709882717378046678738741838924647694848656133816104486883933430271105334231259714568139817337219794523265225551302928835874130276618557059861465274071868230710619878468044947689241355232910076774517651795127775127934425531653859315550313975713555055079978063640504968,
  32303588463845012449546249152735480412008583266605914055133577809375737389103788037718157232925488943489741243475456281245232289454804039859309646303139874939451134772813551850365936710950841394919746325829115635143604010884673490727180268496874366527815352298703448,
  87467949946341634484977759727839917630591813449781549612295080888758751855416668672041376869807287010086112100393130456012664887250136312574745760771868478287914126046983271865899090830651605268118787417860396861579692295057370374682395420897901436728634775701054070824394666648509197876648504476089595762082524840971319838665271541418596397455018284263821972816804351665919584290402721599106,
  14422888401307188785699355134886243019421241892507324100571335414967712756443140876548727596920454389643200230299223524560436632639161618076854108982824052476350006,
  12509861550570590425051091799780779729533815359980670435743536257628514622823491959584014732916951726938984834317984179415637256819983178937248304,
  293013249883359156166742937293959966994699209009915931892675696696234650365981304196201510063749467997507313545357032525145218996276537397995624347213148435168459459090840503514848380279845985536230295312069985795390165950620964181823037573882467683232708181,
  100121155121632337091963079375723307139765942478824216864434569856438858210159329513021717359101813768784144631021339422560243705604171958302299825902745475967274083256535055556821635521014161331916466971882966338715463962429888542127165541968,
  6883236672624683997807131110282499947112571111212804506151299908450367359237175776499033369883931082507454360036056519271504676852099589763885241553221846580,
  17027541193125607370671030394956461255998123691266780105782200077753409204347868539956549578496166994152237006313159388055718749195195017099886016503422375392138382860573902673440086589,
  15123494628289086860168080562024647008569985719500755513307700196887258318577920019543081545964106148078192595678234321115605270654941908517696860665137088696646885183032,
  42631185764313686607538864403892676888603024334767921465574336584017131324377680662318917643098266760133096593553369743214686161092140,
  261134634216700250164743,
  6054664703873496427531784,
  3235401219
]
def atlas21Chunk_22 : List Nat := [
  108280077392785838900629990798891034625290224433752452091398551370400949642817310622438333711562906463794703974061110787729016066233096644062168267067018671159756476085186778559522314054017885845598637005694472033774512631975425438883604924896654593223417689993645941756593440269836480103413784752039705708943923030331138312928998844077592489252989936802870265483393302939871665673705966495329241640657481778096359737995,
  32303588463845012449546249152735480412008583266605914055133577809376422303012673158552445856395582173245009374021630199644537617414330904938248336782243934223851071734399124505548481602386225874971560563007912888159399570512958132026034645797555835145645606175784536,
  435635399637401441660422046561143377877952297897559478746613251929283819791752057888764827421934488388119729316199620319531855350081656085369645349242735081678531155251876593950275190024606123989875230236348461486230513931536628957218664385365040602679338515727609909647382654204295225871423986253947536332398056184993724985773693892680035579701918778919853317591485424420589188699743163024415088693355020474898765521137612885646,
  83415937372533449942418430428967845812495653995550622293265406497542266732443138719560043982416220225680117329071051620161315750823919148780989757337107748411077561210171927187815292807372051099634590150364047533830617115079973615926284837659464542958400506227047100195064831135003122852780966007863189551811411521974786354930408983399591716880346169903536876699229261388293398251703936,
  11377652800156820785032558918304142552725949774364095636809887543653241154754911101243020037938330683432112050458755699000224652463660,
  32303588463845012260764051342122020618004937400081932580737527803609756476864525922790271409163314692137544482058654350599972825314380764610974894245302343888550942908399890585509370619736598571191747918138053508689121194386963951562639168319183026624502956656967256,
  100121155121632337091963079376275621469621100935131287324915221248343589710220424681343903919599007515408066458274727564533164020688864183646527081982971318117126567841134463130634383696526445584770937681049620373624680900444741078012879965776,
  227251376174097183560331379008505049847711495659261895389267776307746433211105044027786484661903241669889571,
  91059660118510089061567741169461794073676704394969099637303554367098526743202662988018095739490158311292339496268012340979037407685784608978516384867196692923624243977747502192270871241036111257055678473716210452039753639626030668,
  7424264865219922636251142585379984133908267565881795612627443890937414163643930,
  11377652972183861510370979701883848455546933528245149867835995224956600029446419649511615422397022427111424399036280230930220178214444,
  28275593751312201232263602180355420588145145211013102355679776549906693656,
  24128396064466913709617207656629343379420709276473611169839636,
  3243799043
]
def atlas21Chunk_23 : List Nat := [
  83415937372533450104912389260158426598573639354931552455966635572154124871358080071983619574871748917403814058583873446805770504577674675074206629806736817545355005767470410175888851962103810897526442305481502786123375194690968009333233180100467966248651119745852178453832528126470039531109804756061350513998677890901007015496544493781943771191828626687378937057872361463343529729199744,
  248340207639652152895586025898621184446725558550463359099798387688302430782199955479147186678417373956887410122644386384498384344618463100095975686255589498597190840600795167707938349232429309606371235488829090199574790644946443228118001717666783992335987744899176940225866904704882818875946206010638920630703842319768723312594490790340069557655019626681931191686560771564437653385673655395553032003362670885091475167887323068182561890827848401201001384075240077053839859739954327295342333932159174682529895769352881206988462,
  435635399637401441660422046561143377877952297897559478746613251929283819791752057888764827421934488388119729316199620319531855350081656085369645349242735081678531155251876593950275190024606123989875230236348461486230513931536628957218664385365040602679338515727609909647382654204295225871423986253947536332398056184993724985773693894790991314637750241093858363745905856277390506448919383005771086964605536434972652984900895379086,
  687268197309170478766209774886272701488210381786078781293675086388435957432783626693170717770294791743896513133265164263520053092325054102832428656353766411694917036295598246561916344796718598995521,
  33078874586977292748335359132401131941896789265004455992456783676801456438284977314357704556949076145402889598998149324436006520232274846656766296865017788645223497456024703493681645160843495295970878016520102797475225160205269127194659477296697175189141343370516150873,
  29379942556120124611474538369988347508192415274589791408865844452796427328364987331231675232791286255261958803892207405156827043293057786794953744244216130925989033086488822875041989381943240177172079895791130151617243396993133853497031893736246000750164,
  90812722121059850669833134862693976864603221742778185341361256195318155644657450561391079867439547413517289800364689920643441825325306062699255535113064539410063322340760036770318414237909354426908966911865391732589929241825098214311785448673292614087808273813575952985,
  150929143636281490582267566636840397250093490713770939644308260676942787300379373094438530849160176327346318301738743830364647522804211606118180793335306435874769097458581063667279436263269358393874478234284294116935,
  514866349753920914914132390852418049207102316368778997777099472971003803219943823895362384871729384172168286840336315499348745530644175636593640913572093063304329756677710825030432276217499793782588048963,
  13754738236720265249612639820065530337678852192312438558754092989043735450920963633280161368361762432023902113661465763845556909630564501992349439580433980980,
  9868540945720667163054668340304051598760028886215451610628995125199618190577751785231638953218832356592787528877606,
  28275593751312201232263602180355420588145145211013102355679945874709953048,
  5856712390729851283256678517905625723664903812624,
  6094859064835400085290504
]
def atlas21Chunk_24 : List Nat := [
  75866353083741568958211990022913036873665722612606167776564779786607435005394280061141550323793223485112774987253850858820331621954531770560732196283192858511510763819250428682213591350563092123215075458621422739698815012749493953373665696417840705817827587406633436114260704169974449545501973818770160842268622456344537516949839595527431865673988277028932553810346934013564,
  1214297797131239355689972173657486936484377911973601726647750977200094834754251826134565777628161335628177703136860675330434972228772478984559477387554963323784266920277661363010140631821076667603173925733496498400435931272029881236157096438548834684757404216426200317529,
  87467949946341634806821348105485387890683442884038489321783066883566879881238296626001392678906070539362754708448007023662271824735941845352175111695593857283725611045961158587276045572379599858264305067649900968726286665068369887008962338406932018449654125840649677107877250707114878180920828127876067907046261798509142024989763231809013371989678332185952482940404722249189140257151293329026,
  17436202181760621951341097549256955858213676663155467087879074637863697722977205196727851051532145763192223517211945942886810320304787274044537753467651339191280166800572587486002205526590,
  14422888401307188988613011075552738268372430845284772274650314991400293173891452160651009662678314853785505825320799696240542159379515163483299136919750105010028086,
  138518834327860710837983834534773235440505133537597176280874268133225578677113730846174326202939684931860313975642637236348754637798206262413159829463451464357452417725699428365179489925653442939038080813867796720269317414586681565068485698714272614715706911592002304903830107,
  30807102645726215791269539978728752529152472750287927680142953690889872134862091060090803891740176989353931877851084997339360407681401014064165674897577298260242415079029423394235171768590763962306924499173501325689183989455078663457541649215579452995933322838,
  8559594619009103177179396430220635341993737260995804401569876904209095550946298301967942283180576,
  178068938539051604211314080989957005900988465856543575427546459676476479601294598564429079617359374863867640083177898480560983150909591939160818311544247402788090897079794726581251778115705515584,
  490845336152106812610219131202127548690339681163052273901415409270803380096720136141585428522703724346947666443474422680619951057991262199038229641475003841466684629867740729,
  91722106125300627712355643230566110576837847203692475285278552388149102515320186066779116663072614332719242436013324376336505676553384697047131915760178,
  6439523374147247317127953051645545701774616355495582256609812,
  3730163668549979456149653001,
  6065316580600337160747528
]
def atlas21Chunk_25 : List Nat := [
  87467949946341635810213021977265847794898052993536887016672871828114071471552343369324136048448306948225106513899521459050004601534138497700726889351474809598811820070642750530414764485123963765912334255719483655372447224917678500646663791924265935992533531228740568025532693888326198156613293821661439458089373067706720437333442345936566069012374727622497806120167282389486054300396919197314,
  15786693782196817701077279038118602507802722173182338899907195146926670053557935703336790932940469911020669154926745843839566955464571444385406946374045482922074895571005314319374320100854201225345558770699197975935041998582622637004963589252057019378396774021719,
  20102573136616335062996956470246560622218355899441183974666079772636530660366279096668464783441997957656103390123197547112599506583816384805748184464035664550662961818379199901373157824034590320492799868484,
  8321322536054269057067774659648264069769617399871318442190104106590996075642242663922688251064757775429821947148839360436946551896585532697400106682173269987925815880741644813733436,
  286333351828586825856689458844074287740130932470222015481646386327090012710239931616186521305028971694181142333101886527243111506881900993801312189675951299315847154018051809157287875877942608207678890814478464018243312352470610995449858600660147853344935589227657253035699990514258537590183431778,
  43332221339216411451935570018482505259114020105276222730216973897694316506216660569585132423066120143882416530114621310591045162,
  73357932726275559905062805626558848945516216720190123720632161988324958367968171634482801958052839263265113510414271650712379357628621994591886668624250916344608985676607723032358843107731256917446963678212152517071693857097468655402448064080,
  63627864024698756598839893485460110691544754095045091866274964924954160282463341631022181466012831606521190285023803321950130369696100249264717728625568181196088386939798456540397541188555492344375661109222194953301310586442,
  22633485000851701566864801945615711560885916632834511563481794864781887452559073471652956691445502415020460529230361276109888140066440542626296126951938100164744525667224540061342104867968818430865392950277114591294804553,
  93923436672307842777452178668099697230681955536581094692125237645464680975687870532381815462986357076704504254477644161368581812790665929776263081738607155,
  36012094817430959221097706957453019886044296505844976088153382171600344186861845486107770795343807712980408916429164628888755950722937601019001203342898,
  164928834419352796530263504013893168980155398455136847775251,
  3721678726556470525594437129,
  19811273050931696217823755785
]
def atlas21Chunk_26 : List Nat := [
  83415937372533450104912389260158426598573639354931552455966635572154124871358080070890680672927306833770908879433413974614960290284162210629247171459988906267807583854600682284986466631882948097869010670824669281270487053260114549202959122470523745857031041482954031882540754720478595385190092706680021974445663289515449191609860659390088914017828411673942675931010519529764301666520704,
  35518171994173656412866121447255137172860633062560555725973043081666240874908881328187293624334294246520203118603266318216605017585728876766293097342386814896257597123127976905010763875590739851272650604377022869202675103515630019698669628310908072960071232313103305796448023132,
  100843680457012577821156001462499643327007279211412018590205549345666865103562903478132350596338924039954886254901934425374704735767596577330973451531249014103239087190719543444821489548466493249881474589851154716273455672162005238795096259818061528847875021326155261569630942630473320703942536502074842935077606434330437628760781232921291984889991456116360401522303162815913810714786029303089112342530335858312,
  17436202181760621951341097549256955858213676663155467087879074637863697720543439001158639658168379715524132312360243869993718919174097337361505886936580752122680316334847855184909311773246,
  39052642750612924799016892200875087270188152521373425052162842343274565550146329919740021335224288518866893157033762367527808318785051962186633094015456380529052583633436689889229247942611149479707694136603897392945986629187099797621208120557167227332521505958981370279373117505195841949280,
  35518171134888244962179581478519448910956920525149503945468277146301469251093809588567477071578602213926189099201281326884282872870860855172103764791493839146876198115215346077863865876941765914957777838927542030611378011225350107028607539483937396469834653311592408233736670812,
  244009307159685251429333028941027523736692663574943950048969572157103640525586107029995766723420010022139996808416806,
  18283183138941825919292156280239991109600756272838405341389492458219887421294869096844713795478586169963214832476438517920204599474888653893587687012207605116749944869152226555215465454975860288,
  14422888401307188823160337908622133140262203265476909710652394452807166037275351145047959558122092425751389850831484636139785326927433338876224138436019305874983478,
  13754738236720265169229938141458855499210765880260119923507138940207709797384956979436483014777304680351958887515258530664484921483183448224973177357451563572,
  241043761546961489214804209249782821450940925138715019051233761377405678383487932623278316650176824611964451,
  209072135946634833302344201296111091690818726012836124709988601195862696805718058316342813,
  6065290028459953129262600,
  69237268716685175302
]
def atlas21Chunk_27 : List Nat := [
  87467949946341635601961919853164412936626587209399959103089740037944919498366025673069724678349446477355477497632107416292111398453578354934314425634802705182958064687641697650816999743982630288131588595712028917291513905568133870705263799415883782053751612248357381244778651125065479650497223443200462257008470961020953137453704740191173351513866216841230866285734891767105456260821192543874,
  362949620080448027061301480518608007806919727321232118180461737453218585100872522180830557400494283634091816140546318265957351006908365096726686330651435893640135981593821615159781456631671584595148367305046053077659987279798929571667291562347139934802044064380537807275814907171516209143813832853866731696120956447788134299887633385970053677104082153596113823302822229133124648686572737727278693048382767599809353754812364019262638152678364615781499153746930902056215519110929880350233858089999683864446689890398640445467407077896393539898658095787646021655624451648130750,
  116264847802591031354180960249542385018464345396051201431926067586340147634077557230714433670618844780710847308097058008741350130328453243198763045921211195879639998580524076247974106079373999462002065729296726313491793390435644741497410295892235026639077898437049044295046847133156805748873265619264940618612998639505198159939663952324401689173049902069237312580121980838614217476480528695888507223841727426699302118219428400782,
  15858133503352857467974830794912277106872966854662170739821184133717226287320397657164174945070504295647792405422596207466953638376280171551436511532924323169576606359204400698,
  1303842331570878913159135500252234774436908086707846557820305539756612240842008947549059527518440346283675712762303303163173049794311506865882561086600021219533221345481798698372834532508075302716073679206325068090097159239168004861014695480471329667485880201542021172210091076188,
  39052642160147511752700703129738051185914434277728116757095751781209735949361565934334456187242422165362746593564678563759250033118902187463193872967255240476551705820726544189350698508277584580128823046378369582336238385888598503393681617293978229411649208238811261546308427813541814210144,
  30085061177467007817037111162972824348080521546163744260036134794179905843534172317524251714338430960246054151895086730641338611206665914890428899826377827906362042383285936088179761935183530384685032854908826096000005724851823382335646965319910770106755669,
  18283183138941825836189141169615320982124941230599148053159402117562370014171247408343887413957367522472888144292167886868871042920288022064702429724323001246857961713964022715722463328562331200,
  82818278423028540657076283577645694161835039626538764093587409995142049177232059253599887360442297277852357634645170327835211505627864954248310100280529376167882104017436698772032539273093548946075555715893862123276872,
  14422888750237812200888064188690919554882795560570277880712767479447567573738736430754194009365869313978335748046771277493782641155290780848118681043627212298614326,
  271391148670719613822314950890869991206918171367509923014656062461442951154946412812131870556886190667069582137133946905128,
  5585396101167622886678205521955963011075598,
  4201986
]
def atlas21Chunk_28 : List Nat := [
  75866353083741569303049245045402518916101725476375170233920139773685264000376337273322514715684291256733389726454218768418077620096816417189325135972346203544020803659821622237641052475835073373970948291840566853899958640126734831065383975016943878707398839377667286960376571375010043434056249886266815061022090150329519827185775840963134092275731523136359074645797085646460,
  26720902093184235631490547725700050530417940709043582136773404138951950043247216030400968586204462605441722208012943352124470076744262419673140804628754202949640273447394168458956825330562083079319597546561003423943808933824833196152491871824,
  7681727562396375817304820403952219153704682754411006200986457138945821482414511145043032133496923914600695784750648038146353918929143284538846314015980761187580571904784690229642057473621771090519971391002527295257082881548197743697304208897675994979673306090919871296919390744342385190805159894522475657927347189380335828576391879553438700373981319327232507459094253605356562563293815713491234684745983003187251565666005547661,
  65803571865555966383163700327638102621445211114967093480486862814888082460034335098689267019482998919543442752438911070305981034945238885391673495564491426818124712667205957716220801151500457551004407938605144775578177216983362658112664512421285378320965032469359179122187200267243399510988374998448684619513192100720716685559253523938253640917718969355894,
  45024630958150055599626947570445890995174757081374655639264080358692454933500669801269165854871518762649849328160773580034119121403358628559323667577678693721976518379150936850886434169850250376288330149906555857778507063374939840381155284669736106122938002375314532176331185006487279353552694281153745522278,
  133083842357998016428347733426909575633381690113800634451536062607157111109104386605554338615171073866187905654042457439998517597819253243349621125539226125365776074871293445320493462902865668963281584755097565156406344271212656586373288714886860912887601796859189829627742785116,
  244009307159685251429333028941027523736692663574943950048969572157103640526963569966916901672346534565216278447929894,
  24302519468291147593909070402484162934443531181251666736322034208904737195473493017202658012865698959700474285975813432789198915950907349427108953717509576005987487483940494663026543568932118277082224924907290326713897884623834700,
  45650753610792264402139884963306071462107102010209345456822319719023818086631810398018240497237376844913292831355788066182725229819621143241246982138681807270573219089540263710834236,
  579487890929398340701009409819279736732936195242405983010449650413842267653308048516827782484694529193115164347748621587197260327712825508444309920291907211118416447507848521635710451462645084736,
  363455413625697393842717068614977522039903227704737878651847066692861232574394079585080114928328302632046141478652496944191947679993388,
  3895773895681258944440911266175567036583790649417293241576059481505370645939485211164,
  2102786
]
def atlas21Chunk_29 : List Nat := [
  75866353083741568876107036242667431445885044835766115183923221581384300141969737661551450639044205129391794853974690599984629702384872133692107741662734346109581181773507314972420987945107326549432974240547582855353043229652565172705939282208036449942057400729134388358193644552268896377786183118697631307193794377378215696627246442365958187567319519881727566455421437742716,
  30807102645726216077994160592562569147312823761205509890869340773540631983648538421471213244682070324400328135669544750062977838784475042114124465063618362420087128686611066750168841798245887639227969013457978452798713226684311957807653450632070449486465338966,
  5896743118212043970414332229592546628720948152077496141829677455407509775840443836178622707036864544191283515703371411596519333764351420259255293191012071861529910501107532768479760371263065592131276196817263771116963662528664474224154996505870845261797570391461839851449517866506825526455688870358964486319928971153258392899297703156850074279377215387005399338439638378622148805568922906390263182733539372792899773078541300365,
  91716793082935126257713054331204466577859669573708457752467045394118364377693311833685697934454316312276765727257286831676853339916340799920454215078552215024319722072945240467324945137634483871918055394529534601390245468593321402117891234616028632857751429364967061595391244301191752978371756547882770723505914514772462846830257023999957647899663675498729785102574739138462685806539526207004741252,
  36370607242125562841271891434003915684819886617753092040159515797813475657626270692676672593337971604971302802328475062522148262205537994259001902630471354544505617455197516716405659801932664850054338982235952445878836078929405836333958830296516827200753572336393214106826569465437,
  28018896633262753061525832572023656184983522596926083182649309018405679968547992796293726036247930580963659305989380088397268335192191710971183292103740201069195959629905958080302388898918408361431194012325553908905089730598371547594397162493972050,
  135272299148301475427718588412864487734868294470309742461791277473853104176868877779467115432558286066269837866838512926121830700974810803137851395960401820661574626685253348012870595630520940370154377540934424840176682103247155255179646570828708605100082290926204426927706,
  182342593063988842712385618933715974042612189037100621237807574708711915111725668929975377528175999860600463445174168044094446746531422145700677951021309340455005078609709800019201820790482448218689,
  17027541193125607293275316403820478340727222366816502113975027685577394453968151852808787872975103112378053501520462228794462087489932796046791998412760907082686165081303587849925141053,
  352285852169283952974076905515848841515733944290365570179553175090031969606450055943886759139935826495030631320903436133043454121281466316780022182262349363,
  13117540585251107453930511303010492646864750091850699003938763608021667651947206340039501451769178961754124451603196487834940834779278408196539493125682,
  271032188132623401508421128,
  3730141207293772929817380361,
  6054683175387368083439112
]
def atlas21Chunk_30 : List Nat := [
  69000046172497212826976456220029864992889745383405322878902352191841996505349270647585899790827687678745777248432717676656817022428106995742076917044530396186241480284235314920088912930567320496128673626189716606682573601105367082662674873436598816103108892583959125313104949023480533995483937110952798478311552519432508619135846372496230112005353350650153406072,
  32303589560727569200335655794270713325182910362018615596883564945948956497024434513577555864925063949131972395216114846778882920072685467101453724381047241044297624566828626789423033106684617174261239672802819695629092461941967536491326200131416205517884283007117912,
  110878799250212699034245110578064419456297189828340554195526876251482466542245458820450072824545734677359215047732154379294952802759206081576464881195764643227047589671176436173711226411179365237771696445354425091643046682839426589287835873559166253188450246576931685852131974499208992108531940490162607756926712539496550725861208167118721949995376502205231896342456498916278549855933537150583144776918462054083625935191692,
  15123494994169364166358402794720769663180782237720539699046270872529212616200669291614509737564825781774147385343891239069320626732050185818596894094001838047375539579448,
  12509861550570590538773872222863568530438050268420397292449868590414547790969962713364227431193718436361481271450089681647341968772266809502993968,
  26094630950375230108877488013378955596111270223675373180442777479445264067917628905592372670011821472084449523763234701126109399986692032125578297435324205435188636048293732061263925119297199677942662192116267945530493184068723603920507471,
  32303588463845012449546249152735480412008583266605914055133577809378538563685151995423324884672155346553937123337938031015811974268774763087565595107293654892160781925278497833955596436615582278232132453035990298627503231816320251647676329678903369081237906323947096,
  24302518880344211756278992682210176640931962279541521887772183385049110350655970457939804344345836005050329555405229185232160322276174299678614116283210684945349222156949525513060724395978464675688464920797554854826025905884655180,
  52631735539391070297680727264834470971378334585976859731139805229606933242420698775511138229497876172193601457196006901109271271158124288940078019746629397907641709921538308262916746522707189456452162,
  103269910741885248914807529877359881746759878946801010099761009420076937094579269723977005495175053685100425329184013742326102261070431508014338911862023929822906769975,
  10596265059135725265714321008050426105644828315173733167909265304114983515504922269015976846251902830232640873217690863109673,
  305453802594144848132689714095114061571647131052384637651410860289732961188525306959561426793302724346805738979877,
  76127182029368357682276791750154
]
def atlas21Chunk_31 : List Nat := [
  75866353083741569303049245045402518916101725476375170233920139773685264000376337272328492575004299245639148356925410530143344922438567923685983013162621314680066199790552165855303690273909881971730794348913254776334003105906929836155852762228642914912407947154946649731080078527593009529125935093738109713779100739063386812710464053142437486013158868637563236777139174903420,
  37243501815936576607418730859506655870356020238617054707618476659021125745164457258543449580423757710802790254177740634688615830534841716254419205634360542751838403856380409443325783072490043314404401543868561692715745236661552956977541299220502986653593355995139286473949488686841438,
  158251510399873390574891875700705550258138751373901300803890216269334540387023884223301061119255016534314910242490712172942667321864396183803944461731172395412306523590127582440083554974004479964355948825460599262456783573509401050291693321635332053529164359008651694785669729568085907353216433711313239277960744729059209729279221475633819665541829113757978637444226936021463190248818583315099718241340649604816258197252731874918588675221354760440631530447027855746715,
  59847999969457274811565031799688703920407376373405648095769334984250393879891845696047195946799699173841745594367366146213126774887363270687153367059945518719712483395135468076043582034033105352086619476420061977423371651292679661502830348448452737515060289644126491608999830977036871636960686944761492867482504186276917486751726901933711036018,
  314826849755607607027437672592188679485019162039702540890336490882926889840308436634828168509723308482308536274071997662825517302614795187887752851595356075072069299466805123574831295219986122244332035102141390401193684947152384633208862743297699676950446387584294606517066650383874700980550705046301634989670,
  102246035376226385654075099188409946889165591649050540172475941907429816220736958571193703673830276175783040915372955948113475118613466881685212133295741188880901347861534502469809211925492509536618458874531733598768132134976647088259259557004670504446255785578709489093169081239998046,
  1161847204444692653185624508839114725106496888985997157078075904780084697301284387407982641152356915140009713232623689700739189871685762412769813758466630295435216889525833359430765988246586294669737916821973766255857796536256300981534197895120313613138491181878853806237574176324189,
  86841259115705575048034421128713411401440338511439847501961466643651369183172516116306687301698986337510561523381085619760115750446265317990499181077488586028914041799688290930560521202228011492984099884854913444612015144522,
  50193534411803312193785804373658044663805160034095359193758221917885947957861467844202962616174624164730510891420327363163980355205839767444869069066272274659475250145212676936814866050374975040,
  920054517167093627620051753913027396262491295323223204930134878156770398592768772672864922456542099119374456650510309756646325708502026492181953802561295453573367098401175097,
  524868459363657276850792887412852196461813954767857558655340418225654300298928020219982368728385636454037323935199202689655182129727399145119721828145745331131327769854520,
  26333698771253415599710868839505520265684598322038634080141732373,
  5997273488107367714054838802335360741032861504234001,
  6073591108378596732844552
]
def atlas21Chunk_32 : List Nat := [
  79551637051137400341723987233457967646815256748050123044858755782065526999182134816755683167093090084886605379899362939151716453537645388618615857589978677254856280097863878399845711052073440115851030579222250069938248288264659134906772128536026437062425604582565313506853827707980808993578960436323589883118706552797775819935804806370739926939141668222582850745926766473743699582,
  248340207639652152411820156360909355280604915373951307137681982842967497739137924503691359232280275372495679561691936284812159782302056872858580484091403319867459906293748338454936309520267598272065987349291624835320644906395407740036459191357288628863750551666455033546308864177883480907404706686781014208292336147520353103903405070234338141463693753405069821827761939201678925381208909743083813821963009653674593284874828028728951551849704306986149441793074047655284809443603558152957494593531792561682816242373178549079726,
  20102572454024644190690546353395653848848895951029197832719253838359824089923388606085180733653539012851332978969927605847401041684405160929885609484116498718915020285942627110054068044619705486908153925188,
  246560898405795637133521186312930006659329313634039139893541450584322651462094008682697641686527849579451331136846950369450467815878363596308132683735351118312288502414435303975402999640553576276845393752257354631424384060425543739152678161818810238468115007121662925562848576405149072871735460460196082181699726206267895893886617788965621995403856685567606,
  48344829369930908082717629415925660643890257169088399449075583131716958671118833252832194808276250722788397284611348594568792194557039135379860767962380214396058162530205340435830102587552023019135759215507195197607394107934051298758758123276664283192704757762986455930551571412369999526359597829822006686184942441065,
  88684298946347509727613541520272105045047528292151564153960868353443352022396329688705721189004518408454260364970865464123614129179150676020805902168747678194462121931802289322174275273147659235172235667109091420387174592614087259689765009663092107093956712233713240,
  1023866479163223983036768929865738785030461857323150447091458975644790270028892205327478400545429005894410539978749144269309748298237539273269064366206304611153422683366620304038755522809095055692178441346337484072524747758859199730328088079221106775490729960722665048,
  23732929311697737316970795073172777178582931385966717898163688099960856348889848063371218063536066130051138746797291993717977827165206741759427640203875670831669257309437801861473917292075191194062395210992968581382140677849675,
  52631735539391070297680727264834470971378334585976859731139805229606933242420698775511138229497876172193601457196006901109271271158124288940078019746629397907641709921538308262916746522707189448052290,
  6752329559476422750628343054104500582294756184218880038129713024534,
  42631185764313686607538864403892676888603024334767921465574336584017131324377680662318917643098266760133096593553369743393906569001516,
  8358979322353517054534714900737384949391548934547934715786550149533422472632736762223794040351,
  5079888238121661808759688230410
]
def atlas21Chunk_33 : List Nat := [
  70656047280637145934823891169310581752719099272607050627996008644446204421477653143127961385802573976211971591463173608128290271344158584774222407753758932008883695881115671882604693332265737995816962261992767669647645840455603543087282419768062628748498270727666829055154481795597806095855900979216577135632362282271106914074017238032748518332028082017954887780985,
  26720902093184235631490547725700050530417940709043582136773404138951950405547651999326589614092105187414476312333552333953136025586372640896592176812820339601761054606471913773484735376257563825450705503688771039263589921071487207016543293008,
  130902581310009099844592774640110583943851093767992998747218525566161489550876325345847043830307784315081526880123470434295400011793217573592606058061211373491956727018788488215576007651332765462391884649945373014947931010305165397954689468205915278722930551257070279358075880895498946743127817471455184252700117012064912670677478430357323953737128620501429569850297666345965978736773797484407567656262204881225305976859464191429631318945319571,
  59847999969457274811565031799688703920407376373405648095769334984250393879891845696047195946799699173841745594367366146213126774887363270687153367059945518719712483395135468076043582034033105352086619476420061977423371651292679661502830348448452737515060289646046394676456655929432202964207140226184822221484524449053214160627627390676976537202,
  35518171134888244754611359868641020363716842214369067047614607737957021392552273781997679812945989459375887842351917872536320323382780493438876501365921835170168772767114407361213705808207857407372514572851404887150631033878497557728080924302388444201787298268563527680789581404,
  1531262609787180860867991680316771269748073533756794398305483516184387546296473469848450211772448883729095057404330911524426017810652694845332263347490945822231265501962147111722217510741055899887603501004206654413508214414176106356079753301333035606798590742625315895379546,
  24302518880344210293961212051453958820655262306030255910421514398833051057633580085531292376076146506822371709870770566453275093176000536616939648993477690391817708809762523030603832230274029051714205393091536965405053342227369548,
  18283183138941825919292156280239991109600756272838405341389492458219887421294869096605162425160905525309620296838991276533671263391847229696542801552478843595967382473122959943378034863846210112,
  45650753610792264402139884963306071462107102010209345456822322301273696173540400053937412500249251174619085660579300895882607033132298754430729849506198911203205398255897923206080060,
  14084852167360713166230641882724598914840389287164864151583788454130320066428598828676422379160097562220662035026853338784853419634279602203279083135031946402357,
  42631185764313686607538864404127850112161452283087607380021944818869598273582856428128135819343312792653511315735090946219707998420524,
  29169441058855358715125019383139811065759231027169495944825117750704320256595833390620,
  76127182029446839751343117176330
]
def atlas21Chunk_34 : List Nat := [
  81460876340364698143874315523790053832249765278340212084979630846636436387479625054936982736408996347547607974987031388143081778226549269352785208589839571713294666326272069039209526484016295304440166982546488848041725527148261660117228944982946591446426744960055766763493862891256390452692620024706212245253876976225481573227241598057197176366468586277022497964378703167414276344447,
  35518171134888244962179581478519448910956920525149503945468277146301469251093810271159167943885012330777095872570741275296269014817686789448810335234384144634488986634066584346348027854320555226845012739597366204811276157522969771599718018941587067509167107187110235278057422428,
  565487079250960923127521537206569948328919795359087327619313057952633103961503860493077558511547136984096952356089923388534815336329052803116222806304417633230278638754391184316167567128874366889444723717690812825030750883329827949239788757876732180666108282860591891521267007872082622030581929613593471071836365782549232383816489793899904742273313583133375477536789978180576280775235486536825619265666488900549710292216654038939335272547482123012775930249508505,
  64261300649956999005235332475584383830161338477384608406032848395890192132596795004849303276033199030927335053545980113953538461010635056346178708164038353623024524737181392203188601301988415765814985706147214803336777681152977770493420362865825729647031920382140128430995133063247420655197109782375412087960310475224599343558032002009217690229969566325,
  47211747431573152700434426175627870596156366081359510911596972326192205703113284299493359052617172596015707036619730372901348071416625405294085574513684677723057486975676801062474189395903472222966386663779851168903509008001550178571592192295019863931815961879138001220310947201720541600112505019457771214997336680,
  146327232141726977175711806050381474225820888300538942267749961180761161663345056850175062093585841075322197753560536294470144741325005383577124786071994717486144092779086049553038614250586285548897706134299030113836098598218733805063744381473259518960113435486160256139180653327923957206624,
  24302518880344210230839580946518431273486220581833907699184315798867216118238042279457786810810067344616787348286112893684964707551962993865289039450150365429008996759778395169947068500552508638853072953758561204402225884182875724,
  17027541193125607370671030394956461255998123691266780105782200077753409204347868540179649177453095251660062775459548940807771495985694838588673329923495282527757757221490355725601199677,
  82818278423028540657076283577645694161835039627078440763522948059725289885120480645577303266783698643934881440977938114839826567812565031112819140100292917704373700208472047357596132294439256136880139083956247755065928,
  56666565611433118587517867103163850331286648337480116946613452118762503868179374347055571461754494444373815840440729853061858532335009475945438579313361850052503639428664,
  363455413625697393842717068614977522039903227704737878651847066692861232574394079585080114928328302632046141478652708167784152797548076,
  7784906143651825426644380111934044351234611994165866371045401459125264254926010197532,
  3721691713064298417114589705,
  5638863123413509
]
def atlas21Chunk_35 : List Nat := [
  72351792415372437625181055467916834734745356798617436829405667826581201893891212125966395995683532598533206507055187364031352234923443225557106579620316490595573878756505079923716493294895290230829541156933228349525223762390761367270255633698184761917804906313872086800218714079981373843007767974209787893072683777495197126440404780342769427482496975574960056012115578,
  39052643104941812950528170302035200800110161349005800668835778000219023806717970504834424084291866511371579954605628937092773784238133862920715030588440546447624195183456856583594119519651952727464944211208690605329811242320139663217055188045779428717027291293490465450299261932237848854112,
  134044243261449318269876081721072522531445982596673618983316349388577604955827266573011195643252194404651194193604439030876860755927812198742665975869400915447390674224543893705567937238610516207347344812187918966284735702888105335059782759537346017042190053009127111692967235251497674094909909972010549687977054520774291819591715469516930144617418697442061658951784360186745173666541856904680631207307526993720226121820933840403692009795000209044,
  3682545095162456163903467797338607555145560065267695375771135862267683187633170380491608483722022139058536540287420970757300629827657497584640002173072785008483778712915357595891862982978834458908714873470924228452790957795265272446209108163512574829192006108768835855996898294611054295469617430395687087211196557141122254032922792702609229087494565677666331736137126276105281183023743,
  1399990043309328309498627754303987026780114261942033318106096334495569343542425983165647506562228331053825581245895627179650400113786862206361264510917328742700305516093360693191673182985408070267709106429390350947985120098682705781906785616005841896871602501849217426095480834862029487711,
  4491521501416914774627373101120661494345120527046618536854655628198702860324032601953468590593916536354,
  126918642385480896404597981860078496508234790846957100820948465568651427552529092328743600043567350252349494751689218072694232293827421644289048348542821566980875380003415923873239134610076446880508031658022743148228204490393863377726759199310608513622778182511286793801306,
  687268197309170478766209774886272701488210381786078781293675086388435957432783626693170717770294791743896513133265164263520053092325054102832428656353766411694917036295598246561916345007824844110401,
  91059660118510089061567741169461794073676704395562480411137108905478854348982287716494204050101746888094685322915225227595898973932771653254165037442491706133830707009897259774339476618299123684447094151855980609165972773248450124,
  399623453459589911487206803835473017071744913919152725263897526768575633883943951730681828548135254264151325855255923176126565704334374061540902448,
  429092415830879181852271986215510993253398522734274035759428211741579227008502183045070263348930019712293622435840854937938011914227554102910441192679096883,
  3001195040901860883409570430838709539914668580598289,
  162438961380643548245819816350240533348278204492911995122630164,
  6084226816020591407020552
]
def atlas21Chunk_36 : List Nat := [
  72351792415372437625181055467916834734745356798617436829405667826581200912895666249209685584612064047985259999481176904913035586121224745898170832424829884686393083124491909142406960553117083266713647114585035357366339063444181618795358494459166941205048805737903769078166089376160955027550526964858061331941625837754580419184394431182611263006405460085290625702825594,
  33872767577064747700979813719853126600186882208811663121492379993874082384161698027737025206738897197159516115780111558635621748818014328496545757778088947621320400017298053186231667549644058265633528508411159770970133924574026034218432342455050429172091323345350955109978,
  22103012495601196095293230076120029368428783330028754298202300927911936246870957175732005399225223039741330004142308474654392800825674559908080969731597850703876863050662227897202463767923300320952439495898110766353992,
  72351792415372437625181055467916834734745356798617436829405667826581200912895666249209685584612064047985259999481176904913035586121224745898170835811242161346339801459234062481185809085636922912231931487272342957478754167550937678323575776332126966425742729696495854957105321586722994659962878933817493904289433480371524939383796475711115899759526516553372895740444282,
  13117540585251107576016703274538247813663866368446881346835939431366835537020462798546768374470334359817121208216849205419332210457937584108821408262706,
  345928987571470814740050942656542431774224589941878425731609260137024396621480451922717904684820653661906874429039299500801124077378084869690914598433335704358850486537369578766672434975239785176942825610189723896343154672006517355869391641646754478766129747319569397636211012188,
  853724333939082307320170785833213414501151783420998536087547122496671944183273595302968516887044716684354684135736834364605200767459596074927580500013380943257278986325653044591660466473113797562904114657349990451760711762474255487384684111,
  82818278423028540657076283577643146508394547607790784864892041600642905773883997177567071858738362731405553285142252642439692765893574655265800354257566481448202625922784368301244569687715271714428190823283560783057480,
  45650753610792264402139884963306071462107102010209345456822319719023818086631810398018240497237376844913292831355788066182725229819621143241246982138681807270573219089832733808004668,
  15123494628289086860168080562024647008569985719500755513307700196885946899297626082750369352375392958070805163131205189411923487173146106387370927411684328851199315951160,
  2795080692415927428211758649348358944645646,
  327978523145173020954197247638526281959988697180554520381404973300907038219488370964919380645083338224308402552367795420712,
  6094859064898072252255752
]
def atlas21Chunk_37 : List Nat := [
  1306303273606496544604696104060348204334784065861195389709631614213690215045644068308483563378169745803159817882054779198104830568578873537720835187647368419598252258526126828843243409831330758359144031291609032269032328031948622495821948456351872284165542537750252825021814879221070175488318209174433904343322275977465680316828353787504456508000009686047019453069657781150500845641145384296695139583479177625494829687534487797747294112493883333777887441714296771604536730717390006137861623531562458306729706744334820193519284797033814859685869575884873877474426138347826079209289067067032014775667042838913693608205539371094554676594259608221295910783404702760315229648862681638696955886027144904067845251723385726129706723821859374836,
  16950833376625469765350204359346433785059069138398048454972505147784990697553475571775568782642161845676451000111582668748715786130655710072701413581937783091709548235020767710978301003851053981765575304749754590017600101074710644961399501377090499739363098333703504399962,
  22103012161409615456525384766516836308311689050976567149712632382466366230919673336655743674403976122931011709926250117721061201066607149788523434465263451988708635058879775049129497589516249050955260128357548021517896,
  89567180745053834856409005929640358847105625302425558121563893798855597566326810289223398070629833192812008957575277994283122072016464235452737971850037970107349058143112717625642299291026995386140337018453741541512972043111016706974005587703309597143141099151913086489171715826964208799041498175916828719768733289355991712167795746463055884958029666696802811177113453178862056349595298907841155,
  46105222101145656934017994312136592379058951251327647374606418287297075881946567487746275725590336103195783541468745085465031228922355515471943799623840261582861761250340972266121340844588183117018417958381969793372853656483489439406191657785719543476910563020245998146294958565767725216626266417579503104320103,
  2658288415133322553131061377743709352502327402844579580534601228248801650045717972964001978032879189725260467154383815477516083375118550284659734586959356780624820146610032045232885966296621750822914626339481506660935759809697857754049557401959928359654225958252460242521,
  28018896633262753116106546754825923450653472208585537999685263195336774409555732706194859874453942243333678294567375110938830212595432645424349034319132100442029345495935637930678295148492137126865361325594155192987747917441318076084911788108139090,
  7784905955312845581379711420539488022380171330441029183580527571370920598197319503388,
  16628458196411725947920928120074669195310667667252714947052929763431063676120965371051317947750163080226793951477694714898162841010932633886607437991623413468885139512279201829531196,
  15123494628289086860168080562024647008569985719500755513307700196887258318577920019216713149839911781993346539559747319772363362426552756654804714066261564012974609272376,
  33538876862666531671860913706433977825608380609978899441802298809960805053694029791380996625259339542109900076341968615435767872932308913519151,
  162438961380643548245819816350240533348278077535312599645687316,
  25716502706302163671592645351079609634457615548865853593888276,
  6094859064898072260655624
]
def atlas21Chunk_38 : List Nat := [
  79551637051137399773514165172727991674970282893115564234078080161300970445261473559447454314655144280780648337932106055408302132665002973126538361823791158725267999701496581271712957279203110938585382064107530476526756864853364349231960106586698476106233063453867711958407011665406460045421945863186524042650941759288092094719402815936369071130290018399353159891870735479569649278,
  29379942556120124554242511415042277307825282190594364599329681853283754278700180094366490072184710056864550020437120215571254041842487615523319491700971485076571234095503630193908686942333495017323025680485582953107218453885101375251280192617120503172692,
  526650882559792067043037654093082383112785257771796750629482280022871192719310246392693779967687820929206168483259565876967285351391061199155729017574896711838248634479626889153411969356617831323821694675345978709531991524310113380440860017000162843615353044605052122358709519883567486825064926421238195502766792850310414772933262172618155645835901678028529719896180216292803808719932872207270397509138152310891530334330744890568299470537166431553851030,
  62755179436757233332565537553906962796046426251348358046247529142768490120429131618191647043031435014193112636891278182624558793793732109728003651653576486638649141232173900390708408285225152518125899264468475453769347330355741470703121816674015118866859519496077741798701060187413040049935204938230967089189528263581720526284242863151338657944506996,
  55737794765597515609313455189978484633287118804601731947785460907725012972769827861941925045705919680350327376861473362750791334977135912490660769454185550010086503148000270138110672832867992066051367331520176880587101463479475357872294468781895304058148302622715803611256640822800394201406836881139998159142717958995289566130656385647,
  139548523084380128074371152925859427966903967071627108686242369045918988368897713774355600389414836702515198875826713893965454901683467580918451837376607746034640150484179941197331102104825117685083241254222013016322651071880587786283243444226381701089510467446300383699006033059909214,
  9411374040337245142988842335037280653724697958198024378422732472609395571947098050323023781191658709231103524,
  909376111447123476804649415564209022937857669187123163726712760674777653616811261840771863292180126853746359976105153757524745969315997530232966873474139702729725967901905819572130836272503583508598584594483618894801064868490741855700638444918559011411,
  7250258657441330683771252092476457378249774994739358484354361492554583212569,
  15123494856952245421046379543034997175271095466403805616903174411943654603974613762973134533534809393665814406740694177868298695448123541515581160255358559078965454048824,
  4491521501416914774612179306436598088433980878783477173902866393566301279541664886934122992733459056162,
  7784906143651825426644380111934044351234611994165866371045401459125264254926004946460,
  20773625450459973385193518555292171
]
def atlas21Chunk_39 : List Nat := [
  64261300649956998254150577094433703453177349067670593856742933571191501343016764752181153549652255772376225561306548935041592477288196790723201741505908217454554029073679124847658311994840662186952462739373916661368086564206413244563334616139886790365410104674310274718924324292820574541312381152918946490022573607451704577011565217410422384974808894069,
  35518172340923370414340739547931038182976515385080185480143470326462150615051946892469573222263332646970989830509568030488410389792042502168378281030142910084169519310083870335273319910997941695931381082907097919823776325171424056095726750011490177245114301088762775410759974492,
  25483038808005393003397087656598751234877210481634751679267724711019064224658965834647079272642963536265730931263198463595338053731925836233864803588525194668020145308161077785289599281617956537861294203660454935747953074304314333953614,
  2249697262177551127692237886256414628836516361518745835310024165098019153924371353386785725565436628140297479494451405255981797951927701788825494895301292694666732424102285757991643824478078865000639462083292329718029078111145462563107632835905734393857802829632175602710516674187910377289267880172594348073489538333180396166789504225726858193184371,
  47211747431573152424528934976489902972549079266687890086987874152067342452264485598468940242457276096473044223253270111883586127497108530644395281213261928121150549345903652769365334558156272479624764858893745310163470808529346971444099729762367464055375740002916460869679268957392577662460544755685553404477482600,
  112420704790157153862793246756397277217296167132457671549931102678836971541339021844936664309815318330786843628276927856639670090151721001258405037600567070720357283873756626755036434916356937251496592336409546234846261068676033994184352135643091012508269780086738324977532678521233637303979621986,
  29379942556120124821325303870090648777422384322425531503941537884941314300326337817428513110163038684790180025357641703576290451920880874957200788707738204179958318611167211224969922737361521359321379907990503137243026403625278529768107498711928918785620,
  162058933982778880275242799056682553740199968889531470651873463037528023179553383958398952369857516597886456892993541171884483216252875764835305004597618976055113606284010595753964751011014585085148492686328717299594565783114,
  7784905955312845596544681420910488070143162313793986324135291310275620663511561635356,
  13117540585251107377271593228777747630320325737247581408984316768845465208313166789589243437168879789195111211831395690002055570813657540576973592464946,
  10347915096812231704799141609222577658826533959877588011146140365741848681360733871326024584411263665162027245093013544488,
  327978523145173020954197247638526281959988697180554520381404973300907038219488370964919380645083338224308402745881854491176,
  85749025347862378393359339514510859
]
def atlas21Chunk_40 : List Nat := [
  75866353083741569844936358674486129423918968914079783482416873724046256064588675324207003752797212681662183170222628535415379003083844555491081101980188187621429993080750540766200656299639785912906727105015748074875977691948320018072236252846396624075297381764334409763643489571512714540587856841278283333810366028792192035398612289396850743429483420498641421531067696811644,
  35518171134888244754611359868641020363716842214369067047614607737960101316575914700408137995066228338752999817576389351978983257712007036445197605347164509654345560624558697040608834886496674523029086354318605875288081693589003650616052230614620968327246670723209993888369052252,
  6881986949424066043044132851815645663798405481728927674639795154396052541471127833327511661720105451133569875957434941560812558959950866809071200731648070395015082418911134887406573132958529947812682947914697640924964771996915944856204724077656554391311571040044450164417629236135153650700521578055451253830471835299626006176812828949316976783228152243245802891303411657643087093125590024348631611882806473380769270323384905963444064276522035210184775948124459611344619410377289580745615285771065859509927,
  49505105274809250155295642789672502005787548567887220484257770521963543710372711141421936186059174676717031136732209157427034504547466697331398703199899605733421425987312081024721912640273578869139860944710147781735183887460452004446454864775508370661687414184687888257649916025918431126830982620346734190601972486245994,
  13117540902601660673906793989491161078042564950528938316631654269665493824267047267089032183654007270868838302746345359531717477834982474494716990233138,
  28691350152461059029430902127197474110080699283360001832876598196631119509666066222541679431646757049729699635988531431124332680245995504329300744908560818916736987155521539598995094731564394579823031198046839357172490054660924150466811148356019980883,
  110084374242599370226183467611698413742902713906056778115814550283276895210106017113302495667017368098561170434880901453691514391357289380891711879097887566095039249541186441906700287508144818052032904556750948700781277168353518797955456991940815502720596,
  566101538305020922195608900332908821469343534010816325351500527142220106527047223958467780887716572155310803299223462069975237466302182444044716087118773113473935292006176594053198874883858352511412032123922980800071,
  7784906143651825426644380111934044351234611994165866371045401460143112474597240351260,
  3222508637397718709957344506537481438391591365615533722446356,
  11377652972183861510370979702105583210652294651301491128600192794140337105668187518111433664036285708404758155545716136423471120911916,
  6439523374147247317127953051645545701774616355363640848694804,
  24128396064466913709617207656629343379420709276316380994485780,
  79860003057739118480551432
]
def atlas21Chunk_41 : List Nat := [
  4451628497185754419842775895294370680823138584500351954736876363116279899690908544668737075717578938538724731002543799302171458422700408851452709665400365815410264729221456056635931536681470661192127955429678784689007153627629650697221874536782579428194669212754742615154701592741845531483147207012902958659861679827027866691277567942276622123840458526200431787377363980649098499757526469256584868708112966416788918914975211261645027414890551435513674195400235511265614791306627400587159528573701148549752871779630035612138383151003877858398475698112865527663186504549918216955061342634887361195371904593191032539923216031153769061549462592124454249801500316555290634442509092624116868974180804646296233327748701315078819568,
  29379942556120124554242511415042277307825282190594364599329681853283754677053722190514359402429146243004704398960457911765296544392419767275523972155854851277384209230277873943621226417659435594508507204737520745436528641944486223145892558965306512379476,
  210352337998759477631577948731559842668469245045981706970733444273505015411029003111706424592193459034371500975617744212694625095632998120778941004975050697627983647793028989201052596140636869770335609595282954216258889435243142902575127919720924670792887969973001663420724516378711323601743378777671902862373212143340672037227773198567783733484451671757539535899121718976204486255108019346159452706624927825562739009882673393587821603844747945450816394204399970539628736870021402303231855540483803439783,
  49505105274809250155295642789672502005787548567887220484257770521963543710372711141421936186059174676717031136732209157427034504547466697331398703199899605733421425987312081024721912640273578869139860944710147781735183887460452004446456784678575827486639809516015134710931339355272433147093758917020610091090715751747178,
  15123494628289086856894689954128506720108514552751070038207321750041138080538084259589644881022087553686589841098812502285259652837936850265523139620042576155821907917368,
  244009307159685251429333028941027523736692663574943950048969572157103640526963569966916901672346534565216278439530022,
  22633484453283446183392044204710013066097406955464050090332994608984376357527058651234295569431173155850145695610689526845957239322364830055217863054459626219996911296399797341417364990593892570318845466795877521303532105,
  195788868469417128689646041865257125066451065581329224719416643028748600422597483544494472392070396391934543274038638205222813383684344111551469401048006666766005332518520552300396930711841742385292497542724,
  15123494628289086771786365394347214361267198276308445963392302942904374534867757196555939598778370131235685681002131991088377826932582585368260876090230315016209947430456,
  7424264865219922636251142585379984135285730502802930561553843787869216879676954,
  13117540585251107453930511303010492646864750091850699003938763608021667651947206340039501451769178961754124451603196487834940834779278408196539501525554,
  162438961380643548245819816350240533348278204493061528708189716,
  162438961380643548245819816350240533348278204493061528716589588,
  252418395255652869
]
def atlas21Chunk_42 : List Nat := [
  2665112701843816238473576013648092755830427901175170542304688854840937595452512322498071186275471224205048383759331829778769890358129865421994520387130097946395529794875745978553613538326563882976151726346265119120849185027495661045610678301651708297460368094163951718357884112319186219294674930125556707272708394061353447099732566209056392112962857262753859615111744501534015409372799,
  39052642160147511482213903188277340050560714168419395828840759743700228554290566249202823554984946586164781552379187973187449270096632131343899254859263556049429503998700873835903470897652603789240933714042924879150072254492823410172551184509386488808032900643923115337055470955527311199840,
  12161626511201855658237444111098167848498087541557021000402033311700146300259790798897127141974348535684194566239917549180678820445915128405887796991664818536029342360521328411019052132025562954124953912267151147069138730089462348,
  67382859627782027744578547212483236277155716087841301053642831739622474176850430379140664748773924289381089489273973897070015312686775600875909274110566797877806143133769382140725615675786022109752226602406398333856231408484662412324012411979050100434547028865636505973588676239308294286720400976549512617683677891093825956638591536003577445218840241450518135,
  213857489361233101277729925290252414314691461229451062282635514729310499999675840988710271550128688671892261549923448501641363004151731639582848207381588363340523182322741295536179314420649183370850255776823981958241191869544920238737650334263749688470709985394098062946976396498267552946970091227876177050979856154125621774689109595393648,
  26094630950375230108877488013378955596111270223675373180442777479445263714108609404688445884965295513126681843762639992309052809320568769212051566786822118860851935697631871402545262965297706761799002077733682383694769563710663046310094415,
  1266630743543308054955602023848763446866918590225065712998486138327426145328623219171734869211291686787063130364972763985452937208847717936441153627173785265372076403663988588793584368332206657341166698605961109517310219445995910475798044990010835538,
  100121155121632337091963079375726387063789583323136077027961476331781640869997131936154912299196863579350129974613015172707177870732263004059305258338755682146510196165303104615210186712292048230373238259392163230316585087533368526338905442896,
  113546467660092477817322964725197717228738824714605891122749243616045662880017208920075311528394020191371167922666739516057066987277568028087174352204953584395528415303330535655995,
  3222508637397718709957344506537481438391661768215873438361108,
  3001195040901860883419722790399083344630582042239505,
  3222508637397718709946443493465221831194177046087080136943124,
  22471319944101305408046774246384709495511566546255377
]
def atlas21Chunk_43 : List Nat := [
  69000046172497213633447571441580411759713541790988332179419443240518609004164932525060979744737062612022949151853598355424200238379712168799488701534017479954336516885876373547564506813303124350928379445704422037962224045573942564017873022884413805805310189805325044229086659519667815144864188631638743327271624093828804457551348785133680003683236417198452915832,
  29379942556120124554242511415042277307825282190594364599329681853283754278700180094366490072184710056864550020437123157814229766929062698440532706814644506437504518582174478889834165040586937598558907019983565853980106495182072177287630362769157932453460,
  178175360816921991939625013778170928643421376809279453672272672308489333108647509229464931183689467574697447547962307475757639326867931487306972364477673687785796031493887134604734353063519154414121845696957309080449248358788944145993137202445121345404062153749565493201745636527933199878665922202566996224358599082495636623966851276553585931876188840356648343140670205385649908072423236198132721477054693952955365597462760402220859107403224061419277544612993417870634211516056866464,
  3035382479129577735326808164952763576565622751113401995045590510056046449125815285845477547049902513545041941778585467342079196812000844935059725974926379213385721995689088166012980746964450642493026146644883741963728842037361886119506341693209162629247106987485441942470632347432432508070133993040627746688000190931977595284200021692403957361,
  1913025339113974632815334374206695409471618265666621180686787566854196806879812575300653213935075511240044723865633737397612253257474945958640985798197677702295586682465465767854906230150841571573780298274775008539464125968659274807063016182597507205326504820265825546372538568553329352069540543456505320132704570937018911730852292515522667039576691,
  28018896633262753061525832572023656184983522596926083182649309018405679968547992796293726036247930580963659305989380088397268335192191710971183293415159481363174201125561844677067363549139169854129992768867784523820356138444051522553603349354122834,
  26094631739397522435478617760357121264514263533193985719570150104083521766050781014678609175186394661136108473613515226721626167021492056303477558874649799340052627007507889336064944605238382078534492874733980857374170096267915601537425999,
  100121155121632337091963079375726387063789583323136077027961476331781640869997131936154912299196863579350129974613015172707177873166029199628516651702521729814601401017005177508301587842981984913405104790462750298916435553258100827431799196240,
  7424264865219922592863732547234959410244063262975011809223683582837842876829210,
  11930333951205885272344670729117898261431550918613482569191232205108907610370516172210480108954250779012522623539256074426180597834317825582,
  8975385704362149374951212248837738660549829443166756037161571952227489794727264853182030909054069507618,
  4491521501416914774612179306436598088433980878783477173902866393566301279541664886856794972171154762274,
  76127182029446839661183159516682
]
def atlas21Chunk_44 : List Nat := [
  2423905881954684662990599475641004351773906729408891389816461792034658715649595544617178517251405741449205728494536587985539781910238039401514943517331719655335773309048587160353793968467074485466720694918208318195728847992991778524456711512950012818201110434678368363491139564138562690727371709841060426035899940017182822975639797922718928123652274064401226146502944631419,
  29379942556120124554242511415042277307825282190594364599329681853283754278700180094366490072184710056864550020437123157814229766929062698440532706814642292939969201033884832724052516404333664498601929934333725252588303365660076621694305562211531498720852,
  225864109914896187080902309278038298662483090929115103878249113589995193433871348291483627732934298469813481170222529808223706830375519702710636848224188844266937134769116899127030522073542257771381835038168549020838441324306247339485228987809172080435793746982681830790776335316656775901293837010925624632081961156020100083565124081187515104314423286354465398266400148940092060089849700581794525422838106901992719842573508087521877290350030034783093475556583690550031585088013300300084288252464937728101029252778,
  3108231658628687600974651560911629902403197697140123642926684682297391563904834852705769008179100173870122948381271518558289097535488865213501159398324612314506979323585626281997292284891597457912858774164360951770858334246258571386374493893846182532349037555185092549089927523770810888263817208873602812608512195514345057571020822213021652552306,
  51909865268638384189719045097159796119345215346195270513540004076679889987027488571782379848023706400365372659353210718491840991342230486632777700553514305591596742177872746296986886015900692069467141611439432463982857236161258814422100561711144524441668337776954663906691638932455896106549534932132797722939691151771990659692,
  27362203743420657339947799565259690869778781453696816609116126273569117606026108685167364812559507039758352767256731502528024130117978836027064678340133026349916809131901952435210969533246166094708606528415662980182961299592220654025573703266897,
  195917229591004038580248889445892616494289396665752930227528468471309797116125333278820054790571878094163185081357156909886961826277220818327837729428772966924058250571769446088911286025076810190709763310681741596214608285571384951881487298024455762,
  18283183138941825919292156280239991109600756272838405341389492458219887421294869096605162425160905525309620296838991276533671263391847229696542801552477466133030461338174054623304182433646120512,
  7784905955312845581379711420539488022380171330441029183580527571370920492644199054876,
  100849522208872313393366728395859259518320194283985361425547860761793883881425068089821294428881888364355884110531263420240334239326593269545252843615257743967682102,
  10347915096812231704799141609424244243793777651536848796786391898549788589360275653335914888917873857649063352751651233320,
  229877244517289628233722886323721715403500485552516001750214588888242691125430753695333832773488635425,
  6073554169804975008386568,
  5648766253702661
]
def atlas21Chunk_45 : List Nat := [
  59847999969457274474767014486504867969434411429519473693406285479346306518891026265222863016968040664159133535315029006969676612063898532962314842996712186832733514482542215607600576465053824334581580067416986554164865040822492073879663576323204660104221081339675174018960827788178560268387516295602688928023049539373778438434825034954008706674,
  29379942556120124554242511415042277307825282190594364599329681853283754677053722190514359402429146243004704398960460854008272269478994850192737187269527872638317493716948722639546704515912878175744388544235503646309416683241457025182242729117343941660244,
  22633485221813367392160980084259441850163986316391494411015973802869002045010595571669264970392824326660228874338005909712675565816572295409733406578287173284062548755332557780561202602698365520910675879742717150663242313,
  79551637051137400341723987233457967646815256748050123044858755782065526999182134816755683167093090084886605379899362939151716453537645388618615857589978582496671935572172035810765604698157713987554087421470105352406630487303191460536268534883143829245167884385667925711109332524720428211894750077006231748877971654610674822767281511680836009450982310570360708081333615678545775230,
  13754738236720265219841325672742970600378230348088178358700174763495603410453676325614668042818683481910697485013944451900302952714491062478232908263074053684,
  102246035376226385654075099188409946889165591649050540172475941907429816220736958571193703673830276175783040915372955948114095090342490040037232609029676560312834484533374622292318631404083987264581621581246096170476686046346034340044163523673970314583375311564612570671245228842266206,
  57869205215591824669422828922154916931240683737644645234106623577970309015126157387891833549120302536824767939478232807242104508956063968421556247350192954344832625667532323837350132911457365323373434944850034246,
  795092744696030679457048686065909838770657576081341631792063938916355319491842384732299034378532987725319977976136686619934812902900945465012994129223172500037848005374570418700259613313818161900065946073597288179919786530057206348,
  7784905955312845552734681219449444797111704303492269982685367457759832252504693424668,
  406157934734716121742451025866643118700708208262026886394388808870752615141335115098708188497879065016644181131135513869737539028209380363361758690711084410460257019194518073,
  30503430810009860278311580106013010144852814280828002013084806165446643878164120098894640653621064767916064500993835827129034157611,
  34437197611705965418212595518166428524278933573825562713016390918273333462073560282549462092886605019409955,
  3730163638534566560627960329,
  5656472508216837
]
def atlas21Chunk_46 : List Nat := [
  29949530197038180556272576815818436686920704308404334185783086097058901682463423993889828935141001539804988181066890291265938122621393445680891732487680310797190127312210174891689344701546242975596695457932872407878443361109876179229731816191902318473837926169075105619874997264638199128378604449694971617211620389457877235404998690477313101426,
  35518171134888244754611359868641020363716842214369067047614607737960101316575914700408137995066228338752999817576389351978983257712007036445197605347164509654345558190792501471397441522730626854937881502616532982196680562899066967584185699544033899727396204998477692795475298908,
  195905881001390028483549450414283145528689781489445909208872506767228546269821713134696969987286228954362361424172416524563295675151672281382933867061094556467125403799764804362875886892936237792826206163863032117425498800327728453059677692549109677984063997955067768609439524833422277691880379613953550683316730186877909312264151001835161676794262773724725483862165036368168969334960960998276409089926797985676722406720603729925370235118913335967179678656069343940195115509237297741999883947684,
  15858133503352857543487605243405556261658281345811224213122135041650143788060252126810414017258085415476273961660178820415453981211083178383024261511705677705611972079665121850,
  2053128143059110758199406910852701922918372461102062222447864396609884531445763604582029588288312054754338923893407480290020002542981966819417586682248540067627571722058133720983064409516753226492969561087795571783049152652352214198130113365530320814675489035070597169619815105881225059127668214410323416548231004760177364035565580289766012373655320180,
  28018896633262752958428615358591283310625682893906251789918552926397577646158267795450858819967536181376659800770050225707356133052729984696582758699766424723375964019064003514643647198793354081858428904342616559738759819004808740690245262066425426,
  28018896633262753122171070552875564798480329727943105972502011073529385735002589226579224388606396122990128676839126453468780171243816779737395040590470033075910046208291008401133851083241792332325462211132163543597183879187540390792075094591909458,
  18283183138941825919292156280239991109600756272838405341389492458219887421294869096605162425160905525309620296838991276533671263391847229696542801552478843595967382473122959943378034863837810240,
  462919228938157625648262859153768861039281883438669220866056186754288730194895272172751401929871664193072816194578803419812387205480186099437317696438309778518535342701100073112697109962246017888833,
  100849522208872313393366728395859259518320191701735483338639271105874711878413193760115501599658375534656002307218585809050851371959076165612620633289873083613580854,
  29788506650400254178038652447278330219582826446121095715903131020943988162269648534076797513301821062418031739251792799930697258,
  36976659377041607059832515131450246099224890420334298365300608126483844002127099439958614797834920698708763458157094,
  19490763121609183505840759287424523
]
def atlas21Chunk_47 : List Nat := [
  62755176415973631406394600074884234332145120340664557093886418670224188056177753985494364411011156145485931658117345536404877949064189842269056490004414970799295071466368536113849960096421871260844585033903892682283790108672890504408614913393819090202852131511787565628435310665990682956716413836795094383067690556062935074063369687527786861138296436,
  39052642160147511253990229971430409837115868752667485246345219851880236264330264662921879178512501777667211171426446911619165688628380162061824975673238091596106354474307824224201104384976097666133848688954544168385029516686698011299593771117480251703419169608381008378101337348584448736864,
  231284841559503371519403731629264437075963079130701170599310175305764485243480464914498900064399627125181782170805838026449070802105497432876802473441589058055556029428215965655497221074810214666506613593461206177512470885258204829614476193262310038583852850230406966466896830451576881245368566582775557931235661575130165023050431404350658929848621216485044432344037893235685630002949025956485738107890148278734652671102543823188859402860766395272643807463287256800964320038152945358671259561484701895175238060989099,
  298073836190145806470236390774010662232288593236236945649153810730590601146457185814654325837410906644137076387303420394628715478140499027021950575090990172770279646883211169532194575355744711840503783116110289867483757079901597245613720490823417436584428035005343124347340729054811133178048479093889685235372703939174927825468226214530715631523200100884620675618543063911196790398,
  50693229027817793038878749202902767713828433265554605848397351026255831104908636791098547333336609590651576015135536511252931936703258463686016302248559031804767531091784139915135413350861192218918247883291326232519451179027917047188105442017642063671530650429233553780129389238542834203302419931906977876488899388331861611,
  43332221339216411451935570018482505259114020105276222730216973897694316506216660569583754960129199008933489995177232690942316074,
  215272137471229988839488789408544304842595623284777023585005890049684896414931960626048491462839614011677506952881335534542878688265051634258876645950949570495990524858534678127119970617891400568956607565924872801488456,
  84805917105181225632846114383506582024596016750377763701649450599058335512457213109828681583348083436959286563985666705858245392275020446992179562759748077002959488944931193140474439360220438235574467403042366241851146825,
  15858133503352857509163616942551321154351089635872699660901595391718039727266603950585957070669305602292794725409951769288870446766908218685622145243137080539078239750597918266,
  579487890929398340701009409819279736732936195242405983010449650413842267653308048516827782484694529193115164689658368849197458979914576881519462516673070151924684480414494398422469416776588980800,
  265030418623749622873354444229365225788006026726083909194201146621389877986017795006395071819985846625406094235817486887,
  4183055368640380701620298723165502854095754100739468982352750742404070943167121044298748479007,
  6084179494391431710117384,
  5666377782840837
]
def atlas21Chunk_48 : List Nat := [
  51909865268638384290839283933823633463220684527120910106501075982838444809647775957827648158233185145813237641230112949458210132638671843445198202301895668651279717381520403148630511819031926402042459241793286496587230707822444657791723199722885469870203145402179797573856408154756548350351812895760721779560298590750283665004,
  29379942556120124554242511415042277307825282190594364599329681853283754677053722190514359402429146243004704398960460854008272269478994850192737187269525659140782176168659076473765055879659605075787411458585663044917613553719461469588917928559717507927636,
  26720902093184235689326353600383343509367774098842424664539543533003857823426787519501620110690625256274754932296474387409335443103167434327153184061865674268000946030306458671910241363788554443053119508906656973860622237808904016571246730832,
  3337438330550512363396706544777700594219351478759835943941623109042861728269389937163063750164897939370022953699164327776027185907069718866034884318471811770671585639637116584214110981040631496733116213225645004148817457859179343616039957820655262407721394589148941931268628319401473841123451283058531269461794082737817480281692907184989585408842690215541,
  47211747431573152700434426175627870596156366081359510911596972326192205703113284299493359052617172596015707036619730372901348071416625405294085574513684677721081331139860937315885263701778049111608175477332641444707875652763213796388105311348726766866145604117348904789750126564619235598390068188126182437340319336,
  43332221339216411451935570018482505259114020105276222730216973897694316506216660569585132423066120143882416530114621310599445034,
  8358979120126077283469974946793591120498243245877321209589557715096790678825744959923608452639,
  29379942556120124617833652476052048234131310224807670288222268763437149176466075001481334354800978607178944844881554480041114803213007928561458224973442011241947156112120128549421373335085716789245220275615518602706114826049205561194436212231479619062356,
  41519118540956937433420430318898135248770906410035736786833076365859431540804335234514147029801621870240790332314452886005460850191976663373904541129997421440360284659256,
  7424264865219922592863732547234959408866600326053876860318534333953053657415194,
  4491521501416914774612179306437516932343906280242099459359544576636824673529013040225840685492754974242,
  190149999931813757304866341015541449169921839723279958625414976151752418535961,
  5585396185617305072075537221926774888217102,
  5676279836239365
]
def atlas21Chunk_49 : List Nat := [
  62755176415973631841050129370687874834141932106820906646516453511611515754489057621923147730501170928639975638228496205032752403330698297213065144691443019796076002317819414699956275229217794140757523060260084128424045089172016163518376763826758002146844037093001174279458300152025744996412130268835192807520456057162668419142709158344296159778638452,
  36370607242125562841271891434003915684819886617753092040159515797812704513120061717666987974538252626715746173512439065903379471173311272395581783280009364105716722313284182370660380522824248552289293045347702993726746785303521046118111251396185157129387117759600881203662269674077,
  21079075523514022647277267599120467492272999727013066004479112911728335577217476818060109767021514924683861866167105094987677929968903436540571843979293157317382958793868102899285204211161327459323190452846331462,
  13754738236720265154358818018580252141423275226058002977419892153924790117314811215579119973266407499813203103886039393556391501688002275090362670925947604532,
  54431438883927762340118837431799430375638528526852051974005723314708692323037335856645280731521305962469521001653952282353300659337670674751451510135601816500014143297736830382697050159114107249939295778586233374481346853146300399892868115996630896588604085525856002797110772654191202700549075585415625089139798295159994199568910958,
  28018897480468988400951733347004650277948731800148394772361205468712430509423066883325580589547774943432147024719631710591852420823785527736806691609133862904622103979033182790096522602887620327814537626231868120578025249652967290672852912148842066,
  4085015008437871778939891647605442911295905339628589185656869851678235401622402508624234014,
  26720902093184235874400932398285157230404715230566154335921544666181320554029605607346196038782217042162465100189039461453185551291317892680309149643779350462826476915476824819934265849371078147052121410516068078543891173126465700777869186640,
  15123494856952245421049304619847504928489140262070461022833789503568030201830844872067285271193782744476767143977285392967338454370748792995743301506456840428280680025656,
  7080330720157549495870363371559040408447045893300154769877306145072835096,
  9411374040337245142988842335037280653724697958198024378422732471378892578737765014757226752635374423520079396,
  5585396185617305072076617404559048507919886,
  6054683175420353436454408,
  5506702268932
]
def atlas21Chunk_50 : List Nat := [
  62755176415973631841050129370687874834141932106820906646516453511611515754489057621923147730501170928639975638228496205032752403330698297213065144691443704709984887438653703323426368458973062271303696978659389456383571954250954853997480823111157939108429609748183719170893684632077559233590927521850988367148740698461522796443390626962126413655719540,
  37243501815936576349462416828420009668165546813936729775589213586447431840270720040305406643332638583457830524371723237190346016148304431774015270843392468878696942303917548916357016022297767288045305116693330669009312570956365512071753907085882277167846492834770958934838742903426654,
  7566824673094443440695981794106217560867420846329054694330175684677200972061741509728512369701495812682242238711797699085148450795279551158224046919137212039192468586487781445543903708541221337623567358799487427968275170733785752580694710424125098350266466345823134679673738356493810269617599402979961448889362242780413966735489304025742964946318385966674228380989096547842083843734153967646046283303687517773589668968748266544935069570551453609159372958943574074713140752392036820272015225736706346574350443310223019,
  72351794603070635544882375395201865689656148124184862815871575996627328494044279690483508919921015230117954859320265167968346497552228774363194821641995971227154897246858612375135747259241476013829683980129168936265350866312410494633025166237024704627973719387969192845068001050940348405751942322571654904422686953811558037819666184659442916554537600019679620789964410,
  1699107822540546160197413860088296119840494805034777297591464033081184942801489312902998930652276775568094468008014652402703828621954814400610610112882950153241867037281900969829445662418657977686980141273997987151979428305156782747665126172085254556988424941246962826089142201448808283129517351457336659209020411466312257997741362798,
  30807102645726215611232806532022495859150826835710461216676261714565808917470827576696692788959672238261626394118461781936771342870143981514343278482676806918590876716634269600313221584122743409594895115799718528805376953913480398847884253899327035969317650006,
  8975385487222089332318015948604453481233987491623995355818576614898363438893604666180987765188506696226,
  8559594619009103177179396430220635341993737260995804401569876904209095550946298301967942274780704,
  8163065546998122442548389003299339909704852518611695521334503964321682933830245541098831390,
  5429916312417173507942152120742698275092338738141292565373002607559510883312690512369160292298439570586517340392289412285728298,
  39703385684931358888315841931749765657450095130845831209397256918267469223940447589679544459188605435316540853635752334626345,
  330560773023259929543853166810529293834318402973383743894234673182710350897099560447786748162187270856562592124330611266088,
  20286743603964817758978045464074
]
def atlas21Chunk_51 : List Nat := [
  54431438883927762964531009050074826390248375710488118022022083007669198193083068175664998637597724456534479387957510262127925854291053828915340374944053963778453188849010698623358604832666686310173694852157563260253145738143976814982477334560143241927407460756526383961280885986678416734057918963336742751159397755253354168494067310,
  39052642160147511253990229971430409837115868752667485246345219851876849852053604829214276696187500068449320666589565692267874702599905937305099645784470940855170269112587093869091527622602440246355534305066776506075721679140771126715953789929718611701551555377770303553040748141755366379104,
  26720902093184235683542773012948916865018341263375797469839967064032341412134871762858754699765143593514016374274151857937523564568338707057680349941536158544840633917873000425010712434810709076863873562905920879084923144133027982446849319504,
  59847999969457274824518776011356577236313934651054913610350054426408308617708585583802328550422136701058872914955744500254811762792519889464547743521433495396751902057437168344268643014641134527671722056079964572153418647886301356770650015359209879200670318735872177148852437320372356687110950639777413022883408391177333471996165097107120631410,
  47211747431573152424528934976489902972549079266687890086987874152067342452264485598468940242457276096473044223253270111883586127497108530644395281213261928119174393510087789022776408864030849368266553672446535585967837453291010589260612848816074361934715382150382402939053119504110520353773528697996624419893546600,
  30085061177467007608661660135477297391750461670203054375139603213757031959578196906395844100358289156576808676635217343156424457879414812825319052242729544233728548199404197880660962183654638029827901626919063897232181764819679045544323492299068969704134229,
  40356275941446806725054578872846910040000472315844355831124795505492311442472655856594215110064669520532237361350313511,
  227251376174097183560331379008505049847711495659261895389267776307746433212387906356637274541283524190277155,
  14422888401307188823160337908622133140262203265476909710652394452807165841719874106807726157666643850727991526045981817595812068945550180329175550689921765787474486,
  6260267284801269850329054961804187608247828989115606903768912893421053880621974159499404694362484936464678282233770526905174993609462203702838832,
  42631185764313686607538864403893988307883318237416285187173363741373679826822405665848339264132028624448979951473101209671689589231148,
  327978523145173020954197247638526281959988697180554520381404973300907038219488370964919380645083338224308402745881846091304,
  19033948360946468267422616491530
]
def atlas21Chunk_52 : List Nat := [
  51909865268638384290839283933823633463220684527120910106501075982838444809647775957147510609776280809461850013874500755194369197997015241833374861239834305489529023456283109269719937052935977210941280413714642790946239461470484629750147541297208767139220498966214654426413119410601750432465495120851259310856062367699956665964,
  47211747431573152690215723790810110097682522361647812445613601057334200560988072800062631036365019923781788568050053021642103410291157330580708716135883908554188800711473692351466833629685502394554705284858799489750347592323527440868831104035336302373993503104782163142613596370823596001660458404396992385704267368,
  23732928594086142803554278268084405540512204706320409216354404338080745980724331668646376343584959711924687565981001324634799072525130286564948412059189984597722157165022481752903655168015079920947325152317677358899435971168843,
  13754738236720265219841325672742970600378230348088178358700174763495603596949912209556541021463482309104337550002561645998346206611093065301897941949557509684,
  59847999969457274824518776011356577236313934651054913610350054426412229357622779059976512732057883965018266238169532233582683534820270999097479470806709890737031428562135033375137200878598944156376902751808559601224253833062512124310857579500089825369080882205652071033822559777022215775392120319072970585604060966951867599808985267886933163634,
  35518171134888244962179581478519448910956920525149503945468277146304549175117450511649874446143968997191860798662851123017611798622612767091518007101594276920067004271731167123263611935307830093118827135165345237651733888277086555575976272295687190556787163556557747021538757212,
  29379942556120124617833652476052048234131310224807670288222268763437149176466075000847308624244902008789665272468426365790775866361195551769529261134533620177528372625266883555470864326785465876984527962085905401394401988889462514104035443077859104098900,
  244009307159685251429333028941027523736692663574943950048969572157103640525586107029995766723420010022139996816816678,
  49017123449026672446802935809674180086123137349241282540503707928216953987647498748741241385692615222366155550997710694660685277691226721685452405127351542848759991975071195757870326305466943,
  16628458196411726066692252296015096672411246481326356701364197018585781617641405337979408964988807124244945731488249684180251074621958661952999245927281278153503142582912417859112508,
  9868540856182319359587804421638269794191135498693119736751877409896431256558030415004837247016333128978527619649062,
  33630075874116259786478057352907566690810755268195046620552858227680507261261137567602552796940540577314,
  76127182029446839751343125576202
]
def atlas21Chunk_53 : List Nat := [
  69000047841804251524173793725500996588646986120366746484637079428258986354457650617398869215521688340236882178161528439880920451674507713289565774962950646381306510391865752423693660672944184275186675568995294064811364039399180874838159110469434828783371751470990119254067584909316670978750176301544503594340859329917384190649515515731417926238434668646565428856,
  40949663305718836999973925749551100120856751419864536400622528489011079088071488468546899277377987023556673943506505706526259822417941237708318028699966070019449842160988344685002913354508568657949394141603781859203038822412234983936067295073783973292519668622429985677467701035228931090490068578,
  20585034891895127104508883425532478077151596441027772390058065687179807396215069794988507938244605908639849871486154288243301894741827978041086140891172520499878872902020300699006113611811420488463558534459973,
  54431438883927762446151092990193050282330092498710335435834472249780805104721226322041908085156773426062268840148468503878690876160693069948277631792680958592856805549928845366728686677294755751331335649761226238474716923832414219187118064987659312077245872857661843571605709489230155421772167689210485937268323396754238246286790254,
  846094340391988377259245971975820242188225519347050239839280923270701003161987818862003086269821099911329342711241502018719824648631075908924503061381307730176525316270648,
  133083842357998016428347733426909575633381690113800634451536062607157111109104386605554338615171073866187905654042457440000493753655069107096210051233351548477134286057740655044689096258104005345465071636043858337721847963820195041138271682460308074005400554129810421854181780060,
  68319898775104023427760978812872291491847687140284221359186025325511543422907750713157283103142715304405534183992325934313590971407128492921485256985063586705000126433193425678050930712121778090900707690242819969609094650575396283981,
  1023866479163223983036768929865738785030461857323150447091458975644790270028892205327478400545429005894411089654950127690218287359307292051234452663860671263528539903539447393454490558090060348839233199870158176832184632586330769534719290439370446393869725066486984280,
  42515577385939903931822520646551690494741408163876594469717070198640057897783639280142486558516860795126569300289999755269591910596584103294878250117117359554928931491293753,
  42515577385939904266991499805123029569561215711287890492433637396332998965086613376257032591331173307815017186233662390858710091959794879864308351589064381457931259537669689,
  8559594619009103129009791795845315719411744062034370090095651709138212082420140120587740106460704,
  229877244517289628233722886323721715403500485552516001750389002864461798410574025318393764760043154977,
  85749025347862378393459395085220363
]
def atlas21Chunk_54 : List Nat := [
  54431438883927762139835080676225395990908883895389839102250594332277893517030885291408470054164391207595266255625600940192886457283656030051420059859730997079835573897564441365466861011603963865656242039601226273739362150829485539252039940332183196100432798029646777667004087368858163489119320998363663355142352465348975273113706094,
  530451476849331051075584173688372106047941222416715413335497533383786867218300629206570110642252483299725463977897063642412420127232398168652821554514187414963108332248824589139101752809680986434355153899322155860430955329707339147591003300562430050446192692693516874005661955110010612690538421084760902789021497792088199979801429385454186854712429100607230717555452780661855436218461480101643620861884994659293758091536886468005807167945380118486579223977747555598955753893623885273849702533308657478017306266179779569094153838006728781622945407555681085041931572417054840233611483380799518866296913824310458017091751630,
  26720902093184235683542773012948916865018341263375795364079726405464910897784931856341228365377371066411665243689894782008009159655983586716031107253200626794843049502436756734061212595753000214050595939028202096264233477030755518075937754704,
  54431438883927762446151092990193050282330092498710335435834472249780805104721226322041908085156773426062268840148468503878690876160693069948277631792680958592856805549928845366728686677294755751331335649761226238474716923832414219187118064987659310157342805400836891176274382242776873998442813687190223160971649520853749503021289070,
  14422888401307188854377823411965033542037894514156788125774659078845482989939890310416629518088106998184936725025200024182301238597051816261723286020895958654093878,
  92992227451965287085909130099398632309353699064604861789553926344005791380129229374864465784258096551441704755573442478738320568130317844120520142765363915605941063278382446214717867338088136240727178537098855571261297252944223841157320600827986466365365987295929177214554,
  1125753099130038387984840017736260032661659658490457414130072223057928888973593855229654195325185572507209435967420089072770960207194885267039419038653866029430291570773227827404667241302424939758299687720898768855351776561169037258273917178219913751191450635538693815413397012060,
  91059660118510089061567741169458992899095339888685172686050072894830789855549782726504160890819379136504853368952662478604303892940975964390678197453174373981650175057838254877149312744020486393145070317171253477800888422432259660,
  39595716992337167511686216858330210269951462476782398756997322101456112195818324923754700078937386449254133912020979813168486665896880328528870224570293496106190390,
  15123494856952245421049304619847504928489140262070461022833789503568030201830844872067285271193782744476767143977285392967338454370748792995743301506456840263353931677240,
  32752809436197784835801673541439431470320684189432518986135057431602348685248075968145504516854823771591699293302703726011492063410457923118,
  27166158947027622456778790227267715209870814371080599673860816052839458227737,
  151283071730885233959015287785083552215507444453483025,
  5516373294596
]
def atlas21Chunk_55 : List Nat := [
  57075500459153437447088981639248444782556471491866029367780737329872425668438516219904259252950798703249810137706512928252040636818427934135959380647119040867568876321255844444531100287095198180839273506240810939935129783521939617891931548461160544586820906387207200192310750313160282790289831771638310454257400885751088592524995838623344,
  45024630958150055336502966858377364132451133028686418616283296730109630940915679579068303752970719736028430597218552432453680495699257715315173081063561882157449696295992194522724108071715121586373918977559184560606511465292375859808911633185376128433535041645574021653081070063930523193052225880545539657318,
  134044243261449317486521412778360668522238822603181522393708176517701122682263007048005558126041509276858330252100945719245197394877918724917733982504696218886012694089290301838544746542792131001813034637971568025918355534235549626466411872437265901102952780903824299902324137020336225886382207002858703940958838158095670167173536380614982491078399842391985239236200430114923655121353243616263184345533997542750749006210860421102556659259333938836,
  2729075406688067828196941837975646981970358170803374635320001387357120097743372618238024894746082533585969544969555793693460367726724982192122388876421220290971725027818904965958751833102661521265799702295212102163036375782747423144408212786203206045500342059051406616173276028022215867355561967134172559222524647306861791630174179133087968543796632383159735608922704815491068610706552448,
  57075500459153437842405882630089649714265699100743319510471750174121112426736597282727550673827109611593164698414053605149776925218883022546892920846808757206106171564853053168464756138429814672271663165014387270431104690247254231314642120973413005546047716814017851707824902149470678024862647356805107338240153178715493044390389254556272,
  8975385487222089332318015948604453481233987491623995355818577992361300360028553571427182240565676740130,
  40356275941446806725054578872846910040000472315844355831124795505492311442472655856595497972393520310411617653551158823,
  8559594619009103129009791795845315719411744062034370090095651709138212082420140120406320683695648,
  16628458196411725872339176175605935879616428092594240345678737974196674271453273293758581907202249133181692872578576395307091882314387496139445310949961823322935708087210535009692220,
  15123494628289086964916580014701227512351803380921734698280667561071624384241118003027994714092353319069794207724271185889166258331859955390427099634763433781247970348600,
  32752809436197784833219423663352522880664765017429507111805351638773125172418376086342191839243634288724331776198771093778077819705912987182,
  28275593751312201232263602180355420588145145211013102214869104700638105112,
  22305510482269713461609143206537249276562958,
  19346946338800484587718152
]
def atlas21Chunk_56 : List Nat := [
  57075500459153437447088981639248444782556471491866029367780737329871215530308976654391121347554104564083838029653039062763926221181636576392571887485623820611449511003564599481114746682962387477204706587057346662080626728013967753584997729734658687632738412059359293951670507036388410557916735194153347386479882112383106754408226777311856,
  45024630958150055599626947570445890995174757081374655639264080358688550665963444907010406732797504443366212471069487098652741502652239952795601734621117973126383942314688988336451379638740044963009043282665652757122361609268975013804351521846208448212515810558999353022375541469967579303984567655337016954470,
  143928910256248299851500710276396320732749605895003991341125769797632891360168843648273649323379329855359210886112055797074344922595810251057335359176801283914546038167781410413358169765190112785693823469944572264854544782801001771541716138439496020633018179085170230130603753136750948372357927021430416243373914925656140460436675383192892867162999099353196760549377400399943298885967380770908645289350338285929620214182027521741643960720948261687716891287,
  65803571865555966383163700327638102621445211114967093480486862814888082460034335098689267019482998919543442752438911070305981034945238885391673498644415450459145905787621870768985726577408898185451045253350769560237271587130578771687920176493323166528810639689373617906536323350491939923474778788892451956185647530741048810135838547347054074684522208266870,
  129612248115630153957974978041593483251991678041422136762132496921828161907969359285118037883666623083098256439350034750565000805211408651525075366932369660682075757649781556462648343419648645642175684803531929631923726998185897043988788308016714544063891279156296957439875689929592281923244049773217582639067696744,
  136277854574589968822628079029155405448582850676531849678372928109728881775722891884087642741935179638976415389739476418560505603742790765666519092462951985640585508923126430765761634568298501473756233355308910937827172314951879722125590202839355467781530167428925871978682142987869,
  1297029881388347448274536472421133769591724636390467290110449805647284372816510176431856506072362687269952645493732110321103807701860063166915741314225956111741006237351924314924630393172179617117354699372504176145725664712699812327217198069771095841363,
  18283183138941825919292156280239991109600756272838405341389492458219887421294869096844713795478586169963214832476438517920204599474888653893587687012206227653813023734203321105857119370468134464,
  16628458598701345223583652715038901031759461131957098392287594441797210365750393441483726428650104169640344544853996181807014289600608999199128742077674512099079362021853420505279036,
  15123494856952245421046379542740261131146537158196040435869381940679046153526961195114090872686580832766827086232508252021285056609842040625646494837927886703556298804792,
  291404026991153653538148067272033169305380278742894679075856379240007684045055067915155444020282874127271069858844022282188887164459,
  28275593751312201232263602180355420588145145211013102355679945874701553176,
  20928047545348578512712171530824136322453006,
  70898963165885619587591
]
def atlas21Chunk_57 : List Nat := [
  51909865268638384302074866026713102467643684122027444825055476992766949015204746337180843241218958073136602467622070465982512177992814542577361251474705504081665531953911990613840384679604749484332858259932058133235854542483698441410288516034719329619585194743052213146466633415144515695792638106217634004027256647360387747436,
  51909865268638384290839283933823633463220684527120906015706161969674601562047648287318053645543000906503985802281381944068816477145751186645709983822276833098979084801086258606702687476122577986103251363753831033764703979331887411453823584556965054743487392561394009208133217674341675447875883080841236835583452207074422820460,
  11326397313924371877906326308006577052639878859330919571595297485310720559451534225509620403847050420645805603116673928853756580917085640510439683675453829146948961876818284775148194406205381224048281006763829986629205577,
  13754738236720265219841325672742970600378230348088178358700174763495603410453676325614668042818683481910697485013945829363239873849439967627481793052293467700,
  51909865268638384290839283933823633463220684527120910106501075982838444809647775957151349626244710623223269678559921634527117729332878455479587100745321204088250053687191619803455839210319197710881905031255851820754640674918361983363014326777628834935539700026258284111019675624941372216122705019232445316190817366065905929836,
  43332221339216411451935570018482505259114020105276222730216973897694316506216660569585132423066120143882416530114457483354324522,
  39410425724069147192436112180514560585937961245941753741332808110832335393039702984956540988665547178136345364795942,
  4085015008437871778926072971841311380952884864003387678078858146878975529826926096696748574,
  14769037722938561354916186018429064335628496143848355543708051919674537821921151085371111585450643303145463322671085381218111558600243384657075763906479888166374013495,
  14084851954401551533291456656853868031191824261386362801671310274772694832522195946942958607131959992680405900815624735400432559598779850982372533614030401237557,
  2930854532130723518954658623865327711445835590160,
  31320448847595844218952634700487895580763700667950368132957125294656033871007280021535747495455,
  5201805555836581692169920748031499
]
def atlas21Chunk_58 : List Nat := [
  57075500459153437842405882630089649714265699100743319510471750174121112426736597282727550673827109611593164698414053605149776925218883022546892920846806832478236981331659720420635829631440230761021391098128687605261413367998970765254380988254668353973492785142465180952871091569320523588968105761387949648586746387501555360762168335861360,
  51909865268638384302074866026713102458012573599140550293469220678045917946691148445010421030884389168249808915521964925803368384384546456327333890519293200548025994359027976720000060856450725787762415626494485823000222611446533499376465941587558104026194001914707041753272960989452515414350120201232412413680686664293797177964,
  776457758492217460407274107486240076924470289141935187296937440348003241691252328840135775760286120825507790992320983027280090725489204555676752079319504396314352597354142601327537127666068002236211202217215810918259314500058699,
  19171307043099064059297207632589919871398145186597975883709667237954823556999276246061409300551253308247712181689389334502927435643960768978043403002516615644081309637402980044851187957386519244717634,
  168703812645795246014452347218869028849056670026393687194719400783382924162617691044714770349648589763129940356962235112941566033262688359891870471600811451559464519332895331328590317184432562754934871010470943070135193571260761079357348936533820734268187416984329850567441022530352163231661204073910875733606,
  10347914940354549534006827792884149292781972883919178048787031801004711327066854796916670994172974394067936156033130434088,
  29379942556120124446137243778250213488722636066160641876865636553350266377898051812503155413025452780984935440945581998767201067281501580082077452164153366873671371796469828360849528708525996493977977161981408441388585244034744876633269033180708033104468,
  846922501406747360531845517050669549906493787828016247345798426004850914344947097674731037851590781336413576980648206113203487841474664912543208657488253268426270367694543157041974100591315648876135276624668268607535248163041777224079854120528,
  82207185963609027585278893562921183293978829157383314802786996103830962979808171766082468667077474827113120838499340878568999483262525647808549678166786752030976702335087955335350221417283294892416770515051077,
  36012094817430959221097706957453019886044296505844976088153382171600344186861845486107770795343807712980408916429164628888755950722937601333461533068850,
  6752329559476422797389334469135050434404790908849277559627302153750,
  29169441058855358715125019383139811065759231027169495944825117750704320256595838641692,
  85749025347862378393459395076820491
]
def atlas21Chunk_59 : List Nat := [
  49505105274809250626759429951630251153117911335801289189496022124939552843973677386807138316360328150526110573953256118445939004496771148219832298258601407522704165648074830299591308023688440071213058083374165344369562934065449385327590184315470871232287004981929948921680999372294877685055752360789592107916225494912618,
  1283522116902604970470246814714324894979242564182063051509508379749438013859898514556799463183779061552959904380669746849343654188108646152745162924907892350852516188986074224112282897344671545839459028882976087259114687984557306937456182930795142372476084847330470352086917256220112739625398558733501631343437284265429770964588,
  24302518880344210341302435165697640391061523826807201989213105121475483336130247931888541975583731133530514165331528403847195622489365256766205772922331222430188216703944410041985014533350485475647829940424495392199725808565096012,
  271096574752069324377076910217520582802797974396748909492725732657141201851088834642132769761721692166689610758305251924000261747740352215342129322561644141051238816862443855997537998400821400158256355630501930456070674224962885146980055602292231508072964318585360028241490139057889057090505747091995073800941992110393411114676461650166045954899759335112412431724318330,
  12509861550570590425051091799780779729533815359980670435743536257628514792440830396623406178572151756365508435922093002350638276289959467387824688,
  25483038037475810653200671888065386324327412327807981621526149882270765691325809478117551435558419406332470238050033887818466210924503937622635056089183794370301402390911847716078051874313671560490881046988542915557122250067112894453326,
  11598230849458556803015312313867421397436722302428823846270346656604271116847503758216363642335474240219411455009066404923649780907977125464034504012641901248663998253970401202611031495731118614482436992672661479550638624330,
  8163065546998122347138647408978116328611565669802071493739802456149209647290766562425398814,
  110885222324309060368479457739450895731190258510357315549559808218794592656266805586011046414447285343137652316133843347326295044612289319882386881376904810458059553487059947066,
  15123494628289086860168080562024647008569985719500755513307700196885946899297626082750369352375392958070805163131205189411923487173146106387370927411684329061206041038392,
  11377652972183861510370979701883848455546933528245149867835995224956600029446419649511615422397022427111424399036280230781786104282668,
  2542111080780093678378542471690,
  3721691733845070381113681417,
  5523898933764
]
def atlas21Chunk_60 : List Nat := [
  227933373160252787279042794918445505033848171030639645884769967143028952526469856440302772243749831164245736866023806335890073734920900940545044695329216896379634081784459058892509040853260921018052665579237330084581659995475355356228666856006310153128671061278859037878967213049370660260419509212641439487081519507771561818720222482271856,
  21487734104247981279672929291602755854551210741388101026297294004875664137375695514934968895412286750786811029705571818168713875800032678876509485840601248879665906303580288130483590643027232095955829921976939399010870286881914158316385356345684140544720672200992649314952350281230551704363641084055140,
  20102572454024644190690546353395653848848895951029197832719253838359824089923388606348570250767503428687335738498156064005629105246757713157615745264878343394075168719357052659220990240422556481194689564228,
  75866353083741569319470066670526250814305005830361704715849066423264630364641232857426535436971922196455614587726600293412829705534773470616184066510544270563436774011384763055529309394063880228112372883694621511349837118088550185923371547530545309076691916843823468844361875615886116105914267979123839175164471625012753550385026482634659133027308634429973022793117590359676,
  95224040910812453315434233668364408837609059561459305031115386260621003738026467838780210410160109368928618409995604399881587438988003338910402162455899874653805954146327087059862031775951885267473158506501448930033775083339476521564194092516445688814478770762333628117413467,
  153435223770243506818999182741089524687646799089996626256498816046536902991313936442886662949627286582907717178589736436055483846430772621636511028734059068054240836933401933621125686560561601616565165492623046525072029676168839868942517420945799377109727337446123620549010773858493819813659414114,
  26720902497197066215568460792586508163172772492533225083702294039681004129400500447917289947001032527611419691513218417452976647119661610875070345707955281735194951631058189016650533581343823239594111547279902182284688939278338894468395044432,
  178185682299048529403306828904435511953387864801473306422420563168370606141366200316788358386995130871731075859640583903353182746538751251435167186563169677287131208296859264090845759733453460458540360660373827701018497723972709492847182,
  3543185717427385447482184887281225234422700531847379571969267527952407064,
  3222508637397718709957344506537481438391661768215873433110036,
  363455413625697393842717068614977522039903227704737878651847066692861232574394079585080114928328302632046141478652708167518070979444268,
  3715299506837138122979079500366558081278270274674099900942922726516695479879194,
  6094804818977888411848200,
  5533572053508
]
def atlas21Chunk_61 : List Nat := [
  62755177934199538434926392915714128856640842168750847563057577124945042991801211080563797818760293321462888505413073689743141996290894633866233357332885722263478337837901337865053993184978193562698539216394505333311248286371829521920662146357640111803786341143668432099791593745355085937944910530445216494936957433235315139108493454597390087872949876,
  48344829369930908354780901161789552740026902898327363754157979025355023154660850723411432103976868846883857635664288657898427171629761514084352465681143362260783571911194155511482360823705324342468565827733302355076737367722718366194219778811436991166745574537832539972343298492588750159143652072169121994733801589353,
  121912529049449694137633430171490943254650451990136876089256958396668205936427779166534683499057310437314537203969119552084218357201093230646612446415817041008845109266516015947277376784212580838014107119661054372257397347954849032657403965983398791513719964262650271455325848643952791678644084126341375547014073646672119796319993446211616010875684100433638698439073354549386644734167645179278675703438608604603596093505429279260819088,
  17436202181760621951341097549256955854978646299603475093781223438740947637597197363681709019676236433993555921879952952760032575776604566723447090042418411378621933008817373472963275885118,
  14422888401307188954273777022076823723174861317559942911415736733504890808335416796710962976543763464994234283184310136689344652492389636412074184069407232971783734,
  29379942556120124611474538369988347508192415274589791408865844452796427328364987331233848039111063197410974219549690359802701240588891930589097341086907728115599736885548258996944668251436167023539375922319341798510928719545561461263892450792146315775572,
  110084374242599370226183467611695027330626054154538799095182884624699471625271146293175264100100985428465084215441074213842466151521608279873921852757122797053045586923227303153512915031970996958884902856113556922161356400867654310072938860097943478734420,
  18283183138941825919292156280239991109600756272838405341389492458219887421294869096605162425160905525309620296838991276533671263391847229696542801552478843595967382473122959943377817160531328576,
  7784905955312845581379711420539488022380171330441029183580527571370920598197327903260,
  68000190442175910783703536086100299838343406603289551253876232285869827748700294394840589630482505755740322795363877526041696013367343356197218031303981477395324366089166667656519888445,
  39703385684931358888315841931968787789495151753618947584202461707284299911542661886781580577924207591129011768600988152012329,
  9190794877877756356809106116777537198915272484247684233590846331693633698446704461243783353843105145710115,
  6065316580600337152347656,
  5543242027524
]
def atlas21Chunk_62 : List Nat := [
  51909865268638384290839283933823633463220684527120910106501075982838444809647775957151349626244710623223269678559921634527117729332878455479587100745321204088250053687191619803455839210319197710881905031255851820754640674918361983363014326443489763242442417657734380365238598655129836631524995071333049078359675541572796026476,
  47211747431573152475622973152745033317798924669190838099161236418734680220981479811846389686481663902618214897238142629250454875915983798178856380235071011334486421233380917331276069352228369303893809951002482711257903528996079561876167264631470471415092681778625343790030137594858362636227590780986612323815788136,
  121912529049449694137633430171490943254650451990136876089256958396668205936427775837177209781779141057917731938173603731309453674224256941775062473907585730664294422890848901922487436481458997204515934041868126157460271833140362712766677332211623025893160705531689361874723475020615675596786363822430813341406951286278315831986470038056288267789195373313369733605855841148708144346223793197551251115911866361855073659408742337039110800,
  17436202181760621951341097549256955854978646299603475093781223438741274457712134538967658489083854580145532597338693767234449869138307989482758042881143643354883029235960224749724821896766,
  51909865268638384302074866026713102458012573599140550293469220678044817332473917811065407104045132674015969695897296983026988697868052097643735758018981579590868902832250318855481522252675944850044173012025602179632113502466063445572594805902349695809924999721390187497483163950636144922596024058676984581494718802732599230060,
  146327232141726977175711806050381474225820888300538942267749961180761161663345056850175062093585841075322197753560536294470144741325005383577124786071994717486144092779086049553038614250586285548897706134299030113836098598218733805063744381473259518960113435486160256139180653005767046086240,
  43332221339216411451935570018482505259114020105276222730216973897694316506216660569583754960129199008933489995177232690950715946,
  18283183138941825919292156280239991109600756272838405341389492458219887421294869096605162425160905525309620296838991276533671263391847229696542801552477466133030461338174054623304182433654520384,
  640068386969315334005476697242141423270302248919456062180618835974890699081852684443044213364175326883696497542099248863309671256993947646424573526115870486660783212907238161714669638320702,
  100849522208872313393366728395859259518320191701735483338639271105874711878413193760115501599658375534656002307218585809050851371959076165612620633289620195935010358,
  320402116057524793153858723158781541784022869515288739584823974919374422467126401846950792914809268490926689374558405809733316456260096235182639,
  3222508637397718709946443493465221831194177046087080131692052,
  3730163668549979456154904073
]
def atlas21Chunk_63 : List Nat := [
  48344829369930908354780901161789552740026902898327363754157979025355023154660850724044859556698412770231475719465048005299838383345452865985927774963369257153139645325390689481002555993169030723250449972798181289736724353897860620913335254400545367679964683748917106188740666603449259880600043599402266699642154142313,
  23626013502179567173175157986292296657605115620215246733181673913404887556175017856486290168978692103988084644023683959811554484977291825025504835665704302826219956986899861819055104633972114506120146784109871714540949152182747997120432231273116877149635931939081807210783582725029109239344375193395267668325437032,
  110878799250212700042205533619827240958921222036348695918838492067760131191269264642446326887745554301831850538264115632122610220177278488924105155470731043359451277198346375323378539891757628391145869609009473035491644030075666735372036751853919478447751284204651048144410968819968540336634836536487796863197285025919081632600858434863417652082429504329082827497653265299401614114838271397528547553009601510533317280992908,
  18283183581263940046463384660816303948592010982486752785901925569032205587629019499898150501218919822551086570231809539493555478023132753821061937586543968159733086687962585087651743452070859328,
  45024630958150055599626947570445890995174757081374655639264080358689401108898242202984182104183158625847923437764536968563514692307550453377548007129869656384916269898621710031377913157576658368903781414748579016279722571363294025280586700521446900864668337425761475686200121407352322966696941688973036619366,
  39052642160147511482213903188277340050560714168419395828840759743703614966567226088047277503665781798547701239716194842490243969819612078266914529151089451221108579705799081024595519561376816732630788833301231848279501052124506906720918558231546245146272192796080458721024963747603709705824,
  110084374242599370226183467612302303358489110023143397510883891515965443066019543285146440156048805624695600608225422972595356038862784960302035135437204874115910714508005516749502643051785527193878775375768419271682703302829036477218344746003197979528788,
  17027541193125607370671030394956461255998123691266780105782200077753409204347868540179649177453095251660062775459548940807771495985694838588673329923493999665428906431610995070875733565,
  20102572454024644195041628790550607819071181487182159160236748033705717066104072747608688295640753186207417970311046403930590275592934915902894789324765994009846690089329073972474710417666555566354576969284,
  15486458499368025052074577935054056972648246662063856331039403582537343369462904835100666587230569798727469268709653694350506248531824594319797350025997756191997921637177913,
  42631185764313686607538864403892676888603024334767921465574336584017131324377680662318917643098266760133096593553369743393906560601644,
  7971743698240353892587190361709979897033723464869959389497789035913487415996412421906973,
  3739845711970838788065732105
]

def atlas21Chunk : Fin 64 → List Nat
  | ⟨0, _⟩ => atlas21Chunk_0
  | ⟨1, _⟩ => atlas21Chunk_1
  | ⟨2, _⟩ => atlas21Chunk_2
  | ⟨3, _⟩ => atlas21Chunk_3
  | ⟨4, _⟩ => atlas21Chunk_4
  | ⟨5, _⟩ => atlas21Chunk_5
  | ⟨6, _⟩ => atlas21Chunk_6
  | ⟨7, _⟩ => atlas21Chunk_7
  | ⟨8, _⟩ => atlas21Chunk_8
  | ⟨9, _⟩ => atlas21Chunk_9
  | ⟨10, _⟩ => atlas21Chunk_10
  | ⟨11, _⟩ => atlas21Chunk_11
  | ⟨12, _⟩ => atlas21Chunk_12
  | ⟨13, _⟩ => atlas21Chunk_13
  | ⟨14, _⟩ => atlas21Chunk_14
  | ⟨15, _⟩ => atlas21Chunk_15
  | ⟨16, _⟩ => atlas21Chunk_16
  | ⟨17, _⟩ => atlas21Chunk_17
  | ⟨18, _⟩ => atlas21Chunk_18
  | ⟨19, _⟩ => atlas21Chunk_19
  | ⟨20, _⟩ => atlas21Chunk_20
  | ⟨21, _⟩ => atlas21Chunk_21
  | ⟨22, _⟩ => atlas21Chunk_22
  | ⟨23, _⟩ => atlas21Chunk_23
  | ⟨24, _⟩ => atlas21Chunk_24
  | ⟨25, _⟩ => atlas21Chunk_25
  | ⟨26, _⟩ => atlas21Chunk_26
  | ⟨27, _⟩ => atlas21Chunk_27
  | ⟨28, _⟩ => atlas21Chunk_28
  | ⟨29, _⟩ => atlas21Chunk_29
  | ⟨30, _⟩ => atlas21Chunk_30
  | ⟨31, _⟩ => atlas21Chunk_31
  | ⟨32, _⟩ => atlas21Chunk_32
  | ⟨33, _⟩ => atlas21Chunk_33
  | ⟨34, _⟩ => atlas21Chunk_34
  | ⟨35, _⟩ => atlas21Chunk_35
  | ⟨36, _⟩ => atlas21Chunk_36
  | ⟨37, _⟩ => atlas21Chunk_37
  | ⟨38, _⟩ => atlas21Chunk_38
  | ⟨39, _⟩ => atlas21Chunk_39
  | ⟨40, _⟩ => atlas21Chunk_40
  | ⟨41, _⟩ => atlas21Chunk_41
  | ⟨42, _⟩ => atlas21Chunk_42
  | ⟨43, _⟩ => atlas21Chunk_43
  | ⟨44, _⟩ => atlas21Chunk_44
  | ⟨45, _⟩ => atlas21Chunk_45
  | ⟨46, _⟩ => atlas21Chunk_46
  | ⟨47, _⟩ => atlas21Chunk_47
  | ⟨48, _⟩ => atlas21Chunk_48
  | ⟨49, _⟩ => atlas21Chunk_49
  | ⟨50, _⟩ => atlas21Chunk_50
  | ⟨51, _⟩ => atlas21Chunk_51
  | ⟨52, _⟩ => atlas21Chunk_52
  | ⟨53, _⟩ => atlas21Chunk_53
  | ⟨54, _⟩ => atlas21Chunk_54
  | ⟨55, _⟩ => atlas21Chunk_55
  | ⟨56, _⟩ => atlas21Chunk_56
  | ⟨57, _⟩ => atlas21Chunk_57
  | ⟨58, _⟩ => atlas21Chunk_58
  | ⟨59, _⟩ => atlas21Chunk_59
  | ⟨60, _⟩ => atlas21Chunk_60
  | ⟨61, _⟩ => atlas21Chunk_61
  | ⟨62, _⟩ => atlas21Chunk_62
  | ⟨63, _⟩ => atlas21Chunk_63
  | ⟨_ + 64, h⟩ => absurd h (by omega)

def W_Atlas21 (w : Word) : Prop :=
  ∃ c : Fin 64, ∃ v ∈ atlas21Chunk c, decWord (unpack55Word v) = w

def B_Atlas21 (w : Word) : Prop :=
  ∃ c : Fin 64, ∃ v ∈ atlas21Chunk c, invWord (decWord (unpack55Word v)) = w

theorem Atlas21_inv_iff (w : Word) : B_Atlas21 w ↔ W_Atlas21 (invWord w) := by
  constructor
  · rintro ⟨c, v, hmem, rfl⟩; exact ⟨c, v, hmem, (invWord_invWord _).symm⟩
  · rintro ⟨c, v, hmem, heq⟩; exact ⟨c, v, hmem, by rw [← invWord_invWord w, heq]⟩

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private def checkAtlas21Packed (v : Nat) : Bool := checkJointKilled m4_12 atlas21EntryNat v
private theorem atlas21Chunk_0_ok : atlas21Chunk_0.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_1_ok : atlas21Chunk_1.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_2_ok : atlas21Chunk_2.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_3_ok : atlas21Chunk_3.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_4_ok : atlas21Chunk_4.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_5_ok : atlas21Chunk_5.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_6_ok : atlas21Chunk_6.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_7_ok : atlas21Chunk_7.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_8_ok : atlas21Chunk_8.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_9_ok : atlas21Chunk_9.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_10_ok : atlas21Chunk_10.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_11_ok : atlas21Chunk_11.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_12_ok : atlas21Chunk_12.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_13_ok : atlas21Chunk_13.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_14_ok : atlas21Chunk_14.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_15_ok : atlas21Chunk_15.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_16_ok : atlas21Chunk_16.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_17_ok : atlas21Chunk_17.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_18_ok : atlas21Chunk_18.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_19_ok : atlas21Chunk_19.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_20_ok : atlas21Chunk_20.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_21_ok : atlas21Chunk_21.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_22_ok : atlas21Chunk_22.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_23_ok : atlas21Chunk_23.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_24_ok : atlas21Chunk_24.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_25_ok : atlas21Chunk_25.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_26_ok : atlas21Chunk_26.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_27_ok : atlas21Chunk_27.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_28_ok : atlas21Chunk_28.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_29_ok : atlas21Chunk_29.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_30_ok : atlas21Chunk_30.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_31_ok : atlas21Chunk_31.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_32_ok : atlas21Chunk_32.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_33_ok : atlas21Chunk_33.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_34_ok : atlas21Chunk_34.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_35_ok : atlas21Chunk_35.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_36_ok : atlas21Chunk_36.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_37_ok : atlas21Chunk_37.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_38_ok : atlas21Chunk_38.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_39_ok : atlas21Chunk_39.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_40_ok : atlas21Chunk_40.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_41_ok : atlas21Chunk_41.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_42_ok : atlas21Chunk_42.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_43_ok : atlas21Chunk_43.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_44_ok : atlas21Chunk_44.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_45_ok : atlas21Chunk_45.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_46_ok : atlas21Chunk_46.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_47_ok : atlas21Chunk_47.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_48_ok : atlas21Chunk_48.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_49_ok : atlas21Chunk_49.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_50_ok : atlas21Chunk_50.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_51_ok : atlas21Chunk_51.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_52_ok : atlas21Chunk_52.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_53_ok : atlas21Chunk_53.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_54_ok : atlas21Chunk_54.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_55_ok : atlas21Chunk_55.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_56_ok : atlas21Chunk_56.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_57_ok : atlas21Chunk_57.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_58_ok : atlas21Chunk_58.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_59_ok : atlas21Chunk_59.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_60_ok : atlas21Chunk_60.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_61_ok : atlas21Chunk_61.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_62_ok : atlas21Chunk_62.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_63_ok : atlas21Chunk_63.all checkAtlas21Packed = true := Eq.refl true
private theorem atlas21Chunk_all_ok (c : Fin 64) : (atlas21Chunk c).all checkAtlas21Packed = true := by
  rcases c with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact atlas21Chunk_0_ok
  | 1, _ => exact atlas21Chunk_1_ok
  | 2, _ => exact atlas21Chunk_2_ok
  | 3, _ => exact atlas21Chunk_3_ok
  | 4, _ => exact atlas21Chunk_4_ok
  | 5, _ => exact atlas21Chunk_5_ok
  | 6, _ => exact atlas21Chunk_6_ok
  | 7, _ => exact atlas21Chunk_7_ok
  | 8, _ => exact atlas21Chunk_8_ok
  | 9, _ => exact atlas21Chunk_9_ok
  | 10, _ => exact atlas21Chunk_10_ok
  | 11, _ => exact atlas21Chunk_11_ok
  | 12, _ => exact atlas21Chunk_12_ok
  | 13, _ => exact atlas21Chunk_13_ok
  | 14, _ => exact atlas21Chunk_14_ok
  | 15, _ => exact atlas21Chunk_15_ok
  | 16, _ => exact atlas21Chunk_16_ok
  | 17, _ => exact atlas21Chunk_17_ok
  | 18, _ => exact atlas21Chunk_18_ok
  | 19, _ => exact atlas21Chunk_19_ok
  | 20, _ => exact atlas21Chunk_20_ok
  | 21, _ => exact atlas21Chunk_21_ok
  | 22, _ => exact atlas21Chunk_22_ok
  | 23, _ => exact atlas21Chunk_23_ok
  | 24, _ => exact atlas21Chunk_24_ok
  | 25, _ => exact atlas21Chunk_25_ok
  | 26, _ => exact atlas21Chunk_26_ok
  | 27, _ => exact atlas21Chunk_27_ok
  | 28, _ => exact atlas21Chunk_28_ok
  | 29, _ => exact atlas21Chunk_29_ok
  | 30, _ => exact atlas21Chunk_30_ok
  | 31, _ => exact atlas21Chunk_31_ok
  | 32, _ => exact atlas21Chunk_32_ok
  | 33, _ => exact atlas21Chunk_33_ok
  | 34, _ => exact atlas21Chunk_34_ok
  | 35, _ => exact atlas21Chunk_35_ok
  | 36, _ => exact atlas21Chunk_36_ok
  | 37, _ => exact atlas21Chunk_37_ok
  | 38, _ => exact atlas21Chunk_38_ok
  | 39, _ => exact atlas21Chunk_39_ok
  | 40, _ => exact atlas21Chunk_40_ok
  | 41, _ => exact atlas21Chunk_41_ok
  | 42, _ => exact atlas21Chunk_42_ok
  | 43, _ => exact atlas21Chunk_43_ok
  | 44, _ => exact atlas21Chunk_44_ok
  | 45, _ => exact atlas21Chunk_45_ok
  | 46, _ => exact atlas21Chunk_46_ok
  | 47, _ => exact atlas21Chunk_47_ok
  | 48, _ => exact atlas21Chunk_48_ok
  | 49, _ => exact atlas21Chunk_49_ok
  | 50, _ => exact atlas21Chunk_50_ok
  | 51, _ => exact atlas21Chunk_51_ok
  | 52, _ => exact atlas21Chunk_52_ok
  | 53, _ => exact atlas21Chunk_53_ok
  | 54, _ => exact atlas21Chunk_54_ok
  | 55, _ => exact atlas21Chunk_55_ok
  | 56, _ => exact atlas21Chunk_56_ok
  | 57, _ => exact atlas21Chunk_57_ok
  | 58, _ => exact atlas21Chunk_58_ok
  | 59, _ => exact atlas21Chunk_59_ok
  | 60, _ => exact atlas21Chunk_60_ok
  | 61, _ => exact atlas21Chunk_61_ok
  | 62, _ => exact atlas21Chunk_62_ok
  | 63, _ => exact atlas21Chunk_63_ok
  | _ + 64, h => omega

private theorem h7_W_in_Atlas21 : ∀ i : Fin 7, W_Atlas21 (atlas21H7U i ++ atlas21H7V i)
  | ⟨0, _⟩ => ⟨⟨28, by decide⟩, atlas21Chunk_28[12]'(by decide), List.getElem_mem (l := atlas21Chunk_28) (n := 12) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨43, by decide⟩, atlas21Chunk_43[8]'(by decide), List.getElem_mem (l := atlas21Chunk_43) (n := 8) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨58, by decide⟩, atlas21Chunk_58[5]'(by decide), List.getElem_mem (l := atlas21Chunk_58) (n := 5) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨21, by decide⟩, atlas21Chunk_21[3]'(by decide), List.getElem_mem (l := atlas21Chunk_21) (n := 3) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨28, by decide⟩, atlas21Chunk_28[1]'(by decide), List.getElem_mem (l := atlas21Chunk_28) (n := 1) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨21, by decide⟩, atlas21Chunk_21[11]'(by decide), List.getElem_mem (l := atlas21Chunk_21) (n := 11) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨30, by decide⟩, atlas21Chunk_30[0]'(by decide), List.getElem_mem (l := atlas21Chunk_30) (n := 0) (by decide), by rfl⟩
  | ⟨_ + 7, h⟩ => by omega

private theorem h7_B_in_Atlas21 : ∀ i j : Fin 7, Atlas21H7Edge i j → B_Atlas21 (atlas21H7U i ++ atlas21H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨44, by decide⟩, atlas21Chunk_44[8]'(by decide), List.getElem_mem (l := atlas21Chunk_44) (n := 8) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, atlas21Chunk_27[12]'(by decide), List.getElem_mem (l := atlas21Chunk_27) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, atlas21Chunk_27[12]'(by decide), List.getElem_mem (l := atlas21Chunk_27) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨25, by decide⟩, atlas21Chunk_25[2]'(by decide), List.getElem_mem (l := atlas21Chunk_25) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, atlas21Chunk_27[11]'(by decide), List.getElem_mem (l := atlas21Chunk_27) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨21, by decide⟩, atlas21Chunk_21[3]'(by decide), List.getElem_mem (l := atlas21Chunk_21) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, atlas21Chunk_27[11]'(by decide), List.getElem_mem (l := atlas21Chunk_27) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨28, by decide⟩, atlas21Chunk_28[1]'(by decide), List.getElem_mem (l := atlas21Chunk_28) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨58, by decide⟩, atlas21Chunk_58[5]'(by decide), List.getElem_mem (l := atlas21Chunk_58) (n := 5) (by decide), by rfl⟩
  · exact ⟨⟨58, by decide⟩, atlas21Chunk_58[5]'(by decide), List.getElem_mem (l := atlas21Chunk_58) (n := 5) (by decide), by rfl⟩
  · exact ⟨⟨45, by decide⟩, atlas21Chunk_45[2]'(by decide), List.getElem_mem (l := atlas21Chunk_45) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨28, by decide⟩, atlas21Chunk_28[1]'(by decide), List.getElem_mem (l := atlas21Chunk_28) (n := 1) (by decide), by rfl⟩
end

/-- `[机证]` 21ST ATLAS FAMILY CROWN JEWEL (`Asym_L6R4_zc4e1_zc5e3(2513)`, `62`c / `76` AST, `1,720` UNFILTERED WORDS):
    HISTORIC FIRST `e3`-CONTAINING DORMANT-`e3` SIDE-A SHARP ONSET: over EVERY `[OrderedFieldK K]`,
    `(W_Atlas21, B_Atlas21)` is `P_d`-sound and satisfies EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`! -/
theorem theorem_Atlas21_AsymL6R4Zc4E1Zc5E3_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymL6R4Zc4E1Zc5E3.isClosed 0 = true ∧
    utAsymL6R4Zc4E1Zc5E3.astSize = 76 ∧
    (∀ w, B_Atlas21 w ↔ W_Atlas21 (invWord w)) ∧
    (∀ w, W_Atlas21 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas21 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas21 B_Atlas21) ∧
    SignedPromiseCertifies (atlas21Rep3 K) W_Atlas21 B_Atlas21 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas21 B_Atlas21) ∧
    NonNegPromiseCertifies (nfaToNonNeg K atlas21NFA4) W_Atlas21 B_Atlas21 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas21 B_Atlas21) ∧
    NFAPromiseCertifies atlas21NFA4 W_Atlas21 B_Atlas21 := by
  have hlb := theorem_Atlas21H7_universal_lower_bounds K W_Atlas21 B_Atlas21 atlas21H7U atlas21H7V h7_W_in_Atlas21 h7_B_in_Atlas21
  have hnfa : NFAPromiseCertifies atlas21NFA4 W_Atlas21 B_Atlas21 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_12 atlas21EntryNat atlas21EntryNat_invKill_sound (List.all_eq_true.mp (atlas21Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_12 (fun k => (atlas21EntryNat k).nfaOp) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_12 atlas21EntryNat atlas21EntryNat_invKill_sound (List.all_eq_true.mp (atlas21Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_12 (fun k => (atlas21EntryNat k).nfaOp) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utAsymL6R4Zc4E1Zc5E3_isClosed, utAsymL6R4Zc4E1Zc5E3_astSize, Atlas21_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K atlas21NFA4 W_Atlas21 B_Atlas21 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointKilled_sound m4_12 atlas21EntryNat atlas21EntryNat_invKill_sound (List.all_eq_true.mp (atlas21Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointKilled_sound m4_12 atlas21EntryNat atlas21EntryNat_invKill_sound (List.all_eq_true.mp (atlas21Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_12 atlas21EntryNat atlas21EntryNat_invKill_sound (List.all_eq_true.mp (atlas21Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas21Rep3 atlas21MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (atlas21EntryNat k).matOp.toMat3Op) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_12 atlas21EntryNat atlas21EntryNat_invKill_sound (List.all_eq_true.mp (atlas21Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas21Rep3 atlas21MatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (atlas21EntryNat k).matOp.toMat3Op) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

end Track64EAtlas21SideA
