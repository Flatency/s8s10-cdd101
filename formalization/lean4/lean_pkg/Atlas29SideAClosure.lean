/-!
# Sprint 68E2 Pillar 1 (29th Atlas Family — Historic First `e7`-Containing Dormant-`e7` Side-A Onset!):
# `Asym_L10R4_zc4e1_zc9e7(2303)` (`78`c / `96` AST, `1,594` Unfiltered Words)
# Exact Side-A Closure `r_K = 3 < 4 = r_+ = r_NFA` Over Every `[OrderedFieldK K]` — Pure-Kernel Constructive Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **HISTORIC FIRST `e7`-CONTAINING DORMANT-`e7` SIDE-A SHARP ONSET**:
  `utAsymL10R4Zc4E1Zc9E7 = ((L_10 x)(R_4 y))[x := zc4_e1, y := zc9_e7]` (`78`c / `96` AST,
  zero Church numerals!) places `zc9_e7` (`m = 7`) in the dormant `R_4` slot while `L_10(zc4_e1)` drives
  the sharp `K_4`-free `chi = 4` onset at step `2,303` (`797` pos + `797` neg = `1,594` unfiltered words,
  verified via pure-kernel `3.00x`-compressed Radix Prefix Trie `WordTrie` + top-26 zero-mul `FastMat3Op`!).
* Exact `M_3(Z)` WFA3 (`191` custom matrices, `273` killer letters, `max_abs = 637488744241431002087`)
  with order-4 finite-group generator `M[-1]^4 = I_3, M[-1]^2 != I_3`,
  `7v / 12e` `H_7` conflict core (`tri = [0, 2, 3]`), and contracted `76`-custom 4-state NFA (`init = 1`, `acc = 15`).
-/

namespace Track68E2Atlas29SideA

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
-- SECTION 4: RADIX-TRIE PURE-KERNEL JOINT WFA3 + NFA4 + STACK ENGINE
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

/-- Compact inverse action stored inside `PairEntry29`: 3 constructors only! -/
inductive InvAction where
  | kill
  | skip
  | push (m : FastMat3Op) (n : Nfa4Op)

structure PairEntry29 where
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

def InvActionSound (fE : Nat → PairEntry29) (k : Nat) : Prop :=
  match (fE k).invAct with
  | .kill => (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero
  | .skip => (fE (invNat k)).matOp.toMat3Op = .id ∧ (fE (invNat k)).nfaOp = .id
  | .push im in_ => im.toMat3Op = (fE (invNat k)).matOp.toMat3Op ∧ in_ = (fE (invNat k)).nfaOp

def checkPair29Entry (fE : Nat → PairEntry29) (k : Nat) : Bool :=
  withStrictNat (invNatFast64 k) fun ik =>
  match (fE k).invAct with
  | .kill => (fE ik).matOp.isZero && (fE ik).nfaOp.isZeroOp
  | .skip => mat3OpEq (fE ik).matOp.toMat3Op .id && nfa4OpEq (fE ik).nfaOp .id
  | .push im in_ => mat3OpEq im.toMat3Op (fE ik).matOp.toMat3Op && nfa4OpEq in_ (fE ik).nfaOp

theorem checkPair29Entry_sound (fE : Nat → PairEntry29) (k : Nat)
    (h : checkPair29Entry fE k = true) : InvActionSound fE k := by
  unfold checkPair29Entry at h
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

def checkPair29Step (fE : Nat → PairEntry29) : Nat → Nat → Nat → Bool
  | 0, lo, _ => checkPair29Entry fE lo
  | d + 1, lo, half =>
      if checkPair29Step fE d lo (Nat.div half 2) then
        withStrictNat (Nat.add lo half) fun hi =>
        withStrictNat (Nat.div half 2) fun h2 =>
          checkPair29Step fE d hi h2
      else false

theorem checkPair29Step_sound (fE : Nat → PairEntry29) :
    ∀ (d lo half : Nat), half = 2 ^ d →
      checkPair29Step fE d lo (Nat.div half 2) = true →
      ∀ k, lo ≤ k → k < lo + half → InvActionSound fE k := by
  intro d
  induction d with
  | zero =>
      intro lo half hh h k h1 h2
      have hk : k = lo := by omega
      subst hk; exact checkPair29Entry_sound fE k h
  | succ d ih =>
      intro lo half hh h k h1 h2
      have hdiv : Nat.div half 2 = 2 ^ d := by
        subst hh; change (2 ^ d * 2) / 2 = 2 ^ d; omega
      unfold checkPair29Step at h
      rw [hdiv] at h
      cases hL : checkPair29Step fE d lo (Nat.div (2 ^ d) 2) with
      | false => rw [hL] at h; cases h
      | true =>
          rw [hL] at h; simp only [ite_true, withStrictNat_eq] at h
          have hpow : half = 2 ^ d + 2 ^ d := by
            subst hh; change 2 ^ d * 2 = 2 ^ d + 2 ^ d; omega
          by_cases hlt : k < lo + 2 ^ d
          · exact ih lo (2 ^ d) rfl hL k h1 hlt
          · exact ih (lo + 2 ^ d) (2 ^ d) rfl h k (by omega) (by omega)

/-- Zero-lookup reverse evaluator on pre-extracted `List (FastMat3Op × Nfa4Op)`. -/
def evalRevOps29 : Option (Int × Int × Int) → Mask4 → List (FastMat3Op × Nfa4Op) → (Option (Int × Int × Int) × Mask4)
  | mst, m4, [] => (mst, m4)
  | none, m4, (_, nOp) :: rest =>
      if m4.isZero then (none, m4_0)
      else evalRevOps29 none (stepMask4 nOp m4) rest
  | some v, m4, (mOp, nOp) :: rest =>
      let mst' := stepFastMat3 mOp (some v)
      let m4' := if m4.isZero then m4_0 else stepMask4 nOp m4
      evalRevOps29 mst' m4' rest

theorem evalRevOps29_none_m4_0 : ∀ ops, evalRevOps29 none m4_0 ops = (none, m4_0)
  | [] => rfl
  | (_, _) :: _ => rfl

theorem evalRevOps29_cons (mOp : FastMat3Op) (nOp : Nfa4Op) (ops : List (FastMat3Op × Nfa4Op))
    (mst : Option (Int × Int × Int)) (m4 : Mask4) :
    evalRevOps29 mst m4 ((mOp, nOp) :: ops) =
      evalRevOps29 (stepMat3Opt mOp.toMat3Op mst) (stepMask4 nOp m4) ops := by
  cases mst with
  | none =>
      dsimp only [evalRevOps29]
      cases hz : m4.isZero with
      | true =>
          have hm0 := Mask4.eq_m4_0_of_isZero hz
          subst hm0; simp only [ite_true, stepMat3Opt, stepMask4_m4_0]
          exact (evalRevOps29_none_m4_0 ops).symm
      | false => simp only [Bool.false_eq_true, ite_false, stepMat3Opt]
  | some v =>
      dsimp only [evalRevOps29]
      rw [stepFastMat3_eq]
      cases hz : m4.isZero with
      | true =>
          have hm0 := Mask4.eq_m4_0_of_isZero hz
          subst hm0; simp only [ite_true, stepMask4_m4_0]
      | false => simp only [Bool.false_eq_true, ite_false]

def fwd29Killed (fE : Nat → PairEntry29) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → (Bool × Stack × Option (Int × Int × Int) × Mask4)
  | [], ok, stk, mst, m4 => (ok, stk, mst, m4)
  | 0 :: rest, _, stk, mst, m4 =>
      match fE 0 with
      | ⟨opM, opN, _⟩ =>
          fwd29Killed fE rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
  | 1 :: rest, ok, stk, mst, m4 => fwd29Killed fE rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4
  | 2 :: rest, ok, stk, mst, m4 => fwd29Killed fE rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4
  | (n + 3) :: rest, ok, stk, mst, m4 =>
      match fE (n + 3) with
      | ⟨opM, opN, _⟩ =>
          fwd29Killed fE rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)

def fwd29Unkilled (fE : Nat → PairEntry29) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → List (FastMat3Op × Nfa4Op) →
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × Bool × List (FastMat3Op × Nfa4Op))
  | [], ok, stk, mst, m4, ops => (ok, stk, mst, m4, false, ops)
  | 0 :: rest, _, stk, mst, m4, ops =>
      let stk' := fastStep55 0 stk
      match fE 0 with
      | ⟨opM, opN, .kill⟩ =>
          let (ok2, stk2, mst2, m42) := fwd29Killed fE rest false stk' (stepFastMat3 opM mst) (stepMask4 opN m4)
          (ok2, stk2, mst2, m42, true, [])
      | ⟨opM, opN, .skip⟩ =>
          fwd29Unkilled fE rest false stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ops
      | ⟨opM, opN, .push im in_⟩ =>
          fwd29Unkilled fE rest false stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)
  | 1 :: rest, ok, stk, mst, m4, ops =>
      fwd29Unkilled fE rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4 ((.s1, .id) :: ops)
  | 2 :: rest, ok, stk, mst, m4, ops =>
      fwd29Unkilled fE rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4 ((.s2, .id) :: ops)
  | (n + 3) :: rest, ok, stk, mst, m4, ops =>
      let stk' := fastStep55 (n + 3) stk
      match fE (n + 3) with
      | ⟨opM, opN, .kill⟩ =>
          let (ok2, stk2, mst2, m42) := fwd29Killed fE rest ok stk' (stepFastMat3 opM mst) (stepMask4 opN m4)
          (ok2, stk2, mst2, m42, true, [])
      | ⟨opM, opN, .skip⟩ =>
          fwd29Unkilled fE rest ok stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ops
      | ⟨opM, opN, .push im in_⟩ =>
          fwd29Unkilled fE rest ok stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)

def fwd29Seg (fE : Nat → PairEntry29) (ns : List Nat) (ok : Bool) (stk : Stack)
    (mst : Option (Int × Int × Int)) (m4 : Mask4) (rk : Bool) (ops : List (FastMat3Op × Nfa4Op)) :
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × Bool × List (FastMat3Op × Nfa4Op)) :=
  match rk with
  | true =>
      let (ok2, stk2, mst2, m42) := fwd29Killed fE ns ok stk mst m4
      (ok2, stk2, mst2, m42, true, [])
  | false => fwd29Unkilled fE ns ok stk mst m4 ops

theorem fwd29Killed_spec (fE : Nat → PairEntry29)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int)) (m4 : Mask4),
      let r := fwd29Killed fE ns ok stk mst m4
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst ns ∧
      r.2.2.2 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4 ns
  | [], ok, stk, mst, m4 => by simp [fwd29Killed, decWord, evalWord, evalMat3OptNat, evalNfa4AuxNat]
  | 1 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd29Killed]
      have ih := fwd29Killed_spec fE h1 h2 rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h1]
      · rw [ih.2.2.2, evalNfa4AuxNat_cons, h1]; rfl
  | 2 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd29Killed]
      have ih := fwd29Killed_spec fE h1 h2 rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h2]
      · rw [ih.2.2.2, evalNfa4AuxNat_cons, h2]; rfl
  | 0 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd29Killed]
      cases he : fE 0 with
      | mk opM opN ia =>
        dsimp only
        have ih := fwd29Killed_spec fE h1 h2 rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
        · rw [ih.2.1, fastStep55_eq]; rfl
        · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
        · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
  | (n + 3) :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd29Killed]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      cases he : fE (n + 3) with
      | mk opM opN ia =>
        dsimp only
        have ih := fwd29Killed_spec fE h1 h2 rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ih.1]; simp [List.all, hb]
        · rw [ih.2.1, fastStep55_eq]; rfl
        · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
        · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]

theorem fwd29Unkilled_spec (fE : Nat → PairEntry29)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩)
    (hinv : ∀ k, InvActionSound fE k) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int)) (m4 : Mask4) (ops : List (FastMat3Op × Nfa4Op)),
      let r := fwd29Unkilled fE ns ok stk mst m4 ops
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst ns ∧
      r.2.2.2.1 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4 ns ∧
      (r.2.2.2.2.1 = true → ∃ k ∈ ns, (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero) ∧
      (r.2.2.2.2.1 = false → ∀ mst0 m40,
        evalRevOps29 mst0 m40 r.2.2.2.2.2 =
        evalRevOps29 (evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst0 (invWordNat ns))
                     (evalNfa4AuxNat (fun k => (fE k).nfaOp) m40 (invWordNat ns)) ops)
  | [], ok, stk, mst, m4, ops => by
      simp [fwd29Unkilled, decWord, evalWord, evalMat3OptNat, evalNfa4AuxNat, invWordNat]
  | 1 :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd29Unkilled]
      have hsnd := hinv 1
      unfold InvActionSound at hsnd; rw [h1] at hsnd; dsimp only at hsnd
      have ih := fwd29Unkilled_spec fE h1 h2 hinv rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4 ((.s1, .id) :: ops)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h1]
      · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, h1]; rfl
      · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf mst0 m40
        rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps29_cons, hsnd.1, hsnd.2]
        have happ : invWordNat (1 :: rest) = invWordNat rest ++ [invNat 1] := by simp [invWordNat, List.reverse_cons]
        rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl
  | 2 :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd29Unkilled]
      have hsnd := hinv 2
      unfold InvActionSound at hsnd; rw [h2] at hsnd; dsimp only at hsnd
      have ih := fwd29Unkilled_spec fE h1 h2 hinv rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4 ((.s2, .id) :: ops)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h2]
      · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, h2]; rfl
      · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf mst0 m40
        rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps29_cons, hsnd.1, hsnd.2]
        have happ : invWordNat (2 :: rest) = invWordNat rest ++ [invNat 2] := by simp [invWordNat, List.reverse_cons]
        rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl
  | 0 :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd29Unkilled]
      have hsnd := hinv 0; unfold InvActionSound at hsnd
      cases he : fE 0 with
      | mk opM opN ia =>
        rw [he] at hsnd; dsimp only at hsnd
        cases ia with
        | kill =>
            dsimp only
            have ih := fwd29Killed_spec fE h1 h2 rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨0, List.Mem.head _, hsnd⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
        | skip =>
            dsimp only
            have ih := fwd29Unkilled_spec fE h1 h2 hinv rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ops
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
            have ih := fwd29Unkilled_spec fE h1 h2 hinv rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, he]
            · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf mst0 m40
              rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps29_cons, hsnd.1, hsnd.2]
              have happ : invWordNat (0 :: rest) = invWordNat rest ++ [invNat 0] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl
  | (n + 3) :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd29Unkilled]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      have hsnd := hinv (n + 3); unfold InvActionSound at hsnd
      cases he : fE (n + 3) with
      | mk opM opN ia =>
        rw [he] at hsnd; dsimp only at hsnd
        cases ia with
        | kill =>
            dsimp only
            have ih := fwd29Killed_spec fE h1 h2 rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨n + 3, List.Mem.head _, hsnd⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
        | skip =>
            dsimp only
            have ih := fwd29Unkilled_spec fE h1 h2 hinv rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ops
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
            have ih := fwd29Unkilled_spec fE h1 h2 hinv rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, he]
            · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf mst0 m40
              rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps29_cons, hsnd.1, hsnd.2]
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

def checkLeaf29 (acc : Mask4) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int))
    (m4 : Mask4) (rk : Bool) (ops : List (FastMat3Op × Nfa4Op)) : Bool :=
  if ok then
    match stackCmp3 [0] stk with
    | .neg =>
        if intNeZero (optMatVal mst) then
          if acc.hit m4 then
            if rk then true
            else
              match evalRevOps29 (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 ops with
              | (mstI, m4I) => intEqZero (optMatVal mstI) && !(acc.hit m4I)
          else false
        else false
    | _ => false
  else false

def checkTrie29 (acc : Mask4) (fE : Nat → PairEntry29) :
    WordTrie → Bool → Stack → Option (Int × Int × Int) → Mask4 → Bool → List (FastMat3Op × Nfa4Op) → Bool
  | .nil, _, _, _, _, _, _ => true
  | .node e here child sib, ok, stk, mst, m4, rk, ops =>
      match fwd29Seg fE (unpack55Word e) ok stk mst m4 rk ops with
      | (ok', stk', mst', m4', rk', ops') =>
          let okHere := if here then checkLeaf29 acc ok' stk' mst' m4' rk' ops' else true
          if okHere then
            if checkTrie29 acc fE child ok' stk' mst' m4' rk' ops' then
              checkTrie29 acc fE sib ok stk mst m4 rk ops
            else false
          else false

theorem checkTrie29_sound_aux (acc : Mask4) (fE : Nat → PairEntry29)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩)
    (hinv : ∀ k, InvActionSound fE k) :
    ∀ (t : WordTrie) (pref : List Nat) (ok : Bool) (stk : Stack)
      (mst : Option (Int × Int × Int)) (m4 : Mask4) (rk : Bool) (ops : List (FastMat3Op × Nfa4Op)),
      ok = pref.all (fun k => Nat.ble 1 k) →
      stk = evalWord (decWord pref) [0] →
      mst = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) pref →
      m4 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4_1 pref →
      (rk = true → ∃ k ∈ pref, (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero) →
      (rk = false → ∀ mst0 m40, evalRevOps29 mst0 m40 ops =
        (evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst0 (invWordNat pref),
         evalNfa4AuxNat (fun k => (fE k).nfaOp) m40 (invWordNat pref))) →
      checkTrie29 acc fE t ok stk mst m4 rk ops = true →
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
      dsimp only [checkTrie29] at hchk
      rcases hseg : fwd29Seg fE (unpack55Word e) ok stk mst m4 rk ops with ⟨ok', stk', mst', m4', rk', ops'⟩
      rw [hseg] at hchk; dsimp only at hchk
      have hInv' :
          ok' = (pref ++ unpack55Word e).all (fun k => Nat.ble 1 k) ∧
          stk' = evalWord (decWord (pref ++ unpack55Word e)) [0] ∧
          mst' = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) (pref ++ unpack55Word e) ∧
          m4' = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4_1 (pref ++ unpack55Word e) ∧
          (rk' = true → ∃ k ∈ pref ++ unpack55Word e, (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero) ∧
          (rk' = false → ∀ mst0 m40, evalRevOps29 mst0 m40 ops' =
            (evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst0 (invWordNat (pref ++ unpack55Word e)),
             evalNfa4AuxNat (fun k => (fE k).nfaOp) m40 (invWordNat (pref ++ unpack55Word e)))) := by
        cases rk with
        | true =>
            dsimp only [fwd29Seg] at hseg
            rcases hk : fwd29Killed fE (unpack55Word e) ok stk mst m4 with ⟨a, b, c, d⟩
            rw [hk] at hseg; cases hseg
            have hs := fwd29Killed_spec fE h1 h2 (unpack55Word e) ok stk mst m4
            rw [hk] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, ?_, fun hf => by cases hf⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2.1, hmst, evalMat3OptNat_append]
            · rw [hs.2.2.2, hm4, evalNfa4AuxNat_append]
            · intro _; rcases hrkt rfl with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_left _ hkm, hkz⟩
        | false =>
            dsimp only [fwd29Seg] at hseg
            have hs := fwd29Unkilled_spec fE h1 h2 hinv (unpack55Word e) ok stk mst m4 ops
            rw [hseg] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2.1, hmst, evalMat3OptNat_append]
            · rw [hs.2.2.2.1, hm4, evalNfa4AuxNat_append]
            · intro ht; rcases hs.2.2.2.2.1 ht with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_right _ hkm, hkz⟩
            · intro hf mst0 m40
              rw [hs.2.2.2.2.2 hf mst0 m40, hrkf rfl, invWordNat_append, evalMat3OptNat_append, evalNfa4AuxNat_append]
      cases hHereB : (if here then checkLeaf29 acc ok' stk' mst' m4' rk' ops' else true) with
      | false => rw [hHereB] at hchk; cases hchk
      | true =>
          rw [hHereB] at hchk; simp only [ite_true] at hchk
          cases hCB : checkTrie29 acc fE child ok' stk' mst' m4' rk' ops' with
          | false => rw [hCB] at hchk; cases hchk
          | true =>
              rw [hCB] at hchk; simp only [ite_true] at hchk
              cases hw with
              | here =>
                  simp only [ite_true] at hHereB
                  unfold checkLeaf29 at hHereB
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

theorem checkTrie29_sound (acc : Mask4) (fE : Nat → PairEntry29)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩)
    (hinv : ∀ k, InvActionSound fE k)
    {t : WordTrie} (hchk : checkTrie29 acc fE t true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true)
    {ns : List Nat} (hmem : TrieMem ns t) :
    checkPdNatWord ns = true ∧
    intNeZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) ns) = true ∧
    intEqZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) (invWordNat ns)) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) ns = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (invWordNat ns) = false := by
  have h := checkTrie29_sound_aux acc fE h1 h2 hinv t [] true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false []
    rfl rfl rfl rfl (fun hf => by cases hf) (fun _ _ _ => by simp [evalRevOps29, evalMat3OptNat, evalNfa4AuxNat, invWordNat]) hchk ns hmem
  simpa using h




-- ============================================================================
-- SECTION 5: 29TH ATLAS FAMILY `Asym_L10R4_zc4e1_zc9e7(2303)` (`78`c / `96` AST, `1,594` WORDS)
--   FIRST `e7`-CONTAINING DORMANT-`e7` SIDE-A SHARP ONSET (`r_K = 3 < 4 = r_+ = r_NFA`)
-- ============================================================================

def utZc4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))
def utZc9E7Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 8)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.app (.var 7) (.app (.var 8) (.app (.var 9) (.var 0)))))))))) (.app (.var 1) (.var 0))))))))))))))
def utLeftChain10 (idx : Nat) : UTerm :=
  .app (.app (.app (.app (.app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)
def utRightChain4 (idx : Nat) : UTerm :=
  .app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx)))

/-- `78`-cell / `96`-AST zero-Church closed UTLC term `utAsymL10R4Zc4E1Zc9E7` (dormant-`e7` Side-A onset). -/
def utAsymL10R4Zc4E1Zc9E7 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain10 1) (utRightChain4 0))) utZc9E7Body)) utZc4E1Body

theorem utAsymL10R4Zc4E1Zc9E7_isClosed : utAsymL10R4Zc4E1Zc9E7.isClosed 0 = true := rfl
theorem utAsymL10R4Zc4E1Zc9E7_astSize : utAsymL10R4Zc4E1Zc9E7.astSize = 96 := rfl

/-- 7-vertex, 12-edge `H_7` conflict graph inside `Asym_L10R4_zc4e1_zc9e7(2303)` (`chi = 4`, directed `K_3` on `(0, 2, 3)`). -/
def Atlas29H7Edge (i j : Fin 7) : Prop :=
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

theorem atlas29H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, Atlas29H7Edge i j → c i ≠ c j) : False := by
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
  have n63 : (c 6).val ≠ (c 3).val := fun h => hc 6 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_Atlas29H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, Atlas29H7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B :=
    (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fin3_lt_cases
        (hedge 0 2 (Or.inl ⟨rfl, rfl⟩))
        (hedge 0 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (hedge 2 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    exact theorem_nonneg_promise_ge_chromatic_dn K nn W B u v Atlas29H7Edge hcert hdiag hedge fun ⟨c, hc⟩ =>
      atlas29H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
        (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  have hnfa : ∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B := by
    intro r hr A hA
    rcases theorem_nfa_promise_ge_chromatic A W B u v Atlas29H7Edge hA hdiag hedge with ⟨c, hc⟩
    exact atlas29H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, hnfa⟩

def atlas29H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 93, .neg 86, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 99, .neg 86, .neg 94, .pos 1, .pos 86, .neg 93, .neg 104, .pos 1, .pos 93, .neg 86, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 106, .pos 100, .pos 94, .pos 86, .neg 120, .neg 128, .neg 147, .neg 155, .pos 1, .pos 147, .pos 128, .pos 120, .neg 86, .neg 94, .neg 100, .neg 106, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .neg 93, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 120, .neg 86, .neg 94, .neg 100, .neg 106, .pos 1, .pos 100, .pos 94, .pos 86, .neg 111, .neg 127, .pos 1, .pos 111, .neg 86, .neg 94, .neg 100, .pos 1, .pos 94, .pos 86, .neg 99, .neg 118, .neg 138, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 99, .neg 86, .neg 94, .pos 1, .pos 86, .neg 93, .neg 104, .pos 1, .pos 93, .neg 86, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 106, .pos 100, .pos 94, .pos 86, .neg 120, .neg 128, .neg 147, .neg 188, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 147, .pos 128, .pos 120, .neg 86, .neg 94, .neg 100, .neg 106, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .neg 93, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 111, .neg 86, .neg 94, .neg 100, .pos 1, .pos 94, .pos 86, .neg 99, .neg 118, .pos 1, .pos 99, .neg 86, .neg 94, .pos 1, .pos 86, .neg 93, .neg 104, .neg 131, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 93, .neg 86, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 237, .pos 222, .neg 223, .neg 258, .neg 1]
  | ⟨6, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 99, .neg 86, .neg 94, .pos 1, .pos 86, .neg 93, .neg 104, .pos 1, .pos 93, .neg 86, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 106, .pos 100, .pos 94, .pos 86, .neg 120, .neg 128, .neg 147, .neg 155, .pos 1, .pos 147, .pos 128, .pos 120, .neg 86, .neg 94, .neg 100, .neg 106, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .neg 93, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨_ + 7, h⟩ => False.elim (by omega)

def atlas29H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 100, .pos 94, .pos 86, .neg 117, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨2, _⟩ => [.pos 8, .neg 4]
  | ⟨3, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 222, .pos 104, .pos 93, .neg 86, .neg 1, .pos 94, .pos 86, .neg 99, .neg 1, .pos 118, .pos 99, .neg 86, .neg 94, .neg 1, .pos 100, .pos 94, .pos 86, .neg 111, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 139, .pos 127, .pos 111, .neg 86, .neg 94, .neg 100, .neg 1, .pos 106, .pos 100, .pos 94, .pos 86, .neg 120, .neg 1, .pos 128, .pos 120, .neg 121, .neg 133, .pos 1, .pos 121, .neg 86, .neg 94, .neg 100, .neg 106, .neg 1, .pos 15, .neg 16, .pos 1, .pos 106, .pos 100, .pos 94, .pos 86, .neg 120, .neg 128, .neg 148, .neg 187, .pos 1, .pos 148, .pos 128, .pos 120, .neg 86, .neg 94, .neg 100, .neg 106, .neg 1, .pos 16, .neg 15, .pos 1, .pos 106, .pos 100, .pos 94, .pos 86, .neg 121, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨4, _⟩ => [.pos 15, .neg 16, .pos 1, .pos 106, .pos 100, .pos 94, .pos 86, .neg 120, .neg 128, .neg 147, .neg 1, .pos 155, .pos 147, .pos 128, .pos 120, .neg 86, .neg 94, .neg 100, .neg 106, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 86, .neg 93, .neg 1, .pos 104, .pos 93, .neg 86, .neg 1, .pos 94, .pos 86, .neg 99, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨5, _⟩ => [.pos 8, .neg 4]
  | ⟨6, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 223, .pos 104, .pos 93, .neg 86, .neg 1, .pos 94, .pos 86, .neg 99, .neg 1, .pos 118, .pos 99, .neg 86, .neg 94, .neg 1, .pos 100, .pos 94, .pos 86, .neg 111, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 139, .pos 127, .pos 111, .neg 86, .neg 94, .neg 100, .neg 1, .pos 106, .pos 100, .pos 94, .pos 86, .neg 120, .neg 1, .pos 128, .pos 120, .neg 121, .neg 133, .pos 1, .pos 121, .neg 86, .neg 94, .neg 100, .neg 106, .neg 1, .pos 15, .neg 16, .pos 1, .pos 106, .pos 100, .pos 94, .pos 86, .neg 120, .neg 128, .neg 148, .neg 187, .neg 1, .pos 8, .neg 4]
  | ⟨_ + 7, h⟩ => False.elim (by omega)

private def a29_d8 : T8 PairEntry29 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩
private def a29_d64 : T64 PairEntry29 := T64.mk a29_d8 a29_d8 a29_d8 a29_d8 a29_d8 a29_d8 a29_d8 a29_d8
private def a29_8_0_0_0 : T8 PairEntry29 := T8.mk ⟨.id, .id, .skip⟩ ⟨.s2, .id, (.push .s1 .id)⟩ ⟨.s1, .id, (.push .s2 .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.s15, .id, (.push .s9 .id)⟩
private def a29_8_0_0_1 : T8 PairEntry29 := T8.mk ⟨.s9, .id, (.push .s15 .id)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)), (.mat m4_9 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_2 m4_4 m4_0), (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)) (.mat m4_9 m4_2 m4_4 m4_8))⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s23, .id, (.push .s12 (.mat m4_0 m4_2 m4_4 m4_0))⟩
private def a29_8_0_0_2 : T8 PairEntry29 := T8.mk ⟨.s12, (.mat m4_0 m4_2 m4_4 m4_0), (.push .s23 .id)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, (.push .s23 .id)⟩ ⟨.s23, .id, (.push .id .full)⟩ ⟨.id, .id, (.push (.mat (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 2) (Int.ofNat 90) (Int.negSucc 48) (Int.negSucc 2) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 2) (Int.ofNat 90) (Int.negSucc 48) (Int.negSucc 2) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), .id, .skip⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_0_3 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s20, .id, (.push .s19 .id)⟩ ⟨.s19, .id, (.push .s20 .id)⟩ ⟨.s13, .id, (.push .s16 .id)⟩
private def a29_8_0_0_4 : T8 PairEntry29 := T8.mk ⟨.s16, .id, (.push .s13 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_0_5 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_0_6 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_0_7 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 15) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), .id, (.push (.mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 15) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_64_0_0 : T64 PairEntry29 := T64.mk a29_8_0_0_0 a29_8_0_0_1 a29_8_0_0_2 a29_8_0_0_3 a29_8_0_0_4 a29_8_0_0_5 a29_8_0_0_6 a29_8_0_0_7
private def a29_8_0_1_0 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_1_1 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 68) (Int.ofNat 68) (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 12) (Int.ofNat 0) (Int.ofNat 221)), (.mat m4_1 m4_2 m4_12 m4_2), (.push (.mat (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 3)) .id)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 3)), .id, (.push (.mat (Int.negSucc 0) (Int.ofNat 68) (Int.ofNat 68) (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 12) (Int.ofNat 0) (Int.ofNat 221)) (.mat m4_1 m4_2 m4_12 m4_2))⟩ ⟨.id, .full, (.push .s1 .id)⟩ ⟨.s1, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_1_2 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_1_3 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_1_7 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 4) (Int.negSucc 5) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_1 m4_0 m4_4 m4_10))⟩ ⟨(.mat (Int.negSucc 4) (Int.negSucc 5) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_0 m4_4 m4_10), (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_64_0_1 : T64 PairEntry29 := T64.mk a29_8_0_1_0 a29_8_0_1_1 a29_8_0_1_2 a29_8_0_1_3 a29_8_0_1_0 a29_8_0_1_3 a29_8_0_1_0 a29_8_0_1_7
private def a29_8_0_2_1 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩
private def a29_8_0_2_2 : T8 PairEntry29 := T8.mk ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_2_4 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_2_5 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s5, .id, (.push .s4 .id)⟩ ⟨.s4, .id, (.push .s5 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_2_7 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)), (.mat m4_14 m4_7 m4_2 m4_1), (.push (.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)) (.mat m4_1 m4_1 m4_6 m4_8))⟩ ⟨(.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)), (.mat m4_1 m4_1 m4_6 m4_8), (.push (.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)) (.mat m4_14 m4_7 m4_2 m4_1))⟩ ⟨.s3, .id, (.push .s7 .id)⟩ ⟨.s7, .id, (.push .s3 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩
private def a29_64_0_2 : T64 PairEntry29 := T64.mk a29_8_0_1_2 a29_8_0_2_1 a29_8_0_2_2 a29_8_0_0_6 a29_8_0_2_4 a29_8_0_2_5 a29_8_0_2_4 a29_8_0_2_7
private def a29_8_0_3_0 : T8 PairEntry29 := T8.mk ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s6 .id)⟩ ⟨.s6, .id, (.push .s22 .id)⟩ ⟨.s6, .id, (.push .s8 .id)⟩
private def a29_8_0_3_1 : T8 PairEntry29 := T8.mk ⟨.s8, .id, (.push .s6 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s17, (.mat m4_8 m4_0 m4_2 m4_3), (.push .s17 (.mat m4_0 m4_0 m4_14 m4_4))⟩
private def a29_8_0_3_2 : T8 PairEntry29 := T8.mk ⟨.s17, (.mat m4_0 m4_0 m4_14 m4_4), (.push .s17 (.mat m4_8 m4_0 m4_2 m4_3))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s3, .id, (.push .s10 .id)⟩ ⟨.s10, .id, (.push .s3 .id)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_3_3 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s18, .id, (.push (.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)), .id, (.push .s18 .id)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_3_4 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push .id (.mat m4_0 m4_0 m4_4 m4_0))⟩ ⟨.id, (.mat m4_0 m4_0 m4_4 m4_0), (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_3_5 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)), (.mat m4_3 m4_2 m4_4 m4_10), (.push (.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)) (.mat m4_0 m4_2 m4_4 m4_1))⟩ ⟨(.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_2 m4_4 m4_1), (.push (.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)) (.mat m4_3 m4_2 m4_4 m4_10))⟩ ⟨(.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_6 m4_15 m4_1 m4_8), (.push .s6 .id)⟩ ⟨.s6, .id, (.push (.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_6 m4_15 m4_1 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s9, .id, (.push .s11 .id)⟩
private def a29_8_0_3_6 : T8 PairEntry29 := T8.mk ⟨.s11, .id, (.push .s9 .id)⟩ ⟨.s21, (.mat m4_2 m4_1 m4_5 m4_5), (.push (.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)) .id)⟩ ⟨(.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)), .id, (.push .s21 (.mat m4_2 m4_1 m4_5 m4_5))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .full, .kill⟩
private def a29_8_0_3_7 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨(.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)), (.mat m4_5 m4_0 m4_2 m4_2), (.push (.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_1 m4_4 m4_8 m4_8))⟩ ⟨(.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_8 m4_8), (.push (.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)) (.mat m4_5 m4_0 m4_2 m4_2))⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)), .id, (.push .s17 .id)⟩ ⟨.s17, .id, (.push (.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)) .id)⟩ ⟨.s14, .id, (.push .s10 .id)⟩
private def a29_64_0_3 : T64 PairEntry29 := T64.mk a29_8_0_3_0 a29_8_0_3_1 a29_8_0_3_2 a29_8_0_3_3 a29_8_0_3_4 a29_8_0_3_5 a29_8_0_3_6 a29_8_0_3_7
private def a29_8_0_4_0 : T8 PairEntry29 := T8.mk ⟨.s10, .id, (.push .s14 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)), .id, (.push .s24 .id)⟩ ⟨.s24, .id, (.push (.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)) .id)⟩ ⟨(.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_4_1 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s26, (.mat m4_2 m4_6 m4_12 m4_11), (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_2 m4_0 m4_1 m4_4))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_0 m4_1 m4_4), (.push .s26 (.mat m4_2 m4_6 m4_12 m4_11))⟩ ⟨(.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)), .id, .skip⟩
private def a29_8_0_4_2 : T8 PairEntry29 := T8.mk ⟨.id, .id, (.push (.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)) .id)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)) (.mat m4_1 m4_0 m4_0 m4_4))⟩ ⟨(.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_0 m4_4), (.push (.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)) .id)⟩ ⟨.s24, .id, (.push .s3 (.mat m4_2 m4_0 m4_2 m4_1))⟩ ⟨.s3, (.mat m4_2 m4_0 m4_2 m4_1), (.push .s24 .id)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_4_3 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)), .id, (.push .s8 .id)⟩ ⟨.s8, .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)) .id)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨(.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)) .id)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_4_4 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_0 m4_10 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_0 m4_10 m4_4 m4_0), (.push (.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s4, (.mat m4_5 m4_12 m4_12 m4_15), (.push .s25 (.mat m4_2 m4_0 m4_4 m4_1))⟩
private def a29_8_0_4_5 : T8 PairEntry29 := T8.mk ⟨.s25, (.mat m4_2 m4_0 m4_4 m4_1), (.push .s4 (.mat m4_5 m4_12 m4_12 m4_15))⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)) (.mat m4_0 m4_3 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_3 m4_4 m4_8), (.push (.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_4_6 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s4, .id, (.push .s11 .id)⟩ ⟨.s11, .id, (.push .s4 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)), (.mat m4_13 m4_2 m4_6 m4_2), (.push (.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)) (.mat m4_1 m4_0 m4_6 m4_14))⟩ ⟨(.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_6 m4_14), (.push (.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)) (.mat m4_13 m4_2 m4_6 m4_2))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_2 m4_0), (.push (.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_10 m4_4 m4_0))⟩
private def a29_8_0_4_7 : T8 PairEntry29 := T8.mk ⟨(.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_10 m4_4 m4_0), (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) (.mat m4_1 m4_0 m4_2 m4_0))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s10 .id)⟩ ⟨.s10, .id, (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)) (.mat m4_1 m4_3 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)), (.mat m4_1 m4_3 m4_4 m4_8), (.push (.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)), (.mat m4_14 m4_8 m4_5 m4_2), (.push (.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)) .id)⟩ ⟨(.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)), .id, (.push (.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)) (.mat m4_14 m4_8 m4_5 m4_2))⟩ ⟨.id, .full, .kill⟩
private def a29_64_0_4 : T64 PairEntry29 := T64.mk a29_8_0_4_0 a29_8_0_4_1 a29_8_0_4_2 a29_8_0_4_3 a29_8_0_4_4 a29_8_0_4_5 a29_8_0_4_6 a29_8_0_4_7
private def a29_8_0_5_0 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .id, (.push .s25 .id)⟩
private def a29_8_0_5_1 : T8 PairEntry29 := T8.mk ⟨.s25, .id, (.push .s11 .id)⟩ ⟨(.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s18 .id)⟩ ⟨.s18, .id, (.push .s22 .id)⟩ ⟨.s14, (.mat m4_3 m4_2 m4_4 m4_8), (.push .s4 .id)⟩
private def a29_8_0_5_2 : T8 PairEntry29 := T8.mk ⟨.s4, .id, (.push .s14 (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_2 m4_0), (.push (.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_6 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_2 m4_0))⟩ ⟨.s25, (.mat m4_3 m4_0 m4_12 m4_8), (.push (.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)) (.mat m4_1 m4_10 m4_0 m4_1))⟩ ⟨(.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)), (.mat m4_1 m4_10 m4_0 m4_1), (.push .s25 (.mat m4_3 m4_0 m4_12 m4_8))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), .id, .skip⟩
private def a29_8_0_5_3 : T8 PairEntry29 := T8.mk ⟨.id, .id, (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)) .id)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s24 (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨.s24, (.mat m4_0 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s8, .id, (.push .s9 (.mat m4_5 m4_3 m4_5 m4_8))⟩ ⟨.s9, (.mat m4_5 m4_3 m4_5 m4_8), (.push .s8 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_5_4 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)), (.mat m4_1 m4_1 m4_0 m4_8), (.push (.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)) (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_5_5 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)), .id, (.push .s20 .id)⟩ ⟨.s20, .id, (.push (.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)) .id)⟩ ⟨(.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s20 .id)⟩ ⟨.s20, .id, (.push (.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_5_6 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)), .id, (.push (.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)) (.mat m4_1 m4_4 m4_0 m4_8))⟩ ⟨(.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_0 m4_8), (.push (.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s17, (.mat m4_1 m4_6 m4_2 m4_4), (.push .s21 .id)⟩ ⟨.s21, .id, (.push .s17 (.mat m4_1 m4_6 m4_2 m4_4))⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_5_7 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)), (.mat m4_5 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)) (.mat m4_0 m4_0 m4_6 m4_12))⟩
private def a29_64_0_5 : T64 PairEntry29 := T64.mk a29_8_0_5_0 a29_8_0_5_1 a29_8_0_5_2 a29_8_0_5_3 a29_8_0_5_4 a29_8_0_5_5 a29_8_0_5_6 a29_8_0_5_7
private def a29_8_0_6_0 : T8 PairEntry29 := T8.mk ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_6 m4_12), (.push (.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)) (.mat m4_5 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)) (.mat m4_0 m4_0 m4_4 m4_12))⟩ ⟨(.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)), (.mat m4_0 m4_0 m4_4 m4_12), (.push (.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_6_1 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s6, (.mat m4_1 m4_0 m4_4 m4_0), (.push .s3 .id)⟩ ⟨.s3, .id, (.push .s6 (.mat m4_1 m4_0 m4_4 m4_0))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)), (.mat m4_3 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)) (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)), (.mat m4_0 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)) (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_6_3 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)), (.mat m4_1 m4_0 m4_8 m4_1), (.push (.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)) (.mat m4_0 m4_6 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), (.push (.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)) (.mat m4_1 m4_0 m4_8 m4_1))⟩ ⟨(.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)), .id, (.push .s24 .id)⟩ ⟨.s24, .id, (.push (.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)) .id)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_6_4 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_1 m4_0 m4_4 m4_8), (.push (.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s7, (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)) .id)⟩
private def a29_8_0_6_5 : T8 PairEntry29 := T8.mk ⟨(.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)), .id, (.push .s7 (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_6_7 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_0 m4_14 m4_4))⟩ ⟨(.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_14 m4_4), (.push (.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)) .id)⟩ ⟨.s14, (.mat m4_9 m4_2 m4_0 m4_0), (.push (.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)) (.mat m4_0 m4_9 m4_2 m4_6))⟩ ⟨(.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)), (.mat m4_0 m4_9 m4_2 m4_6), (.push .s14 (.mat m4_9 m4_2 m4_0 m4_0))⟩ ⟨.s7, .id, (.push (.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)) (.mat m4_0 m4_2 m4_4 m4_8))⟩
private def a29_64_0_6 : T64 PairEntry29 := T64.mk a29_8_0_6_0 a29_8_0_6_1 a29_8_0_1_3 a29_8_0_6_3 a29_8_0_6_4 a29_8_0_6_5 a29_8_0_1_3 a29_8_0_6_7
private def a29_8_0_7_0 : T8 PairEntry29 := T8.mk ⟨(.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)), (.mat m4_0 m4_2 m4_4 m4_8), (.push .s7 .id)⟩ ⟨.s17, .id, (.push (.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)) .id)⟩ ⟨(.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)), .id, (.push .s17 .id)⟩ ⟨.s20, (.mat m4_6 m4_1 m4_12 m4_8), (.push .s21 (.mat m4_1 m4_0 m4_0 m4_8))⟩ ⟨.s21, (.mat m4_1 m4_0 m4_0 m4_8), (.push .s20 (.mat m4_6 m4_1 m4_12 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_7_1 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)), .id, (.push (.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)) .id)⟩
private def a29_8_0_7_2 : T8 PairEntry29 := T8.mk ⟨(.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)) .id)⟩ ⟨(.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)), (.mat m4_13 m4_2 m4_4 m4_15), (.push (.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)) (.mat m4_0 m4_0 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)), (.mat m4_0 m4_0 m4_4 m4_8), (.push (.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)) (.mat m4_13 m4_2 m4_4 m4_15))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_7_3 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)), .id, (.push .s25 (.mat m4_7 m4_2 m4_4 m4_8))⟩ ⟨.s25, (.mat m4_7 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s22 .id)⟩
private def a29_8_0_7_4 : T8 PairEntry29 := T8.mk ⟨.s22, .id, (.push .s22 .id)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_0), (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)), (.mat m4_5 m4_2 m4_6 m4_10), (.push (.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_4 m4_10))⟩ ⟨(.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_10), (.push (.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)) (.mat m4_5 m4_2 m4_6 m4_10))⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_7_5 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)), (.mat m4_1 m4_0 m4_4 m4_8), (.push (.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_7_6 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, (.mat m4_1 m4_1 m4_0 m4_8), (.push (.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)) (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)), (.mat m4_0 m4_2 m4_4 m4_0), (.push .s22 (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a29_8_0_7_7 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s18, (.mat m4_1 m4_0 m4_2 m4_8), (.push (.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)), .id, (.push .s18 (.mat m4_1 m4_0 m4_2 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_64_0_7 : T64 PairEntry29 := T64.mk a29_8_0_7_0 a29_8_0_7_1 a29_8_0_7_2 a29_8_0_7_3 a29_8_0_7_4 a29_8_0_7_5 a29_8_0_7_6 a29_8_0_7_7
private def a29_512_0 : T512 PairEntry29 := T512.mk a29_64_0_0 a29_64_0_1 a29_64_0_2 a29_64_0_3 a29_64_0_4 a29_64_0_5 a29_64_0_6 a29_64_0_7
private def a29_8_1_0_0 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)), (.mat m4_5 m4_4 m4_4 m4_12), (.push .s25 .id)⟩ ⟨.s25, .id, (.push (.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)) (.mat m4_5 m4_4 m4_4 m4_12))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s20, .id, (.push (.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_0 m4_10 m4_4 m4_1))⟩
private def a29_8_1_0_1 : T8 PairEntry29 := T8.mk ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_10 m4_4 m4_1), (.push .s20 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_1_0_2 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s9 .id)⟩
private def a29_8_1_0_3 : T8 PairEntry29 := T8.mk ⟨.s9, .id, (.push (.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_4 m4_8), (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_1_0_4 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩
private def a29_8_1_0_6 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)), (.mat m4_1 m4_1 m4_0 m4_8), (.push .s22 (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨.s22, (.mat m4_0 m4_2 m4_4 m4_0), (.push (.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)) (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_1_0_7 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)), (.mat m4_1 m4_2 m4_2 m4_8), (.push .s10 .id)⟩ ⟨.s10, .id, (.push (.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)) (.mat m4_1 m4_2 m4_2 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_64_1_0 : T64 PairEntry29 := T64.mk a29_8_1_0_0 a29_8_1_0_1 a29_8_1_0_2 a29_8_1_0_3 a29_8_1_0_4 a29_8_0_1_3 a29_8_1_0_6 a29_8_1_0_7
private def a29_8_1_1_6 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s25, (.mat m4_1 m4_0 m4_4 m4_8), (.push .id .full)⟩ ⟨.id, .full, (.push .s25 (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_1_1_7 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_64_1_1 : T64 PairEntry29 := T64.mk a29_8_0_1_3 a29_8_0_1_3 a29_8_0_1_3 a29_8_0_1_3 a29_8_0_1_3 a29_8_0_1_3 a29_8_1_1_6 a29_8_1_1_7
private def a29_8_1_2_5 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩
private def a29_8_1_2_6 : T8 PairEntry29 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_64_1_2 : T64 PairEntry29 := T64.mk a29_8_1_0_4 a29_8_0_1_3 a29_8_0_1_3 a29_8_0_1_3 a29_8_0_1_3 a29_8_1_2_5 a29_8_1_2_6 a29_8_0_1_3
private def a29_8_1_3_0 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩
private def a29_8_1_3_4 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩
private def a29_8_1_3_5 : T8 PairEntry29 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a29_8_1_3_6 : T8 PairEntry29 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩
private def a29_64_1_3 : T64 PairEntry29 := T64.mk a29_8_1_3_0 a29_8_1_2_5 a29_8_1_2_6 a29_8_0_1_3 a29_8_1_3_4 a29_8_1_3_5 a29_8_1_3_6 a29_8_1_3_6
private def a29_64_1_4 : T64 PairEntry29 := T64.mk a29_8_1_2_5 a29_d8 a29_d8 a29_d8 a29_d8 a29_d8 a29_d8 a29_d8
private def a29_512_1 : T512 PairEntry29 := T512.mk a29_64_1_0 a29_64_1_1 a29_64_1_2 a29_64_1_3 a29_64_1_4 a29_d64 a29_d64 a29_d64
private def a29Tbl : T1024 PairEntry29 := T1024.mk a29_512_0 a29_512_1

def atlas29EntryNat (k : Nat) : PairEntry29 :=
  match k with
  | 0 => ⟨.id, .id, .skip⟩
  | 1 => ⟨.s2, .id, .push .s1 .id⟩
  | 2 => ⟨.s1, .id, .push .s2 .id⟩
  | _ => getT1024 a29Tbl ⟨.id, .id, .skip⟩ k

def atlas29MatOp (l : SignedLetter) : Mat3Op := (atlas29EntryNat (encLetter l)).matOp.toMat3Op
def atlas29Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K atlas29MatOp
def atlas29NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_15 (fun l => (atlas29EntryNat (encLetter l)).nfaOp)
def atlas29NFA4 : PromiseSafeNFA 4 := atlas29NFA4Dec.toNFA

-- Exact order-4 certification of M[-1] (`M[-1]^4 = I_3 ∧ M[-1]^2 ≠ I_3`)
def mulMat3Int (A B : Fin 3 → Fin 3 → Int) : Fin 3 → Fin 3 → Int :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def idMat3Int : Fin 3 → Fin 3 → Int :=
  fun i j => if i.val = j.val then 1 else 0

def mat3OpInt : Mat3Op → Fin 3 → Fin 3 → Int
  | .id => idMat3Int
  | .zero => fun _ _ => 0
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8 => fun i j =>
      match i.val, j.val with
      | 0, 0 => a0 | 0, 1 => a1 | 0, 2 => a2
      | 1, 0 => a3 | 1, 1 => a4 | 1, 2 => a5
      | 2, 0 => a6 | 2, 1 => a7 | 2, 2 => a8
      | _, _ => 0

/-- `[机证]` Exact order-4 finite-group certification of `M[-1]` in Atlas #29 (`M[-1]^4 = I_3` and `M[-1]^2 ≠ I_3`). -/
theorem theorem_Atlas29_Mneg1_order4 :
    let M := mat3OpInt (atlas29MatOp (.neg 1))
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

theorem atlas29EntryNat_ge_1024 {k : Nat} (hk : 1024 ≤ k) :
    atlas29EntryNat k = ⟨.id, .id, .skip⟩ := by
  have heq : atlas29EntryNat k = getT1024 a29Tbl ⟨.id, .id, .skip⟩ k := by
    cases k with | zero => exact False.elim (by omega) | succ k1 => cases k1 with | zero => exact False.elim (by omega) | succ k2 => cases k2 with | zero => exact False.elim (by omega) | succ _ => rfl
  rw [heq]; exact getT1024_ge a29Tbl ⟨.id, .id, .skip⟩ hk

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas29Pair_0_1024_ok : checkPair29Step atlas29EntryNat 10 0 512 = true := Eq.refl true

theorem atlas29EntryNat_inv_sound : ∀ k : Nat, InvActionSound atlas29EntryNat k := by
  intro k
  by_cases hlt : k < 1024
  · exact checkPair29Step_sound atlas29EntryNat 10 0 1024 rfl atlas29Pair_0_1024_ok k (Nat.zero_le k) hlt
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
      rw [atlas29EntryNat_ge_1024 hge, atlas29EntryNat_ge_1024 hinv_ge]
      exact ⟨rfl, rfl⟩
end

def atlas29Trie_0 : WordTrie := (.node 2102786 true (.node 1239150146850664126585242633 false (.node 13980167683 true (.node 634444875187540032811645807114 true (.node 1330527338889299954891005329155856908 true (.node 634444875187540032811645807114 true (.node 1686643779763089879627261980449185068447034016708396681649574643222 true .nil .nil) (.node 1131763278340 true (.node 634444875187540032811645807114 true (.node 1686643779763089879627261991327586985950785520553153662983914653206 true .nil .nil) (.node 1445558707555693800002706988277553323574798 true .nil (.node 96321512325287832577543 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true (.node 1686643779763089879627261991327586985950785520553153662983914653206 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 1149021366833669 false (.node 1481646620261232372724362323213611189177157135 true .nil (.node 69830087476880445958 true (.node 513 false (.node 6292994 true .nil (.node 11265 false (.node 2589841523826224510167660763298580979371914516158094887687429969413655 true .nil (.node 9729 true (.node 1330527338889299954891005338827883020 false (.node 605053782641925843059208 false (.node 6292994 true .nil (.node 19446610924261028837990651620019923081480760003161095128406794885957298822905656772124 true .nil (.node 21372205375352563828513011848044028441233978180264763582102948630249836247554233206300 true .nil .nil))) (.node 96604132141329142206473343935577919041679359815675020818 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 22579550723 true (.node 634444875187540032811645807114 true (.node 1686643779763089879627261980449185068447034016708396681649574643222 true .nil .nil) (.node 1131763268100 true (.node 634444875187540032811645807114 true (.node 1686643779763089879627261991327586985950785520553153662983914653206 true .nil .nil) (.node 1445558707555693800002706988277553323574798 true .nil (.node 84505210809669971984903 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true (.node 1686643779763089879627261991327586985950785520553153662983914653206 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 40883730730026102152879839255696389441037 true .nil .nil))) .nil) (.node 3073 false (.node 6657 false (.node 649671552192040993599123691144715 true .nil (.node 11777 true (.node 634444875187540032811645807114 true .nil (.node 21870383373069410962951 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) (.node 13825 false (.node 649671552192040993599123691144715 true .nil (.node 19969 true (.node 634444875187540032811645807114 true .nil (.node 31326656821659605480967 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) (.node 22017 false (.node 649671552192040993599123691144715 true .nil (.node 29185 true .nil .nil)) .nil))) .nil))
def atlas29Trie_1 : WordTrie := (.node 3243799043 false (.node 634444875187540032811645807114 true .nil (.node 43144112387985887550983 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) (.node 4201986 true (.node 1100586419204 false (.node 92438790659 false (.node 537395715 false (.node 8392194 true .nil (.node 29169441116804436374677609402265906975193405248198518894994145970350719049162091925020 true .nil (.node 31089344111891205553750318589780494626186792193906798741745090119565629532959651401244 true .nil .nil))) (.node 135117715672315640360451440388866571 false (.node 8392194 true .nil (.node 32072139695603212112902927677225602407094184074742219333965194849584004247272822258752478611770912 true .nil (.node 34183095350967325749511069978518863135459650976418411426370916057381018460327376624210901808975392 true .nil .nil))) .nil)) (.node 136041682647079848432765971175926397274254097402384 true (.node 550296894980 true (.node 1428642851895441130293572366629827239016528399 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232009966091 true (.node 550296894980 true (.node 1299343104499877492041525704105483 false (.node 513 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 1280936583257348021778514796591131245037107991326634604922507665109460930901634374995252941716258375875093422398656172910136430661045791510325985201234210716551719205089180380249289546847351732687154320991231142949308210810763407057799146901072 true .nil .nil)) (.node 1594354843040941832690031284251166888735152049680 false (.node 1748705506311745716047023608529014403792407790362552697363 false (.node 8392194 true .nil (.node 29169441116804436374677609402265906975193405248198518894994145970350719049162091925020 true .nil (.node 31089344111891205553750318589780494626186792193906798741745090119565629532959651401244 true .nil .nil))) (.node 337409 true (.node 550296894980 true .nil (.node 383489 true .nil .nil)) .nil)) .nil)) .nil) (.node 1554541556770301030049069184688963501687310 false (.node 8392194 true .nil (.node 39410425724158824557668955849296468312091583979350894032914027833279073518959963480909501172719996410381027159872038 true (.node 550296894980 true (.node 1768574188224324177228150257306409856052997915831033938686890584932617752 true .nil .nil) (.node 338433 true .nil .nil)) .nil)) (.node 221697 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) .nil) (.node 1297168763603051014 true (.node 550296894980 true (.node 1570809427599530611815373016726350525096852269581174571539 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659620369921380046884830215224726888531791075175617031629788832764651924233537784440187554004775311724769847846 true .nil (.node 17595945190404 false (.node 351966113416695013756555646031788198905819467578014609895989362739219722541079291354843793490667037665826 true .nil (.node 426414484649619890408920480512858341954128858476728685740925634077219761937137837508278091507988137317117185992179238 true .nil (.node 1288060686072707009807716214438765000527936081065284052132614829257379560824952742096262887700096060116713692768047150864723996083803509949961712292488069789425920257363769475273612705747346142309024433599533938223867786180482483938767128235600 true .nil .nil))) .nil))) (.node 326188894779752699037207982542447240721124512174632916691073887904398765794022930046027047024720488993 true .nil (.node 380292651104583926153359430055517686704177614821043643734711643812895282824247772361337627044986950895520846986789 true .nil (.node 533402546554800116036429636619727977896344357518192277455082948778909763420490612363088996729776394923447259497568932312754871421083811843972116606359703091 true .nil (.node 705628030244322295926494249622622958865431174102516642799037608711032362345980399557202790310952297479811950203350355223113227921352293685448566872052086524523804617640482721955387 true (.node 550296894980 true .nil (.node 1535477768736977991252583121597718744534542 true .nil .nil)) .nil))))) .nil) (.node 1773278601512126556424574750008615665556962428333144648211 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) (.node 2605101153267931961213364733768702886947611038229248790900408778107716998225417556925871373774029666989603 true (.node 550296894980 true .nil .nil) .nil)) .nil)) .nil)) .nil)) .nil) .nil))
def atlas29Trie_2 : WordTrie := (.node 4620131368315126790 false (.node 107317964920765022726 false (.node 21944648437409829561574237698785891174388062675472 false (.node 4164620306772860711291612353174432308997130230916003074396945569948479341529550558333136349552402702885136607087801417801387747284542043432245143880692435699537667639 true .nil (.node 206337 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427599530611815373016726350525096852269581174571539 false (.node 563500254498309 true .nil (.node 326188894779752699037207982542447240721124512174632916691073887904398765794022930046027047024720488993 true .nil .nil)) .nil) .nil)) .nil) .nil)) (.node 22305510482320467810065461081683541461306894 true .nil .nil)) (.node 116977250512500844764679 false (.node 513 false (.node 875747338979846767848927293753411420865310364870190085496329188459646005403433593347487816923622780470678698240317941158411611639974555856917547767528325198316730788586013674791467936317 true .nil (.node 1017888035618944286467511666135076737785534894125048944447390720925387730078744157954406352153744106786775043229255681403639264805349293365366825999948269511306052156117429208210942462781770698304 true .nil .nil)) (.node 1287909585638176326151 false (.node 19490763170013484960895622410037771 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6040714932033941339361652331556010856944773670402714893374121673490967 false (.node 8392194 true .nil (.node 17595945190404 false (.node 875747338979846767848927293753411420865310364870190085496329188459646005403433593347487816923622780470678698240317941158411611639974555856917547767528325198316730788586013674791467936317 true .nil (.node 1017888035618944286467511666135076737785534894125048944447390720925387730078744157954406352153744106786775043229255681403639264805349293365366825999948269511306052156117429208210942462781770698304 true .nil .nil)) .nil)) (.node 14849 true (.node 1428642851895441130293572366629827239016528399 false (.node 2234917699894254132058750665945133966202846070799496732395581900171266401392657779579932123949365487404128879304662496059176535298652008287163734326052926259765 false (.node 8392194 true .nil (.node 34183095351058659685329920239502343469955104766412897818719956174614442705901073171682600666795552 true .nil .nil)) (.node 1438889388284433529792232010061323 true (.node 550296894980 true .nil (.node 1630054967431975172884732769404414592745266482704 true .nil (.node 342529 true .nil .nil))) .nil)) .nil) .nil)) .nil)) (.node 1881925501110369074263620674859132950998227217871826844002026005 false (.node 8392194 true .nil (.node 17595945190404 false (.node 875747338979846767848927293753411420865310364870190085496329188459646005403433593347487816923622780470678698240317941158411611639974555856917547767528325198316730788586013674791467936317 true .nil (.node 1017888035618944286467511666135076737785534894125048944447390720925387730078744157954406352153744106786775043229255681403639264805349293365366825999948269511306052156117429208210942462781770698304 true .nil .nil)) .nil)) .nil)) (.node 19811273050791971259756966409 false (.node 1833650624986345075949723827336919807471027791187204057178574357 true .nil (.node 132609 true (.node 550296894980 true (.node 1768574188195399292431488432346654538254433583911215754733380958502784536 true .nil .nil) (.node 138753 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1768574188195399292431488432346654538254433583911215754733380958502784536 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 137514818018287717441023366665 false (.node 513 false (.node 559153018234519797454014174328339757115249872993298611662723021742936237053949143171968292961155786015071500536963978335848165822799319925541831216 false (.node 8392194 true .nil (.node 94778432531332920648702378786462568106201264119984810365545203000029430053383221084951371281019952122538512237411152010408752887486180912753077078776716120457820877006533501162396706249986977046828397542140720071426550506629707 true .nil .nil)) (.node 747603334290763128388871359704444628838681163087059530758459399066889765023205057292346903179482619474656796377263812654288009391140777991726 true .nil (.node 923473667861582443746498905633755901835194381566256758339630466161022888734763254157525055484248633695757779371661076649781851304894418667856847637069362 true .nil (.node 971764723581691977391419786873361925131375501495290899337433587414853508169641942017542272399782222603651557418114625538140215507880828270973729873002354292276 true .nil .nil)))) (.node 1357724743810181139938281993 true (.node 550296894980 true (.node 1608508853820997170895703834717330909312812410784960048941588 true (.node 550296894980 true (.node 1428642851895441130293572366629827239016528399 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232009983499 true (.node 550296894980 true (.node 1299343104499877492041525704105483 false (.node 513 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 1280936583257348021778514796591131245037107991326634604922507665109460930901634374995252941716258375875093422398656172910136430661045791510325985201234210716551719205089180380249289546847351732687154320991231142949308210810763407057799146901072 true .nil .nil)) (.node 1594354843040941832690031284251166888735152090640 false (.node 1833650624986345075949723827336919807471027791187204057178574357 true .nil (.node 384513 true .nil .nil)) .nil)) .nil) (.node 1554541556770301030049069184688963501687310 false (.node 8392194 true .nil (.node 39410425724158824557668955849296468312091583979350894032914027833279073518959963480909501172719996410381027159912998 true .nil .nil)) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil)) .nil))) .nil)
def atlas29Trie_3 : WordTrie := (.node 7080330720157549557225615435883604739280682561394337107672683573640038936 false (.node 697584189221326206336347865001078183952910 false (.node 19033948408216293907124631259658 false (.node 513 false (.node 554067035140 false (.node 1811020169174871683756312179315240174290756391159352707518557174342977545753 false (.node 3828253503276007578971774202885146716511766782644271518375907998921711073902932236350013778846743038810690315140042420144939290125770922198182518948955501108 false (.node 550296894980 true .nil (.node 385537 true .nil .nil)) (.node 239105 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) (.node 323618049315110488614180337383451349315036470988030638527237787706551677992018623900878305758751 true .nil .nil)) (.node 323618049315110488614180337383451349315036470988030638527237787706551677992018623900878305758751 true .nil (.node 1740842100063650519529276806992793647523648636565204300433061147945640596033182090299369918010530015248626897177984535444785880057575774178596450388703486466065472082996608931921469439255396101424053169737921452777051738724106284555847358774251844800083 true .nil .nil))) (.node 1297168763603069446 true (.node 550296894980 true (.node 1570809427599530611815373016726350525096852269581174571539 false (.node 537395715 false (.node 8392194 true .nil (.node 17595945190404 false (.node 351966113416695013756555646031788198905819467578014609895989362739219722541079291354843793490667037665826 true .nil (.node 426414484649619890408920480512858341954128858476728685740925634077219761937137837508278091507988137317117185992179238 true .nil (.node 1288060686072707009807716214438765000527936081065284052132614829257379560824952742096262887700096060116713692768047150864723996083803509949961712292488069789425920257363769475273612705747346142309024433599533938223867786180482483938767128235600 true .nil .nil))) .nil)) (.node 326188894779752699037207982542447240721124512174632916691073887904398765794022930046027047024720488993 true .nil (.node 380292651104583926153359430055517686704177614821043643734711643812895282824247772361337627044986950895520846986789 true .nil (.node 508692308955001941715650211925247171303123815077011373000224064616117251797190296519364353875900645183036098001069004357104178830226718753788105589297 false (.node 8392194 true .nil (.node 33630075978506285079209979002249030855991120502439581160947844433135627867961408280182300777158356766242 true .nil .nil)) (.node 705628030244322295926494249622622958865431174102516642799037608711032362345980399557202790310952297479811950203350355223113227921352293685448566872052086524523804617640482721955387 true (.node 550296894980 true .nil .nil) .nil))))) .nil) (.node 1773278601512126556424574750008615665556962428333144670739 true (.node 545263107 true .nil (.node 2605101153267931961213364733768702886947611038229248790900408778107716998225417556925871373774029667036707 true .nil .nil)) (.node 223745 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) (.node 19811273050791971259756839433 false (.node 537395715 false (.node 8392194 true .nil (.node 33630075938839077538341687850041175926229891239551794328153924948924985584465565711117603659532843617826 true .nil (.node 35843573390719632237327303538134276782254861719860734573437777514671802300905663266136132731887320829474 true .nil .nil))) (.node 248889072843952668764163553260670540298888567201321852983625751208523743369961524298780189 true .nil .nil)) .nil)) (.node 1464345711457231513264258500669211148 false (.node 8392194 true .nil (.node 17595945190404 false (.node 586314435248279831135140366860513189156880250823821085022851455247121107705081776750689824760036889476539613747047540547490326325807619690244951167209010 true .nil (.node 747603334290763128388871359704444628838681163087059530758459399066889765023205057292346903179482619474656796377263812654288009391140777991726 true .nil .nil)) .nil)) (.node 139777 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1268889750481243982038953361930 false (.node 19033948408216293907124631259658 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1395159189481249235286397180332102633781774 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232010072587 true (.node 550296894980 true .nil (.node 354817 true .nil .nil)) .nil)) (.node 323618049315110488614180337383451349315036470988030638527237787706551677992018623900878305758751 true .nil .nil)) .nil) (.node 323618049315110488614180337383451349315036470988030638527237787706551677992018623900878305758751 true .nil (.node 1740842100063650519529276806992793647523648636565204300433061147945640596033182090299369918010530015248626897177984535444785880057575774178596450388703486466065472082996608931921469439255396101424053169737921452777051738724106284555847358774251844800083 true .nil .nil))) (.node 1297168763603130886 true (.node 550296894980 true .nil (.node 312833 true .nil .nil)) .nil)) (.node 21272192461319415865006886560138265100 false (.node 8392194 true .nil (.node 33630075938839077538341687850041175926229891239551794328153924948924985584465565711117603659532843617826 true .nil .nil)) .nil)) .nil) .nil)) .nil) .nil))) .nil)
def atlas29Trie_4 : WordTrie := (.node 4620131368315126790 false (.node 293729868534085739745527045716995113185333574291332847453059902626839626229457997774090375669894904346923827647722788514955817 false (.node 1203629256264470915048746848592286415707784486852870237738783065142454333504477172423213037817603247254030781989 true .nil (.node 248889072843952668764163553260670540298888567201321852983625751208523743369961524298780189 true .nil .nil)) (.node 155877405750170688386054792686467595 false (.node 1150436756792709846818473333211981889861473540644406138007694144811944116761 false (.node 19490763170013484960895622411102731 true (.node 513 false (.node 8392194 true .nil (.node 106047382229227880682224220561077783266984789557246779248352616818374885786541902623899382145879661396621659795163036480339805391880575941479832373177018173930728669231089002342898728120180542262368378596298961292622254918896974680836584190477602386 true .nil (.node 16385 false (.node 6040714933640879383620642607097972949286066376422494046185983855559191 false (.node 8392194 true .nil (.node 32599540091533476169095426233362049342935994051320123243343505390617479775332636026287951390 true .nil .nil)) (.node 14849 true (.node 1428642851895441130293572366629827239016528399 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232010113547 true .nil .nil)) .nil) .nil)) .nil))) (.node 1883532439154628064539162636951474243704246997024638706184094229 false (.node 8392194 true .nil (.node 32599540091533476169095426233362049342935994051320123243343505390617479775332636026287951390 true .nil .nil)) .nil)) (.node 32599540091412981773670524917831673878708833723158591100232921028268294326262997121692077598 true .nil .nil)) (.node 1438889388284433529792232009901579 true (.node 550296894980 true (.node 1299343104499877492041525704105483 false (.node 513 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 1280936583257348021778514796591131245037107991326634604922507665109460930901634374995252941716258375875093422398656172910136430661045791510325985201234210716551719205089180380249289546847351732687154320991231142949308210810763407057799146901072 true .nil (.node 875747338979846767848927293753411420865310364870190085496329188459646005403433593347487816923622780470678698240317941158411611639974555856917547767528325198316730788586013674791467936317 true .nil (.node 1628351449829002173788564563154239010764747085909316315588427398918089440914642574933598737380828847905915498348419104921545989736979337471052263300999127707162388545264273842508708081792120919428894219545115747420270188370865383501671576561849082656591444 true .nil (.node 970733676546997343509208360800816285882506269574212021300688477445018510893577726320654251245254618441367190579658204463614716344212811818472696304271955024057438045613698204241697752744510 false (.node 8392194 true .nil (.node 29649108993455203447174731561166484774520386660740707987218115020233088006360602 true .nil .nil)) .nil))))) (.node 1287909585638176326151 false (.node 19490763170013484960895622410071563 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6040714932033941339361652331556010856944773670402714893374121673490967 false (.node 8392194 true .nil (.node 29169441116804436374677609402265906975193405248198518894994145970350719049162091925020 true .nil (.node 17595945190404 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 875747338979846767848927293753411420865310364870190085496329188459646005403433593347487816923622780470678698240317941158411611639974555856917547767528325198316730788586013674791467936317 true .nil (.node 1628351449829002173788564563154239010764747085909316315588427398918089440914642574933598737380828847905915498348419104921545989736979337471052263300999127707162388545264273842508708081792120919428894219545115747420270188370865383501671576561849082656591444 true .nil .nil))) .nil))) (.node 14849 true .nil .nil)) .nil)) (.node 1881925501110369074263620674859132950998227217871826844002026005 false (.node 8392194 true .nil (.node 29169441116804436374677609402265906975193405248198518894994145970350719049162091925020 true .nil (.node 17595945190404 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 875747338979846767848927293753411420865310364870190085496329188459646005403433593347487816923622780470678698240317941158411611639974555856917547767528325198316730788586013674791467936317 true .nil (.node 1628351449829002173788564563154239010764747085909316315588427398918089440914642574933598737380828847905915498348419104921545989736979337471052263300999127707162388545264273842508708081792120919428894219545115747420270188370865383501671576561849082656591444 true .nil .nil))) .nil))) .nil)) (.node 19811273050791971259757031945 false (.node 1748705506311745716047023608529014403792407790362552697363 false (.node 8392194 true .nil (.node 29169441116804436374677609402265906975193405248198518894994145970350719049162091925020 true .nil (.node 17595945190404 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 1280936583257348021778514796591131245037107991326634604922507665109460930901634374995252941716258375875093422398656172910136430661045791510325985201234210716551719205089180380249289546847351732687154320991231142949308210810763407057799146901072 true .nil .nil)) .nil))) (.node 212481 true (.node 550296894980 true (.node 1686643779940985958510864670130400217298921188269820933087712248342 false (.node 8392194 true .nil (.node 29169441116804436374677609402265906975193405248198518894994145970350719049162091925020 true .nil (.node 17595945190404 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 1280936583257348021778514796591131245037107991326634604922507665109460930901634374995252941716258375875093422398656172910136430661045791510325985201234210716551719205089180380249289546847351732687154320991231142949308210810763407057799146901072 true .nil .nil)) .nil))) .nil) (.node 231937 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) .nil) (.node 1554541556770301030049069184688963501687310 false (.node 8392194 true .nil (.node 39410425724158824557668955849296468312091583979350894032914027833279073518959963480909501172719996410381027159769638 true (.node 550296894980 true .nil .nil) .nil)) .nil)) .nil)) .nil)) .nil)
def atlas29Trie_5 : WordTrie := (.node 4620131368315126790 false (.node 202340441048292485382364783126311222284084600232847272027386986243606 false (.node 3828253503276007578971774202885146716511766782644271518375907998921711073902932236350013778846743038810690315140042420144939290125770922198182518948955357748 false (.node 972290453646773004319888358787317262737349109589346698248271103927841990902305263132 true .nil (.node 4971667045504322820545435764033314928514946464097232427821767616923325617929101871059875675400249437970442072898202771871240580092686406649175492307114035416663026095147000059536327229 true (.node 513 false (.node 8392194 true .nil (.node 117330016491030992018305599524265058279298940299162085175659279005990347239573124972105968120440765352086799178985917059445979983829157636994367095923739384860462109028531449244473162361217949613816250371933266567970761569739520388820230209190241719291476 true .nil .nil)) (.node 8108983362526318798436283030289699229313340513378124561168275664355835062426889616233199515408729969595853650846331811126726563554864021352618061798820980683753160566511531288115481711621049294009614497514379023378559536801139303419950957334097 true .nil .nil)) (.node 213505 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1768574188224324177228150257306409856052997915831033938686890584932617752 true .nil .nil) .nil)) .nil) .nil))) (.node 145921 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1299343104499877492041525704105483 false (.node 513 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 1280936583257348021778514796591131245037107991326634604922507665109460930901634374995252941716258375875093422398656172910136430661045791510325985201234210716551719205089180380249289546847351732687154320991231142949308210810763407057799146901072 true .nil (.node 875747338979846767848927293753411420865310364870190085496329188459646005403433593347487816923622780470678698240317941158411611639974555856917547767528325198316730788586013674791467936317 true .nil (.node 1628351449829002173788564563154239010764747085909316315588427398918089440914642574933598737380828847905915498348419104921545989736979337471052263300999127707162388545264273842508708081792120919428894219545115747420270188370865383501671576561849082656591444 true .nil (.node 970733676546997343509208360800816285882506269574212021300688477445018510893577726320654251245254618441367190579658204463614716344212811818472696304271955024057438045613698204241697752744510 false (.node 8392194 true .nil (.node 29649108993455203447174731561166484774520386660740707987218115020233088006360602 true .nil .nil)) .nil))))) (.node 1287909585638176326151 false (.node 19490763170013484960895622410149387 true (.node 545263107 true .nil (.node 1973341914252306362415050312761090193225917103207168704776268406590999 true .nil .nil)) (.node 19811273050791971259757109769 false (.node 1748705506311745716047023608529014403792407790362552697363 false (.node 8392194 true .nil (.node 29169441116804436374677609402265906975193405248198518894994145970350719049162091925020 true .nil (.node 31089344111891205553750318589780494626186792193906798741745090119565629532959651401244 true .nil .nil))) (.node 313857 true (.node 550296894980 true .nil (.node 355841 true .nil .nil)) .nil)) .nil)) .nil)) .nil) .nil)) .nil) .nil)) (.node 176963858250317982841965204366496025877531110034960 true (.node 550296894980 true (.node 1025 false (.node 1395159189481249235286397180332102633781774 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232009969163 true (.node 550296894980 true (.node 1299343104499877492041525704105483 false (.node 513 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 1280936583257348021778514796591131245037107991326634604922507665109460930901634374995252941716258375875093422398656172910136430661045791510325985201234210716551719205089180380249289546847351732687154320991231142949308210810763407057799146901072 true .nil .nil)) (.node 1594354843040941832690031284251166888735152052752 false (.node 1748705506311745716047023608529014403792407790362552697363 false (.node 8392194 true .nil (.node 29169441116804436374677609402265906975193405248198518894994145970350719049162091925020 true .nil (.node 31089344111891205553750318589780494626186792193906798741745090119565629532959651401244 true .nil .nil))) (.node 343553 true (.node 550296894980 true .nil (.node 389633 true .nil .nil)) .nil)) .nil)) .nil) (.node 1554541556770301030049069184688963501687310 false (.node 8392194 true .nil (.node 39410425724158824557668955849296468312091583979350894032914027833279073518959963480909501172719996410381027159875110 true (.node 550296894980 true (.node 1768574188224324177228150257306409856052997915831033938686890584932617752 true .nil .nil) (.node 344577 true .nil .nil)) .nil)) (.node 224769 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) (.node 358117546540883224605289515530074113336691828788744746784559562192170259901181836792950638791825425028491811 true .nil .nil)) .nil) .nil) .nil)) .nil)
def atlas29Trie_6 : WordTrie := (.node 6752329559476422855902262539566056923726799128009434357488078704150 false (.node 513 false (.node 554067035140 false (.node 429058604084283405792695710249946897806097389804728075179341697099343196093346922986209906904395867489662783037600972327 true .nil (.node 573668660363711400520194077428497359638078559941593652520068115709513216619073592435672643257013460750882352210638369550886921534518060532232931178116022835 false (.node 24707477691202596949822497144084866474494946844051497457406472725 true .nil (.node 74767000081742877509812369447181377840013252841960864103877498571024584037598091269902021091717171647332056035887680014141032560776503973543462674778384662602047107192393117819625574822556367371841 true .nil .nil)) (.node 795197084722729218740756982311403436667242113222783261248583490898434515497281962635174774286130201639619197516574446834235966750864098616773618415962899091983987886387907604669089413693 true (.node 513 false (.node 541081091 true (.node 1608508853820997170895703834717330909312812410784960048941588 true (.node 550296894980 true .nil .nil) .nil) (.node 283913676894724 true .nil .nil)) (.node 1535477768736977991252583121597718744534542 true .nil .nil)) .nil))) (.node 358117546540883224605289515530074113336691828788744746784559562192170259901181836792950638791825425028491811 true .nil (.node 429058604084283405792695710249946897806097389804728075179341697099343196093346922986209906904395867489662783037600972327 true .nil (.node 573668660363711400520194077428497359638078559941593652520068115709513216619073592435672643257013460750882352210638369550886921534518060532232931178116022835 false (.node 24707477691202596949822497144084866474494946844051497457406471701 true (.node 545263107 true .nil .nil) (.node 25113772174180352424605338266307974928477186043416258773523 false (.node 827074572760581 true (.node 550296894980 true .nil .nil) (.node 3454180630144093695025801036552498453506699488019919479140869772669424900106998324275045839681907232265644854970740950319134385204810746414 true (.node 545263107 true .nil (.node 3938266417733929106028646616411974721026721705971919429453741816177562115223468520951158399301762746399047578293669053260928797028794262176853363418730035 true .nil .nil)) .nil)) .nil)) (.node 795197084722729218740756982311403436667242113222783261248583490898434515497281962635174774286130201639619197516574446834235966750864098616773618415962899091983987886387907604669089412669 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809562006895353741742376168306790609417002167213640211 true (.node 513 false (.node 541081091 true (.node 2459605085236020571009202043553003463917740993344683408474279395528771403772659173923840392695328 true .nil .nil) (.node 323618049315110488614180337383451349315036470988030638527237787706551677992018623900878305758751 true .nil .nil)) (.node 1297168763603257862 true .nil .nil)) (.node 260822860081668 true .nil .nil)) .nil) (.node 260822860080644 true .nil .nil)) (.node 1464345711457231513264258500669211148 false (.node 8392194 true .nil (.node 57598401723896964235622927061591567807286053298066761484607930334635852934928847153780618991236847028110547206146284265308766399934745325132137295437639284504399414 true .nil .nil)) .nil)) .nil))))) (.node 1297168763603052038 true (.node 550296894980 true (.node 1570809427599530611815373016726350525096852269581174571539 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659620369921380046884830215224726888531791075175617031629788832764651924233537784440187554004775311724769847846 true .nil (.node 17595945190404 false (.node 351966113416695013756555646031788198905819467578014609895989362739219722541079291354843793490667037665826 true .nil (.node 426414484649619890408920480512858341954128858476728685740925634077219761937137837508278091507988137317117185992179238 true .nil (.node 1288060686072707009807716214438765000527936081065284052132614829257379560824952742096262887700096060116713692768047150864723996083803509949961712292488069789425920257363769475273612705747346142309024433599533938223867786180482483938767128235600 true .nil .nil))) .nil))) (.node 326188894779752699037207982542447240721124512174632916691073887904398765794022930046027047024720488993 true .nil (.node 380292651104583926153359430055517686704177614821043643734711643812895282824247772361337627044986950895520846986789 true .nil (.node 508692308955001941715650211925247171303123815077011373000224064616117251797190296519364353875900645183036098001069004357104178830226718753788105589297 false (.node 8392194 true .nil (.node 16122381315 false (.node 358117546540883224605289515530074113336691828788744746784559562192170259901181836792950638791825425028491811 true .nil (.node 429058604084283405792695710249946897806097389804728075179341697099343196093346922986209906904395867489662783037600972327 true .nil .nil)) .nil)) (.node 705628030244322295926494249622622958865431174102516642799037608711032362345980399557202790310952297479811950203350355223113227921352293685448566872052086524523804617640482721955387 true (.node 550296894980 true .nil (.node 1535477768736977991252583121597718744534542 true .nil .nil)) .nil))))) .nil) (.node 1773278601512126556424574750008615665556962428333144649235 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) (.node 2605101153267931961213364733768702886947611038229248790900408778107716998225417556925871373774029666993699 true (.node 550296894980 true .nil (.node 390657 true .nil .nil)) .nil)) .nil)) .nil)) .nil)
def atlas29Trie_7 : WordTrie := (.node 4620131368315126790 false (.node 139599869410748662278 false (.node 22471319999907665471052019404765678382188005355631121 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427599530611815373016726350525096852269581174571539 false (.node 563500254498309 true .nil (.node 326188894779752699037207982542447240721124512174632916691073887904398765794022930046027047024720488993 true .nil .nil)) .nil) .nil)) .nil) (.node 19811273050791971259775713801 false (.node 537395715 false (.node 8392194 true .nil (.node 16122381315 false (.node 394833728063708995010817749637990742015914997604522367892761269737289954409760466279398034928432285125061155 true .nil (.node 479554809832806487111722048098259202211723758387336560167992173429705196503343218872305755750908562329525713548123061799 true .nil .nil)) (.node 17595945190404 false (.node 351966113416695013756555646031788198905819467578014609895989362739219722541079291354843793490667037665826 true .nil (.node 426414484649619890408920480512858341954128858476728685740925634077219761937137837508278091507988137317117185992179238 true .nil .nil)) .nil))) (.node 326188894779752699037207982542447240721124512174632916691073887904398765794022930046027047024720488993 true .nil (.node 380292651104583926153359430055517686704177614821043643734711643812895282824247772361337627044986950895520846986789 true .nil (.node 705628030244322295926494249622622958865431174102516642799037608711032362345980399557202790310952297479811950203350355223113227921352293685448566872052086524523804617640482721955387 true (.node 550296894980 true (.node 1570809427559567549702835776092366898934186616648267989523 false (.node 537395715 false (.node 8392194 true .nil (.node 33630075938839077538341687850041175926229891239551794328153924948924985584465565711117603659532843617826 true .nil (.node 35843573390719632237327303538134276782254861719860734573437777514671802300905663266136132731887320829474 true .nil .nil))) (.node 248889072843952668764163553260670540298888567201321852983625751208523743369961524298780189 true .nil .nil)) .nil) (.node 1535477768736977991252583121597718744534542 true .nil .nil)) .nil)))) .nil)) (.node 245995837258616161363594647000202147502013115060438110751592980 true (.node 550296894980 true (.node 1608508853861919346498941969126530142503382039388237061574164 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1395159189481249235286397180332102633781774 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232010032651 true (.node 550296894980 true .nil (.node 1630054967431975172884732769404414592745266482704 true .nil (.node 314881 true .nil .nil))) .nil)) (.node 358117546540883224605289515530074113336691828788744746784559562192170259901181836792950638791825425028491811 true .nil (.node 429058604084283405792695710249946897806097389804728075179341697099343196093346922986209906904395867489662783037600972327 true .nil (.node 573668660363711400520194077428497359638078559941593652520068115709513216619073592435672643257013460750882352210638369550886921534518060532232931178116022835 false (.node 24707477691202596949822497144084866474494946844051497457406472725 true .nil (.node 74767000081742877509812369447181377840013252841960864103877498571024584037598091269902021091717171647332056035887680014141032560776503973543462674778384662602047107192393117819625574822556367417921 true .nil .nil)) (.node 795197084722729218740756982311403436667242113222783261248583490898434515497281962635174774286130201639619197516574446834235966750864098616773618415962899091983987886387907604669089413693 true (.node 550296894980 true (.node 1608508853820997170895703834717330909312812410784960048941588 true .nil .nil) (.node 1535477768736977991252583121597718744534542 true .nil .nil)) .nil))))) .nil) (.node 358117546540883224605289515530074113336691828788744746784559562192170259901181836792950638791825425028491811 true .nil (.node 429058604084283405792695710249946897806097389804728075179341697099343196093346922986209906904395867489662783037600972327 true .nil (.node 573668660363711400520194077428497359638078559941593652520068115709513216619073592435672643257013460750882352210638369550886921534518060532232931178116022835 false (.node 24707477691202596949822497144084866474494946844051497457406471701 true .nil (.node 25113772174180352424605338266307974928477186043416258773523 false (.node 827074572760581 true .nil (.node 3454180630144093695025801036552498453506699488019919479140869772669424900106998324275045839681907232265644854970740950319134385204810840622 true .nil .nil)) .nil)) (.node 795197084722729218740756982311403436667242113222783261248583490898434515497281962635174774286130201639619197516574446834235966750864098616773618415962899091983987886387907604669089412669 true (.node 513 false (.node 541081091 true (.node 1608508853820997170895703834717330909312812410784960048941588 true .nil .nil) (.node 260822860080644 true .nil .nil)) (.node 1535477768736977991252583121597718744534542 true .nil .nil)) .nil))))) (.node 1297168763603111430 true (.node 550296894980 true (.node 1570809427599530611815373016726350525096852269581174571539 false (.node 563500254498309 true .nil (.node 326188894779752699037207982542447240721124512174632916691073887904398765794022930046027047024720488993 true .nil .nil)) .nil) .nil) .nil)) .nil) .nil) .nil)) .nil)
def atlas29Trie_8 : WordTrie := (.node 4302832643 false (.node 1074791427 false (.node 245995837258616161363594647000202147502013115060438110751592980 false (.node 1019520434723118649777707665750436390194306113734898428844077778802262367026338073687084574 false (.node 1773278601512126556424574750008615665556962428333144765971 true .nil (.node 272897 true (.node 545263107 true .nil .nil) .nil)) (.node 1773278601512126556424574750008615665556962428333144622611 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 8621596430689633679273727132523015180128981898698101724912055330152189401858938361837693582628950949389607116789286 true .nil (.node 14849 true .nil .nil)) .nil)) (.node 15428415957343698451856114380975871134591766747916510449152266466604019964102648949439487546681993525588254446276467549479209733886851147615461999724861992291650298452690455810715040710483667085961753682635113848786709560283611314315498192301086509162917775194289744337183456659106854706708870064420065325798527772665417485524980334 true .nil .nil)) .nil)) (.node 465868374442663936851338593206281133588070776020180375222544840649928101557148857745085249959308269266368717257299497561891266537114156 true (.node 550296894980 true (.node 1299343104499877492041525704105483 false (.node 513 false (.node 875747338979846767848927293753411420865310364870190085496329188459646005403433593347487816923622780470678698240317941158411611639974555856917547767528325198316730788586013674791467936317 true .nil (.node 1017888035618944286467511666135076737785534894125048944447390720925387730078744157954406352153744106786775043229255681403639264805349293365366825999948269511306052156117429208210942462781770698304 true .nil .nil)) (.node 1671802223896498623153499381634457814427575317923875346 true (.node 513 false (.node 8392194 true .nil (.node 29649108993453518450508034646179318086077447797400200591273176169033663636311578 true .nil .nil)) (.node 1973341914252306362415050312761090193225917103207168704776268406590999 true .nil .nil)) .nil)) .nil) .nil) (.node 348523801009370542119147705893648171184059478765223960499572658905313178932787037528159777640991 false (.node 2606407569772098243701480179133219863742200642883049866554338541886699260925009505177857997637451214282697399683596719790981147388162300206428333010705628462806729271 false (.node 24707477691202596949822497144084866474494946844051497457407523349 true (.node 545263107 true .nil (.node 3404042037140074048873219104554638878807352328068263585512151320431857121668549624485658332283374916920456369860161682232991288875 true .nil .nil)) (.node 66406435978321523014688993533366614698832511047364744793255026431179621733708111100940866323425072147433489062064199958542475627650352920842995989421648500855888247393362927291469372 true .nil .nil)) (.node 1936896404049737936403009361466933916144382956230674405478607047190 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6964470181698788800295218811998766112499752665143233165258200947378979119248727353593373 true .nil (.node 14849 true (.node 1608508853861919346498941969126530142503382039388237061574164 true .nil .nil) .nil)) .nil)) (.node 2203069550081048947876036450832186724147141312981570453458465007256788054887632411 true .nil .nil)) .nil)) (.node 245654435204870438152942441215891073206736405398032 false (.node 24128396182815036083811032367270377416498971527394040485749268 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 3777652121394509738603717759671978544874365622988074554911417365089314288311679541768475395642845861628843519415197757058921386862491528860118739230677529946427348598328 true .nil (.node 1499712393087340649801009947172335048931285320741100775823077677021637409858780855701698215889681153032968045099123921327658846447356412462988889996081121987987672667320987169804099251035280928960150214632463454652422011054935627 true .nil .nil)) .nil) (.node 1499712393087340649801009947172335048931285320741100775823077677021637409858780855701698215889681153032968045099123921327658846447356412462988889996081121987987672667320987169804099251035280928960150214632463454652422011054935627 true .nil (.node 1863838398391406966756248491228637412523592007801450727766558629985076321383541892494330280951278091435677456856389010423321304643095864860435215010324749463114114569751519433952736778866594131562728718180832324669392466423205143810668510799 true .nil .nil))) (.node 1358019086152176134 true (.node 550296894980 true .nil (.node 377345 true .nil .nil)) .nil)) (.node 25113772174180352424605338266307974928477186043416295244307 false (.node 537395715 false (.node 8392194 true .nil (.node 101767567022309039732540761359499626069843009285120159887080641915476951284451799440910741692164336859087916551860647205560928252854001806117825387360231927281764264177344810656144134182712495193020965658906670751797861089353294611697230 true .nil .nil)) (.node 1384864915595136674163583888603790436196592397779805394611353104678932524932753525834853597026814906060034753819041864881681955294563400360313980312540293022259915078570575344331510364697545461460071423131091210248567606857 true .nil (.node 1671716814456749630173099075553081723730757435270463592518983866665945313800773715216247475069152073165976161097630736428541247994886888074981060982294748195856641507892661823075616123077847066944949451998683736215614136205977178881613 true .nil (.node 3436446864817423615054991103752372205353151243470751757172470440130226196719536376359090026456729055483685129127842074784210358379064805232939668482256936839445885008648743057242838580362471894773815136438392243626008900639060698995765997661718336131377159835958113257061265053371557796313131283618953073253 true .nil .nil)))) .nil)) (.node 643196057916556730769156059790561938948647868912227351086197231150375273713715350715748681351346240648802952694234182602280 true (.node 550296894980 true (.node 2584774071908524173412522374388982222846543005150446190573798845794313606506546995347880640465447101081536531452156158504 true .nil .nil) .nil) (.node 2617945233073071254544407035127310179419277372706862384646916292296235977564270020146240879957924927184400254264535950512758189256608057210249762906792462744708225944955355626181135811412946316517104390235894177671115226407493744930357847110405100921211690404979771457228236331767560990303 true .nil .nil)))))) (.node 125258109875783972034055 true (.node 550296894980 true (.node 1854484447966233998460892072318321765826610511041408377338839901300953051725338 true (.node 550296894980 true (.node 2350838323533457455583304360004153576091169357963016016533101059055892545634656411284861967769325975289990692 true .nil .nil) (.node 1630054967431975172884732769404414592745266482704 true .nil .nil)) .nil) .nil) .nil)) .nil)
def atlas29Trie_9 : WordTrie := (.node 4302832643 false (.node 116655705380868 false (.node 128445978115 false (.node 1043988925156473497372370924291860165918916173497717540485970009299238029692610859058698305055 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2350838323533457455583304360004153576091169357963016016533101059055892545634656411284861967769325975289990692 true .nil .nil) .nil)) .nil) (.node 1297168763603015174 true (.node 550296894980 true .nil (.node 1773278601512126556424574750008615665556962428333144606227 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2710332057085182996585319849795975671735430608354114517080568450368316309577005740027805461131305416714114346598335890306633258 true .nil .nil) .nil)) .nil) (.node 164353 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 142849 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1854484447966233998460892072318321765826610511041408377338839901300953051794970 true (.node 550296894980 true (.node 2350838323533457455583304360004153576091169357963016016533101059055892545634656411284861967769325975289990692 true .nil .nil) (.node 1630054967431975172884732769404414592745266482704 true .nil (.node 247297 true (.node 545263107 true .nil .nil) .nil))) .nil) .nil)) .nil) .nil))) (.node 126353922 false (.node 563500254498309 true .nil (.node 199221843423297231900026752154979552276731999235484177 true (.node 550296894980 true (.node 1362459995158918821679826488349162067469 false (.node 1262958825751877017702317184815367424319762424165024333833639437091157267726774187331101 true .nil (.node 1357724743810181139938327049 true (.node 550296894980 true .nil (.node 1464345711457231513264258500669211148 false (.node 8392194 true .nil (.node 32072139695603212112902927677225602407094184074742219333965194849584004247272822258752478611770912 true .nil (.node 34183095350967325749511069978518863135459650976418411426370916057381018460327376624210901808975392 true .nil .nil))) (.node 195073 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) .nil) (.node 1722723254639374990586674880441212115991931799004515858 true .nil .nil)) .nil)) .nil)) (.node 202292592913688047732963209525676766759311374 false (.node 178968532483 true (.node 550296894980 true (.node 3868315175138652854433955608691659322843801695329423073212146668816608456577872104077962241977565423824092459550917374934424000047905479184603027412697758278643408163322425 true (.node 545263107 true .nil (.node 2203069550081048947876036450832186724147141312981570453458465007256788054887632411 true .nil .nil)) .nil) (.node 1358019086152095238 true (.node 550296894980 true .nil (.node 3007270013788566078808770298730055880219290357885672002842952394187249910920919932785206062799632895827212926751445543 true .nil (.node 278017 true (.node 545263107 true .nil .nil) .nil))) (.node 217601 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 175636994 false (.node 563500254498309 true .nil (.node 474161735565741610569249738594594332709167035718636148529552359683128630415135208647161154772459272280848374386213 true .nil .nil)) .nil)) .nil)) .nil)
def atlas29Trie_10 : WordTrie := (.node 4302832643 false (.node 510126975966069911852021524840910509534611953931111217424156942595485728299142032498897458807918438752577034896106603165628416230863278746222087387251553138855477 false (.node 550296894980 true (.node 1768574188253249062024965559915494540475066428924936944240194875424412184 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809602929070956979876785367539981179045605444226272787 true (.node 550296894980 true .nil .nil) (.node 855680600522627616782678100752921611674215165989484529685525138942875033207158548575499816989747096121307868577682072673499532923983965972902560651385810504449806506356510952525371 true .nil .nil)) .nil) (.node 855680600522627616782678100752921611674215165989484529685525138942875033207158548575499816989747096121307868577682072673499532923983965972902560651385810504449806506356510952525371 true .nil .nil)) (.node 1773278601512126556424574750008615665556962428333144772115 true .nil .nil)) .nil) (.node 2898273187055218350409990282548492072939483084823302742624279553681682743205376045168458224789772317706651942522406 true .nil .nil)) (.node 573668660363711400520194077428497359638078559941593652520068115709513216619073592435672643257013460750882352210638369550886921534518060532232931178116022835 false (.node 24707477691202596949822497144084866474494946844051497457406472725 true (.node 545263107 true .nil .nil) (.node 24525168138848000414653650650691381766091001995523690002 false (.node 241306440195 true (.node 545263107 true .nil .nil) (.node 230913 false (.node 849065877945861 true .nil (.node 3454180630144093695025801036552498453506699488019919479140869772669424900106998324275045839681907232265644854970740950319134385204810749486 true (.node 545263107 true .nil (.node 3938266417733929106028646616411974721026721705971919429453741816177562115223468520951158399301762746399047578293669053260928797028794262176853363418730035 true .nil .nil)) .nil)) .nil)) .nil)) (.node 795197084722729218740756982311403436667242113222783261248583490898434515497281962635174774286130201639619197516574446834235966750864098616773618415962899091983987886387907604669089413693 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809562006895353741742376168306790609417002167213640211 true (.node 550296894980 true .nil .nil) (.node 283913676894724 true .nil .nil)) .nil) (.node 283913676894724 true .nil .nil)) .nil) (.node 515609751454162871595032978020443583692297071498463088163510138687824759289625390083196920042295094499362 false (.node 298297696771 true .nil (.node 328795343394051605925383 true .nil .nil)) (.node 260822860081668 true .nil .nil))))) (.node 5121 false (.node 8705 false (.node 577024252557921798 true .nil (.node 17324546 true (.node 550296894980 true .nil (.node 31233 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 17921 false (.node 577024252557921798 true .nil (.node 24673794 true (.node 550296894980 true .nil (.node 40449 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 25089 false (.node 577024252557921798 true .nil (.node 34120194 true (.node 550296894980 true .nil (.node 47617 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 34305 false (.node 577024252557921798 true .nil (.node 43564546 true (.node 550296894980 true .nil (.node 55809 true (.node 545263107 true .nil .nil) .nil)) .nil)) .nil)))) .nil))
def atlas29Trie_11 : WordTrie := (.node 5121 false (.node 39597719076643975215623 true .nil (.node 43521 false (.node 577024252557921798 true .nil (.node 50912770 true (.node 550296894980 true .nil (.node 65025 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 50689 false (.node 577024252557921798 true .nil (.node 59310594 true (.node 550296894980 true .nil (.node 75265 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 58881 false (.node 577024252557921798 true .nil (.node 68758018 true (.node 550296894980 true .nil (.node 84481 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 68097 false (.node 577024252557921798 true .nil (.node 79252994 true (.node 550296894980 true .nil (.node 92673 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 78337 false (.node 577024252557921798 true .nil (.node 88698370 true (.node 550296894980 true .nil (.node 99841 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) .nil)))))) (.node 19033948408216293907124631254538 true (.node 550296894980 true (.node 1428642851895441130293572366629827239016528399 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232009947659 true (.node 550296894980 true (.node 1299343104499877492041525704105483 false (.node 513 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 1280936583257348021778514796591131245037107991326634604922507665109460930901634374995252941716258375875093422398656172910136430661045791510325985201234210716551719205089180380249289546847351732687154320991231142949308210810763407057799146901072 true .nil .nil)) (.node 1594354843040941832690031284251166888735152010768 false (.node 1748705506311745716047023608529014403792407790362552697363 false (.node 8392194 true .nil (.node 29169441116804436374677609402265906975193405248198518894994145970350719049162091925020 true .nil (.node 17595945190404 false (.node 231636567736366495410797140753070642544801748562154463607942322436526050840 true .nil (.node 1280936583257348021778514796591131245037107991326634604922507665109460930901634374995252941716258375875093422398656172910136430661045791510325985201234210716551719205089180380249289546847351732687154320991231142949308210810763407057799146901072 true .nil .nil)) .nil))) (.node 294401 true (.node 550296894980 true (.node 1768574188195399292431488432346654538254433583911215754733380958502784536 true .nil .nil) (.node 334337 true .nil .nil)) .nil)) .nil)) .nil) (.node 1554541556770301030049069184688963501687310 false (.node 8392194 true .nil (.node 39410425724158824557668955849296468312091583979350894032914027833279073518959963480909501172719996410381027159833126 true (.node 550296894980 true (.node 1768574188224324177228150257306409856052997915831033938686890584932617752 true .nil .nil) .nil) .nil)) .nil)) .nil)) .nil) .nil) .nil))
def atlas29Trie_12 : WordTrie := (.node 19033948408216293907124631254538 false (.node 1019520434723118649777705980753769693280191575681364785630830087206287138371690292049533470 false (.node 3828253503276007578971774202885146716511766782644271518375907998921711073902932236350013778846743038810690315140042420144939290125770922198182518948955421236 false (.node 4971667045504322820545435764033314928514946464097232427821767616923325617929101871059875675400249437970442072898202771871240580092686406649175492307114035416663026095147000059536462397 true .nil (.node 295425 true (.node 545263107 true .nil .nil) .nil)) (.node 204289 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2350838323533457455583304360004153576091169357963016016533101059055892545634656411284861967769325975289990692 true .nil .nil) .nil)) .nil) .nil)) (.node 1297168763603034630 true (.node 550296894980 true (.node 1570809427599530611815373016726350525096852269581174571539 false (.node 537395715 false (.node 8392194 true .nil (.node 16122381315 false (.node 394833728063708995010817749637990742015914997604522367892761269737289954409760466279398034928432285125061155 true .nil (.node 479554809832806487111722048098259202211723758387336560167992173429705196503343218872305755750908562329525713548123061799 true .nil .nil)) (.node 17595945190404 false (.node 351966113416695013756555646031788198905819467578014609895989362739219722541079291354843793490667037665826 true .nil (.node 426414484649619890408920480512858341954128858476728685740925634077219761937137837508278091507988137317117185992179238 true .nil (.node 1288060686072707009807716214438765000527936081065284052132614829257379560824952742096262887700096060116713692768047150864723996083803509949961712292488069789425920257363769475273612705747346142309024433599533938223867786180482483938767128235600 true .nil .nil))) .nil))) (.node 326188894779752699037207982542447240721124512174632916691073887904398765794022930046027047024720488993 true .nil (.node 380292651104583926153359430055517686704177614821043643734711643812895282824247772361337627044986950895520846986789 true .nil (.node 533402546554800116036429636619727977896344357518192277455082948778909763420490612363088996729776394923447259497568932312754871421083811843972116606359703091 true .nil (.node 705628030244322295926494249622622958865431174102516642799037608711032362345980399557202790310952297479811950203350355223113227921352293685448566872052086524523804617640482721955387 true (.node 513 false (.node 541081091 true (.node 1570809427559567549702835776092366898934186616648267989523 false (.node 563500254498309 true .nil (.node 248889072843952668764163553260670540298888567201321852983625751208523743369961524298780189 true .nil .nil)) .nil) (.node 6833589092460435512108782077129197512582161754561167929697751536339354024545714324407202044562246477325868917246591867653454671660133540662887009873391295600735401690069014130091784531411342934540377086831040381982744955344866212946566591610127937629866795416921858186541829355898484627824222647294323491150166118401136046809158332572723762419196910775240988117622108026642928663287129817785068414932102279464665672672631328397 true .nil .nil)) (.node 1464345711457231513264258500669211148 false (.node 8392194 true .nil (.node 32072139695603212112902927677225602407094184074742219333965194849584004247272822258752478611770912 true .nil (.node 34183095350967325749511069978518863135459650976418411426370916057381018460327376624210901808975392 true .nil .nil))) .nil)) .nil))))) .nil) (.node 1773278601512126556424574750008615665556962428333144628755 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 8222195082368501357339598782084479503754598520944692349350028352882565881594599116440349448321064037499347492 false (.node 1862575509783006900909479145135484139390845975140713683608407573 true .nil (.node 382465 true .nil .nil)) (.node 14849 true .nil .nil)) .nil)) (.node 2605101153267931961213364733768702886947611038229248790900408778107716998225417556925871373774029666944547 true (.node 550296894980 true (.node 1768574188224324177228150257306409856052997915831033938686890584932617752 true .nil .nil) (.node 3965801376620104973527380036160424586531062007589844982152314678371681355119318638424368817060503672412095415193309361331315865420942133750259130751917231668 true .nil (.node 335361 true .nil .nil))) .nil)) (.node 187905 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427599530611815373016726350525096852269581174571539 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659620369921380046884830215224726888531791075175617031629788832764651924233537784440187554004775311724769847846 true .nil (.node 39410425724199188133807790413450480119656756232105667451431074776012242942978389081313647715218987383207790201416230 true .nil .nil))) (.node 326188894779752699037207982542447240721124512174632916691073887904398765794022930046027047024720488993 true .nil (.node 380292651104583926153359430055517686704177614821043643734711643812895282824247772361337627044986950895520846986789 true .nil (.node 533402546554800116036429636619727977896344357518192277455082948778909763420490612363088996729776394923447259497568932312754871421083811843972116606359703091 true .nil .nil)))) .nil) .nil)) .nil) .nil))) (.node 148993 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851895441130293572366629827239016528399 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232010022411 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)
def atlas29Trie_13 : WordTrie := (.node 16122381315 false (.node 255155276144629937200251387910957995034900483471273408927169903019579685399957949832071827149432562163279300656677 false (.node 550296894980 true (.node 2350838323533457455583304360004153576091169357963016016533101059055892545634656411284861967769325975289990692 true .nil .nil) (.node 1630054967431975172884732769404414592745266482704 true .nil (.node 297473 true (.node 545263107 true .nil .nil) .nil))) (.node 217210017696832878939790981520994346374565727638870545 true (.node 550296894980 true (.node 2295740550467484935763583334599051914759252273621710667606801984705107344640197073104750241667696181301795 false (.node 10815328789618594590247405900277288376570410402305555135301948282179560901214681772129337905792159688752237938077160274753881975899385480877307159998139295080040191288761505957132930625830622269179955696628372347561698900682764089458660427215657204515431668267823810077856563186483302955406618248452200672446891634211710324918037743393876102614643 true .nil (.node 1936896404049737936403009361466933916144382956230674405478607158806 true .nil .nil)) .nil) (.node 1358019086152130054 true (.node 550296894980 true .nil (.node 328193 true .nil .nil)) (.node 236033 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 943974395020838226892602507679706223398748306584890755574000792243015707336053038379647586884166994251647636079022936584268223309136299475139712389743697259823216184402192217117089551432123988030662984915042413429176904 true .nil .nil))) (.node 17595945190404 false (.node 110052184798724 false (.node 577024252557921798 true .nil (.node 121236994 true (.node 550296894980 true .nil (.node 131585 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 245811059626177070071825012831607609757801785444089231449431769750122791448 false (.node 19490763170013484960895622411101707 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851895441130293572366629827239016528399 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232010108427 true (.node 550296894980 true .nil (.node 392705 true .nil .nil)) .nil)) .nil) .nil)) .nil) (.node 20286743604010978570010495726090 true (.node 550296894980 true .nil (.node 194049 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 196699701252378125102860984116214386036727310 false (.node 577024252557921798 true .nil (.node 170575362 true (.node 550296894980 true .nil (.node 199169 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 1899859611756771492621726023987055927322069461053246504748355471743082813529159124735382066525210424326750324702732087488266625195068438953485497781357959532867888639194625696080349640068209011677775595084614009421962780421958249301542272020232509808281649513675348346170041312417148347164559980926752370398709351 true .nil (.node 763652479527205005302283606385041694349172703226584813636269059344890587881968073495178932609297519194089794688106561148515041611831835053810445192623257347743547958 false (.node 24707477691202596949822497144084866474494946844051497457407522325 true (.node 545263107 true .nil .nil) (.node 25716502706360680882795866384699366326760638508458286611488276 true (.node 550296894980 true .nil (.node 359937 true .nil .nil)) .nil)) (.node 479703811346332842824963573454233317702253705721543819788948957340292012224893589089378907981268860001826 false (.node 577024252557921798 true .nil (.node 287107586 true (.node 550296894980 true .nil (.node 366081 true .nil .nil)) .nil)) .nil)))))) .nil))
def atlas29Trie_14 : WordTrie := (.node 17595945190404 false (.node 691224101191137895915487041264973892138999659041443524266483216454883225413678313361002604278554994621759724956189749938697126958124578399790 true (.node 550296894980 true .nil (.node 329217 true .nil .nil)) (.node 264124619338244 true (.node 550296894980 true .nil (.node 349697 true .nil .nil)) (.node 971764723581691977391419786873361925131375501495290899337433587414853508169641942017542272399782222603651557418114625538140215507880828270973729873002354291252 true .nil .nil))) (.node 110052184793604 false (.node 577024252557921798 true .nil (.node 113887746 true (.node 550296894980 true .nil (.node 125441 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 119455442310118917 false (.node 577024252557921798 true .nil (.node 124384770 true (.node 550296894980 true .nil (.node 134657 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 245811059626177070071825012831607609757801785444089231449431769750122791448 false (.node 19490763170013484960895622411087371 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851895441130293572366629827239016528399 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232010064395 true (.node 550296894980 true .nil (.node 1630054967431975172884732769404414592745266482704 true .nil (.node 346625 true .nil .nil))) .nil)) .nil) .nil)) .nil) (.node 20286743604010978570010486272522 true (.node 550296894980 true .nil (.node 175617 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 196699701252378125102860984116214386036719118 false (.node 577024252557921798 true .nil (.node 157976066 true (.node 550296894980 true .nil (.node 180737 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 207147615143616560878554326554293009161534989839 false (.node 577024252557921798 true .nil (.node 173723138 true (.node 550296894980 true .nil (.node 200193 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 1154575721655637319939978396350384963655562926861292327543403080573051409987445644087968618914132853473905603742462390534806384369991833653955708230200948770588147007189275703013933778132392024535130554771542016585147081708344219745711592231846543954 false (.node 24707477691202596949822497144084866474494946844051497457407563285 true .nil (.node 25716502706360680882795866384699366326760638508458286657667604 true .nil .nil)) (.node 573668660363711400520194077428497359638078559941593652520068115709513216619073592435672643257013460750882352210638369550886921534518060532232931178116022835 false (.node 24707477691202596949822497144084866474494946844051497457406438933 true (.node 545263107 true .nil (.node 3829562029935717436799055960048499571298933793523409319708035773275172161643372213001972769844732285652508889476544926832673833684407853589051952 true .nil .nil)) (.node 74767000081742877509812369447181377840013252841960864045954429766333321931884861420224130653022479547103099135180666114842142875644134068967470528092498478972445846150668669564243213585762011035201 true .nil .nil)) .nil))))))))
def atlas29Trie_15 : WordTrie := (.node 900244135876501299755671031646448348425625139794245486806870262377753932319691694621703707584540361644408832625410973152416442212234782672061645879501054057906356987383072106473054458076595294981635079302828210758 false (.node 3454180630144093695025801036552498453506699488019919479140869772669424900106998324275045839681907232265644854970740950319134385204810724910 false (.node 513 false (.node 8392194 true .nil (.node 57598401723896964235622927061591567807286053298066761484607930334635852934928847153780618991236847028110547206146284265308766399934745325132137295437639284504399414 true .nil .nil)) (.node 3938266417733929106028646616411974721026721705971919429453741816177562115223468520951158399301762746399047578293669053260928797028794262176853363418730035 true .nil .nil)) (.node 228865 true (.node 550296894980 true (.node 3124800113389298178975971009916837128743927741556317005772895384426117372179466163972339334620658088927839768001537174499248336646795534129613360 true (.node 550296894980 true .nil .nil) .nil) (.node 244225 true (.node 545263107 true .nil .nil) .nil)) .nil)) (.node 675974520859160538340758483738085203219419913375665814178015108363255855679403647410996721853701395780372136224109413554117359362482803828006768004559722671792830266825272 true .nil (.node 795197084722729218740756982311403436667242113222783261248583490898434515497281962635174774286130201639619197516574446834235966750864098616773618415962899091983987886387907604669089396285 true (.node 550296894980 true (.node 1608508853820997170895703834717330909312812410784960048941588 true (.node 550296894980 true (.node 1428642851895441130293572366629827239016528399 false (.node 2343481062084317420777636538294084793745115521534653085668429686553985838106707523880806906802329865320271843745765781467747094677319328241720999884675273205712162359 true .nil (.node 1438889388284433529792232010154507 true .nil .nil)) .nil) (.node 1297168763603210758 true (.node 550296894980 true .nil (.node 394753 true .nil .nil)) .nil)) .nil) (.node 225793 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1608508853820997170895703834717330909312812410784960048941588 true .nil .nil) .nil)) .nil) .nil)) (.node 763652479527205005302283606385041694349172703226584813636269059344890587881968073495178932609297519194089794688106561148515041611831835053810445192623257347743547958 false (.node 24707477691202596949822497144084866474494946844051497457407488533 true (.node 545263107 true .nil .nil) (.node 25716502706360680882795866384699366326760638508458286586277396 true (.node 550296894980 true .nil (.node 317953 true .nil .nil)) .nil)) (.node 479703811346332842824963573454233317702253705721543819788948957340292012224893589089378907981268859982370 false (.node 577024252557921798 true .nil (.node 258753026 true (.node 550296894980 true .nil (.node 321025 true .nil .nil)) .nil)) (.node 527984385489062780513313769492934229700912201214426202279434382016332553512576399445193646123310176767567395 false (.node 577024252557921798 true .nil (.node 290255362 true (.node 550296894980 true .nil (.node 367105 true .nil .nil)) .nil)) (.node 691224101191137895915487041264973892138999659041443524266483216454883225413678313361002604278554994621759724956189749938697126958124578368046 true (.node 550296894980 true .nil (.node 287233 true (.node 545263107 true .nil .nil) .nil)) (.node 260822860039684 true (.node 545263107 true .nil .nil) (.node 264124619296260 true (.node 550296894980 true (.node 3124800113389298178975971009916837128743927741556317005772895384426117372179466163972339334620658088927839768001537174499248336646795534129613360 true .nil .nil) (.node 306689 true .nil .nil)) (.node 971764723581691977391419786873361925131375501495290899337433587414853508169641942017542272399782222603651557418114625538140215507880828270973729873002354249268 true (.node 550296894980 true .nil (.node 372225 true .nil .nil)) (.node 4087454415069445610421687142039298486178605655835857786927833020934759084669360551418245284272378762793389371398253863628438089853740521919781254700805866974971385681803564425584808180794156323668597904288181779741134111259995949037066892980229941065273624767000591616042952522483526452169605441516703964333283205380844661355 true .nil .nil)))))))))))

def atlas29Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas29Trie_0
  | ⟨1, _⟩ => atlas29Trie_1
  | ⟨2, _⟩ => atlas29Trie_2
  | ⟨3, _⟩ => atlas29Trie_3
  | ⟨4, _⟩ => atlas29Trie_4
  | ⟨5, _⟩ => atlas29Trie_5
  | ⟨6, _⟩ => atlas29Trie_6
  | ⟨7, _⟩ => atlas29Trie_7
  | ⟨8, _⟩ => atlas29Trie_8
  | ⟨9, _⟩ => atlas29Trie_9
  | ⟨10, _⟩ => atlas29Trie_10
  | ⟨11, _⟩ => atlas29Trie_11
  | ⟨12, _⟩ => atlas29Trie_12
  | ⟨13, _⟩ => atlas29Trie_13
  | ⟨14, _⟩ => atlas29Trie_14
  | ⟨15, _⟩ => atlas29Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas29 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas29Trie c) ∧ w = decWord ns
def B_Atlas29 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas29Trie c) ∧ w = invWord (decWord ns)

theorem Atlas29_inv_iff (w : Word) : B_Atlas29 w ↔ W_Atlas29 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas29Trie_0_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_0 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_1_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_1 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_2_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_2 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_3_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_3 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_4_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_4 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_5_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_5 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_6_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_6 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_7_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_7 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_8_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_8 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_9_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_9 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_10_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_10 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_11_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_11 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_12_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_12 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_13_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_13 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_14_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_14 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas29Trie_15_ok : checkTrie29 m4_15 atlas29EntryNat atlas29Trie_15 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true

private theorem atlas29Trie_all_ok : ∀ c : Fin 16, checkTrie29 m4_15 atlas29EntryNat (atlas29Trie c) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas29Trie_0_ok
    | 1, _ => exact atlas29Trie_1_ok
    | 2, _ => exact atlas29Trie_2_ok
    | 3, _ => exact atlas29Trie_3_ok
    | 4, _ => exact atlas29Trie_4_ok
    | 5, _ => exact atlas29Trie_5_ok
    | 6, _ => exact atlas29Trie_6_ok
    | 7, _ => exact atlas29Trie_7_ok
    | 8, _ => exact atlas29Trie_8_ok
    | 9, _ => exact atlas29Trie_9_ok
    | 10, _ => exact atlas29Trie_10_ok
    | 11, _ => exact atlas29Trie_11_ok
    | 12, _ => exact atlas29Trie_12_ok
    | 13, _ => exact atlas29Trie_13_ok
    | 14, _ => exact atlas29Trie_14_ok
    | 15, _ => exact atlas29Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem h7_W_in_Atlas29 : ∀ i : Fin 7, W_Atlas29 (atlas29H7U i ++ atlas29H7V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.here _ _ _), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))))), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨_ + 7, h⟩ => False.elim (by omega)

private theorem h7_B_in_Atlas29 : ∀ i j : Fin 7, Atlas29H7Edge i j → B_Atlas29 (atlas29H7U i ++ atlas29H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)), by rfl⟩
  · exact ⟨⟨10, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  · exact ⟨⟨10, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
end

/-- `[机证]` 29TH ATLAS FAMILY CROWN JEWEL (`Asym_L10R4_zc4e1_zc9e7(2303)`, `78`c / `96` AST, `1,594` UNFILTERED WORDS):
    FIRST `e7`-CONTAINING DORMANT-`e7` SIDE-A SHARP ONSET: over EVERY `[OrderedFieldK K]`,
    `(W_Atlas29, B_Atlas29)` is `P_d`-sound and satisfies EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`
    with 100% constructive foundations! -/
theorem theorem_Atlas29_AsymL10R4Zc4E1Zc9E7_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymL10R4Zc4E1Zc9E7.isClosed 0 = true ∧
    utAsymL10R4Zc4E1Zc9E7.astSize = 96 ∧
    (∀ w, B_Atlas29 w ↔ W_Atlas29 (invWord w)) ∧
    (∀ w, W_Atlas29 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas29 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas29 B_Atlas29) ∧
    SignedPromiseCertifies (atlas29Rep3 K) W_Atlas29 B_Atlas29 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas29 B_Atlas29) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas29NFA4Dec) W_Atlas29 B_Atlas29 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas29 B_Atlas29) ∧
    NFAPromiseCertifies atlas29NFA4 W_Atlas29 B_Atlas29 := by
  have hlb := theorem_Atlas29H7_universal_lower_bounds K W_Atlas29 B_Atlas29 atlas29H7U atlas29H7V h7_W_in_Atlas29 h7_B_in_Atlas29
  have hnfa : NFAPromiseCertifies atlas29NFA4 W_Atlas29 B_Atlas29 := by
    constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie29_sound m4_15 atlas29EntryNat rfl rfl atlas29EntryNat_inv_sound (atlas29Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 (fun k => (atlas29EntryNat k).nfaOp) ns hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie29_sound m4_15 atlas29EntryNat rfl rfl atlas29EntryNat_inv_sound (atlas29Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 (fun k => (atlas29EntryNat k).nfaOp) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utAsymL10R4Zc4E1Zc9E7_isClosed, utAsymL10R4Zc4E1Zc9E7_astSize, Atlas29_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_decNfa_compiles_to_nonneg K atlas29NFA4Dec W_Atlas29 B_Atlas29 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrie29_sound m4_15 atlas29EntryNat rfl rfl atlas29EntryNat_inv_sound (atlas29Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrie29_sound m4_15 atlas29EntryNat rfl rfl atlas29EntryNat_inv_sound (atlas29Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie29_sound m4_15 atlas29EntryNat rfl rfl atlas29EntryNat_inv_sound (atlas29Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas29Rep3 atlas29MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (atlas29EntryNat k).matOp.toMat3Op) ns hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie29_sound m4_15 atlas29EntryNat rfl rfl atlas29EntryNat_inv_sound (atlas29Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas29Rep3 atlas29MatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (atlas29EntryNat k).matOp.toMat3Op) (invWordNat ns) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

end Track68E2Atlas29SideA
