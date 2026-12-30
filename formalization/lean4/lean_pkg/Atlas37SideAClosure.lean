/-!
# Sprint 71L1 Pillar 1 (37th Atlas Family -- Historic First `e11`-Containing Dormant-`e11` Side-A Onset!):
# `Asym_L14R4_zc4e1_zc13e11(2479)` (`94`c / `116` AST, `1,642` Unfiltered Words)
# Exact Side-A Closure `r_K = 3 < 4 = r_+ = r_NFA` Over Every `[OrderedFieldK K]` -- Pure-Kernel Constructive Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **HISTORIC FIRST `e11`-CONTAINING DORMANT-`e11` SIDE-A SHARP ONSET**:
  `utAsymL14R4Zc4E1Zc13E11 = ((L_14 x)(R_4 y))[x := zc4_e1, y := zc13_e11]` (`94`c / `116` AST,
  zero Church numerals!) places `zc13_e11` (`m = 11`) in the dormant `R_4` slot while `L_14(zc4_e1)` drives
  the sharp `K_4`-free `chi = 4` onset at step `2,479` (`821` pos + `821` neg = `1,642` unfiltered words,
  verified via pure-kernel compressed Radix Prefix Trie `WordTrie` + top-26 zero-mul `FastMat3Op`!).
* Exact `M_3(Z)` WFA3 (`182` custom matrices, `309` killer letters, `max_abs = 637488744241431002087`)
  with order-4 finite-group generator `M[-1]^4 = I_3, M[-1]^2 != I_3` (closing the `k = 13 == 1 (mod 4)`
  plane-collinearity resonance `R_57 = -2823 * R_58` in `{y + z = 0}`!),
  `7v / 11e` Moser-spindle `H_7` conflict core (`tri = [0, 2, 6]`), and contracted `72`-custom 4-state NFA (`init = 1`, `acc = 15`).
-/

namespace Track71L1Atlas37SideA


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

/-- Compact inverse action stored inside `PairEntry33`: 3 constructors only! -/
inductive InvAction where
  | kill
  | skip
  | push (m : FastMat3Op) (n : Nfa4Op)

structure PairEntry33 where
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

def InvActionSound (fE : Nat → PairEntry33) (k : Nat) : Prop :=
  match (fE k).invAct with
  | .kill => (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero
  | .skip => (fE (invNat k)).matOp.toMat3Op = .id ∧ (fE (invNat k)).nfaOp = .id
  | .push im in_ => im.toMat3Op = (fE (invNat k)).matOp.toMat3Op ∧ in_ = (fE (invNat k)).nfaOp

def checkPair33Entry (fE : Nat → PairEntry33) (k : Nat) : Bool :=
  withStrictNat (invNatFast64 k) fun ik =>
  match (fE k).invAct with
  | .kill => (fE ik).matOp.isZero && (fE ik).nfaOp.isZeroOp
  | .skip => mat3OpEq (fE ik).matOp.toMat3Op .id && nfa4OpEq (fE ik).nfaOp .id
  | .push im in_ => mat3OpEq im.toMat3Op (fE ik).matOp.toMat3Op && nfa4OpEq in_ (fE ik).nfaOp

theorem checkPair33Entry_sound (fE : Nat → PairEntry33) (k : Nat)
    (h : checkPair33Entry fE k = true) : InvActionSound fE k := by
  unfold checkPair33Entry at h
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

def checkPair33Step (fE : Nat → PairEntry33) : Nat → Nat → Nat → Bool
  | 0, lo, _ => checkPair33Entry fE lo
  | d + 1, lo, half =>
      if checkPair33Step fE d lo (Nat.div half 2) then
        withStrictNat (Nat.add lo half) fun hi =>
        withStrictNat (Nat.div half 2) fun h2 =>
          checkPair33Step fE d hi h2
      else false

theorem checkPair33Step_sound (fE : Nat → PairEntry33) :
    ∀ (d lo half : Nat), half = 2 ^ d →
      checkPair33Step fE d lo (Nat.div half 2) = true →
      ∀ k, lo ≤ k → k < lo + half → InvActionSound fE k := by
  intro d
  induction d with
  | zero =>
      intro lo half hh h k h1 h2
      have hk : k = lo := by omega
      subst hk; exact checkPair33Entry_sound fE k h
  | succ d ih =>
      intro lo half hh h k h1 h2
      have hdiv : Nat.div half 2 = 2 ^ d := by
        subst hh; change (2 ^ d * 2) / 2 = 2 ^ d; omega
      unfold checkPair33Step at h
      rw [hdiv] at h
      cases hL : checkPair33Step fE d lo (Nat.div (2 ^ d) 2) with
      | false => rw [hL] at h; cases h
      | true =>
          rw [hL] at h; simp only [ite_true, withStrictNat_eq] at h
          have hpow : half = 2 ^ d + 2 ^ d := by
            subst hh; change 2 ^ d * 2 = 2 ^ d + 2 ^ d; omega
          by_cases hlt : k < lo + 2 ^ d
          · exact ih lo (2 ^ d) rfl hL k h1 hlt
          · exact ih (lo + 2 ^ d) (2 ^ d) rfl h k (by omega) (by omega)

/-- Zero-lookup reverse evaluator on pre-extracted `List (FastMat3Op × Nfa4Op)`. -/
def evalRevOps33 : Option (Int × Int × Int) → Mask4 → List (FastMat3Op × Nfa4Op) → (Option (Int × Int × Int) × Mask4)
  | mst, m4, [] => (mst, m4)
  | none, m4, (_, nOp) :: rest =>
      if m4.isZero then (none, m4_0)
      else evalRevOps33 none (stepMask4 nOp m4) rest
  | some v, m4, (mOp, nOp) :: rest =>
      let mst' := stepFastMat3 mOp (some v)
      let m4' := if m4.isZero then m4_0 else stepMask4 nOp m4
      evalRevOps33 mst' m4' rest

theorem evalRevOps33_none_m4_0 : ∀ ops, evalRevOps33 none m4_0 ops = (none, m4_0)
  | [] => rfl
  | (_, _) :: _ => rfl

theorem evalRevOps33_cons (mOp : FastMat3Op) (nOp : Nfa4Op) (ops : List (FastMat3Op × Nfa4Op))
    (mst : Option (Int × Int × Int)) (m4 : Mask4) :
    evalRevOps33 mst m4 ((mOp, nOp) :: ops) =
      evalRevOps33 (stepMat3Opt mOp.toMat3Op mst) (stepMask4 nOp m4) ops := by
  cases mst with
  | none =>
      dsimp only [evalRevOps33]
      cases hz : m4.isZero with
      | true =>
          have hm0 := Mask4.eq_m4_0_of_isZero hz
          subst hm0; simp only [ite_true, stepMat3Opt, stepMask4_m4_0]
          exact (evalRevOps33_none_m4_0 ops).symm
      | false => simp only [Bool.false_eq_true, ite_false, stepMat3Opt]
  | some v =>
      dsimp only [evalRevOps33]
      rw [stepFastMat3_eq]
      cases hz : m4.isZero with
      | true =>
          have hm0 := Mask4.eq_m4_0_of_isZero hz
          subst hm0; simp only [ite_true, stepMask4_m4_0]
      | false => simp only [Bool.false_eq_true, ite_false]

def fwd33Killed (fE : Nat → PairEntry33) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → (Bool × Stack × Option (Int × Int × Int) × Mask4)
  | [], ok, stk, mst, m4 => (ok, stk, mst, m4)
  | 0 :: rest, _, stk, mst, m4 =>
      match fE 0 with
      | ⟨opM, opN, _⟩ =>
          fwd33Killed fE rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
  | 1 :: rest, ok, stk, mst, m4 => fwd33Killed fE rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4
  | 2 :: rest, ok, stk, mst, m4 => fwd33Killed fE rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4
  | (n + 3) :: rest, ok, stk, mst, m4 =>
      match fE (n + 3) with
      | ⟨opM, opN, _⟩ =>
          fwd33Killed fE rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)

def fwd33Unkilled (fE : Nat → PairEntry33) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → List (FastMat3Op × Nfa4Op) →
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × Bool × List (FastMat3Op × Nfa4Op))
  | [], ok, stk, mst, m4, ops => (ok, stk, mst, m4, false, ops)
  | 0 :: rest, _, stk, mst, m4, ops =>
      let stk' := fastStep55 0 stk
      match fE 0 with
      | ⟨opM, opN, .kill⟩ =>
          let (ok2, stk2, mst2, m42) := fwd33Killed fE rest false stk' (stepFastMat3 opM mst) (stepMask4 opN m4)
          (ok2, stk2, mst2, m42, true, [])
      | ⟨opM, opN, .skip⟩ =>
          fwd33Unkilled fE rest false stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ops
      | ⟨opM, opN, .push im in_⟩ =>
          fwd33Unkilled fE rest false stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)
  | 1 :: rest, ok, stk, mst, m4, ops =>
      fwd33Unkilled fE rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4 ((.s1, .id) :: ops)
  | 2 :: rest, ok, stk, mst, m4, ops =>
      fwd33Unkilled fE rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4 ((.s2, .id) :: ops)
  | (n + 3) :: rest, ok, stk, mst, m4, ops =>
      let stk' := fastStep55 (n + 3) stk
      match fE (n + 3) with
      | ⟨opM, opN, .kill⟩ =>
          let (ok2, stk2, mst2, m42) := fwd33Killed fE rest ok stk' (stepFastMat3 opM mst) (stepMask4 opN m4)
          (ok2, stk2, mst2, m42, true, [])
      | ⟨opM, opN, .skip⟩ =>
          fwd33Unkilled fE rest ok stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ops
      | ⟨opM, opN, .push im in_⟩ =>
          fwd33Unkilled fE rest ok stk' (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)

def fwd33Seg (fE : Nat → PairEntry33) (ns : List Nat) (ok : Bool) (stk : Stack)
    (mst : Option (Int × Int × Int)) (m4 : Mask4) (rk : Bool) (ops : List (FastMat3Op × Nfa4Op)) :
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × Bool × List (FastMat3Op × Nfa4Op)) :=
  match rk with
  | true =>
      let (ok2, stk2, mst2, m42) := fwd33Killed fE ns ok stk mst m4
      (ok2, stk2, mst2, m42, true, [])
  | false => fwd33Unkilled fE ns ok stk mst m4 ops

theorem fwd33Killed_spec (fE : Nat → PairEntry33)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int)) (m4 : Mask4),
      let r := fwd33Killed fE ns ok stk mst m4
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst ns ∧
      r.2.2.2 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4 ns
  | [], ok, stk, mst, m4 => by simp [fwd33Killed, decWord, evalWord, evalMat3OptNat, evalNfa4AuxNat]
  | 1 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd33Killed]
      have ih := fwd33Killed_spec fE h1 h2 rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h1]
      · rw [ih.2.2.2, evalNfa4AuxNat_cons, h1]; rfl
  | 2 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd33Killed]
      have ih := fwd33Killed_spec fE h1 h2 rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h2]
      · rw [ih.2.2.2, evalNfa4AuxNat_cons, h2]; rfl
  | 0 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd33Killed]
      cases he : fE 0 with
      | mk opM opN ia =>
        dsimp only
        have ih := fwd33Killed_spec fE h1 h2 rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
        · rw [ih.2.1, fastStep55_eq]; rfl
        · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
        · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
  | (n + 3) :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd33Killed]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      cases he : fE (n + 3) with
      | mk opM opN ia =>
        dsimp only
        have ih := fwd33Killed_spec fE h1 h2 rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ih.1]; simp [List.all, hb]
        · rw [ih.2.1, fastStep55_eq]; rfl
        · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
        · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]

theorem fwd33Unkilled_spec (fE : Nat → PairEntry33)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩)
    (hinv : ∀ k, InvActionSound fE k) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int)) (m4 : Mask4) (ops : List (FastMat3Op × Nfa4Op)),
      let r := fwd33Unkilled fE ns ok stk mst m4 ops
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst ns ∧
      r.2.2.2.1 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4 ns ∧
      (r.2.2.2.2.1 = true → ∃ k ∈ ns, (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero) ∧
      (r.2.2.2.2.1 = false → ∀ mst0 m40,
        evalRevOps33 mst0 m40 r.2.2.2.2.2 =
        evalRevOps33 (evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst0 (invWordNat ns))
                     (evalNfa4AuxNat (fun k => (fE k).nfaOp) m40 (invWordNat ns)) ops)
  | [], ok, stk, mst, m4, ops => by
      simp [fwd33Unkilled, decWord, evalWord, evalMat3OptNat, evalNfa4AuxNat, invWordNat]
  | 1 :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd33Unkilled]
      have hsnd := hinv 1
      unfold InvActionSound at hsnd; rw [h1] at hsnd; dsimp only at hsnd
      have ih := fwd33Unkilled_spec fE h1 h2 hinv rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4 ((.s1, .id) :: ops)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h1]
      · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, h1]; rfl
      · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf mst0 m40
        rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps33_cons, hsnd.1, hsnd.2]
        have happ : invWordNat (1 :: rest) = invWordNat rest ++ [invNat 1] := by simp [invWordNat, List.reverse_cons]
        rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl
  | 2 :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd33Unkilled]
      have hsnd := hinv 2
      unfold InvActionSound at hsnd; rw [h2] at hsnd; dsimp only at hsnd
      have ih := fwd33Unkilled_spec fE h1 h2 hinv rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4 ((.s2, .id) :: ops)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h2]
      · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, h2]; rfl
      · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
      · intro hf mst0 m40
        rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps33_cons, hsnd.1, hsnd.2]
        have happ : invWordNat (2 :: rest) = invWordNat rest ++ [invNat 2] := by simp [invWordNat, List.reverse_cons]
        rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl
  | 0 :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd33Unkilled]
      have hsnd := hinv 0; unfold InvActionSound at hsnd
      cases he : fE 0 with
      | mk opM opN ia =>
        rw [he] at hsnd; dsimp only at hsnd
        cases ia with
        | kill =>
            dsimp only
            have ih := fwd33Killed_spec fE h1 h2 rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨0, List.Mem.head _, hsnd⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
        | skip =>
            dsimp only
            have ih := fwd33Unkilled_spec fE h1 h2 hinv rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ops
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
            have ih := fwd33Unkilled_spec fE h1 h2 hinv rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, he]
            · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf mst0 m40
              rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps33_cons, hsnd.1, hsnd.2]
              have happ : invWordNat (0 :: rest) = invWordNat rest ++ [invNat 0] := by simp [invWordNat, List.reverse_cons]
              rw [happ, evalMat3OptNat_append, evalNfa4AuxNat_append, evalMat3OptNat_cons, evalNfa4AuxNat_cons]; rfl
  | (n + 3) :: rest, ok, stk, mst, m4, ops => by
      dsimp only [fwd33Unkilled]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      have hsnd := hinv (n + 3); unfold InvActionSound at hsnd
      cases he : fE (n + 3) with
      | mk opM opN ia =>
        rw [he] at hsnd; dsimp only at hsnd
        cases ia with
        | kill =>
            dsimp only
            have ih := fwd33Killed_spec fE h1 h2 rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨n + 3, List.Mem.head _, hsnd⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
        | skip =>
            dsimp only
            have ih := fwd33Unkilled_spec fE h1 h2 hinv rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ops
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
            have ih := fwd33Unkilled_spec fE h1 h2 hinv rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4) ((im, in_) :: ops)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, he]
            · intro ht; rcases ih.2.2.2.2.1 ht with ⟨j, hj, hz⟩; exact ⟨j, List.Mem.tail _ hj, hz⟩
            · intro hf mst0 m40
              rw [ih.2.2.2.2.2 hf mst0 m40, evalRevOps33_cons, hsnd.1, hsnd.2]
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

def checkLeaf33 (acc : Mask4) (ok : Bool) (stk : Stack) (mst : Option (Int × Int × Int))
    (m4 : Mask4) (rk : Bool) (ops : List (FastMat3Op × Nfa4Op)) : Bool :=
  if ok then
    match stackCmp3 [0] stk with
    | .neg =>
        if intNeZero (optMatVal mst) then
          if acc.hit m4 then
            if rk then true
            else
              match evalRevOps33 (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 ops with
              | (mstI, m4I) => intEqZero (optMatVal mstI) && !(acc.hit m4I)
          else false
        else false
    | _ => false
  else false

def checkTrie33 (acc : Mask4) (fE : Nat → PairEntry33) :
    WordTrie → Bool → Stack → Option (Int × Int × Int) → Mask4 → Bool → List (FastMat3Op × Nfa4Op) → Bool
  | .nil, _, _, _, _, _, _ => true
  | .node e here child sib, ok, stk, mst, m4, rk, ops =>
      match fwd33Seg fE (unpack55Word e) ok stk mst m4 rk ops with
      | (ok', stk', mst', m4', rk', ops') =>
          let okHere := if here then checkLeaf33 acc ok' stk' mst' m4' rk' ops' else true
          if okHere then
            if checkTrie33 acc fE child ok' stk' mst' m4' rk' ops' then
              checkTrie33 acc fE sib ok stk mst m4 rk ops
            else false
          else false

theorem checkTrie33_sound_aux (acc : Mask4) (fE : Nat → PairEntry33)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩)
    (hinv : ∀ k, InvActionSound fE k) :
    ∀ (t : WordTrie) (pref : List Nat) (ok : Bool) (stk : Stack)
      (mst : Option (Int × Int × Int)) (m4 : Mask4) (rk : Bool) (ops : List (FastMat3Op × Nfa4Op)),
      ok = pref.all (fun k => Nat.ble 1 k) →
      stk = evalWord (decWord pref) [0] →
      mst = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) pref →
      m4 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4_1 pref →
      (rk = true → ∃ k ∈ pref, (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero) →
      (rk = false → ∀ mst0 m40, evalRevOps33 mst0 m40 ops =
        (evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst0 (invWordNat pref),
         evalNfa4AuxNat (fun k => (fE k).nfaOp) m40 (invWordNat pref))) →
      checkTrie33 acc fE t ok stk mst m4 rk ops = true →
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
      dsimp only [checkTrie33] at hchk
      rcases hseg : fwd33Seg fE (unpack55Word e) ok stk mst m4 rk ops with ⟨ok', stk', mst', m4', rk', ops'⟩
      rw [hseg] at hchk; dsimp only at hchk
      have hInv' :
          ok' = (pref ++ unpack55Word e).all (fun k => Nat.ble 1 k) ∧
          stk' = evalWord (decWord (pref ++ unpack55Word e)) [0] ∧
          mst' = evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) (pref ++ unpack55Word e) ∧
          m4' = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4_1 (pref ++ unpack55Word e) ∧
          (rk' = true → ∃ k ∈ pref ++ unpack55Word e, (fE (invNat k)).matOp.toMat3Op = .zero ∧ (fE (invNat k)).nfaOp = .zero) ∧
          (rk' = false → ∀ mst0 m40, evalRevOps33 mst0 m40 ops' =
            (evalMat3OptNat (fun k => (fE k).matOp.toMat3Op) mst0 (invWordNat (pref ++ unpack55Word e)),
             evalNfa4AuxNat (fun k => (fE k).nfaOp) m40 (invWordNat (pref ++ unpack55Word e)))) := by
        cases rk with
        | true =>
            dsimp only [fwd33Seg] at hseg
            rcases hk : fwd33Killed fE (unpack55Word e) ok stk mst m4 with ⟨a, b, c, d⟩
            rw [hk] at hseg; cases hseg
            have hs := fwd33Killed_spec fE h1 h2 (unpack55Word e) ok stk mst m4
            rw [hk] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, ?_, fun hf => by cases hf⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2.1, hmst, evalMat3OptNat_append]
            · rw [hs.2.2.2, hm4, evalNfa4AuxNat_append]
            · intro _; rcases hrkt rfl with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_left _ hkm, hkz⟩
        | false =>
            dsimp only [fwd33Seg] at hseg
            have hs := fwd33Unkilled_spec fE h1 h2 hinv (unpack55Word e) ok stk mst m4 ops
            rw [hseg] at hs; dsimp only at hs
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hs.1, hok, List.all_append]
            · rw [hs.2.1, hstk, decWord_append, evalWord_append]
            · rw [hs.2.2.1, hmst, evalMat3OptNat_append]
            · rw [hs.2.2.2.1, hm4, evalNfa4AuxNat_append]
            · intro ht; rcases hs.2.2.2.2.1 ht with ⟨k, hkm, hkz⟩; exact ⟨k, List.mem_append_right _ hkm, hkz⟩
            · intro hf mst0 m40
              rw [hs.2.2.2.2.2 hf mst0 m40, hrkf rfl, invWordNat_append, evalMat3OptNat_append, evalNfa4AuxNat_append]
      cases hHereB : (if here then checkLeaf33 acc ok' stk' mst' m4' rk' ops' else true) with
      | false => rw [hHereB] at hchk; cases hchk
      | true =>
          rw [hHereB] at hchk; simp only [ite_true] at hchk
          cases hCB : checkTrie33 acc fE child ok' stk' mst' m4' rk' ops' with
          | false => rw [hCB] at hchk; cases hchk
          | true =>
              rw [hCB] at hchk; simp only [ite_true] at hchk
              cases hw with
              | here =>
                  simp only [ite_true] at hHereB
                  unfold checkLeaf33 at hHereB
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

theorem checkTrie33_sound (acc : Mask4) (fE : Nat → PairEntry33)
    (h1 : fE 1 = ⟨.s2, .id, .push .s1 .id⟩) (h2 : fE 2 = ⟨.s1, .id, .push .s2 .id⟩)
    (hinv : ∀ k, InvActionSound fE k)
    {t : WordTrie} (hchk : checkTrie33 acc fE t true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true)
    {ns : List Nat} (hmem : TrieMem ns t) :
    checkPdNatWord ns = true ∧
    intNeZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) ns) = true ∧
    intEqZero (evalMat3Nat (fun k => (fE k).matOp.toMat3Op) (invWordNat ns)) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) ns = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (invWordNat ns) = false := by
  have h := checkTrie33_sound_aux acc fE h1 h2 hinv t [] true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false []
    rfl rfl rfl rfl (fun hf => by cases hf) (fun _ _ _ => by simp [evalRevOps33, evalMat3OptNat, evalNfa4AuxNat, invWordNat]) hchk ns hmem
  simpa using h





-- ============================================================================

-- ============================================================================
-- SECTION 5: 37TH ATLAS FAMILY `Asym_L14R4_zc4e1_zc13e11(2479)` (`94`c / `116` AST, `1,642` WORDS)
--   FIRST `e11`-CONTAINING DORMANT-`e11` SIDE-A SHARP ONSET (`r_K = 3 < 4 = r_+ = r_NFA`)
-- ============================================================================

def utZc4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))
def utZc13E11Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 12)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.app (.var 7) (.app (.var 8) (.app (.var 9) (.app (.var 10) (.app (.var 11) (.app (.var 12) (.app (.var 13) (.var 0)))))))))))))) (.app (.var 1) (.var 0))))))))))))))))))
def utLeftChain14 (idx : Nat) : UTerm :=
  (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx))
def utRightChain4 (idx : Nat) : UTerm :=
  (.app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx))))

/-- `94`-cell / `116`-AST zero-Church closed UTLC term `utAsymL14R4Zc4E1Zc13E11` (dormant-`e11` Side-A onset). -/
def utAsymL14R4Zc4E1Zc13E11 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain14 1) (utRightChain4 0))) utZc13E11Body)) utZc4E1Body

theorem utAsymL14R4Zc4E1Zc13E11_isClosed : utAsymL14R4Zc4E1Zc13E11.isClosed 0 = true := rfl
theorem utAsymL14R4Zc4E1Zc13E11_astSize : utAsymL14R4Zc4E1Zc13E11.astSize = 116 := rfl

/-- 7-vertex, 11-edge Moser-spindle `H_7` conflict graph inside `Asym_L14R4_zc4e1_zc13e11(2479)` (`chi = 4`, directed `K_3` on `(0, 2, 6)`). -/
def Atlas37H7Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 2) ∨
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

theorem atlas37H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, Atlas37H7Edge i j → c i ≠ c j) : False := by
  have n02 : (c 0).val ≠ (c 2).val := fun h => hc 0 2 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => hc 1 2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n13 : (c 1).val ≠ (c 3).val := fun h => hc 1 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n14 : (c 1).val ≠ (c 4).val := fun h => hc 1 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n26 : (c 2).val ≠ (c 6).val := fun h => hc 2 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n32 : (c 3).val ≠ (c 2).val := fun h => hc 3 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n34 : (c 3).val ≠ (c 4).val := fun h => hc 3 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n45 : (c 4).val ≠ (c 5).val := fun h => hc 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n56 : (c 5).val ≠ (c 6).val := fun h => hc 5 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_Atlas37H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, Atlas37H7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨6, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B :=
    (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fin3_lt_cases
        (hedge 0 2 (Or.inl ⟨rfl, rfl⟩))
        (hedge 0 6 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        (hedge 2 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    exact theorem_nonneg_promise_ge_chromatic_dn K nn W B u v Atlas37H7Edge hcert hdiag hedge fun ⟨c, hc⟩ =>
      atlas37H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
        (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  have hnfa : ∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B := by
    intro r hr A hA
    rcases theorem_nfa_promise_ge_chromatic A W B u v Atlas37H7Edge hA hdiag hedge with ⟨c, hc⟩
    exact atlas37H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, hnfa⟩

def atlas37H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 133, .neg 126, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 139, .neg 126, .neg 134, .pos 1, .pos 126, .neg 133, .neg 144, .pos 1, .pos 133, .neg 126, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 146, .pos 140, .pos 134, .pos 126, .neg 160, .neg 168, .neg 187, .neg 195, .pos 1, .pos 187, .pos 168, .pos 160, .neg 126, .neg 134, .neg 140, .neg 146, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 126, .neg 133, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 151, .neg 126, .neg 134, .neg 140, .pos 1, .pos 134, .pos 126, .neg 139, .neg 158, .pos 1, .pos 139, .neg 126, .neg 134, .pos 1, .pos 126, .neg 133, .neg 144, .neg 171, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 133, .neg 126, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 277, .pos 262, .neg 263, .neg 298, .neg 1]
  | ⟨5, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 139, .neg 126, .neg 134, .pos 1, .pos 126, .neg 133, .neg 144, .pos 1, .pos 133, .neg 126, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 146, .pos 140, .pos 134, .pos 126, .neg 160, .neg 168, .neg 187, .neg 195, .pos 1, .pos 187, .pos 168, .pos 160, .neg 126, .neg 134, .neg 140, .neg 146, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 126, .neg 133, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨6, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 160, .neg 126, .neg 134, .neg 140, .neg 146, .pos 1, .pos 140, .pos 134, .pos 126, .neg 151, .neg 167, .pos 1, .pos 151, .neg 126, .neg 134, .neg 140, .pos 1, .pos 134, .pos 126, .neg 139, .neg 158, .neg 178, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 139, .neg 126, .neg 134, .pos 1, .pos 126, .neg 133, .neg 144, .pos 1, .pos 133, .neg 126, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 146, .pos 140, .pos 134, .pos 126, .neg 160, .neg 168, .neg 187, .neg 228, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 187, .pos 168, .pos 160, .neg 126, .neg 134, .neg 140, .neg 146, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 126, .neg 133, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨_ + 7, h⟩ => False.elim (by omega)

def atlas37H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 140, .pos 134, .pos 126, .neg 157, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨2, _⟩ => [.pos 8, .neg 4]
  | ⟨3, _⟩ => [.pos 15, .neg 16, .pos 1, .pos 146, .pos 140, .pos 134, .pos 126, .neg 160, .neg 168, .neg 187, .neg 1, .pos 195, .pos 187, .pos 168, .pos 160, .neg 126, .neg 134, .neg 140, .neg 146, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 126, .neg 133, .neg 1, .pos 144, .pos 133, .neg 126, .neg 1, .pos 134, .pos 126, .neg 139, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨4, _⟩ => [.pos 8, .neg 4]
  | ⟨5, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 263, .pos 144, .pos 133, .neg 126, .neg 1, .pos 134, .pos 126, .neg 139, .neg 1, .pos 158, .pos 139, .neg 126, .neg 134, .neg 1, .pos 140, .pos 134, .pos 126, .neg 151, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 179, .pos 167, .pos 151, .neg 126, .neg 134, .neg 140, .neg 1, .pos 146, .pos 140, .pos 134, .pos 126, .neg 160, .neg 1, .pos 168, .pos 160, .neg 161, .neg 173, .pos 1, .pos 161, .neg 126, .neg 134, .neg 140, .neg 146, .neg 1, .pos 15, .neg 16, .pos 1, .pos 146, .pos 140, .pos 134, .pos 126, .neg 160, .neg 168, .neg 188, .neg 227, .neg 1, .pos 8, .neg 4]
  | ⟨6, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 262, .pos 144, .pos 133, .neg 126, .neg 1, .pos 134, .pos 126, .neg 139, .neg 1, .pos 158, .pos 139, .neg 126, .neg 134, .neg 1, .pos 140, .pos 134, .pos 126, .neg 151, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 179, .pos 167, .pos 151, .neg 126, .neg 134, .neg 140, .neg 1, .pos 146, .pos 140, .pos 134, .pos 126, .neg 160, .neg 1, .pos 168, .pos 160, .neg 161, .neg 173, .pos 1, .pos 161, .neg 126, .neg 134, .neg 140, .neg 146, .neg 1, .pos 15, .neg 16, .pos 1, .pos 146, .pos 140, .pos 134, .pos 126, .neg 160, .neg 168, .neg 188, .neg 227, .pos 1, .pos 188, .pos 168, .pos 160, .neg 126, .neg 134, .neg 140, .neg 146, .neg 1, .pos 16, .neg 15, .pos 1, .pos 146, .pos 140, .pos 134, .pos 126, .neg 161, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨_ + 7, h⟩ => False.elim (by omega)

private def a37_d8 : T8 PairEntry33 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩
private def a37_8_0_0_0 : T8 PairEntry33 := T8.mk ⟨.id, .id, .skip⟩ ⟨.s2, .id, (.push .s1 .id)⟩ ⟨.s1, .id, (.push .s2 .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s11, .full, .kill⟩ ⟨.s15, .id, (.push .s9 .id)⟩
private def a37_8_0_0_1 : T8 PairEntry33 := T8.mk ⟨.s9, .id, (.push .s15 .id)⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s11, .full, .kill⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)), (.mat m4_9 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_2 m4_4 m4_0), (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)) (.mat m4_9 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s23, .id, (.push .s12 (.mat m4_0 m4_2 m4_4 m4_0))⟩
private def a37_8_0_0_2 : T8 PairEntry33 := T8.mk ⟨.s12, (.mat m4_0 m4_2 m4_4 m4_0), (.push .s23 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), .id, (.push .id .full)⟩ ⟨.id, .id, (.push (.mat (Int.negSucc 1) (Int.ofNat 9) (Int.ofNat 6) (Int.ofNat 4711) (Int.negSucc 1406) (Int.ofNat 3) (Int.negSucc 6) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 9) (Int.ofNat 6) (Int.ofNat 4711) (Int.negSucc 1406) (Int.ofNat 3) (Int.negSucc 6) (Int.ofNat 0) (Int.ofNat 0)), .id, .skip⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_0_3 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s20, .id, (.push .s19 .id)⟩ ⟨.s19, .id, (.push .s20 .id)⟩ ⟨.s13, .id, (.push .s16 .id)⟩
private def a37_8_0_0_4 : T8 PairEntry33 := T8.mk ⟨.s16, .id, (.push .s13 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_0_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_0_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_0_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 5) (Int.ofNat 1) (Int.negSucc 39) (Int.ofNat 39) (Int.ofNat 0) (Int.ofNat 33) (Int.negSucc 38)), .id, (.push (.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), .id, (.push (.mat (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 5) (Int.ofNat 1) (Int.negSucc 39) (Int.ofNat 39) (Int.ofNat 0) (Int.ofNat 33) (Int.negSucc 38)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_1_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 39) (Int.negSucc 157) (Int.ofNat 158) (Int.ofNat 0) (Int.negSucc 1184) (Int.ofNat 2370) (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_12 m4_2), (.push (.mat (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 3)) .id)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 3)), .id, (.push (.mat (Int.ofNat 39) (Int.negSucc 157) (Int.ofNat 158) (Int.ofNat 0) (Int.negSucc 1184) (Int.ofNat 2370) (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_12 m4_2))⟩ ⟨.id, .full, (.push .s1 .id)⟩ ⟨.s1, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_1_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 4) (Int.negSucc 5) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_1 m4_0 m4_4 m4_10))⟩ ⟨(.mat (Int.negSucc 4) (Int.negSucc 5) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_0 m4_4 m4_10), (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_2_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩
private def a37_8_0_2_2 : T8 PairEntry33 := T8.mk ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_2_4 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_3_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_3_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s5, .id, (.push .s4 .id)⟩ ⟨.s4, .id, (.push .s5 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_4_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)), (.mat m4_14 m4_7 m4_2 m4_1), (.push (.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)) (.mat m4_1 m4_1 m4_6 m4_8))⟩ ⟨(.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)), (.mat m4_1 m4_1 m4_6 m4_8), (.push (.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)) (.mat m4_14 m4_7 m4_2 m4_1))⟩ ⟨.s3, .id, (.push .s7 .id)⟩ ⟨.s7, .id, (.push .s3 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩
private def a37_8_0_4_2 : T8 PairEntry33 := T8.mk ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s6 .id)⟩ ⟨.s6, .id, (.push .s22 .id)⟩ ⟨.s6, .id, (.push .s8 .id)⟩
private def a37_8_0_4_3 : T8 PairEntry33 := T8.mk ⟨.s8, .id, (.push .s6 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s17, (.mat m4_8 m4_0 m4_2 m4_3), (.push .s17 (.mat m4_0 m4_0 m4_14 m4_4))⟩
private def a37_8_0_4_4 : T8 PairEntry33 := T8.mk ⟨.s17, (.mat m4_0 m4_0 m4_14 m4_4), (.push .s17 (.mat m4_8 m4_0 m4_2 m4_3))⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s3, .id, (.push .s10 .id)⟩ ⟨.s10, .id, (.push .s3 .id)⟩ ⟨.id, .full, (.push .id (.mat m4_1 m4_2 m4_4 m4_0))⟩ ⟨.id, (.mat m4_1 m4_2 m4_4 m4_0), (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_4_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s18, .id, (.push (.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)), .id, (.push .s18 .id)⟩ ⟨.s11, .full, .kill⟩
private def a37_8_0_4_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_4_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)), (.mat m4_3 m4_2 m4_4 m4_10), (.push (.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)) (.mat m4_0 m4_2 m4_4 m4_1))⟩ ⟨(.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_2 m4_4 m4_1), (.push (.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)) (.mat m4_3 m4_2 m4_4 m4_10))⟩ ⟨(.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_6 m4_15 m4_1 m4_8), (.push .s6 .id)⟩ ⟨.s6, .id, (.push (.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_6 m4_15 m4_1 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s9, .id, (.push .s11 .id)⟩
private def a37_8_0_5_0 : T8 PairEntry33 := T8.mk ⟨.s11, .id, (.push .s9 .id)⟩ ⟨.s21, (.mat m4_2 m4_1 m4_5 m4_5), (.push (.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)) .id)⟩ ⟨(.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)), .id, (.push .s21 (.mat m4_2 m4_1 m4_5 m4_5))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_5_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)), (.mat m4_5 m4_0 m4_2 m4_2), (.push (.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_1 m4_4 m4_8 m4_8))⟩ ⟨(.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_8 m4_8), (.push (.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)) (.mat m4_5 m4_0 m4_2 m4_2))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)), .id, (.push .s17 .id)⟩ ⟨.s17, .id, (.push (.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)) .id)⟩ ⟨.s14, .id, (.push .s10 .id)⟩
private def a37_8_0_5_2 : T8 PairEntry33 := T8.mk ⟨.s10, .id, (.push .s14 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)), .id, (.push .s24 .id)⟩ ⟨.s24, .id, (.push (.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)) .id)⟩ ⟨(.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_5_3 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s26, (.mat m4_2 m4_6 m4_12 m4_11), (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_2 m4_0 m4_1 m4_4))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_0 m4_1 m4_4), (.push .s26 (.mat m4_2 m4_6 m4_12 m4_11))⟩ ⟨(.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)), .id, .skip⟩
private def a37_8_0_5_4 : T8 PairEntry33 := T8.mk ⟨.id, .id, (.push (.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)) .id)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)) (.mat m4_1 m4_0 m4_0 m4_4))⟩ ⟨(.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_0 m4_4), (.push (.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)) .id)⟩ ⟨.s24, .id, (.push .s3 (.mat m4_2 m4_0 m4_2 m4_1))⟩ ⟨.s3, (.mat m4_2 m4_0 m4_2 m4_1), (.push .s24 .id)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_5_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)), .id, (.push .s8 .id)⟩ ⟨.s8, .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)) .id)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨(.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)) .id)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_5_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_0 m4_10 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_0 m4_10 m4_4 m4_0), (.push (.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s4, (.mat m4_5 m4_12 m4_12 m4_15), (.push .s25 (.mat m4_2 m4_0 m4_4 m4_1))⟩
private def a37_8_0_5_7 : T8 PairEntry33 := T8.mk ⟨.s25, (.mat m4_2 m4_0 m4_4 m4_1), (.push .s4 (.mat m4_5 m4_12 m4_12 m4_15))⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)) (.mat m4_0 m4_3 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_3 m4_4 m4_8), (.push (.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_6_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s4, .id, (.push .s11 .id)⟩ ⟨.s11, .id, (.push .s4 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)), (.mat m4_13 m4_2 m4_6 m4_2), (.push (.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)) (.mat m4_1 m4_0 m4_6 m4_14))⟩ ⟨(.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_6 m4_14), (.push (.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)) (.mat m4_13 m4_2 m4_6 m4_2))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_2 m4_0), (.push (.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_10 m4_4 m4_0))⟩
private def a37_8_0_6_1 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_10 m4_4 m4_0), (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) (.mat m4_1 m4_0 m4_2 m4_0))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s10 .id)⟩ ⟨.s10, .id, (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)) .full)⟩ ⟨(.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)), .full, (.push (.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)), (.mat m4_14 m4_8 m4_5 m4_2), (.push (.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)) .id)⟩ ⟨(.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)), .id, (.push (.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)) (.mat m4_14 m4_8 m4_5 m4_2))⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_6_2 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .id, (.push .s25 .id)⟩
private def a37_8_0_6_3 : T8 PairEntry33 := T8.mk ⟨.s25, .id, (.push .s11 .id)⟩ ⟨(.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s18 .id)⟩ ⟨.s18, .id, (.push .s22 .id)⟩ ⟨.s14, (.mat m4_3 m4_2 m4_4 m4_8), (.push .s4 .id)⟩
private def a37_8_0_6_4 : T8 PairEntry33 := T8.mk ⟨.s4, .id, (.push .s14 (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_2 m4_0), (.push (.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_6 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_2 m4_0))⟩ ⟨.s25, (.mat m4_3 m4_0 m4_12 m4_8), (.push (.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)) (.mat m4_1 m4_10 m4_0 m4_1))⟩ ⟨(.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)), (.mat m4_1 m4_10 m4_0 m4_1), (.push .s25 (.mat m4_3 m4_0 m4_12 m4_8))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), .id, .skip⟩
private def a37_8_0_6_5 : T8 PairEntry33 := T8.mk ⟨.id, .id, (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)) .id)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s24 (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨.s24, (.mat m4_0 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s8, .id, (.push .s9 (.mat m4_5 m4_3 m4_5 m4_8))⟩ ⟨.s9, (.mat m4_5 m4_3 m4_5 m4_8), (.push .s8 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_6_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)), (.mat m4_1 m4_1 m4_0 m4_8), (.push (.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)) (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_6_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)), .id, (.push .s20 .id)⟩ ⟨.s20, .id, (.push (.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)) .id)⟩ ⟨(.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s20 .id)⟩ ⟨.s20, .id, (.push (.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_7_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)), .id, (.push (.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)) (.mat m4_1 m4_4 m4_0 m4_8))⟩ ⟨(.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_0 m4_8), (.push (.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s17, (.mat m4_1 m4_6 m4_2 m4_4), (.push .s21 .id)⟩ ⟨.s21, .id, (.push .s17 (.mat m4_1 m4_6 m4_2 m4_4))⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_7_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)), (.mat m4_5 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)) (.mat m4_0 m4_0 m4_6 m4_12))⟩
private def a37_8_0_7_2 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_6 m4_12), (.push (.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)) (.mat m4_5 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)) (.mat m4_0 m4_0 m4_4 m4_12))⟩ ⟨(.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)), (.mat m4_0 m4_0 m4_4 m4_12), (.push (.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_7_3 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s6, (.mat m4_1 m4_0 m4_4 m4_0), (.push .s3 .id)⟩ ⟨.s3, .id, (.push .s6 (.mat m4_1 m4_0 m4_4 m4_0))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)), (.mat m4_3 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)) (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)), (.mat m4_0 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)) (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_7_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)), (.mat m4_1 m4_0 m4_8 m4_1), (.push (.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)) (.mat m4_0 m4_6 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), (.push (.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)) (.mat m4_1 m4_0 m4_8 m4_1))⟩ ⟨(.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)), .id, (.push .s24 .id)⟩ ⟨.s24, .id, (.push (.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)) .id)⟩ ⟨.id, .full, .kill⟩
private def a37_8_0_7_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_1 m4_0 m4_4 m4_8), (.push (.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s7, .full, (.push (.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)) .id)⟩
private def a37_8_0_7_7 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)), .id, (.push .s7 .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_0_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_0 m4_14 m4_4))⟩ ⟨(.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_14 m4_4), (.push (.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)) .id)⟩ ⟨.s14, (.mat m4_9 m4_2 m4_0 m4_0), (.push (.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)) (.mat m4_0 m4_9 m4_2 m4_6))⟩ ⟨(.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)), (.mat m4_0 m4_9 m4_2 m4_6), (.push .s14 (.mat m4_9 m4_2 m4_0 m4_0))⟩ ⟨.s7, .id, (.push (.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)) (.mat m4_0 m4_2 m4_4 m4_8))⟩
private def a37_8_1_0_2 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)), (.mat m4_0 m4_2 m4_4 m4_8), (.push .s7 .id)⟩ ⟨.s17, .id, (.push (.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)) .id)⟩ ⟨(.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)), .id, (.push .s17 .id)⟩ ⟨.s20, (.mat m4_6 m4_1 m4_12 m4_8), (.push .s21 (.mat m4_1 m4_0 m4_0 m4_8))⟩ ⟨.s21, (.mat m4_1 m4_0 m4_0 m4_8), (.push .s20 (.mat m4_6 m4_1 m4_12 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_0_3 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)), .id, (.push (.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)) .id)⟩
private def a37_8_1_0_4 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)) .id)⟩ ⟨(.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)), .full, (.push (.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)) (.mat m4_0 m4_0 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)), (.mat m4_0 m4_0 m4_4 m4_8), (.push (.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)) .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_0_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)), .id, (.push .s25 .full)⟩ ⟨.s25, .full, (.push (.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s22 .id)⟩
private def a37_8_1_0_6 : T8 PairEntry33 := T8.mk ⟨.s22, .id, (.push .s22 .id)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_0), (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)), (.mat m4_5 m4_2 m4_6 m4_10), (.push (.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_4 m4_10))⟩ ⟨(.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_10), (.push (.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)) (.mat m4_5 m4_2 m4_6 m4_10))⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_0_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)), (.mat m4_1 m4_0 m4_4 m4_8), (.push (.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_1_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, (.mat m4_1 m4_1 m4_0 m4_8), (.push (.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)) (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)), (.mat m4_0 m4_2 m4_4 m4_0), (.push .s22 (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_1_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s18, (.mat m4_1 m4_0 m4_2 m4_8), (.push (.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)), .id, (.push .s18 (.mat m4_1 m4_0 m4_2 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_1_2 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)), (.mat m4_5 m4_4 m4_4 m4_12), (.push .s25 .id)⟩ ⟨.s25, .id, (.push (.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)) (.mat m4_5 m4_4 m4_4 m4_12))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s20, .id, (.push (.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_0 m4_10 m4_4 m4_1))⟩
private def a37_8_1_1_3 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_10 m4_4 m4_1), (.push .s20 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_1_4 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s9 .id)⟩
private def a37_8_1_1_5 : T8 PairEntry33 := T8.mk ⟨.s9, .id, (.push (.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_4 m4_8), (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_1_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_2_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)), (.mat m4_1 m4_1 m4_0 m4_8), (.push .s22 (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨.s22, (.mat m4_0 m4_2 m4_4 m4_0), (.push (.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)) (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_2_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)), (.mat m4_1 m4_2 m4_2 m4_8), (.push .s10 .id)⟩ ⟨.s10, .id, (.push (.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)) (.mat m4_1 m4_2 m4_2 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_3_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s25, (.mat m4_1 m4_0 m4_4 m4_8), (.push .id .full)⟩ ⟨.id, .full, (.push .s25 (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_3_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_3_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩
private def a37_8_1_4_0 : T8 PairEntry33 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_4_2 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_4_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩
private def a37_8_1_4_7 : T8 PairEntry33 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a37_8_1_5_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩
private def a37_d64 : T64 PairEntry33 := T64.mk a37_d8 a37_d8 a37_d8 a37_d8 a37_d8 a37_d8 a37_d8 a37_d8
private def a37_64_0_0 : T64 PairEntry33 := T64.mk a37_8_0_0_0 a37_8_0_0_1 a37_8_0_0_2 a37_8_0_0_3 a37_8_0_0_4 a37_8_0_0_5 a37_8_0_0_6 a37_8_0_0_7
private def a37_64_0_1 : T64 PairEntry33 := T64.mk a37_8_0_0_6 a37_8_0_1_1 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_1_7
private def a37_64_0_2 : T64 PairEntry33 := T64.mk a37_8_0_0_6 a37_8_0_2_1 a37_8_0_2_2 a37_8_0_0_6 a37_8_0_2_4 a37_8_0_0_6 a37_8_0_2_1 a37_8_0_2_2
private def a37_64_0_3 : T64 PairEntry33 := T64.mk a37_8_0_0_6 a37_8_0_2_4 a37_8_0_0_6 a37_8_0_2_1 a37_8_0_2_2 a37_8_0_0_6 a37_8_0_3_6 a37_8_0_3_7
private def a37_64_0_4 : T64 PairEntry33 := T64.mk a37_8_0_3_6 a37_8_0_4_1 a37_8_0_4_2 a37_8_0_4_3 a37_8_0_4_4 a37_8_0_4_5 a37_8_0_4_6 a37_8_0_4_7
private def a37_64_0_5 : T64 PairEntry33 := T64.mk a37_8_0_5_0 a37_8_0_5_1 a37_8_0_5_2 a37_8_0_5_3 a37_8_0_5_4 a37_8_0_5_5 a37_8_0_5_6 a37_8_0_5_7
private def a37_64_0_6 : T64 PairEntry33 := T64.mk a37_8_0_6_0 a37_8_0_6_1 a37_8_0_6_2 a37_8_0_6_3 a37_8_0_6_4 a37_8_0_6_5 a37_8_0_6_6 a37_8_0_6_7
private def a37_64_0_7 : T64 PairEntry33 := T64.mk a37_8_0_7_0 a37_8_0_7_1 a37_8_0_7_2 a37_8_0_7_3 a37_8_0_0_6 a37_8_0_7_5 a37_8_0_7_6 a37_8_0_7_7
private def a37_64_1_0 : T64 PairEntry33 := T64.mk a37_8_0_0_6 a37_8_1_0_1 a37_8_1_0_2 a37_8_1_0_3 a37_8_1_0_4 a37_8_1_0_5 a37_8_1_0_6 a37_8_1_0_7
private def a37_64_1_1 : T64 PairEntry33 := T64.mk a37_8_1_1_0 a37_8_1_1_1 a37_8_1_1_2 a37_8_1_1_3 a37_8_1_1_4 a37_8_1_1_5 a37_8_1_1_6 a37_8_0_0_6
private def a37_64_1_2 : T64 PairEntry33 := T64.mk a37_8_1_2_0 a37_8_1_2_1 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_0_6
private def a37_64_1_3 : T64 PairEntry33 := T64.mk a37_8_1_3_0 a37_8_1_3_1 a37_8_1_1_6 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_0_6 a37_8_0_0_6 a37_8_1_3_7
private def a37_64_1_4 : T64 PairEntry33 := T64.mk a37_8_1_4_0 a37_8_0_0_6 a37_8_1_4_2 a37_8_1_3_7 a37_8_1_4_0 a37_8_0_0_6 a37_8_1_4_6 a37_8_1_4_7
private def a37_64_1_5 : T64 PairEntry33 := T64.mk a37_8_1_5_0 a37_8_1_5_0 a37_8_1_3_7 a37_d8 a37_d8 a37_d8 a37_d8 a37_d8
private def a37_512_0 : T512 PairEntry33 := T512.mk a37_64_0_0 a37_64_0_1 a37_64_0_2 a37_64_0_3 a37_64_0_4 a37_64_0_5 a37_64_0_6 a37_64_0_7
private def a37_512_1 : T512 PairEntry33 := T512.mk a37_64_1_0 a37_64_1_1 a37_64_1_2 a37_64_1_3 a37_64_1_4 a37_64_1_5 a37_d64 a37_d64
private def a37Tbl : T1024 PairEntry33 := T1024.mk a37_512_0 a37_512_1

def atlas37EntryNat (k : Nat) : PairEntry33 :=
  match k with
  | 0 => ⟨.id, .id, .skip⟩
  | 1 => ⟨.s2, .id, .push .s1 .id⟩
  | 2 => ⟨.s1, .id, .push .s2 .id⟩
  | _ => getT1024 a37Tbl ⟨.id, .id, .skip⟩ k

def atlas37MatOp (l : SignedLetter) : Mat3Op := (atlas37EntryNat (encLetter l)).matOp.toMat3Op
def atlas37Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K atlas37MatOp
def atlas37NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_15 (fun l => (atlas37EntryNat (encLetter l)).nfaOp)
def atlas37NFA4 : PromiseSafeNFA 4 := atlas37NFA4Dec.toNFA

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

/-- `[机证]` Exact order-4 finite-group certification of `M[-1]` in Atlas #37 (`M[-1]^4 = I_3` and `M[-1]^2 ≠ I_3`). -/
theorem theorem_Atlas37_Mneg1_order4 :
    let M := mat3OpInt (atlas37MatOp (.neg 1))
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

theorem atlas37EntryNat_ge_1024 {k : Nat} (hk : 1024 ≤ k) :
    atlas37EntryNat k = ⟨.id, .id, .skip⟩ := by
  have heq : atlas37EntryNat k = getT1024 a37Tbl ⟨.id, .id, .skip⟩ k := by
    cases k with | zero => exact False.elim (by omega) | succ k1 => cases k1 with | zero => exact False.elim (by omega) | succ k2 => cases k2 with | zero => exact False.elim (by omega) | succ _ => rfl
  rw [heq]; exact getT1024_ge a37Tbl ⟨.id, .id, .skip⟩ hk

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas37Pair_0_1024_ok : checkPair33Step atlas37EntryNat 10 0 512 = true := Eq.refl true

theorem atlas37EntryNat_inv_sound : ∀ k : Nat, InvActionSound atlas37EntryNat k := by
  intro k
  by_cases hlt : k < 1024
  · exact checkPair33Step_sound atlas37EntryNat 10 0 1024 rfl atlas37Pair_0_1024_ok k (Nat.zero_le k) hlt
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
      rw [atlas37EntryNat_ge_1024 hge, atlas37EntryNat_ge_1024 hinv_ge]
      exact ⟨rfl, rfl⟩
end

def atlas37Trie_0 : WordTrie := (.node 2102786 true (.node 1362459995022643153808389435034723943437 false (.node 13980167683 true (.node 697579517451593294749895390737778660616718 true (.node 1462930280182643781271332618476513990371138116112 true (.node 697579517451593294749895390737778660616718 true (.node 2039027213848009533078092262884851649033389223906200994755428851113804367383889982378739230 true .nil .nil) (.node 1131763278340 true (.node 697579517451593294749895390737778660616718 true (.node 2039027213848009533078092262884851649045350153306117104238007807784754427616754134310454814 true .nil .nil) (.node 1589408607590331640218007353887423198944155966162077202 true .nil (.node 107208507412803703855298079440406027 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true (.node 2039027213848009533078092262884851649045350153306117104238007807784754427616754134310454814 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 1149021366833669 false (.node 1629087687232236548481950361768202669965000905422362641939 true .nil (.node 76778994361918661243060011807242 true (.node 513 false (.node 6292994 true .nil (.node 11265 false (.node 3130926286863618638041410669659689707082323647602160223964134736628513073604569823172200760863 true .nil (.node 9729 true (.node 1462930280182643781271332618476513990380810142224 false (.node 665263669444649977445502653825548812 false (.node 6292994 true .nil (.node 23509510137914617672273122047876130143069985720680701723422408208742794548795158298586187361176732086084568612 true .nil (.node 25837410900370281591638713168284600120778353649399429772740233298434234306664172824978189226143778197089551908 true .nil .nil))) (.node 106217366580600605631625290674961175844799618899588103246405712217622 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 22579550723 true (.node 697579517451593294749895390737778660616718 true (.node 2039027213848009533078092262884851649033389223906200994755428851113804367383889982378739230 true .nil .nil) (.node 1131763268100 true (.node 697579517451593294749895390737778660616718 true (.node 2039027213848009533078092262884851649045350153306117104238007807784754427616754134310454814 true .nil .nil) (.node 1589408607590331640218007353887423198944155966162077202 true .nil (.node 92915733264579984896963188127064587 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true (.node 2039027213848009533078092262884851649045350153306117104238007807784754427616754134310454814 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 44952137324526672377081370066163955092552692046759441 true .nil .nil))) .nil) (.node 3073 false (.node 6657 false (.node 714321425870431533823892880115485346856175119 true .nil (.node 11777 true (.node 697579517451593294749895390737778660616718 true .nil (.node 24046740822608713529385363263041035 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) (.node 13825 false (.node 714321425870431533823892880115485346856175119 true .nil (.node 19969 true (.node 697579517451593294749895390737778660616718 true .nil (.node 34444023434763087357379613538506251 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) (.node 22017 false (.node 714321425870431533823892880115485346856175119 true .nil (.node 29185 true (.node 697579517451593294749895390737778660616718 true .nil (.node 47437453240665050843699539957382667 true .nil .nil)) .nil)) .nil))) .nil))
def atlas37Trie_1 : WordTrie := (.node 4311748545244186273447143418430932782857847311 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) (.node 4201986 true (.node 1100586419204 false (.node 135430406659 false (.node 537395715 false (.node 8392194 true .nil (.node 29169441189245235115520521733820803620231077632776594218107166117586480023800096230940 true .nil (.node 31089344111961948521270608781603525640794522170191133648832757742140400502651949682204 true .nil .nil))) (.node 187091439799321887063752144773972491 false (.node 8392194 true .nil (.node 32072139775252712653840799994071117958128002439242366981444511791227048899729163808084082049420832 true .nil (.node 34183095351045108464883079550503218983002134924845574946274598208549826809878198651537165161336352 true .nil .nil))) .nil)) (.node 194558838048024203556155695970625524634847165475344 true (.node 550296894980 true (.node 1428642851947414854468935600000896949572770319 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274007051 true (.node 550296894980 true (.node 1299343104547147318766445695483403 false (.node 513 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1547917884499293936492585483007161932766745964400547027866593162712234565142320430087609158415280343880279047343809446866263281234581673156044936597318909215687271913457851199245309985253474646642189845611360934453855597098328791286632171966032 true .nil .nil)) (.node 1651500502612176554490216562324873395113957338640 false (.node 1810065249570601745109242235935499577565104950120016249363 false (.node 8392194 true .nil (.node 29169441189245235115520521733820803620231077632776594218107166117586480023800096230940 true .nil (.node 31089344111961948521270608781603525640794522170191133648832757742140400502651949682204 true .nil .nil))) (.node 378369 true (.node 550296894980 true .nil (.node 424449 true .nil .nil)) .nil)) .nil)) .nil) (.node 1609039956571157238599833346835333037687310 false (.node 8392194 true .nil (.node 39410425724248501922908059329633651913990124198296043744290640764632814327431058355213225752382500007547668222784038 true (.node 550296894980 true (.node 1768574188288664531375548476836354815556354237531872612553308513819954712 true .nil .nil) (.node 379393 true .nil .nil)) .nil)) (.node 262657 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) .nil) (.node 1342248783333523974 true (.node 550296894980 true (.node 1570809427656676325885007488676671940502933552417399636499 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659712199543384888848774985168181187569232870213141728222132420187598795929101337958446468984342334132187744806 true .nil (.node 17595945190404 false (.node 441643478655798494093663288247348008838257425543362003979858734134000242555205227469081236108046993377826 true .nil (.node 525015790478329437521280513421017923648028890223337264011400598884044783008125192039103086329190966370293095048691238 true .nil (.node 1555041987314895505242139741796173309589532036638039089770964968478241611526197055795262041477670478245394412638726008915049700100223389450889157368520096803665190639500128733910549384090707384090366529063727294524714611676873187433116279508560 true .nil .nil))) .nil))) (.node 413764446771064613847158975364486048293262588136045604560881244133243932713521229048369933540391569953 true .nil (.node 476582988827933007815792087856064867904861185266005244338942940023611925068575774650666811035526902054859927731749 true .nil (.node 667611689470354438965398619281790180644803312984132853408393867155409059401945903281214651304111645212461511386483100977497386240345177511082200657964305971 true .nil (.node 867876928343285708360598936774449263585947180939333675847755309137367728584619120338387260826079080534587349300993231305315899121600465100668796982973060689354916878033059640483387 true (.node 550296894980 true .nil (.node 1589976168487177693395743360999035569704462 true .nil .nil)) .nil))))) .nil) (.node 1834638344770982639985193178320778634586290508132030106131 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) (.node 2694778518507035441550548335667243105892760749605861722254149586578811872529142136588374970940670729901603 true (.node 550296894980 true .nil (.node 427521 true .nil .nil)) .nil)) (.node 247297 true (.node 545263107 true .nil .nil) .nil))) .nil)) .nil)) .nil) .nil))
def atlas37Trie_2 : WordTrie := (.node 4620131368315126790 false (.node 153479861101312606726 false (.node 24128396184310160830750303794081497612843094941876359484422676 true (.node 1570809427656676325885007488676671940502933552417399636499 false (.node 563500254498309 true .nil (.node 413764446771064613847158975364486048293262588136045604560881244133243932713521229048369933540391569953 true .nil .nil)) .nil) (.node 22305510482371223400080418122368268994874894 true .nil .nil)) (.node 164247077237420836142599 false (.node 513 false (.node 1045877639552710996610571725314503910309149104820906860066957762765512790057152379878173369060568107014765196619007270147756830444384635403871574529848783086382753786592862396520907639357 true .nil (.node 1200564054873719768362393019318927354833663048321593244082254263127088665333843376186931288875714879498498096412162604241994876610075671422098336339867052436553251522423251319172779484021958643264 true .nil .nil)) (.node 1334071481818723910151 false (.node 19490763218417787572249689854773771 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6040714996374295486818389072653777659777318774464926577911136659178007 false (.node 8392194 true .nil (.node 17595945190404 false (.node 1045877639552710996610571725314503910309149104820906860066957762765512790057152379878173369060568107014765196619007270147756830444384635403871574529848783086382753786592862396520907639357 true .nil (.node 1200564054873719768362393019318927354833663048321593244082254263127088665333843376186931288875714879498498096412162604241994876610075671422098336339867052436553251522423251319172779484021958643264 true .nil .nil)) .nil)) (.node 14849 true (.node 1428642851947414854468935600000896949572770319 false (.node 2372347862239781880681434058784876956113516969489142199932550539921720865236981383082373149962600914982657705763072318616001805102035901204681118691625546547765 false (.node 8392194 true .nil (.node 34183095351136442400701929811486699317497650014661638828463956194261462601428049473382481989209632 true .nil .nil)) (.node 1489644978299390615556979274102283 true (.node 550296894980 true .nil (.node 1687200681501557772622058851491206175326002482704 true .nil (.node 383489 true .nil .nil))) .nil)) .nil) .nil)) .nil)) (.node 1946265855257825811004718441661965496102289429556363858987713045 false (.node 8392194 true .nil (.node 17595945190404 false (.node 1045877639552710996610571725314503910309149104820906860066957762765512790057152379878173369060568107014765196619007270147756830444384635403871574529848783086382753786592862396520907639357 true .nil (.node 1200564054873719768362393019318927354833663048321593244082254263127088665333843376186931288875714879498498096412162604241994876610075671422098336339867052436553251522423251319172779484021958643264 true .nil .nil)) .nil)) .nil)) (.node 19811273050837051279487439369 false (.node 1897990979133743295479668786788302405044907488177046158680526357 true .nil (.node 173569 true (.node 550296894980 true (.node 1768574188259739646578886651876599497705816181485095451723223060004736536 true .nil .nil) (.node 179713 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1768574188259739646578886651876599497705816181485095451723223060004736536 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil)) .nil)) (.node 187080823892269246508159366665 false (.node 513 false (.node 684145022751570558294430928100073156239303524907178636575352487778993900026607911554772018012846565413657096704866962963732600987131962743039984176 false (.node 8392194 true .nil (.node 94778432531548586426340775161779246748339836048952587474736263427726299962897926002828438135980720309347222686067340210951250589218149939294462791062704354734694092964238581355121917118109734103479875246754862161138622333143627 true .nil .nil)) (.node 866804998754808424905687264104062204602434722117477950513088024971028008672362360513862356349026966537142714923747059175807285235607112793646 true .nil (.node 1054537283990053462345499743636705022555098063675505419342415821139248088743981894873291920104232637242650755657783418952970600101204355447948505367199282 true .nil (.node 1109194885927219604189885689583142302339369224866678423297090243796500975494508387424718228235546569106838406920311646741048660965720316540095165049050795759156 true .nil .nil)))) (.node 1406129046376499211109313033 true (.node 550296894980 true (.node 1608508853879514326296648189840720634107511538145553117014548 true (.node 550296894980 true (.node 1428642851947414854468935600000896949572770319 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274024459 true (.node 550296894980 true (.node 1299343104547147318766445695483403 false (.node 513 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1547917884499293936492585483007161932766745964400547027866593162712234565142320430087609158415280343880279047343809446866263281234581673156044936597318909215687271913457851199245309985253474646642189845611360934453855597098328791286632171966032 true .nil .nil)) (.node 1651500502612176554490216562324873395113957379600 false (.node 1897990979133743295479668786788302405044907488177046158680526357 true .nil (.node 425473 true .nil .nil)) .nil)) .nil) (.node 1609039956571157238599833346835333037687310 false (.node 8392194 true .nil (.node 39410425724248501922908059329633651913990124198296043744290640764632814327431058355213225752382500007547668222824998 true (.node 550296894980 true .nil (.node 426497 true .nil .nil)) .nil)) (.node 280065 true (.node 545263107 true .nil .nil) .nil))) .nil)) .nil) .nil) .nil) .nil) .nil)) .nil))) .nil)
def atlas37Trie_3 : WordTrie := (.node 4620131368315126790 false (.node 231594842478737099771541864835439377788045743168016787986 false (.node 697584189221326206336394026897258731536910 false (.node 19033948455486120676025087748618 false (.node 513 false (.node 554067035140 false (.node 1991237808324007974425974929905927945460446002927972862414788052551420811197005883783709 true .nil (.node 407136603994324959089058927386285653761502744323542985655350172309889798926075707526996668976671 true .nil .nil)) (.node 407136603994324959089058927386285653761502744323542985655350172309889798926075707526996668976671 true .nil (.node 2027511089433331460617495873366086339761399850935151780907860492071383465956632463138920952859166410734210675819447045323661636227532734655911157846717121507145521882546070588563503597008429265859305820488687745776036924702565656611206078705932798266963 true .nil .nil))) (.node 1342248783333542406 true (.node 550296894980 true (.node 1570809427656676325885007488676671940502933552417399636499 false (.node 537395715 false (.node 8392194 true .nil (.node 17595945190404 false (.node 441643478655798494093663288247348008838257425543362003979858734134000242555205227469081236108046993377826 true .nil (.node 525015790478329437521280513421017923648028890223337264011400598884044783008125192039103086329190966370293095048691238 true .nil (.node 1555041987314895505242139741796173309589532036638039089770964968478241611526197055795262041477670478245394412638726008915049700100223389450889157368520096803665190639500128733910549384090707384090366529063727294524714611676873187433116279508560 true .nil .nil))) .nil)) (.node 413764446771064613847158975364486048293262588136045604560881244133243932713521229048369933540391569953 true .nil (.node 476582988827933007815792087856064867904861185266005244338942940023611925068575774650666811035526902054859927731749 true .nil (.node 636684121580461920705221766740598850865176499351628163727182261615189608957239058762755061439620633327924262415392971971032510986657311926920128496177 false (.node 8392194 true .nil (.node 33630076062024839758424449477127620858825424948905854496460191561248012471299529214239384403276719984162 true .nil .nil)) (.node 867876928343285708360598936774449263585947180939333675847755309137367728584619120338387260826079080534587349300993231305315899121600465100668796982973060689354916878033059640483387 true (.node 550296894980 true .nil .nil) .nil))))) .nil) (.node 1834638344770982639985193178320778634586290508132030128659 true (.node 545263107 true .nil (.node 2694778518507035441550548335667243105892760749605861722254149586578811872529142136588374970940670729948707 true .nil .nil)) (.node 264705 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) (.node 19811273050837051279487271433 false (.node 537395715 false (.node 8392194 true .nil (.node 33630076022357632217556158324849092046473060312834735763636555336404270831928661886849823037599502044706 true .nil (.node 35843573390801193325881223919386657505249901316475530604363659076094774742813301403562080624682022735394 true .nil .nil))) (.node 328538573384890470407059011925140713036183746445433250510449684671409178784386071664791069 true .nil .nil)) .nil)) (.node 1516319435584237759967559205054317068 false (.node 8392194 true .nil (.node 17595945190404 false (.node 717378051376750849734141204863462309876783932933069746025636810225346307714300417466456623559838600175190903834402580556658875812682884965245894405393970 true .nil (.node 866804998754808424905687264104062204602434722117477950513088024971028008672362360513862356349026966537142714923747059175807285235607112793646 true .nil .nil)) .nil)) (.node 180737 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1268889750527405878219500945930 false (.node 19033948455486120676025087748618 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1395159241454973410649630551401813190023694 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274113547 true (.node 550296894980 true .nil (.node 395777 true .nil .nil)) .nil)) (.node 407136603994324959089058927386285653761502744323542985655350172309889798926075707526996668976671 true .nil .nil)) .nil) (.node 407136603994324959089058927386285653761502744323542985655350172309889798926075707526996668976671 true .nil (.node 2027511089433331460617495873366086339761399850935151780907860492071383465956632463138920952859166410734210675819447045323661636227532734655911157846717121507145521882546070588563503597008429265859305820488687745776036924702565656611206078705932798266963 true .nil .nil))) (.node 1342248783333603846 true (.node 550296894980 true .nil (.node 353793 true .nil .nil)) .nil)) (.node 19811273050837051279487271433 false (.node 537395715 false (.node 8392194 true .nil (.node 33630076022357632217556158324849092046473060312834735763636555336404270831928661886849823037599502044706 true .nil (.node 35843573390801193325881223919386657505249901316475530604363659076094774742813301403562080624682022735394 true .nil .nil))) (.node 328538573384890470407059011925140713036183746445433250510449684671409178784386071664791069 true .nil .nil)) .nil)) .nil) .nil)) .nil) .nil))) (.node 488147229507773015122814889201883458745201289130024485380732240282168196431787241905437630139984205665426758283625967413103017640573678621772335 true (.node 513 false (.node 8392194 true .nil (.node 106320771081699881701786197057176580771842250525080765004754651631396420495084436142148775279859721024169731174328829989421040517022987758773391922404149664483540484884978213566413512136479433153456660629144320265576034544084423911139152723894603346 true .nil (.node 29649108993522669198365255156351518106443433651529469251856416981834547165400602 true .nil .nil))) .nil) .nil)) .nil)
def atlas37Trie_4 : WordTrie := (.node 5997273397430212072263675179986867372055068762872337 false (.node 1221179724313064316101974944256163483478167744434744256191417781627242676761 false (.node 19490763218417787572249689855838731 false (.node 540674 false (.node 12305153773671075193599980373454112189962577397579020871771081786251598032051309660437169952456711841082848089165973890169042293547760238701050396518809530797621 true .nil (.node 14849 true (.node 1428642851947414854468935600000896949572770319 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274154507 true .nil .nil)) .nil) .nil)) (.node 1947872793302084801280260403754306838374315036573800580575134229 false (.node 8392194 true .nil (.node 32599540091607655547006049375589561557160375734906950530825288703842201230783411953195814430 true .nil .nil)) .nil)) (.node 32599540091487161151581148060059186092933156889534265580363254393914429056731560452223405598 true .nil .nil)) (.node 1489644978299390615556979273942539 true (.node 550296894980 true (.node 1299343104547147318766445695483403 false (.node 513 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1547917884499293936492585483007161932766745964400547027866593162712234565142320430087609158415280343880279047343809446866263281234581673156044936597318909215687271913457851199245309985253474646642189845611360934453855597098328791286632171966032 true .nil (.node 1045877639552710996610571725314503910309149104820906860066957762765512790057152379878173369060568107014765196619007270147756830444384635403871574529848783086382753786592862396520907639357 true .nil (.node 1921900494943288736885585693186654563771130083482995022100547014619030025351074549135179335218803485414480136440900411890862690419428093887279989292320042267113187669509747172774699501612355378864778831576244829052014802688355670604737675284795785515896404 true .nil (.node 1144947104333610313761132258719374995072997139283745998461012137534226098378985763728076256633486632822511764919436077348704220399928733274553619708888103901437045595572711295292644008657470 false (.node 8392194 true .nil (.node 29649108993522669198365255156351518106443433651529469251856416981834547165400602 true .nil .nil)) .nil))))) (.node 1334071481818723910151 false (.node 19490763218417787572249689854807563 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6040714996374295486818389072653777659777318774464926577911136659178007 false (.node 8392194 true .nil (.node 29169441189245235115520521733820803620231077632776594218107166117586480023800096230940 true .nil (.node 17595945190404 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1045877639552710996610571725314503910309149104820906860066957762765512790057152379878173369060568107014765196619007270147756830444384635403871574529848783086382753786592862396520907639357 true .nil (.node 1921900494943288736885585693186654563771130083482995022100547014619030025351074549135179335218803485414480136440900411890862690419428093887279989292320042267113187669509747172774699501612355378864778831576244829052014802688355670604737675284795785515896404 true .nil .nil))) .nil))) (.node 14849 true .nil .nil)) .nil)) (.node 1946265855257825811004718441661965496102289429556363858987713045 false (.node 8392194 true .nil (.node 29169441189245235115520521733820803620231077632776594218107166117586480023800096230940 true .nil (.node 17595945190404 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1045877639552710996610571725314503910309149104820906860066957762765512790057152379878173369060568107014765196619007270147756830444384635403871574529848783086382753786592862396520907639357 true .nil (.node 1921900494943288736885585693186654563771130083482995022100547014619030025351074549135179335218803485414480136440900411890862690419428093887279989292320042267113187669509747172774699501612355378864778831576244829052014802688355670604737675284795785515896404 true .nil .nil))) .nil))) .nil)) (.node 19811273050837051279487504905 false (.node 1810065249570601745109242235935499577565104950120016249363 false (.node 8392194 true .nil (.node 29169441189245235115520521733820803620231077632776594218107166117586480023800096230940 true .nil (.node 17595945190404 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1547917884499293936492585483007161932766745964400547027866593162712234565142320430087609158415280343880279047343809446866263281234581673156044936597318909215687271913457851199245309985253474646642189845611360934453855597098328791286632171966032 true .nil .nil)) .nil))) (.node 253441 true (.node 550296894980 true (.node 1686643780002345701769720699192618844705406362042518092845175800342 false (.node 8392194 true .nil (.node 29169441189245235115520521733820803620231077632776594218107166117586480023800096230940 true .nil (.node 17595945190404 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1547917884499293936492585483007161932766745964400547027866593162712234565142320430087609158415280343880279047343809446866263281234581673156044936597318909215687271913457851199245309985253474646642189845611360934453855597098328791286632171966032 true .nil .nil)) .nil))) .nil) (.node 272897 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) .nil)) .nil)) .nil) (.node 1609039956571157238599833346835333037687310 false (.node 8392194 true .nil (.node 39410425724248501922908059329633651913990124198296043744290640764632814327431058355213225752382500007547668222681638 true (.node 550296894980 true (.node 1768574188288664531375548476836354815556354237531872612553308513819954712 true .nil .nil) (.node 5137809917157661354877958963676785064548754855098133069663654542159893032957467921139808573207739263818532081574189076979416115401740534178361007940697112961450085049788998824109040189 true (.node 513 false (.node 8392194 true .nil (.node 117330016491297973319547545438979128965714970986891723148733191428934432737175898606346654175533121568785821146991102684391133257785284487567902977569458336256546807527667001952841833180213970052222373285888302092590891361244067775107795593419074744356436 true .nil .nil)) (.node 8375964663768264713150353716705729917042978486452036984112361161958608696667575671325555732107751937601039275791485085082853414128399902998337013194905679182888713274880202107111502150027172207964650022134508814883106923088704687648783982399057 true .nil .nil)) (.node 254465 true (.node 545263107 true .nil .nil) .nil))) .nil)) .nil)) .nil)) .nil)
def atlas37Trie_5 : WordTrie := (.node 4620131368315126790 false (.node 269806192238816020704348195689644214075928267531050259194758825690646 false (.node 4356773754115546646859069270705972356716601229215743675832914387710616038414705320871572173306160517432175343866950524279101996949952490595067658774613528109461861841464 true (.node 1768574188288664531375548476836354815556354237531872612553308513819954712 true .nil .nil) (.node 186881 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1299343104547147318766445695483403 false (.node 513 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1547917884499293936492585483007161932766745964400547027866593162712234565142320430087609158415280343880279047343809446866263281234581673156044936597318909215687271913457851199245309985253474646642189845611360934453855597098328791286632171966032 true .nil (.node 1045877639552710996610571725314503910309149104820906860066957762765512790057152379878173369060568107014765196619007270147756830444384635403871574529848783086382753786592862396520907639357 true .nil (.node 1921900494943288736885585693186654563771130083482995022100547014619030025351074549135179335218803485414480136440900411890862690419428093887279989292320042267113187669509747172774699501612355378864778831576244829052014802688355670604737675284795785515896404 true .nil (.node 1144947104333610313761132258719374995072997139283745998461012137534226098378985763728076256633486632822511764919436077348704220399928733274553619708888103901437045595572711295292644008657470 false (.node 8392194 true .nil (.node 29649108993522669198365255156351518106443433651529469251856416981834547165400602 true .nil .nil)) .nil))))) (.node 1334071481818723910151 false (.node 19490763218417787572249689854885387 true (.node 545263107 true .nil (.node 2040807665442829957600083644684137132040954240886493789801900180246039 true .nil .nil)) (.node 19811273050837051279487582729 false (.node 1810065249570601745109242235935499577565104950120016249363 false (.node 8392194 true .nil (.node 29169441189245235115520521733820803620231077632776594218107166117586480023800096230940 true .nil (.node 31089344111961948521270608781603525640794522170191133648832757742140400502651949682204 true .nil .nil))) (.node 354817 true (.node 550296894980 true .nil (.node 396801 true .nil .nil)) .nil)) .nil)) .nil)) .nil) .nil)) .nil) .nil)) (.node 235481069457623682119094333789546924330522070674960 true (.node 550296894980 true (.node 1025 false (.node 1395159241454973410649630551401813190023694 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274010123 true (.node 550296894980 true (.node 1299343104547147318766445695483403 false (.node 513 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1547917884499293936492585483007161932766745964400547027866593162712234565142320430087609158415280343880279047343809446866263281234581673156044936597318909215687271913457851199245309985253474646642189845611360934453855597098328791286632171966032 true .nil .nil)) (.node 1651500502612176554490216562324873395113957341712 false (.node 1810065249570601745109242235935499577565104950120016249363 false (.node 8392194 true .nil (.node 29169441189245235115520521733820803620231077632776594218107166117586480023800096230940 true .nil (.node 31089344111961948521270608781603525640794522170191133648832757742140400502651949682204 true .nil .nil))) (.node 384513 true (.node 550296894980 true .nil (.node 430593 true .nil .nil)) .nil)) .nil)) .nil) (.node 1609039956571157238599833346835333037687310 false (.node 8392194 true .nil (.node 39410425724248501922908059329633651913990124198296043744290640764632814327431058355213225752382500007547668222787110 true (.node 550296894980 true (.node 1768574188288664531375548476836354815556354237531872612553308513819954712 true .nil .nil) (.node 385537 true .nil .nil)) .nil)) (.node 265729 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) (.node 449947168545725188550137165740062179941323644789714279884412681412604041045585427548255174530256040786315811 true .nil (.node 530026341252881982123327852420659545132091223237113009312143911359913334960248651170274142300753679981181845085320396327 true .nil (.node 707877803279265842650827413120654928807288777727026084214166545222259094790941392078270935321850813339576568499706772343351312125232497168314688722807816755 false (.node 24707477752562340208734332567699570589018501501254512462951944725 true .nil (.node 74767000081913007810385388257443798996666707763196215055912668734480595270881423490356068414208597116939965318955384731796199163635023857834405211762731423635752452081750605575737053428259566214721 true .nil .nil)) (.node 965327385295748029003322104068853577969307066492975962384922320441237368432836659454607123280013459944068574944992201341019047616767454321212338168905458341717709443925417572960472668733 true (.node 513 false (.node 541081091 true (.node 1608508853879514326296648189840720634107511538145553117014548 true (.node 550296894980 true .nil .nil) .nil) (.node 327937133662724 true .nil .nil)) (.node 1589976168487177693395743360999035569704462 true .nil .nil)) .nil))))) .nil) .nil) .nil)) .nil)
def atlas37Trie_6 : WordTrie := (.node 5326648808639166853106549654679978508 false (.node 19033948455486120676025087749642 false (.node 513 false (.node 449947168545725188550137165740062179941323644789714279884412681412604041045585427548255174530256040786315811 true .nil (.node 530026341252881982123327852420659545132091223237113009312143911359913334960248651170274142300753679981181845085320396327 true .nil (.node 707877803279265842650827413120654928807288777727026084214166545222259094790941392078270935321850813339576568499706772343351312125232497168314688722807816755 false (.node 24707477752562340208734332567699570589018501501254512462951943701 true (.node 545263107 true .nil .nil) (.node 25113772174237498138674972789013837954629975457300850942483 false (.node 871098029528581 true (.node 550296894980 true .nil .nil) (.node 3570588505597262929804634932330071865499695249696184141180662332083399166054865744300699928722522550086681119130774299558692551266807884334 true (.node 545263107 true .nil (.node 4069330033862400124627647454414923841746625388081168090456527171155787315232687161666925198101564457097698868381024093270097346515669527451854306656914995 true .nil .nil)) .nil)) .nil)) (.node 965327385295748029003322104068853577969307066492975962384922320441237368432836659454607123280013459944068574944992201341019047616767454321212338168905458341717709443925417572960472667709 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809620524050754686097499558031585308544362760281713171 true (.node 513 false (.node 541081091 true (.node 2543123639915235041484080633555837768364207266680195755602391780132109524706716257549958755913248 true .nil .nil) (.node 407136603994324959089058927386285653761502744323542985655350172309889798926075707526996668976671 true .nil .nil)) (.node 1342248783333730822 true .nil .nil)) (.node 304846316849668 true .nil .nil)) .nil) (.node 304846316848644 true .nil .nil)) (.node 1516319435584237759967559205054317068 false (.node 8392194 true .nil (.node 57598401724028027851751398080190568645289002418786665166717178995638638289907072353789837631952613826910348916844935555396121439943913874619012560712640227742584374 true .nil .nil)) .nil)) .nil)))) (.node 1342248783333524998 true (.node 550296894980 true (.node 1570809427656676325885007488676671940502933552417399636499 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659712199543384888848774985168181187569232870213141728222132420187598795929101337958446468984342334132187744806 true .nil (.node 17595945190404 false (.node 441643478655798494093663288247348008838257425543362003979858734134000242555205227469081236108046993377826 true .nil (.node 525015790478329437521280513421017923648028890223337264011400598884044783008125192039103086329190966370293095048691238 true .nil (.node 1555041987314895505242139741796173309589532036638039089770964968478241611526197055795262041477670478245394412638726008915049700100223389450889157368520096803665190639500128733910549384090707384090366529063727294524714611676873187433116279508560 true .nil .nil))) .nil))) (.node 413764446771064613847158975364486048293262588136045604560881244133243932713521229048369933540391569953 true .nil (.node 476582988827933007815792087856064867904861185266005244338942940023611925068575774650666811035526902054859927731749 true .nil (.node 636684121580461920705221766740598850865176499351628163727182261615189608957239058762755061439620633327924262415392971971032510986657311926920128496177 false (.node 8392194 true .nil (.node 16122381315 false (.node 449947168545725188550137165740062179941323644789714279884412681412604041045585427548255174530256040786315811 true .nil (.node 530026341252881982123327852420659545132091223237113009312143911359913334960248651170274142300753679981181845085320396327 true .nil .nil)) .nil)) (.node 867876928343285708360598936774449263585947180939333675847755309137367728584619120338387260826079080534587349300993231305315899121600465100668796982973060689354916878033059640483387 true (.node 550296894980 true .nil (.node 1589976168487177693395743360999035569704462 true .nil .nil)) .nil))))) .nil) (.node 1834638344770982639985193178320778634586290508132030107155 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) (.node 2694778518507035441550548335667243105892760749605861722254149586578811872529142136588374970940670729905699 true (.node 550296894980 true .nil (.node 431617 true .nil .nil)) .nil)) (.node 250369 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427656676325885007488676671940502933552417399636499 false (.node 563500254498309 true .nil (.node 413764446771064613847158975364486048293262588136045604560881244133243932713521229048369933540391569953 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) (.node 19811273050837051279506145801 false (.node 537395715 false (.node 8392194 true .nil (.node 16122381315 false (.node 486663350068550958955587693092289779457710035129218960236348692684161649973313984538313014495454692542958115 true .nil (.node 580522547001405063442268750787535013134421790951474712216210279509381069259447065392057102358235149199043857112365022759 true .nil .nil)) (.node 17595945190404 false (.node 441643478655798494093663288247348008838257425543362003979858734134000242555205227469081236108046993377826 true .nil (.node 525015790478329437521280513421017923648028890223337264011400598884044783008125192039103086329190966370293095048691238 true .nil .nil)) .nil))) (.node 413764446771064613847158975364486048293262588136045604560881244133243932713521229048369933540391569953 true .nil .nil)) .nil)) .nil)
def atlas37Trie_7 : WordTrie := (.node 4620131368315126790 false (.node 229961981892210627070651493103630804848350855695 false (.node 476582988827933007815792087856064867904861185266005244338942940023611925068575774650666811035526902054859927731749 true .nil (.node 867876928343285708360598936774449263585947180939333675847755309137367728584619120338387260826079080534587349300993231305315899121600465100668796982973060689354916878033059640483387 true (.node 550296894980 true (.node 1570809427616713209274070497892552177007893123027073237523 false (.node 537395715 false (.node 8392194 true .nil (.node 33630076022357632217556158324849092046473060312834735763636555336404270831928661886849823037599502044706 true .nil (.node 35843573390801193325881223919386657505249901316475530604363659076094774742813301403562080624682022735394 true .nil .nil))) (.node 328538573384890470407059011925140713036183746445433250510449684671409178784386071664791069 true .nil .nil)) .nil) (.node 1589976168487177693395743360999035569704462 true .nil .nil)) .nil)) (.node 310336191406072840959087340968113798146949496382193790798737940 true (.node 550296894980 true (.node 1608508853920436557706247668403659271926432937841228022214164 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1395159241454973410649630551401813190023694 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274073611 true (.node 550296894980 true .nil (.node 1687200681501557772622058851491206175326002482704 true .nil (.node 355841 true .nil .nil))) .nil)) (.node 449947168545725188550137165740062179941323644789714279884412681412604041045585427548255174530256040786315811 true .nil (.node 530026341252881982123327852420659545132091223237113009312143911359913334960248651170274142300753679981181845085320396327 true .nil (.node 707877803279265842650827413120654928807288777727026084214166545222259094790941392078270935321850813339576568499706772343351312125232497168314688722807816755 false (.node 24707477752562340208734332567699570589018501501254512462951944725 true .nil (.node 74767000081913007810385388257443798996666707763196215055912668734480595270881423490356068414208597116939965318955384731796199163635023857834405211762731423635752452081750605575737053428259566260801 true .nil .nil)) (.node 965327385295748029003322104068853577969307066492975962384922320441237368432836659454607123280013459944068574944992201341019047616767454321212338168905458341717709443925417572960472668733 true (.node 550296894980 true (.node 1608508853879514326296648189840720634107511538145553117014548 true .nil .nil) (.node 1589976168487177693395743360999035569704462 true .nil .nil)) .nil))))) .nil) (.node 449947168545725188550137165740062179941323644789714279884412681412604041045585427548255174530256040786315811 true .nil (.node 530026341252881982123327852420659545132091223237113009312143911359913334960248651170274142300753679981181845085320396327 true .nil (.node 707877803279265842650827413120654928807288777727026084214166545222259094790941392078270935321850813339576568499706772343351312125232497168314688722807816755 false (.node 24707477752562340208734332567699570589018501501254512462951943701 true .nil (.node 25113772174237498138674972789013837954629975457300850942483 false (.node 871098029528581 true .nil (.node 3570588505597262929804634932330071865499695249696184141180662332083399166054865744300699928722522550086681119130774299558692551266807978542 true .nil .nil)) .nil)) (.node 965327385295748029003322104068853577969307066492975962384922320441237368432836659454607123280013459944068574944992201341019047616767454321212338168905458341717709443925417572960472667709 true (.node 513 false (.node 541081091 true (.node 1608508853879514326296648189840720634107511538145553117014548 true .nil .nil) (.node 304846316848644 true .nil .nil)) (.node 1589976168487177693395743360999035569704462 true .nil .nil)) .nil))))) (.node 1342248783333584390 true (.node 550296894980 true (.node 1570809427656676325885007488676671940502933552417399636499 false (.node 563500254498309 true .nil (.node 413764446771064613847158975364486048293262588136045604560881244133243932713521229048369933540391569953 true .nil .nil)) .nil) (.node 1834638344770982639985193178320778634586290508132030223891 true .nil (.node 313857 true (.node 545263107 true .nil .nil) .nil))) .nil)) .nil) (.node 1834638344770982639985193178320778634586290508132030080531 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 8621596522519255684115690997799023524234166098531406174563697036382777276260089648851663205389667232615222526965286 true .nil (.node 14849 true .nil .nil)) .nil)) (.node 15959519976522343944759483209559335966057686917649196347793580535839660870859840121891007029114892014540870014474040383312880838489798813368070908571887220330007073601533128305060320858817379496960452627963551066863763746971493699018912444454108915652582952814903698498175390581136158235904290326578902414186728892831864788707275374 true .nil .nil)) .nil)) (.node 579547940314899517690043569551567668737480699532157584245779761952637345646863135113888071288034165575974443976082065178647288082033196 true (.node 550296894980 true (.node 1330527339056278854416840392174993932 false (.node 1045877639552710996610571725314503910309149104820906860066957762765512790057152379878173369060568107014765196619007270147756830444384635403871574529848783086382753786592862396520907639357 true .nil (.node 1200564054873719768362393019318927354833663048321593244082254263127088665333843376186931288875714879498498096412162604241994876610075671422098336339867052436553251522423251319172779484021958643264 true .nil .nil)) .nil) .nil) .nil))) .nil)
def atlas37Trie_8 : WordTrie := (.node 4302832643 false (.node 1074791427 false (.node 1267616652500265706066888140795094161467670396251946981347327141635306086716604120018192397782697192689451052331938204605144043816134415247795185746898059684382652712227986039868858095626858834779469025904897200546699647960964215368269 true (.node 513 false (.node 8392194 true .nil (.node 29649108993520984201698558241364351418000494736215237728952501254059295409966618 true .nil .nil)) (.node 2040807665442829957600083644684137132040954240886493789801900180246039 true .nil .nil)) (.node 432042355688584938414719197325724001501524950325717218585293343329760815895175481956577890234911 false (.node 2750513539683722348366006920088182591455572299022664646255940691158989868830465556594373686179826176771561655853268898714338228941387065190923170824166665779115721271 false (.node 24707477752562340208734332567699570589018501501254512462952995349 true (.node 545263107 true .nil (.node 3512455319412637679746183548104983145176320140593638665318138432096108475519213269260969874604647387204687999230298851174407736875 true .nil .nil)) (.node 66406435978472629076195044690539325490756102044539521190857613473408692609402902750468368107939799521371978088219389472040449075189731554230915198140454758464916375496648874396749372 true .nil .nil)) (.node 2002780926696733576308793880090075446404797810704152221846883527190 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6964470255878166710918361039510980336881436251970520647041514172100434570024654261456413 true .nil (.node 14849 true (.node 1608508853920436557706247668403659271926432937841228022214164 true .nil .nil) .nil)) .nil)) (.node 2277248927991672090103548665056568407733968600463353766683186462707563981795495451 true .nil .nil)) .nil)) (.node 304171646412176137430121136597546171455890319213072 false (.node 24128396242736660360092121648144111903338380372318859827102228 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 3777652262122995980424007479357760173081932133394837994391000462043057001805897853564829417639214487432839990862366515973836976568660814787881972228878959889320587976248 true .nil (.node 1736839423314110709543950166541051551730371122529443570864457906068915374949034083306082589223617128441415336206404786222441484207831494501090492712336608300676393220746317147016689437529821801387619324819090568788371406720855627 true .nil .nil)) .nil) (.node 1736839423314110709543950166541051551730371122529443570864457906068915374949034083306082589223617128441415336206404786222441484207831494501090492712336608300676393220746317147016689437529821801387619324819090568788371406720855627 true .nil (.node 2124562325385731669555069459950993417648088898010441606163988146902592634441863121529664760230051723777985644362453123629000897656818785507235447865749282274268977828642991569667680802020410177543218436018089006080147526211004322499262430799 true .nil .nil))) (.node 1403099105882649094 true (.node 550296894980 true .nil (.node 418305 true .nil .nil)) .nil)) (.node 25113772174237498138674972789013837954629975457300887372307 false (.node 537395715 false (.node 8392194 true .nil (.node 101767567022540609097996591495967145172674722768885219317528898303606408500325562140364590463362955502440924040429897295467602493740394255443094449661278605483394194316610438358490483414035265523098731313919187968967236875946047023345230 true .nil .nil)) (.node 1611006874048095791611690366914159635513110387154962702004282802169753395592143612164305342105062123454171518873857751594270801310867914977424952933619807249076801610655702069791821063860927482847085704000753075439975263817 true .nil (.node 1920362527303815272122446992729086600210795916412729476706645197187609032117913267495700128309779467651946016601418225895884619549295277977738331871328454133711426489869871160385723002797685874653518769226243710506931042918856994602573 true .nil (.node 3875765812730990552046696000131143798350340538115234229872800593745757395229449714075512312721019247602414156998417389511513027651826312848091894509149056053192023560451725427258061432453426176591088616061113810990740143237402699408661014382807388086887247951435055781238549062116840839116262703447593923173 true .nil .nil)))) .nil)) (.node 746587020777201581102189029606399048393167101872070724880299814527977656131944346110288554815479415590600441985569747955240 true (.node 550296894980 true (.node 2584774072002557706345480461950031264730356620286213979607363563540761801031045743220647748695892292341659293439819006504 true .nil .nil) .nil) (.node 2998993679266619267243685192045581414751259624425267335830261258217728288119215428296570822880323338375257574245489192374433003859891827630229533167946301222068641696802712955606491257735261213282702011066214477757768376597179946722385996771725336918494193137215322334908128062848325488223 true .nil .nil))))) (.node 172527936644684428523015 true (.node 550296894980 true (.node 1854484448033699749651415607640305178389943502833252044637042888468324891172378 true (.node 550296894980 true (.node 2350838323618980455495248259944791090196404723680758237118055328988698602281935899997565126708588922496093732 true .nil .nil) (.node 1687200681501557772622058851491206175326002482704 true .nil (.node 220673 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2350838323618980455495248259944791090196404723680758237118055328988698602281935899997565126708588922496093732 true .nil .nil) .nil)) .nil) .nil))) .nil) (.node 1342248783333488134 true (.node 550296894980 true .nil (.node 1834638344770982639985193178320778634586290508132030064147 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2710332057183784302413939807204171592387111716337818714669945746782648297742287453336940786270163581322164823115307144122994218 true .nil .nil) .nil)) .nil) (.node 205313 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) .nil)) .nil)
def atlas37Trie_9 : WordTrie := (.node 4302832643 false (.node 160679162148868 false (.node 175552138497540 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1854484448033699749651415607640305178389943502833252044637042888468324891242010 true (.node 550296894980 true (.node 2350838323618980455495248259944791090196404723680758237118055328988698602281935899997565126708588922496093732 true .nil .nil) (.node 1687200681501557772622058851491206175326002482704 true .nil (.node 288257 true (.node 545263107 true .nil .nil) .nil))) .nil) .nil)) .nil) (.node 168296962 false (.node 563500254498309 true .nil (.node 259143467699523876002193186053576201719435202164083217 true (.node 550296894980 true (.node 1362459995208484827553808017416298067469 false (.node 1340741541123886589686673032357851372746925944068706485002447786641979295053037539692061 true .nil (.node 1406129046376499211109358089 true (.node 550296894980 true .nil (.node 1516319435584237759967559205054317068 false (.node 8392194 true .nil (.node 32072139775252712653840799994071117958128002439242366981444511791227048899729163808084082049420832 true .nil (.node 34183095351045108464883079550503218983002134924845574946274598208549826809878198651537165161336352 true .nil .nil))) (.node 236033 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) .nil) (.node 1782644878915656026698428833097375166722430166080949778 true .nil .nil)) .nil)) .nil)) (.node 258098954309815511312954794622802878934415374 false (.node 221960189443 true (.node 550296894980 true (.node 3868315175279381340675775898411345104472009261839829836651626251913562199291366322389758595999561792449896456022364543693338915637611648470530790645695959708586301402700345 true (.node 545263107 true .nil (.node 2277248927991672090103548665056568407733968600463353766683186462707563981795495451 true .nil .nil)) .nil) (.node 1403099105882568198 true (.node 550296894980 true .nil (.node 3105871319617186036216966219461230923387367786558549311160927678592979179987821964353068507892005207543409664847655463 true .nil (.node 318977 true (.node 545263107 true .nil .nil) .nil))) (.node 258561 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 217580034 false (.node 563500254498309 true .nil (.node 570452073289003287725691067433632460802992649656992894933825098360598619738281723850151823807979107941196751433253 true (.node 550296894980 true (.node 1768574188317589416172422239510987234442978079569873325561950555471557144 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809661446282164285576062496669404229944058435186912787 true (.node 550296894980 true .nil .nil) (.node 1017929498621591173182161643449249702268079611040284357063358867497690997741975027330589490789489257595817196061998784943634677315098573616198262046161972618435924064807899153567291 true .nil .nil)) .nil) (.node 1017929498621591173182161643449249702268079611040284357063358867497690997741975027330589490789489257595817196061998784943634677315098573616198262046161972618435924064807899153567291 true .nil .nil)) (.node 1834638344770982639985193178320778634586290508132030230035 true .nil .nil)) .nil) (.node 2994563524778567517511904456834867131195926809748287107100966976360297649488373965389603021919136482242308503244326 true .nil .nil)) .nil)) .nil)) (.node 707877803279265842650827413120654928807288777727026084214166545222259094790941392078270935321850813339576568499706772343351312125232497168314688722807816755 false (.node 24707477752562340208734332567699570589018501501254512462951944725 true (.node 545263107 true .nil .nil) (.node 24525168138903806776049778114271326127568335407520362002 false (.node 284298097155 true (.node 545263107 true .nil .nil) (.node 271873 false (.node 893089334713861 true .nil (.node 3570588505597262929804634932330071865499695249696184141180662332083399166054865744300699928722522550086681119130774299558692551266807887406 true .nil .nil)) .nil)) .nil)) .nil))) .nil)
def atlas37Trie_10 : WordTrie := (.node 4302832643 false (.node 3307162052602364374050243596180440941868701038762101386032154739632814817847691517480127849764913571972349956632401679388869591310511394000929185789945941849027230683119434551364500528666153668430222846519374316722049944762956623526006166299034950715975707177789447577869023088108263844864104423597886024672578946925513662269665416696672591930375059060 false (.node 545263107 true .nil (.node 4069330033862400124627647454414923841746625388081168090456527171155787315232687161666925198101564457097698868381024093270097346515669527451854306656914995 true .nil .nil)) (.node 965327385295748029003322104068853577969307066492975962384922320441237368432836659454607123280013459944068574944992201341019047616767454321212338168905458341717709443925417572960472668733 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809620524050754686097499558031585308544362760281713171 true (.node 550296894980 true .nil .nil) (.node 327937133662724 true .nil .nil)) .nil) (.node 327937133662724 true .nil .nil)) .nil) (.node 605287116693266352009923261428705797885937432590731163883513699610309591174794188088803713359369474275362 false (.node 341289353731 true .nil (.node 376019008222748058062343 true .nil .nil)) (.node 304846316849668 true .nil .nil)))) (.node 5121 false (.node 8705 false (.node 577024252557921798 true .nil (.node 17324546 true (.node 550296894980 true .nil (.node 31233 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 17921 false (.node 577024252557921798 true .nil (.node 24673794 true (.node 550296894980 true .nil (.node 40449 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 25089 false (.node 577024252557921798 true .nil (.node 34120194 true (.node 550296894980 true .nil (.node 47617 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 34305 false (.node 577024252557921798 true .nil (.node 43564546 true (.node 550296894980 true .nil (.node 55809 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 43521 false (.node 577024252557921798 true .nil (.node 50912770 true (.node 550296894980 true .nil (.node 65025 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 50689 false (.node 577024252557921798 true .nil (.node 59310594 true (.node 550296894980 true .nil (.node 75265 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 58881 false (.node 577024252557921798 true .nil (.node 68758018 true (.node 550296894980 true .nil (.node 85505 true .nil .nil)) .nil)) .nil))))))) .nil))
def atlas37Trie_11 : WordTrie := (.node 5121 false (.node 64811342736392709 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) (.node 68097 false (.node 577024252557921798 true .nil (.node 79254018 true (.node 550296894980 true .nil (.node 95745 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 78337 false (.node 577024252557921798 true .nil (.node 89750018 true (.node 550296894980 true .nil (.node 105985 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 88577 false (.node 577024252557921798 true .nil (.node 100246018 true (.node 550296894980 true .nil (.node 116225 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 98817 false (.node 577024252557921798 true .nil (.node 110742018 true (.node 550296894980 true .nil (.node 125441 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 109057 false (.node 577024252557921798 true .nil (.node 121236994 true (.node 550296894980 true .nil (.node 133633 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 119297 false (.node 577024252557921798 true .nil (.node 130682370 true (.node 550296894980 true .nil (.node 140801 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) .nil))))))) (.node 19033948455486120676025087743498 true (.node 550296894980 true (.node 1428642851947414854468935600000896949572770319 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979273988619 true (.node 550296894980 true (.node 1299343104547147318766445695483403 false (.node 513 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1547917884499293936492585483007161932766745964400547027866593162712234565142320430087609158415280343880279047343809446866263281234581673156044936597318909215687271913457851199245309985253474646642189845611360934453855597098328791286632171966032 true .nil .nil)) (.node 1651500502612176554490216562324873395113957299728 false (.node 1810065249570601745109242235935499577565104950120016249363 false (.node 8392194 true .nil (.node 29169441189245235115520521733820803620231077632776594218107166117586480023800096230940 true .nil (.node 17595945190404 false (.node 302379535256656687233828155360800618829136655649822086182713292128824331800 true .nil (.node 1547917884499293936492585483007161932766745964400547027866593162712234565142320430087609158415280343880279047343809446866263281234581673156044936597318909215687271913457851199245309985253474646642189845611360934453855597098328791286632171966032 true .nil .nil)) .nil))) (.node 335361 true (.node 550296894980 true .nil .nil) .nil)) .nil)) .nil) .nil) .nil)) .nil) .nil) .nil))
def atlas37Trie_12 : WordTrie := (.node 19033948455486120676025087743498 false (.node 1019520434723118649777773446504960216815513559093928118622621930873585341358857663888980510 false (.node 1069044659360228861309341465653796884726506730656404101573619099154140300756103123435338711506464 false (.node 972290453646773004319923774256667999131919299230999516513925165440878323377377381916 true .nil (.node 375297 true .nil .nil)) (.node 1609039956571157238599833346835333037687310 false (.node 8392194 true .nil (.node 39410425724248501922908059329633651913990124198296043744290640764632814327431058355213225752382500007547668222745126 true (.node 550296894980 true (.node 1768574188288664531375548476836354815556354237531872612553308513819954712 true .nil .nil) (.node 5137809917157661354877958963676785064548754855098133069663654542159893032957467921139808573207739263818532081574189076979416115401740534178361007940697112961450085049788998824109175357 true .nil (.node 336385 true (.node 545263107 true .nil .nil) .nil))) .nil)) (.node 245249 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2350838323618980455495248259944791090196404723680758237118055328988698602281935899997565126708588922496093732 true .nil .nil) .nil)) .nil) .nil))) (.node 1342248783333507590 true (.node 550296894980 true (.node 1570809427656676325885007488676671940502933552417399636499 false (.node 537395715 false (.node 8392194 true .nil (.node 16122381315 false (.node 486663350068550958955587693092289779457710035129218960236348692684161649973313984538313014495454692542958115 true .nil (.node 580522547001405063442268750787535013134421790951474712216210279509381069259447065392057102358235149199043857112365022759 true .nil .nil)) (.node 17595945190404 false (.node 441643478655798494093663288247348008838257425543362003979858734134000242555205227469081236108046993377826 true .nil (.node 525015790478329437521280513421017923648028890223337264011400598884044783008125192039103086329190966370293095048691238 true .nil (.node 1555041987314895505242139741796173309589532036638039089770964968478241611526197055795262041477670478245394412638726008915049700100223389450889157368520096803665190639500128733910549384090707384090366529063727294524714611676873187433116279508560 true .nil .nil))) .nil))) (.node 413764446771064613847158975364486048293262588136045604560881244133243932713521229048369933540391569953 true .nil (.node 476582988827933007815792087856064867904861185266005244338942940023611925068575774650666811035526902054859927731749 true .nil (.node 667611689470354438965398619281790180644803312984132853408393867155409059401945903281214651304111645212461511386483100977497386240345177511082200657964305971 true .nil (.node 867876928343285708360598936774449263585947180939333675847755309137367728584619120338387260826079080534587349300993231305315899121600465100668796982973060689354916878033059640483387 true (.node 513 false (.node 541081091 true (.node 1570809427616713209274070497892552177007893123027073237523 false (.node 563500254498309 true .nil (.node 328538573384890470407059011925140713036183746445433250510449684671409178784386071664791069 true .nil .nil)) .nil) (.node 7968020392151511674263260700008823368717420516035598200868440285898303065027958694322957434070093371367288818528632177559716119726977353108512611926492746039515799223621710666862427317779028981453809698849584823179298809336107122183323786386740525005725795665017784329051673174919497609957784707562591366540951397436547518288629222730358206675882166637081749812049670302050015761402226651289670163208088659605552941661098610317 true .nil .nil)) (.node 1516319435584237759967559205054317068 false (.node 8392194 true .nil (.node 32072139775252712653840799994071117958128002439242366981444511791227048899729163808084082049420832 true .nil (.node 34183095351045108464883079550503218983002134924845574946274598208549826809878198651537165161336352 true .nil .nil))) .nil)) .nil))))) .nil) (.node 1834638344770982639985193178320778634586290508132030086675 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 8222195169944053348651591298865340732797781084567457365573594128020074154148187303671384274984733145547260452 false (.node 1926915863930405120439424104638840461091684649007131612495744533 true .nil (.node 423425 true .nil .nil)) (.node 14849 true .nil .nil)) .nil)) (.node 2694778518507035441550548335667243105892760749605861722254149586578811872529142136588374970940670729856547 true (.node 550296894980 true (.node 1768574188288664531375548476836354815556354237531872612553308513819954712 true .nil .nil) (.node 4100010519535659296456349018822486789279520963055785558105625596748180651100773929342494471634838922701109667082223529996058380240203499417369214803521834548 true .nil (.node 376321 true .nil .nil))) .nil)) (.node 228865 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427656676325885007488676671940502933552417399636499 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659712199543384888848774985168181187569232870213141728222132420187598795929101337958446468984342334132187744806 true .nil (.node 39410425724288865499046893893787587761872316042038105409396422170096112314373169601327773651333224825825170157128230 true .nil .nil))) (.node 413764446771064613847158975364486048293262588136045604560881244133243932713521229048369933540391569953 true .nil (.node 476582988827933007815792087856064867904861185266005244338942940023611925068575774650666811035526902054859927731749 true .nil (.node 667611689470354438965398619281790180644803312984132853408393867155409059401945903281214651304111645212461511386483100977497386240345177511082200657964305971 true .nil .nil)))) .nil) .nil)) .nil) .nil))) (.node 189953 true .nil .nil))) .nil)
def atlas37Trie_13 : WordTrie := (.node 16122381315 false (.node 180908653695136619331726082569 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851947414854468935600000896949572770319 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274063371 true (.node 550296894980 true (.node 2350838323618980455495248259944791090196404723680758237118055328988698602281935899997565126708588922496093732 true .nil .nil) (.node 1687200681501557772622058851491206175326002482704 true .nil (.node 338433 true (.node 545263107 true .nil .nil) .nil))) .nil)) .nil) .nil)) (.node 277131641973113968220664716007833755219490546980223505 true (.node 550296894980 true (.node 2295740550551003490442797730894623406191328103939176139167295242790828029064644710067138686096114293895715 false (.node 11413298755335574741488662779962270467623125029562188816113094004944105756826771672369712756695952273726555636064605350931302817459406730750748993312052745946451861181221602895817944354870571608302637677289751486850904106877725016742835938642990212710081860350956498568578868215655450989497093321434577725439311498311775402813837256913230908886643 true .nil (.node 2002780926696733576308793880090075446404797810704152221846883638806 true .nil .nil)) .nil) (.node 1403099105882603014 true (.node 550296894980 true .nil (.node 369153 true .nil .nil)) (.node 276993 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 1164816151322556115217068314618907133890396708449116125329945198202907430248495166732586093701363751199893226909501790337808667605443677767945203815617537556323969073123483025138841752686652973294138948285968150890895944 true .nil .nil))) (.node 17595945190404 false (.node 154075641566724 false (.node 577024252557921798 true .nil (.node 163220994 true (.node 550296894980 true .nil (.node 172545 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 316554027146531539355326623875789203374495989234427349633155406565421351448 false (.node 19490763218417787572249689855837707 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851947414854468935600000896949572770319 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274149387 true (.node 550296894980 true .nil (.node 433665 true .nil .nil)) .nil)) .nil) .nil)) .nil) (.node 20286743604057140510214500078090 true (.node 550296894980 true .nil (.node 235009 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 252506062648505588682805345593547798033399310 false (.node 577024252557921798 true .nil (.node 212559362 true (.node 550296894980 true .nil (.node 240129 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 2360518916884187448796202459169105264289708832471475551052031927187497666426784361216274155344421582464153256723813764352271776217488063476927644454540335371020684590228937842050276882228448542094898122363802070818072082813551665348583804020120684964152942389399723286612498408553369793260892746695346527344158311 true .nil (.node 907758449438829109966810347340004422062544359366199593337871208617181195787424124911694621151672481682954050857778740071872123165056600038305283006084294664052539958 false (.node 24707477752562340208734332567699570589018501501254512462952994325 true (.node 545263107 true .nil .nil) (.node 25716502706419198094003172135950170065541094868276108992544276 true (.node 550296894980 true .nil (.node 400897 true .nil .nil)) .nil)) (.node 656451802803698075488029009847218578659322070284662121330812441618631353764324864018798433789629640235257494975979664182824 true .nil .nil)))))) .nil))
def atlas37Trie_14 : WordTrie := (.node 17595945190404 false (.node 597039436619250478077473426171508052593091697676447548775115539336758369030871894227674087041695784351412619812 true (.node 550296894980 true .nil (.node 407041 true .nil .nil)) (.node 810425765655183298201156984463582981059531991604168679568910011798880109201056037627217364134180185549646533723318297154354951849486262797870 true (.node 550296894980 true .nil (.node 370177 true .nil .nil)) (.node 308148076106244 true (.node 550296894980 true .nil (.node 390657 true .nil .nil)) (.node 1109194885927219604189885689583142302339369224866678423297090243796500975494508387424718228235546569106838406920311646741048660965720316540095165049050795758132 true .nil .nil)))) (.node 154075641561604 false (.node 577024252557921798 true .nil (.node 155871746 true (.node 550296894980 true .nil (.node 166401 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 164535462040591877 false (.node 577024252557921798 true .nil (.node 166368770 true (.node 550296894980 true .nil (.node 175617 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 316554027146531539355326623875789203374495989234427349633155406565421351448 false (.node 19490763218417787572249689855823371 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851947414854468935600000896949572770319 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274105355 true (.node 550296894980 true .nil (.node 1687200681501557772622058851491206175326002482704 true .nil (.node 387585 true .nil .nil))) .nil)) .nil) .nil)) .nil) (.node 20286743604057140510214490624522 true (.node 550296894980 true .nil (.node 216577 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 252506062648505588682805345593547798033391118 false (.node 577024252557921798 true .nil (.node 199960066 true (.node 550296894980 true .nil (.node 221697 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 264293329213251083584465709693750148028841526799 false (.node 577024252557921798 true .nil (.node 215707138 true (.node 550296894980 true .nil (.node 241153 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 1434525906586966115568547791811489440412204485946223516508746329609162309539038873734041117988892326073560380033304740346240019036527984545722368289909107478411920501234774653554429782808033270917760305524548160173740097947490911080364545034380902994 false (.node 24707477752562340208734332567699570589018501501254512462953035285 true .nil (.node 25716502706419198094003172135950170065541094868276109038723604 true .nil .nil)) (.node 1164816151322556115217068314618907133890396708449116125329945198202907430248495166732586093701363751199893226909501790337808667605443677767945203815617537554697748054312564385613926053173249415198559304425783535704247880 true (.node 545263107 true .nil .nil) .nil))))))))
def atlas37Trie_15 : WordTrie := (.node 707877803279265842650827413120654928807288777727026084214166545222259094790941392078270935321850813339576568499706772343351312125232497168314688722807816755 false (.node 77130532856026115358066444943126954283028349358897651717836917874978091625931365495259641219893666475884912806944334193450172202680507034649176819070263177923851842083791959379498583257549090330162411185527365 true .nil (.node 25113772174237498138674972789013837954629975457300850924051 false (.node 3570588505597262929804634932330071865499695249696184141180662332083399166054865744300699928722522550086681119130774299558692551266807862830 true (.node 513 false (.node 8392194 true .nil (.node 57598401724028027851751398080190568645289002418786665166717178995638638289907072353789837631952613826910348916844935555396121439943913874619012560712640227742584374 true .nil .nil)) (.node 4069330033862400124627647454414923841746625388081168090456527171155787315232687161666925198101564457097698868381024093270097346515669527451854306656914995 true .nil .nil)) (.node 269825 true (.node 550296894980 true (.node 3124800113502977744848206590755542105089214276705726929284872593449352293482175408062053611989460910256565664311142901218030904263551555674532400 true (.node 550296894980 true .nil .nil) .nil) (.node 285185 true (.node 545263107 true .nil .nil) .nil)) .nil)) .nil)) (.node 827080582365211561435517967926149075078844382278931165230595399575514560770355325002443720280427736353694169900266460331478319094312409459676435505478687786456884428274232 true .nil (.node 965327385295748029003322104068853577969307066492975962384922320441237368432836659454607123280013459944068574944992201341019047616767454321212338168905458341717709443925417572960472651325 true (.node 550296894980 true (.node 1608508853879514326296648189840720634107511538145553117014548 true (.node 550296894980 true (.node 1428642851947414854468935600000896949572770319 false (.node 2487587031995941525317415399624411139133687169799046771436474114948958377986732990746982508095184217028855286478219319565092708786672397141599708713189949096822050359 true .nil (.node 1489644978299390615556979274195467 true .nil .nil)) .nil) (.node 1342248783333683718 true (.node 550296894980 true .nil (.node 435713 true .nil .nil)) .nil)) .nil) (.node 266753 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1608508853879514326296648189840720634107511538145553117014548 true .nil .nil) .nil)) .nil) .nil)) (.node 907758449438829109966810347340004422062544359366199593337871208617181195787424124911694621151672481682954050857778740071872123165056600038305283006084294664052539958 false (.node 24707477752562340208734332567699570589018501501254512462952960533 true (.node 545263107 true .nil .nil) (.node 25716502706419198094003172135950170065541094868276108967333396 true (.node 550296894980 true .nil (.node 358913 true .nil .nil)) .nil)) (.node 569381176585436323239777971431263020127383897472808407569041766487844819098350424029993140260406288462370 false (.node 577024252557921798 true .nil (.node 300737026 true (.node 550296894980 true .nil (.node 361985 true .nil .nil)) .nil)) (.node 619814007493904744458161419702994737035199930972908711816718028400957021362989248602935002479994341658232355 false (.node 577024252557921798 true .nil (.node 332239362 true (.node 550296894980 true .nil (.node 408065 true .nil .nil)) .nil)) (.node 810425765655183298201156984463582981059531991604168679568910011798880109201056037627217364134180185549646533723318297154354951849486262766126 true (.node 550296894980 true .nil (.node 328193 true (.node 545263107 true .nil .nil) .nil)) (.node 304846316807684 true (.node 545263107 true .nil .nil) (.node 308148076064260 true (.node 550296894980 true (.node 3124800113502977744848206590755542105089214276705726929284872593449352293482175408062053611989460910256565664311142901218030904263551555674532400 true .nil .nil) (.node 347649 true .nil .nil)) (.node 1109194885927219604189885689583142302339369224866678423297090243796500975494508387424718228235546569106838406920311646741048660965720316540095165049050795716148 true (.node 550296894980 true .nil (.node 413185 true .nil .nil)) (.node 4593954677500251791479721205150468139501901526245739624761315355937981740467763794089805919850731912461406172493754856697805025711056596449623897063363238331540955150617767001492472129404945844694105195132105049808015380558723107073591508002941190232601976737439469447471528188380607958569937577354698115880410290403463285355 true .nil .nil)))))))))))

def atlas37Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas37Trie_0
  | ⟨1, _⟩ => atlas37Trie_1
  | ⟨2, _⟩ => atlas37Trie_2
  | ⟨3, _⟩ => atlas37Trie_3
  | ⟨4, _⟩ => atlas37Trie_4
  | ⟨5, _⟩ => atlas37Trie_5
  | ⟨6, _⟩ => atlas37Trie_6
  | ⟨7, _⟩ => atlas37Trie_7
  | ⟨8, _⟩ => atlas37Trie_8
  | ⟨9, _⟩ => atlas37Trie_9
  | ⟨10, _⟩ => atlas37Trie_10
  | ⟨11, _⟩ => atlas37Trie_11
  | ⟨12, _⟩ => atlas37Trie_12
  | ⟨13, _⟩ => atlas37Trie_13
  | ⟨14, _⟩ => atlas37Trie_14
  | ⟨15, _⟩ => atlas37Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas37 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas37Trie c) ∧ w = decWord ns
def B_Atlas37 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas37Trie c) ∧ w = invWord (decWord ns)

theorem Atlas37_inv_iff (w : Word) : B_Atlas37 w ↔ W_Atlas37 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas37Trie_0_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_0 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_1_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_1 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_2_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_2 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_3_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_3 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_4_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_4 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_5_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_5 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_6_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_6 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_7_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_7 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_8_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_8 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_9_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_9 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_10_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_10 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_11_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_11 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_12_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_12 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_13_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_13 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_14_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_14 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas37Trie_15_ok : checkTrie33 m4_15 atlas37EntryNat atlas37Trie_15 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true

private theorem atlas37Trie_all_ok : ∀ c : Fin 16, checkTrie33 m4_15 atlas37EntryNat (atlas37Trie c) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas37Trie_0_ok
    | 1, _ => exact atlas37Trie_1_ok
    | 2, _ => exact atlas37Trie_2_ok
    | 3, _ => exact atlas37Trie_3_ok
    | 4, _ => exact atlas37Trie_4_ok
    | 5, _ => exact atlas37Trie_5_ok
    | 6, _ => exact atlas37Trie_6_ok
    | 7, _ => exact atlas37Trie_7_ok
    | 8, _ => exact atlas37Trie_8_ok
    | 9, _ => exact atlas37Trie_9_ok
    | 10, _ => exact atlas37Trie_10_ok
    | 11, _ => exact atlas37Trie_11_ok
    | 12, _ => exact atlas37Trie_12_ok
    | 13, _ => exact atlas37Trie_13_ok
    | 14, _ => exact atlas37Trie_14_ok
    | 15, _ => exact atlas37Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem h7_W_in_Atlas37 : ∀ i : Fin 7, W_Atlas37 (atlas37H7U i ++ atlas37H7V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.here _ _ _), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))), by rfl⟩
  | ⟨_ + 7, h⟩ => False.elim (by omega)

private theorem h7_B_in_Atlas37 : ∀ i j : Fin 7, Atlas37H7Edge i j → B_Atlas37 (atlas37H7U i ++ atlas37H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)), by rfl⟩
  · exact ⟨⟨10, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  · exact ⟨⟨1, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  · exact ⟨⟨10, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))), by rfl⟩
  · exact ⟨⟨6, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))), by rfl⟩
end

/-- `[机证]` 37TH ATLAS FAMILY CROWN JEWEL (`Asym_L14R4_zc4e1_zc13e11(2479)`, `94`c / `116` AST, `1,642` UNFILTERED WORDS):
    FIRST `e11`-CONTAINING DORMANT-`e11` SIDE-A SHARP ONSET: over EVERY `[OrderedFieldK K]`,
    `(W_Atlas37, B_Atlas37)` is `P_d`-sound and satisfies EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`
    with 100% constructive foundations! -/
theorem theorem_Atlas37_AsymL14R4Zc4E1Zc13E11_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymL14R4Zc4E1Zc13E11.isClosed 0 = true ∧
    utAsymL14R4Zc4E1Zc13E11.astSize = 116 ∧
    (∀ w, B_Atlas37 w ↔ W_Atlas37 (invWord w)) ∧
    (∀ w, W_Atlas37 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas37 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas37 B_Atlas37) ∧
    SignedPromiseCertifies (atlas37Rep3 K) W_Atlas37 B_Atlas37 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas37 B_Atlas37) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas37NFA4Dec) W_Atlas37 B_Atlas37 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas37 B_Atlas37) ∧
    NFAPromiseCertifies atlas37NFA4 W_Atlas37 B_Atlas37 := by
  have hlb := theorem_Atlas37H7_universal_lower_bounds K W_Atlas37 B_Atlas37 atlas37H7U atlas37H7V h7_W_in_Atlas37 h7_B_in_Atlas37
  have hnfa : NFAPromiseCertifies atlas37NFA4 W_Atlas37 B_Atlas37 := by
    constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie33_sound m4_15 atlas37EntryNat rfl rfl atlas37EntryNat_inv_sound (atlas37Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 (fun k => (atlas37EntryNat k).nfaOp) ns hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie33_sound m4_15 atlas37EntryNat rfl rfl atlas37EntryNat_inv_sound (atlas37Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 (fun k => (atlas37EntryNat k).nfaOp) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utAsymL14R4Zc4E1Zc13E11_isClosed, utAsymL14R4Zc4E1Zc13E11_astSize, Atlas37_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_decNfa_compiles_to_nonneg K atlas37NFA4Dec W_Atlas37 B_Atlas37 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrie33_sound m4_15 atlas37EntryNat rfl rfl atlas37EntryNat_inv_sound (atlas37Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrie33_sound m4_15 atlas37EntryNat rfl rfl atlas37EntryNat_inv_sound (atlas37Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie33_sound m4_15 atlas37EntryNat rfl rfl atlas37EntryNat_inv_sound (atlas37Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas37Rep3 atlas37MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (atlas37EntryNat k).matOp.toMat3Op) ns hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie33_sound m4_15 atlas37EntryNat rfl rfl atlas37EntryNat_inv_sound (atlas37Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas37Rep3 atlas37MatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (atlas37EntryNat k).matOp.toMat3Op) (invWordNat ns) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

end Track71L1Atlas37SideA
