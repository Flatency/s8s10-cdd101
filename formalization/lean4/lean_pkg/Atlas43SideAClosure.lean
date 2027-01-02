/-!
# Sprint 74A1 Pillar 1 (43rd Atlas Family -- Historic First `e14`-Containing Dormant-`e14` Side-A Onset!):
# `Asym_L17R4_zc4e1_zc16e14(2611)` (`106`c / `131` AST, `1,678` Unfiltered Words)
# Exact Side-A Closure `r_K = 3 < 4 = r_+ = r_NFA` Over Every `[OrderedFieldK K]` -- Pure-Kernel Constructive Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  100% constructive foundations (strictly `[propext, Quot.sound]` only!).
* **HISTORIC FIRST `e14`-CONTAINING DORMANT-`e14` SIDE-A SHARP ONSET**:
  `utAsymL17R4Zc4E1Zc16E14 = ((L_17 x)(R_4 y))[x := zc4_e1, y := zc16_e14]` (`106`c / `131` AST,
  zero Church numerals!) places `zc16_e14` (`m = 14`) in the dormant `R_4` slot while `L_17(zc4_e1)` drives
  the sharp `K_4`-free `chi = 4` onset at step `2,611` (`839` pos + `839` neg = `1,678` unfiltered words,
  extending the unbroken `e6..e14` dormant cadence across NINE consecutive rungs `+6` pos words / `+44` steps,
  verified via 16-case strict-WHNF compressed weight-balanced Radix Prefix Trie `WordTrie` + top-26 zero-mul `FastMat3Op`!).
* Exact `M_3(Z)` WFA3 (`182` custom matrices, `336` killer letters, `max_abs = 637488744241431002087`)
  with order-4 finite-group generator `M[-1]^4 = I_3, M[-1]^2 != I_3` and ultra-compact transverse `k = 16 == 0 (mod 4)`
  dormant chain (`max|M[-30]|=42, max|M[11]|=18, max|M[-38]|=11, max|M[10]|=3`),
  `7v / 11e` Moser-spindle `H_7` conflict core (`tri = [0, 2, 6]`), and contracted `72`-custom 4-state NFA (`init = 1`, `acc = 15`).
-/

namespace Track74A1Atlas43SideA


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

def withStrictStack {α : Type} (s : Stack) (k : Stack → α) : α :=
  match s with
  | [] => k []
  | h :: t => k (h :: t)

theorem withStrictStack_eq {α : Type} (s : Stack) (k : Stack → α) :
    withStrictStack s k = k s := by cases s <;> rfl

def withStrictMask4 {α : Type} (m : Mask4) (k : Mask4 → α) : α :=
  match m with
  | ⟨true, true, true, true⟩ => k m4_15
  | ⟨true, true, true, false⟩ => k m4_7
  | ⟨true, true, false, true⟩ => k m4_11
  | ⟨true, true, false, false⟩ => k m4_3
  | ⟨true, false, true, true⟩ => k m4_13
  | ⟨true, false, true, false⟩ => k m4_5
  | ⟨true, false, false, true⟩ => k m4_9
  | ⟨true, false, false, false⟩ => k m4_1
  | ⟨false, true, true, true⟩ => k m4_14
  | ⟨false, true, true, false⟩ => k m4_6
  | ⟨false, true, false, true⟩ => k m4_10
  | ⟨false, true, false, false⟩ => k m4_2
  | ⟨false, false, true, true⟩ => k m4_12
  | ⟨false, false, true, false⟩ => k m4_4
  | ⟨false, false, false, true⟩ => k m4_8
  | ⟨false, false, false, false⟩ => k m4_0

theorem withStrictMask4_eq {α : Type} (m : Mask4) (k : Mask4 → α) :
    withStrictMask4 m k = k m := by
  rcases m with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

def strictStepMask4 {α : Type} (op : Nfa4Op) (m : Mask4) (k : Mask4 → α) : α :=
  match op with
  | .id => k m
  | .zero => k m4_0
  | .full => withStrictMask4 (stepMask4 .full m) k
  | .mat r0 r1 r2 r3 => withStrictMask4 (stepMask4 (.mat r0 r1 r2 r3) m) k

theorem strictStepMask4_eq {α : Type} (op : Nfa4Op) (m : Mask4) (k : Mask4 → α) :
    strictStepMask4 op m k = k (stepMask4 op m) := by
  cases op with
  | id => rfl
  | zero => rfl
  | full => exact withStrictMask4_eq (stepMask4 .full m) k
  | mat r0 r1 r2 r3 => exact withStrictMask4_eq (stepMask4 (.mat r0 r1 r2 r3) m) k

def withStrictOptMat3 {α : Type} (mst : Option (Int × Int × Int)) (k : Option (Int × Int × Int) → α) : α :=
  match mst with
  | none => k none
  | some (a, b, c) => k (some (a, b, c))

theorem withStrictOptMat3_eq {α : Type} (mst : Option (Int × Int × Int)) (k : Option (Int × Int × Int) → α) :
    withStrictOptMat3 mst k = k mst := by
  cases mst with
  | none => rfl
  | some v => rcases v with ⟨a, b, c⟩; rfl

def strictStepFastMat3 {α : Type} (opM : FastMat3Op) (mst : Option (Int × Int × Int)) (k : Option (Int × Int × Int) → α) : α :=
  match opM with
  | .id => k mst
  | .zero => k none
  | _ => withStrictOptMat3 (stepFastMat3 opM mst) k

theorem strictStepFastMat3_eq {α : Type} (opM : FastMat3Op) (mst : Option (Int × Int × Int)) (k : Option (Int × Int × Int) → α) :
    strictStepFastMat3 opM mst k = k (stepFastMat3 opM mst) := by
  cases opM with
  | id => cases mst <;> rfl
  | zero => cases mst <;> rfl
  | _ => exact withStrictOptMat3_eq (stepFastMat3 _ mst) k

def fwd33Killed (fE : Nat → PairEntry33) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → (Bool × Stack × Option (Int × Int × Int) × Mask4)
  | [], ok, stk, mst, m4 => (ok, stk, mst, m4)
  | 0 :: rest, _, stk, mst, m4 =>
      withStrictStack (fastStep55 0 stk) fun stk' =>
      match fE 0 with
      | ⟨opM, opN, _⟩ =>
          strictStepFastMat3 opM mst fun mst' =>
          strictStepMask4 opN m4 fun m4' =>
            fwd33Killed fE rest false stk' mst' m4'
  | 1 :: rest, ok, stk, mst, m4 =>
      withStrictStack (fastAtomNeg1 stk) fun stk' =>
      withStrictOptMat3 (stepFastMat3 .s2 mst) fun mst' =>
        fwd33Killed fE rest ok stk' mst' m4
  | 2 :: rest, ok, stk, mst, m4 =>
      withStrictStack (fastAtomPos1 stk) fun stk' =>
      withStrictOptMat3 (stepFastMat3 .s1 mst) fun mst' =>
        fwd33Killed fE rest ok stk' mst' m4
  | (n + 3) :: rest, ok, stk, mst, m4 =>
      withStrictStack (fastStep55 (n + 3) stk) fun stk' =>
      match fE (n + 3) with
      | ⟨opM, opN, _⟩ =>
          strictStepFastMat3 opM mst fun mst' =>
          strictStepMask4 opN m4 fun m4' =>
            fwd33Killed fE rest ok stk' mst' m4'

def fwd33Unkilled (fE : Nat → PairEntry33) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → List (FastMat3Op × Nfa4Op) →
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × Bool × List (FastMat3Op × Nfa4Op))
  | [], ok, stk, mst, m4, ops => (ok, stk, mst, m4, false, ops)
  | 0 :: rest, _, stk, mst, m4, ops =>
      withStrictStack (fastStep55 0 stk) fun stk' =>
      match fE 0 with
      | ⟨opM, opN, .kill⟩ =>
          strictStepFastMat3 opM mst fun mst' =>
          strictStepMask4 opN m4 fun m4' =>
          let (ok2, stk2, mst2, m42) := fwd33Killed fE rest false stk' mst' m4'
          (ok2, stk2, mst2, m42, true, [])
      | ⟨opM, opN, .skip⟩ =>
          strictStepFastMat3 opM mst fun mst' =>
          strictStepMask4 opN m4 fun m4' =>
            fwd33Unkilled fE rest false stk' mst' m4' ops
      | ⟨opM, opN, .push im in_⟩ =>
          strictStepFastMat3 opM mst fun mst' =>
          strictStepMask4 opN m4 fun m4' =>
            fwd33Unkilled fE rest false stk' mst' m4' ((im, in_) :: ops)
  | 1 :: rest, ok, stk, mst, m4, ops =>
      withStrictStack (fastAtomNeg1 stk) fun stk' =>
      withStrictOptMat3 (stepFastMat3 .s2 mst) fun mst' =>
        fwd33Unkilled fE rest ok stk' mst' m4 ((.s1, .id) :: ops)
  | 2 :: rest, ok, stk, mst, m4, ops =>
      withStrictStack (fastAtomPos1 stk) fun stk' =>
      withStrictOptMat3 (stepFastMat3 .s1 mst) fun mst' =>
        fwd33Unkilled fE rest ok stk' mst' m4 ((.s2, .id) :: ops)
  | (n + 3) :: rest, ok, stk, mst, m4, ops =>
      withStrictStack (fastStep55 (n + 3) stk) fun stk' =>
      match fE (n + 3) with
      | ⟨opM, opN, .kill⟩ =>
          strictStepFastMat3 opM mst fun mst' =>
          strictStepMask4 opN m4 fun m4' =>
          let (ok2, stk2, mst2, m42) := fwd33Killed fE rest ok stk' mst' m4'
          (ok2, stk2, mst2, m42, true, [])
      | ⟨opM, opN, .skip⟩ =>
          strictStepFastMat3 opM mst fun mst' =>
          strictStepMask4 opN m4 fun m4' =>
            fwd33Unkilled fE rest ok stk' mst' m4' ops
      | ⟨opM, opN, .push im in_⟩ =>
          strictStepFastMat3 opM mst fun mst' =>
          strictStepMask4 opN m4 fun m4' =>
            fwd33Unkilled fE rest ok stk' mst' m4' ((im, in_) :: ops)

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
      dsimp only [fwd33Killed]; rw [withStrictStack_eq, withStrictOptMat3_eq]
      have ih := fwd33Killed_spec fE h1 h2 rest ok (fastAtomNeg1 stk) (stepFastMat3 .s2 mst) m4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 1 = true from rfl]
      · rw [ih.2.1, fastAtomNeg1_eq, fastAtomNeg_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h1]
      · rw [ih.2.2.2, evalNfa4AuxNat_cons, h1]; rfl
  | 2 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd33Killed]; rw [withStrictStack_eq, withStrictOptMat3_eq]
      have ih := fwd33Killed_spec fE h1 h2 rest ok (fastAtomPos1 stk) (stepFastMat3 .s1 mst) m4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1]; simp [List.all, show Nat.ble 1 2 = true from rfl]
      · rw [ih.2.1, fastAtomPos1_eq, fastAtomPos_eq]; rfl
      · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, h2]
      · rw [ih.2.2.2, evalNfa4AuxNat_cons, h2]; rfl
  | 0 :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd33Killed]; rw [withStrictStack_eq]
      cases he : fE 0 with
      | mk opM opN ia =>
        dsimp only; rw [strictStepFastMat3_eq, strictStepMask4_eq]
        have ih := fwd33Killed_spec fE h1 h2 rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
        · rw [ih.2.1, fastStep55_eq]; rfl
        · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
        · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
  | (n + 3) :: rest, ok, stk, mst, m4 => by
      dsimp only [fwd33Killed]; rw [withStrictStack_eq]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      cases he : fE (n + 3) with
      | mk opM opN ia =>
        dsimp only; rw [strictStepFastMat3_eq, strictStepMask4_eq]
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
      dsimp only [fwd33Unkilled]; rw [withStrictStack_eq, withStrictOptMat3_eq]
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
      dsimp only [fwd33Unkilled]; rw [withStrictStack_eq, withStrictOptMat3_eq]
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
      dsimp only [fwd33Unkilled]; rw [withStrictStack_eq]
      have hsnd := hinv 0; unfold InvActionSound at hsnd
      cases he : fE 0 with
      | mk opM opN ia =>
        rw [he] at hsnd; dsimp only at hsnd
        cases ia with
        | kill =>
            dsimp only; rw [strictStepFastMat3_eq, strictStepMask4_eq]
            have ih := fwd33Killed_spec fE h1 h2 rest false (fastStep55 0 stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨0, List.Mem.head _, hsnd⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, show Nat.ble 1 0 = false from rfl]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
        | skip =>
            dsimp only; rw [strictStepFastMat3_eq, strictStepMask4_eq]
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
            dsimp only; rw [strictStepFastMat3_eq, strictStepMask4_eq]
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
      dsimp only [fwd33Unkilled]; rw [withStrictStack_eq]
      have hb : Nat.ble 1 (n + 3) = true := Nat.ble_eq.mpr (by omega)
      have hsnd := hinv (n + 3); unfold InvActionSound at hsnd
      cases he : fE (n + 3) with
      | mk opM opN ia =>
        rw [he] at hsnd; dsimp only at hsnd
        cases ia with
        | kill =>
            dsimp only; rw [strictStepFastMat3_eq, strictStepMask4_eq]
            have ih := fwd33Killed_spec fE h1 h2 rest ok (fastStep55 (n + 3) stk) (stepFastMat3 opM mst) (stepMask4 opN m4)
            refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨n + 3, List.Mem.head _, hsnd⟩, fun hf => by cases hf⟩
            · rw [ih.1]; simp [List.all, hb]
            · rw [ih.2.1, fastStep55_eq]; rfl
            · rw [ih.2.2.1, stepFastMat3_eq, evalMat3OptNat_cons, he]
            · rw [ih.2.2.2, evalNfa4AuxNat_cons, he]
        | skip =>
            dsimp only; rw [strictStepFastMat3_eq, strictStepMask4_eq]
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
            dsimp only; rw [strictStepFastMat3_eq, strictStepMask4_eq]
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
-- SECTION 5: 43RD ATLAS FAMILY `Asym_L17R4_zc4e1_zc16e14(2611)` (`106`c / `131` AST, `1,678` WORDS)
--   FIRST `e14`-CONTAINING DORMANT-`e14` SIDE-A SHARP ONSET (`r_K = 3 < 4 = r_+ = r_NFA`)
-- ============================================================================

def utZc4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))
def utZc16E14Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 15)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.app (.var 6) (.app (.var 7) (.app (.var 8) (.app (.var 9) (.app (.var 10) (.app (.var 11) (.app (.var 12) (.app (.var 13) (.app (.var 14) (.app (.var 15) (.app (.var 16) (.var 0))))))))))))))))) (.app (.var 1) (.var 0)))))))))))))))))))))
def utLeftChain17 (idx : Nat) : UTerm :=
  (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx))
def utRightChain4 (idx : Nat) : UTerm :=
  (.app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx))))

/-- `106`-cell / `131`-AST zero-Church closed UTLC term `utAsymL17R4Zc4E1Zc16E14` (dormant-`e14` Side-A onset). -/
def utAsymL17R4Zc4E1Zc16E14 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain17 1) (utRightChain4 0))) utZc16E14Body)) utZc4E1Body

theorem utAsymL17R4Zc4E1Zc16E14_isClosed : utAsymL17R4Zc4E1Zc16E14.isClosed 0 = true := rfl
theorem utAsymL17R4Zc4E1Zc16E14_astSize : utAsymL17R4Zc4E1Zc16E14.astSize = 131 := rfl

/-- 7-vertex, 11-edge Moser-spindle `H_7` conflict graph inside `Asym_L17R4_zc4e1_zc16e14(2611)` (`chi = 4`, directed `K_3` on `(0, 2, 6)`). -/
def Atlas43H7Edge (i j : Fin 7) : Prop :=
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

theorem atlas43H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, Atlas43H7Edge i j → c i ≠ c j) : False := by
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

theorem theorem_Atlas43H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, Atlas43H7Edge i j → B (u i ++ v j)) :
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
    exact theorem_nonneg_promise_ge_chromatic_dn K nn W B u v Atlas43H7Edge hcert hdiag hedge fun ⟨c, hc⟩ =>
      atlas43H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
        (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  have hnfa : ∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B := by
    intro r hr A hA
    rcases theorem_nfa_promise_ge_chromatic A W B u v Atlas43H7Edge hA hdiag hedge with ⟨c, hc⟩
    exact atlas43H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, hnfa⟩

def atlas43H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 163, .neg 156, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 169, .neg 156, .neg 164, .pos 1, .pos 156, .neg 163, .neg 174, .pos 1, .pos 163, .neg 156, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 176, .pos 170, .pos 164, .pos 156, .neg 190, .neg 198, .neg 217, .neg 225, .pos 1, .pos 217, .pos 198, .pos 190, .neg 156, .neg 164, .neg 170, .neg 176, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 156, .neg 163, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 181, .neg 156, .neg 164, .neg 170, .pos 1, .pos 164, .pos 156, .neg 169, .neg 188, .pos 1, .pos 169, .neg 156, .neg 164, .pos 1, .pos 156, .neg 163, .neg 174, .neg 201, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 163, .neg 156, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 307, .pos 292, .neg 293, .neg 328, .neg 1]
  | ⟨5, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 169, .neg 156, .neg 164, .pos 1, .pos 156, .neg 163, .neg 174, .pos 1, .pos 163, .neg 156, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 176, .pos 170, .pos 164, .pos 156, .neg 190, .neg 198, .neg 217, .neg 225, .pos 1, .pos 217, .pos 198, .pos 190, .neg 156, .neg 164, .neg 170, .neg 176, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 156, .neg 163, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨6, _⟩ => [.pos 4, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 190, .neg 156, .neg 164, .neg 170, .neg 176, .pos 1, .pos 170, .pos 164, .pos 156, .neg 181, .neg 197, .pos 1, .pos 181, .neg 156, .neg 164, .neg 170, .pos 1, .pos 164, .pos 156, .neg 169, .neg 188, .neg 208, .neg 1, .neg 1, .pos 4, .neg 16, .pos 1, .pos 1, .pos 1, .pos 1, .pos 169, .neg 156, .neg 164, .pos 1, .pos 156, .neg 163, .neg 174, .pos 1, .pos 163, .neg 156, .neg 1, .neg 1, .neg 1, .neg 1, .pos 15, .neg 16, .pos 1, .pos 176, .pos 170, .pos 164, .pos 156, .neg 190, .neg 198, .neg 217, .neg 258, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 217, .pos 198, .pos 190, .neg 156, .neg 164, .neg 170, .neg 176, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 156, .neg 163, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨_ + 7, h⟩ => False.elim (by omega)

def atlas43H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 170, .pos 164, .pos 156, .neg 187, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨2, _⟩ => [.pos 8, .neg 4]
  | ⟨3, _⟩ => [.pos 15, .neg 16, .pos 1, .pos 176, .pos 170, .pos 164, .pos 156, .neg 190, .neg 198, .neg 217, .neg 1, .pos 225, .pos 217, .pos 198, .pos 190, .neg 156, .neg 164, .neg 170, .neg 176, .neg 1, .pos 16, .neg 15, .pos 1, .pos 1, .pos 1, .pos 1, .pos 156, .neg 163, .neg 1, .pos 174, .pos 163, .neg 156, .neg 1, .pos 164, .pos 156, .neg 169, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨4, _⟩ => [.pos 8, .neg 4]
  | ⟨5, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 293, .pos 174, .pos 163, .neg 156, .neg 1, .pos 164, .pos 156, .neg 169, .neg 1, .pos 188, .pos 169, .neg 156, .neg 164, .neg 1, .pos 170, .pos 164, .pos 156, .neg 181, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 209, .pos 197, .pos 181, .neg 156, .neg 164, .neg 170, .neg 1, .pos 176, .pos 170, .pos 164, .pos 156, .neg 190, .neg 1, .pos 198, .pos 190, .neg 191, .neg 203, .pos 1, .pos 191, .neg 156, .neg 164, .neg 170, .neg 176, .neg 1, .pos 15, .neg 16, .pos 1, .pos 176, .pos 170, .pos 164, .pos 156, .neg 190, .neg 198, .neg 218, .neg 257, .neg 1, .pos 8, .neg 4]
  | ⟨6, _⟩ => [.pos 16, .neg 4, .pos 1, .pos 1, .pos 292, .pos 174, .pos 163, .neg 156, .neg 1, .pos 164, .pos 156, .neg 169, .neg 1, .pos 188, .pos 169, .neg 156, .neg 164, .neg 1, .pos 170, .pos 164, .pos 156, .neg 181, .neg 1, .neg 1, .neg 1, .neg 1, .pos 16, .neg 4, .pos 1, .pos 1, .pos 209, .pos 197, .pos 181, .neg 156, .neg 164, .neg 170, .neg 1, .pos 176, .pos 170, .pos 164, .pos 156, .neg 190, .neg 1, .pos 198, .pos 190, .neg 191, .neg 203, .pos 1, .pos 191, .neg 156, .neg 164, .neg 170, .neg 176, .neg 1, .pos 15, .neg 16, .pos 1, .pos 176, .pos 170, .pos 164, .pos 156, .neg 190, .neg 198, .neg 218, .neg 257, .pos 1, .pos 218, .pos 198, .pos 190, .neg 156, .neg 164, .neg 170, .neg 176, .neg 1, .pos 16, .neg 15, .pos 1, .pos 176, .pos 170, .pos 164, .pos 156, .neg 191, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 4]
  | ⟨_ + 7, h⟩ => False.elim (by omega)

private def a43_d8 : T8 PairEntry33 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩
private def a43_8_0_0_0 : T8 PairEntry33 := T8.mk ⟨.id, .id, .skip⟩ ⟨.s2, .id, (.push .s1 .id)⟩ ⟨.s1, .id, (.push .s2 .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s11, .full, .kill⟩ ⟨.s15, .id, (.push .s9 .id)⟩
private def a43_8_0_0_1 : T8 PairEntry33 := T8.mk ⟨.s9, .id, (.push .s15 .id)⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s11, .full, .kill⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)), (.mat m4_9 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_2 m4_4 m4_0), (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)) (.mat m4_9 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s23, .id, (.push .s12 (.mat m4_0 m4_2 m4_4 m4_0))⟩
private def a43_8_0_0_2 : T8 PairEntry33 := T8.mk ⟨.s12, (.mat m4_0 m4_2 m4_4 m4_0), (.push .s23 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 3) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)) .id)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 3) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), .id, (.push .id .full)⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 1) (Int.ofNat 18) (Int.ofNat 13) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 2) (Int.negSucc 1) (Int.negSucc 1)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 18) (Int.ofNat 13) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 2) (Int.negSucc 1) (Int.negSucc 1)), .id, .skip⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_0_3 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s20, .id, (.push .s19 .id)⟩ ⟨.s19, .id, (.push .s20 .id)⟩ ⟨.s13, .id, (.push .s16 .id)⟩
private def a43_8_0_0_4 : T8 PairEntry33 := T8.mk ⟨.s16, .id, (.push .s13 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_0_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .id, (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_0_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_0_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 41) (Int.ofNat 1) (Int.ofNat 38) (Int.negSucc 37)), .id, (.push (.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)) .id)⟩ ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 41) (Int.ofNat 1) (Int.ofNat 38) (Int.negSucc 37)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_1_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 11) (Int.ofNat 6) (Int.ofNat 7) (Int.ofNat 3) (Int.negSucc 0) (Int.negSucc 3)), (.mat m4_1 m4_2 m4_12 m4_2), (.push (.mat (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 3)) .id)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 3)), .id, (.push (.mat (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 11) (Int.ofNat 6) (Int.ofNat 7) (Int.ofNat 3) (Int.negSucc 0) (Int.negSucc 3)) (.mat m4_1 m4_2 m4_12 m4_2))⟩ ⟨.id, .full, (.push .s1 .id)⟩ ⟨.s1, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_1_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 4) (Int.negSucc 5) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_1 m4_0 m4_4 m4_10))⟩ ⟨(.mat (Int.negSucc 4) (Int.negSucc 5) (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_0 m4_4 m4_10), (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_2_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩
private def a43_8_0_2_2 : T8 PairEntry33 := T8.mk ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_2_4 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_4_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_4_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s5, .id, (.push .s4 .id)⟩
private def a43_8_0_4_7 : T8 PairEntry33 := T8.mk ⟨.s4, .id, (.push .s5 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_5_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)), (.mat m4_14 m4_7 m4_2 m4_1), (.push (.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)) (.mat m4_1 m4_1 m4_6 m4_8))⟩ ⟨(.mat (Int.negSucc 6) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 3) (Int.negSucc 5) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0)), (.mat m4_1 m4_1 m4_6 m4_8), (.push (.mat (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 4) (Int.negSucc 0)) (.mat m4_14 m4_7 m4_2 m4_1))⟩ ⟨.s3, .id, (.push .s7 .id)⟩
private def a43_8_0_5_1 : T8 PairEntry33 := T8.mk ⟨.s7, .id, (.push .s3 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_5_2 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s6 .id)⟩ ⟨.s6, .id, (.push .s22 .id)⟩ ⟨.s6, .id, (.push .s8 .id)⟩ ⟨.s8, .id, (.push .s6 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .skip⟩
private def a43_8_0_5_3 : T8 PairEntry33 := T8.mk ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s17, (.mat m4_8 m4_0 m4_2 m4_3), (.push .s17 (.mat m4_0 m4_0 m4_14 m4_4))⟩ ⟨.s17, (.mat m4_0 m4_0 m4_14 m4_4), (.push .s17 (.mat m4_8 m4_0 m4_2 m4_3))⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s3, .id, (.push .s10 .id)⟩
private def a43_8_0_5_4 : T8 PairEntry33 := T8.mk ⟨.s10, .id, (.push .s3 .id)⟩ ⟨.id, .full, (.push .id (.mat m4_1 m4_2 m4_4 m4_0))⟩ ⟨.id, (.mat m4_1 m4_2 m4_4 m4_0), (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .full, .kill⟩
private def a43_8_0_5_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s18, .id, (.push (.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 4) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0)), .id, (.push .s18 .id)⟩ ⟨.s11, .full, .kill⟩ ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.id, .full, .skip⟩ ⟨.id, .id, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_5_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)), (.mat m4_3 m4_2 m4_4 m4_10), (.push (.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)) (.mat m4_0 m4_2 m4_4 m4_1))⟩ ⟨(.mat (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_2 m4_4 m4_1), (.push (.mat (Int.negSucc 1681567) (Int.ofNat 524797) (Int.negSucc 1190280) (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 0) (Int.negSucc 1190280)) (.mat m4_3 m4_2 m4_4 m4_10))⟩ ⟨(.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_6 m4_15 m4_1 m4_8), (.push .s6 .id)⟩
private def a43_8_0_5_7 : T8 PairEntry33 := T8.mk ⟨.s6, .id, (.push (.mat (Int.ofNat 12477795795) (Int.ofNat 473702328) (Int.negSucc 12870430406) (Int.negSucc 42291838568) (Int.ofNat 0) (Int.ofNat 5487376433) (Int.ofNat 47587192662) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_6 m4_15 m4_1 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s9, .id, (.push .s11 .id)⟩ ⟨.s11, .id, (.push .s9 .id)⟩ ⟨.s21, (.mat m4_2 m4_1 m4_5 m4_5), (.push (.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)) .id)⟩ ⟨(.mat (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 2)), .id, (.push .s21 (.mat m4_2 m4_1 m4_5 m4_5))⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_6_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)), (.mat m4_5 m4_0 m4_2 m4_2), (.push (.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_1 m4_4 m4_8 m4_8))⟩ ⟨(.mat (Int.ofNat 465) (Int.ofNat 787) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_8 m4_8), (.push (.mat (Int.ofNat 4196226191) (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 132633970) (Int.ofNat 4244287072) (Int.negSucc 8488574143) (Int.ofNat 0) (Int.ofNat 4244287072) (Int.negSucc 4244287071)) (.mat m4_5 m4_0 m4_2 m4_2))⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_6_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)), .id, (.push .s17 .id)⟩ ⟨.s17, .id, (.push (.mat (Int.negSucc 0) (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 32) (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (Int.negSucc 31)) .id)⟩ ⟨.s14, .id, (.push .s10 .id)⟩ ⟨.s10, .id, (.push .s14 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)), .id, (.push .s24 .id)⟩
private def a43_8_0_6_2 : T8 PairEntry33 := T8.mk ⟨.s24, .id, (.push (.mat (Int.negSucc 131431166047) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1064489685716) (Int.negSucc 2128979371433) (Int.ofNat 6780189081) (Int.negSucc 3193469057150) (Int.negSucc 3193469057150)) .id)⟩ ⟨(.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 43) (Int.ofNat 17) (Int.ofNat 34) (Int.ofNat 30) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 391011) (Int.negSucc 1959233) (Int.negSucc 60) (Int.ofNat 30770012) (Int.negSucc 15385005) (Int.ofNat 0) (Int.ofNat 4395716) (Int.ofNat 2197858) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s11, .full, .kill⟩
private def a43_8_0_6_3 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨.s26, (.mat m4_2 m4_6 m4_12 m4_11), (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_2 m4_0 m4_1 m4_4))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_0 m4_1 m4_4), (.push .s26 (.mat m4_2 m4_6 m4_12 m4_11))⟩ ⟨(.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 1406740475) (Int.negSucc 813) (Int.negSucc 0) (Int.ofNat 20344008934) (Int.negSucc 3429286243) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 20344008933)) .id)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 3) (Int.ofNat 12) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)) (.mat m4_1 m4_0 m4_0 m4_4))⟩
private def a43_8_0_6_4 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.ofNat 6) (Int.negSucc 6) (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_0 m4_4), (.push (.mat (Int.ofNat 19374157521) (Int.ofNat 38393036359) (Int.ofNat 319) (Int.ofNat 3935106994) (Int.negSucc 3935106993) (Int.ofNat 0) (Int.negSucc 11805320981) (Int.negSucc 23610641963) (Int.ofNat 0)) .id)⟩ ⟨.s24, .id, (.push .s3 (.mat m4_2 m4_0 m4_2 m4_1))⟩ ⟨.s3, (.mat m4_2 m4_0 m4_2 m4_1), (.push .s24 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)), .id, (.push .s8 .id)⟩ ⟨.s8, .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 8) (Int.ofNat 1)) .id)⟩ ⟨.s11, .full, .kill⟩
private def a43_8_0_6_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .s11 .full)⟩ ⟨(.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.s12, .id, (.push .s12 .id)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_6_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)) (.mat m4_0 m4_10 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1)), (.mat m4_0 m4_10 m4_4 m4_0), (.push (.mat (Int.ofNat 116) (Int.ofNat 2882) (Int.ofNat 2882) (Int.ofNat 1134) (Int.negSucc 2881) (Int.negSucc 1440) (Int.negSucc 50) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s4, (.mat m4_5 m4_12 m4_12 m4_15), (.push .s25 (.mat m4_2 m4_0 m4_4 m4_1))⟩ ⟨.s25, (.mat m4_2 m4_0 m4_4 m4_1), (.push .s4 (.mat m4_5 m4_12 m4_12 m4_15))⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)) (.mat m4_0 m4_3 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 15) (Int.negSucc 57) (Int.negSucc 28) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_0 m4_3 m4_4 m4_8), (.push (.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_6_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s4, .id, (.push .s11 .id)⟩ ⟨.s11, .id, (.push .s4 .id)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_7_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)), (.mat m4_13 m4_2 m4_6 m4_2), (.push (.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)) (.mat m4_1 m4_0 m4_6 m4_14))⟩ ⟨(.mat (Int.negSucc 132) (Int.ofNat 0) (Int.negSucc 40) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1)), (.mat m4_1 m4_0 m4_6 m4_14), (.push (.mat (Int.ofNat 174102) (Int.negSucc 227661) (Int.ofNat 22201) (Int.ofNat 185705) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 148563) (Int.ofNat 148564) (Int.ofNat 0)) (.mat m4_13 m4_2 m4_6 m4_2))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_2 m4_0), (.push (.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_10 m4_4 m4_0))⟩ ⟨(.mat (Int.negSucc 19) (Int.ofNat 0) (Int.negSucc 26) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_10 m4_4 m4_0), (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) (.mat m4_1 m4_0 m4_2 m4_0))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s10 .id)⟩ ⟨.s10, .id, (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)) .full)⟩
private def a43_8_0_7_1 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.negSucc 20) (Int.ofNat 946) (Int.ofNat 473) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0)), .full, (.push (.mat (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)), (.mat m4_14 m4_8 m4_5 m4_2), (.push (.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)) .id)⟩ ⟨(.mat (Int.negSucc 16094) (Int.ofNat 19303) (Int.negSucc 6688) (Int.negSucc 19) (Int.negSucc 9) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 6688)), .id, (.push (.mat (Int.negSucc 260) (Int.negSucc 873) (Int.ofNat 874) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 874)) (.mat m4_14 m4_8 m4_5 m4_2))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_7_2 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s11, .id, (.push .s25 .id)⟩ ⟨.s25, .id, (.push .s11 .id)⟩ ⟨(.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 2) (Int.negSucc 27) (Int.ofNat 21) (Int.negSucc 17) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 5) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_7_3 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s18 .id)⟩ ⟨.s18, .id, (.push .s22 .id)⟩ ⟨.s14, (.mat m4_3 m4_2 m4_4 m4_8), (.push .s4 .id)⟩ ⟨.s4, .id, (.push .s14 (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_2 m4_0), (.push (.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_6 m4_4 m4_8))⟩
private def a43_8_0_7_4 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_2 m4_0))⟩ ⟨.s25, (.mat m4_3 m4_0 m4_12 m4_8), (.push (.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)) (.mat m4_1 m4_10 m4_0 m4_1))⟩ ⟨(.mat (Int.ofNat 685) (Int.negSucc 797) (Int.ofNat 0) (Int.ofNat 506) (Int.negSucc 797) (Int.negSucc 132) (Int.ofNat 17) (Int.ofNat 0) (Int.negSucc 265)), (.mat m4_1 m4_10 m4_0 m4_1), (.push .s25 (.mat m4_3 m4_0 m4_12 m4_8))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)), .id, .skip⟩ ⟨.id, .id, (.push (.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1)) .id)⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s24 (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨.s24, (.mat m4_0 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s8, .id, (.push .s9 (.mat m4_5 m4_3 m4_5 m4_8))⟩
private def a43_8_0_7_5 : T8 PairEntry33 := T8.mk ⟨.s9, (.mat m4_5 m4_3 m4_5 m4_8), (.push .s8 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_0_7_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)), (.mat m4_1 m4_1 m4_0 m4_8), (.push (.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.negSucc 201) (Int.ofNat 0) (Int.negSucc 210) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.ofNat 11806671660) (Int.ofNat 4430344446252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1813820173459) (Int.ofNat 0) (Int.negSucc 2850288844006) (Int.ofNat 0)) (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)), .id, (.push .s20 .id)⟩ ⟨.s20, .id, (.push (.mat (Int.negSucc 2772) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1439) (Int.negSucc 0) (Int.ofNat 1439) (Int.ofNat 2878)) .id)⟩ ⟨(.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s20 .id)⟩
private def a43_8_0_7_7 : T8 PairEntry33 := T8.mk ⟨.s20, .id, (.push (.mat (Int.ofNat 183280) (Int.ofNat 0) (Int.negSucc 122328) (Int.negSucc 0) (Int.negSucc 122328) (Int.negSucc 122328) (Int.ofNat 147) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)), .id, (.push (.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)) (.mat m4_1 m4_4 m4_0 m4_8))⟩ ⟨(.mat (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_1 m4_4 m4_0 m4_8), (.push (.mat (Int.negSucc 20906382947527) (Int.negSucc 140232599522) (Int.negSucc 140232599522) (Int.ofNat 0) (Int.negSucc 36740941075025) (Int.negSucc 18370470537512) (Int.ofNat 0) (Int.negSucc 6123490179170) (Int.ofNat 12246980358342)) .id)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_0_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s17, (.mat m4_1 m4_6 m4_2 m4_4), (.push .s21 .id)⟩ ⟨.s21, .id, (.push .s17 (.mat m4_1 m4_6 m4_2 m4_4))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)), .id, .skip⟩
private def a43_8_1_0_1 : T8 PairEntry33 := T8.mk ⟨.id, .id, (.push (.mat (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)), (.mat m4_5 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)) (.mat m4_0 m4_0 m4_6 m4_12))⟩ ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1128932) (Int.negSucc 1857379) (Int.ofNat 156193) (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_6 m4_12), (.push (.mat (Int.negSucc 9873642593297) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 553039810442622) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 553039810442623) (Int.negSucc 11286526743726) (Int.ofNat 0)) (.mat m4_5 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)) (.mat m4_0 m4_0 m4_4 m4_12))⟩ ⟨(.mat (Int.negSucc 1895841834) (Int.ofNat 107428933) (Int.negSucc 214857865) (Int.ofNat 447934323) (Int.ofNat 0) (Int.ofNat 214857866) (Int.negSucc 3) (Int.ofNat 1074289330) (Int.ofNat 2148578660)), (.mat m4_0 m4_0 m4_4 m4_12), (.push (.mat (Int.ofNat 361) (Int.ofNat 636) (Int.ofNat 318) (Int.ofNat 0) (Int.ofNat 636) (Int.ofNat 636) (Int.negSucc 473) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_0_2 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s6, (.mat m4_1 m4_0 m4_4 m4_0), (.push .s3 .id)⟩ ⟨.s3, .id, (.push .s6 (.mat m4_1 m4_0 m4_4 m4_0))⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_0_3 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)), (.mat m4_3 m4_2 m4_4 m4_8), (.push (.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)) (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 7) (Int.ofNat 24) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 12)), (.mat m4_0 m4_2 m4_4 m4_8), (.push (.mat (Int.ofNat 3514) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 226) (Int.negSucc 5901) (Int.negSucc 2950) (Int.ofNat 1362) (Int.negSucc 8852) (Int.negSucc 2950)) (.mat m4_3 m4_2 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_0_4 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)), (.mat m4_1 m4_0 m4_8 m4_1), (.push (.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)) (.mat m4_0 m4_6 m4_4 m4_8))⟩
private def a43_8_1_0_5 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.ofNat 88) (Int.ofNat 295) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 0)), (.mat m4_0 m4_6 m4_4 m4_8), (.push (.mat (Int.negSucc 20) (Int.ofNat 40) (Int.ofNat 39) (Int.negSucc 48) (Int.negSucc 48) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 49) (Int.negSucc 48)) (.mat m4_1 m4_0 m4_8 m4_1))⟩ ⟨(.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)), .id, (.push .s24 .id)⟩ ⟨.s24, .id, (.push (.mat (Int.ofNat 7121199690597) (Int.negSucc 266903156) (Int.ofNat 533806314) (Int.negSucc 17256) (Int.ofNat 0) (Int.negSucc 13817843341046) (Int.ofNat 0) (Int.ofNat 13817843341047) (Int.negSucc 13817843341046)) .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)) (.mat m4_1 m4_10 m4_4 m4_8))⟩
private def a43_8_1_0_6 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.negSucc 55) (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_1 m4_10 m4_4 m4_8), (.push (.mat (Int.negSucc 100479) (Int.negSucc 39138) (Int.ofNat 39139) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 78277) (Int.ofNat 39139)) (.mat m4_1 m4_10 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨(.mat (Int.negSucc 16308) (Int.negSucc 551) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_1 m4_0 m4_4 m4_8), (.push (.mat (Int.negSucc 529582540) (Int.ofNat 13732569216) (Int.ofNat 12650359922) (Int.negSucc 333960) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 667922) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨.s7, .full, (.push (.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)) .id)⟩ ⟨(.mat (Int.negSucc 343) (Int.negSucc 847) (Int.ofNat 848) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1)), .id, (.push .s7 .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩
private def a43_8_1_0_7 : T8 PairEntry33 := T8.mk ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_1_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)), .id, (.push (.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_0 m4_0 m4_14 m4_4))⟩
private def a43_8_1_1_1 : T8 PairEntry33 := T8.mk ⟨(.mat (Int.negSucc 354844) (Int.ofNat 116285) (Int.ofNat 116285) (Int.ofNat 638680) (Int.negSucc 209312) (Int.negSucc 209312) (Int.negSucc 14) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_0 m4_0 m4_14 m4_4), (.push (.mat (Int.ofNat 9427347991111) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 97) (Int.ofNat 0) (Int.negSucc 336640546942) (Int.ofNat 0)) .id)⟩ ⟨.s14, (.mat m4_9 m4_2 m4_0 m4_0), (.push (.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)) (.mat m4_0 m4_9 m4_2 m4_6))⟩ ⟨(.mat (Int.negSucc 6965333) (Int.negSucc 11489541) (Int.ofNat 960862) (Int.negSucc 540969735) (Int.negSucc 1683295477) (Int.negSucc 960861) (Int.negSucc 686329) (Int.negSucc 3088484) (Int.ofNat 0)), (.mat m4_0 m4_9 m4_2 m4_6), (.push .s14 (.mat m4_9 m4_2 m4_0 m4_0))⟩ ⟨.s7, .id, (.push (.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)) (.mat m4_0 m4_2 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 1074) (Int.ofNat 0) (Int.negSucc 619) (Int.ofNat 1645) (Int.ofNat 0) (Int.ofNat 620) (Int.ofNat 2) (Int.ofNat 465) (Int.negSucc 619)), (.mat m4_0 m4_2 m4_4 m4_8), (.push .s7 .id)⟩ ⟨.s17, .id, (.push (.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)) .id)⟩ ⟨(.mat (Int.negSucc 75) (Int.ofNat 42) (Int.negSucc 209) (Int.ofNat 0) (Int.negSucc 41) (Int.ofNat 105) (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 419)), .id, (.push .s17 .id)⟩ ⟨.s20, (.mat m4_6 m4_1 m4_12 m4_8), (.push .s21 (.mat m4_1 m4_0 m4_0 m4_8))⟩
private def a43_8_1_1_2 : T8 PairEntry33 := T8.mk ⟨.s21, (.mat m4_1 m4_0 m4_0 m4_8), (.push .s20 (.mat m4_6 m4_1 m4_12 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩
private def a43_8_1_1_3 : T8 PairEntry33 := T8.mk ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)), .id, (.push (.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.negSucc 1168850954421535304) (Int.negSucc 2494740739715007994) (Int.negSucc 675885019563622211) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 0)), .id, (.push (.mat (Int.ofNat 176276085) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 237712012) (Int.ofNat 0) (Int.ofNat 297140015) (Int.ofNat 297140015)) .id)⟩ ⟨(.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)), .full, (.push (.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)) (.mat m4_0 m4_0 m4_4 m4_8))⟩ ⟨(.mat (Int.ofNat 1) (Int.negSucc 30) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0)), (.mat m4_0 m4_0 m4_4 m4_8), (.push (.mat (Int.ofNat 4649465138) (Int.ofNat 1670500618) (Int.negSucc 7441) (Int.ofNat 1796382553) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 513252158) (Int.ofNat 0)) .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_1_4 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)), .id, (.push .s25 .full)⟩ ⟨.s25, .full, (.push (.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 40433138997747477) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 637488744241431002087) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0)) .id)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_1_5 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, .id, (.push .s22 .id)⟩ ⟨.s22, .id, (.push .s22 .id)⟩ ⟨.id, .full, (.push (.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.negSucc 0) (Int.ofNat 78495) (Int.negSucc 189208) (Int.negSucc 1) (Int.ofNat 885166812461976) (Int.ofNat 378418) (Int.ofNat 1) (Int.negSucc 903607787881854) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_0), (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_1_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)), (.mat m4_5 m4_2 m4_6 m4_10), (.push (.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_2 m4_4 m4_10))⟩ ⟨(.mat (Int.negSucc 218680) (Int.negSucc 138595) (Int.negSucc 69297) (Int.negSucc 222177) (Int.ofNat 0) (Int.negSucc 69297) (Int.negSucc 2467) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_2 m4_4 m4_10), (.push (.mat (Int.ofNat 12288998) (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 221102917) (Int.ofNat 0) (Int.negSucc 221102916) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 126344524)) (.mat m4_5 m4_2 m4_6 m4_10))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)), (.mat m4_1 m4_0 m4_4 m4_8), (.push (.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.ofNat 103991835) (Int.negSucc 79652005) (Int.negSucc 159304011) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2)), .id, (.push (.mat (Int.negSucc 70713) (Int.ofNat 62) (Int.negSucc 61) (Int.negSucc 7485) (Int.ofNat 116033) (Int.negSucc 116032) (Int.ofNat 67374) (Int.ofNat 0) (Int.ofNat 116033)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_1_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_2_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s22, (.mat m4_1 m4_1 m4_0 m4_8), (.push (.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)) (.mat m4_0 m4_2 m4_4 m4_0))⟩ ⟨(.mat (Int.ofNat 39387604092859426) (Int.ofNat 0) (Int.ofNat 43843971997957455) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)), (.mat m4_0 m4_2 m4_4 m4_0), (.push .s22 (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s18, (.mat m4_1 m4_0 m4_2 m4_8), (.push (.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)) .id)⟩ ⟨(.mat (Int.ofNat 24340270) (Int.ofNat 0) (Int.negSucc 43835546) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)), .id, (.push .s18 (.mat m4_1 m4_0 m4_2 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_2_1 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)), (.mat m4_5 m4_4 m4_4 m4_12), (.push .s25 .id)⟩
private def a43_8_1_2_2 : T8 PairEntry33 := T8.mk ⟨.s25, .id, (.push (.mat (Int.negSucc 209312) (Int.ofNat 209313) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0) (Int.ofNat 429367) (Int.ofNat 0)) (.mat m4_5 m4_4 m4_4 m4_12))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s20, .id, (.push (.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)) (.mat m4_0 m4_10 m4_4 m4_1))⟩ ⟨(.mat (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_10 m4_4 m4_1), (.push .s20 .id)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_2_4 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)), .id, (.push .s9 .id)⟩ ⟨.s9, .id, (.push (.mat (Int.negSucc 179508) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 26505) (Int.negSucc 238553) (Int.ofNat 0) (Int.ofNat 477108) (Int.ofNat 0) (Int.ofNat 0)) .id)⟩ ⟨(.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_1 m4_0 m4_4 m4_8), (.push .id .full)⟩ ⟨.id, .full, (.push (.mat (Int.ofNat 14843) (Int.ofNat 31) (Int.ofNat 31) (Int.negSucc 3742) (Int.negSucc 116032) (Int.ofNat 116033) (Int.ofNat 33687) (Int.ofNat 0) (Int.ofNat 0)) (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_2_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_2_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)), (.mat m4_1 m4_1 m4_0 m4_8), (.push .s22 (.mat m4_0 m4_2 m4_4 m4_0))⟩
private def a43_8_1_3_0 : T8 PairEntry33 := T8.mk ⟨.s22, (.mat m4_0 m4_2 m4_4 m4_0), (.push (.mat (Int.ofNat 69) (Int.negSucc 1) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 34)) (.mat m4_1 m4_1 m4_0 m4_8))⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨(.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)), (.mat m4_1 m4_2 m4_2 m4_8), (.push .s10 .id)⟩
private def a43_8_1_3_1 : T8 PairEntry33 := T8.mk ⟨.s10, .id, (.push (.mat (Int.ofNat 7911) (Int.negSucc 65) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4191) (Int.ofNat 127)) (.mat m4_1 m4_2 m4_2 m4_8))⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_3_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.s25, (.mat m4_1 m4_0 m4_4 m4_8), (.push .id .full)⟩ ⟨.id, .full, (.push .s25 (.mat m4_1 m4_0 m4_4 m4_8))⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_4_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩
private def a43_8_1_4_1 : T8 PairEntry33 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_4_7 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩
private def a43_8_1_5_2 : T8 PairEntry33 := T8.mk ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_5_6 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_6_0 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩
private def a43_8_1_6_2 : T8 PairEntry33 := T8.mk ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .full, .kill⟩ ⟨.zero, .zero, (.push .id .full)⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩ ⟨.id, .id, .skip⟩
private def a43_d64 : T64 PairEntry33 := T64.mk a43_d8 a43_d8 a43_d8 a43_d8 a43_d8 a43_d8 a43_d8 a43_d8
private def a43_64_0_0 : T64 PairEntry33 := T64.mk a43_8_0_0_0 a43_8_0_0_1 a43_8_0_0_2 a43_8_0_0_3 a43_8_0_0_4 a43_8_0_0_5 a43_8_0_0_6 a43_8_0_0_7
private def a43_64_0_1 : T64 PairEntry33 := T64.mk a43_8_0_0_6 a43_8_0_1_1 a43_8_0_0_6 a43_8_0_0_6 a43_8_0_0_6 a43_8_0_0_6 a43_8_0_0_6 a43_8_0_1_7
private def a43_64_0_2 : T64 PairEntry33 := T64.mk a43_8_0_0_6 a43_8_0_2_1 a43_8_0_2_2 a43_8_0_0_6 a43_8_0_2_4 a43_8_0_0_6 a43_8_0_2_1 a43_8_0_2_2
private def a43_64_0_3 : T64 PairEntry33 := T64.mk a43_8_0_0_6 a43_8_0_2_4 a43_8_0_0_6 a43_8_0_2_1 a43_8_0_2_2 a43_8_0_0_6 a43_8_0_2_4 a43_8_0_0_6
private def a43_64_0_4 : T64 PairEntry33 := T64.mk a43_8_0_2_1 a43_8_0_2_2 a43_8_0_0_6 a43_8_0_2_4 a43_8_0_0_6 a43_8_0_4_5 a43_8_0_4_6 a43_8_0_4_7
private def a43_64_0_5 : T64 PairEntry33 := T64.mk a43_8_0_5_0 a43_8_0_5_1 a43_8_0_5_2 a43_8_0_5_3 a43_8_0_5_4 a43_8_0_5_5 a43_8_0_5_6 a43_8_0_5_7
private def a43_64_0_6 : T64 PairEntry33 := T64.mk a43_8_0_6_0 a43_8_0_6_1 a43_8_0_6_2 a43_8_0_6_3 a43_8_0_6_4 a43_8_0_6_5 a43_8_0_6_6 a43_8_0_6_7
private def a43_64_0_7 : T64 PairEntry33 := T64.mk a43_8_0_7_0 a43_8_0_7_1 a43_8_0_7_2 a43_8_0_7_3 a43_8_0_7_4 a43_8_0_7_5 a43_8_0_7_6 a43_8_0_7_7
private def a43_64_1_0 : T64 PairEntry33 := T64.mk a43_8_1_0_0 a43_8_1_0_1 a43_8_1_0_2 a43_8_1_0_3 a43_8_1_0_4 a43_8_1_0_5 a43_8_1_0_6 a43_8_1_0_7
private def a43_64_1_1 : T64 PairEntry33 := T64.mk a43_8_1_1_0 a43_8_1_1_1 a43_8_1_1_2 a43_8_1_1_3 a43_8_1_1_4 a43_8_1_1_5 a43_8_1_1_6 a43_8_1_1_7
private def a43_64_1_2 : T64 PairEntry33 := T64.mk a43_8_1_2_0 a43_8_1_2_1 a43_8_1_2_2 a43_8_0_0_6 a43_8_1_2_4 a43_8_0_0_6 a43_8_1_2_6 a43_8_1_2_7
private def a43_64_1_3 : T64 PairEntry33 := T64.mk a43_8_1_3_0 a43_8_1_3_1 a43_8_0_0_6 a43_8_0_0_6 a43_8_0_0_6 a43_8_0_0_6 a43_8_0_0_6 a43_8_1_3_7
private def a43_64_1_4 : T64 PairEntry33 := T64.mk a43_8_1_4_0 a43_8_1_4_1 a43_8_1_2_6 a43_8_0_0_6 a43_8_0_0_6 a43_8_0_0_6 a43_8_0_0_6 a43_8_1_4_7
private def a43_64_1_5 : T64 PairEntry33 := T64.mk a43_8_1_4_1 a43_8_1_4_0 a43_8_1_5_2 a43_8_1_4_7 a43_8_1_4_1 a43_8_0_0_6 a43_8_1_5_6 a43_8_0_0_6
private def a43_64_1_6 : T64 PairEntry33 := T64.mk a43_8_1_6_0 a43_8_1_6_0 a43_8_1_6_2 a43_d8 a43_d8 a43_d8 a43_d8 a43_d8
private def a43_512_0 : T512 PairEntry33 := T512.mk a43_64_0_0 a43_64_0_1 a43_64_0_2 a43_64_0_3 a43_64_0_4 a43_64_0_5 a43_64_0_6 a43_64_0_7
private def a43_512_1 : T512 PairEntry33 := T512.mk a43_64_1_0 a43_64_1_1 a43_64_1_2 a43_64_1_3 a43_64_1_4 a43_64_1_5 a43_64_1_6 a43_d64
private def a43Tbl : T1024 PairEntry33 := T1024.mk a43_512_0 a43_512_1

def atlas43EntryNat (k : Nat) : PairEntry33 :=
  match k with
  | 0 => ⟨.id, .id, .skip⟩
  | 1 => ⟨.s2, .id, .push .s1 .id⟩
  | 2 => ⟨.s1, .id, .push .s2 .id⟩
  | _ => getT1024 a43Tbl ⟨.id, .id, .skip⟩ k

def atlas43MatOp (l : SignedLetter) : Mat3Op := (atlas43EntryNat (encLetter l)).matOp.toMat3Op
def atlas43Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K atlas43MatOp
def atlas43NFA4Dec : DecidableNFA 4 := nfa4OfOpDec m4_15 (fun l => (atlas43EntryNat (encLetter l)).nfaOp)
def atlas43NFA4 : PromiseSafeNFA 4 := atlas43NFA4Dec.toNFA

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

/-- `[机证]` Exact order-4 finite-group certification of `M[-1]` in Atlas #43 (`M[-1]^4 = I_3` and `M[-1]^2 ≠ I_3`). -/
theorem theorem_Atlas43_Mneg1_order4 :
    let M := mat3OpInt (atlas43MatOp (.neg 1))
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

theorem atlas43EntryNat_ge_1024 {k : Nat} (hk : 1024 ≤ k) :
    atlas43EntryNat k = ⟨.id, .id, .skip⟩ := by
  have heq : atlas43EntryNat k = getT1024 a43Tbl ⟨.id, .id, .skip⟩ k := by
    cases k with | zero => exact False.elim (by omega) | succ k1 => cases k1 with | zero => exact False.elim (by omega) | succ k2 => cases k2 with | zero => exact False.elim (by omega) | succ _ => rfl
  rw [heq]; exact getT1024_ge a43Tbl ⟨.id, .id, .skip⟩ hk

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas43Pair_0_1024_ok : checkPair33Step atlas43EntryNat 10 0 512 = true := Eq.refl true

theorem atlas43EntryNat_inv_sound : ∀ k : Nat, InvActionSound atlas43EntryNat k := by
  intro k
  by_cases hlt : k < 1024
  · exact checkPair33Step_sound atlas43EntryNat 10 0 1024 rfl atlas43Pair_0_1024_ok k (Nat.zero_le k) hlt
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
      rw [atlas43EntryNat_ge_1024 hge, atlas43EntryNat_ge_1024 hinv_ge]
      exact ⟨rfl, rfl⟩
end

def atlas43Trie_0 : WordTrie := (.node 2102786 true (.node 1462930280182643781271332618476513990349633356816 false (.node 13980167683 true (.node 749020303453513616010922300659975163059012280265233 true (.node 1570809427428142986844537724673668233159533718284254353939 true (.node 749020303453513616010922300659975163059012280265233 true (.node 2350838323323954276988101789943578803551025347145504568659552121380005520279728841446658535703853839297807908 true .nil .nil) (.node 1131763278340 true (.node 749020303453513616010922300659975163059012280265233 true (.node 2350838323323954276988101789943578803551025347158347518810153270222813545439611726934003954943227253911193124 true .nil .nil) (.node 1706614497395342940132594973808495276294212901241157486720845333 true .nil (.node 115114258297742641303228132059562047551766030 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true (.node 2350838323323954276988101789943578803551025347158347518810153270222813545439611726934003954943227253911193124 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 1149021366833669 false (.node 1749219584744683183166473812522449800049890088349852959976183563798 true .nil (.node 82440817451052259463945420443053896411661 true (.node 513 false (.node 6292994 true .nil (.node 11265 false (.node 3609712245463931792315230298458365252852599420532853972475581938603348650731392568558450014513773977531450394149 true .nil (.node 9729 true (.node 1570809427428142986844537724673668233159533718293926380051 false (.node 714321425870431533823892880115485346850406927 false (.node 6292994 true .nil (.node 27104619876500246441185867898802180398031032846542906922488641319116259155127190942853519805708715775137996750940549799988954666 true .nil (.node 29788506650400253882094761674757706241991129315054961004901469159361352722498450358333261035886380006889944356032930793660614186 true .nil .nil))) (.node 114050028932730737306406011693863004080779883711748602828495984686996452804121 true .nil .nil)) .nil) .nil)) .nil)) .nil) .nil)) .nil)) (.node 22579550723 true (.node 749020303453513616010922300659975163059012280265233 true (.node 2350838323323954276988101789943578803551025347145504568659552121380005520279728841446658535703853839297807908 true .nil .nil) (.node 1131763268100 true (.node 749020303453513616010922300659975163059012280265233 true (.node 2350838323323954276988101789943578803551025347158347518810153270222813545439611726934003954943227253911193124 true .nil .nil) (.node 1706614497395342940132594973808495276294212901241157486720845333 true .nil (.node 99767508913807588818731616364176746817968654 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true (.node 2350838323323954276988101789943578803551025347158347518810153270222813545439611726934003954943227253911193124 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 48266989923535749134817766091261885824131616368204208758851092 true .nil .nil))) .nil) (.node 3073 false (.node 6657 false (.node 766996790736397942795184435875814566972428573376251410 true .nil (.node 11777 true (.node 749020303453513616010922300659975163059012280265233 true .nil (.node 25819991352123140503335717548960387195086350 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) (.node 13825 false (.node 766996790736397942795184435875814566972428573376251410 true .nil (.node 19969 true (.node 749020303453513616010922300659975163059012280265233 true .nil (.node 36983988548741262426984126101252022005812750 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) (.node 22017 false (.node 766996790736397942795184435875814566972428573376251410 true .nil (.node 29185 true (.node 749020303453513616010922300659975163059012280265233 true .nil (.node 50935577568546402665966682942930284778780174 true (.node 513 false (.node 6292994 true .nil (.node 11544066 true .nil .nil)) .nil) .nil)) .nil)) .nil))) (.node 4201986 true (.node 1100586419204 false (.node 167674118659 false (.node 537395715 false (.node 8392194 true .nil (.node 29169441243575834171152705982486976104009331921210150710441931228013300754778599460380 true .nil (.node 31089344112015005746910826425470798901750319652404384829148508459071478729921173392924 true .nil .nil))) (.node 226071732894576572091227673062801931 false (.node 8392194 true .nil (.node 32072139834989838059544204231705254621403366212617477717053999497459332389071419970082784627658272 true .nil (.node 34183095351103445501412086729491485868658997886165947586202359821926433072041315172031862675607072 true .nil .nil))) .nil)) (.node 238446704598732469898697989566649870155291966530064 true (.node 550296894980 true (.node 1428642851986395147600458025029199232489951759 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722037771 true .nil .nil)) .nil) .nil) .nil)) .nil) .nil)))
def atlas43Trie_1 : WordTrie := (.node 4620131368315126790 false (.node 188101283236723294726 false (.node 19033948490938490752700430115338 false (.node 1019520434723118649777824045818353109467005046653350618366465813624058993599233192768584222 false (.node 550296894980 true (.node 1299343104582599688810135689016843 false (.node 513 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1748153860430753372528138497819184948563974444205981345074657285914314790822834971406876320939546819884168266052674402333358419164733584390334150144382433090038936444734354313492325314058066832108466489076458278082266136814002829458256940764752 true .nil .nil)) (.node 1694359747290602595840355520880153274898061305360 false (.node 1856085057014743766905906206490363457894627819938113913363 false (.node 8392194 true .nil (.node 29169441243575834171152705982486976104009331921210150710441931228013300754778599460380 true .nil (.node 31089344112015005746910826425470798901750319652404384829148508459071478729921173392924 true .nil .nil))) (.node 409089 true (.node 550296894980 true .nil (.node 455169 true .nil .nil)) .nil)) .nil)) .nil) (.node 1649913756421799395012906468445110189687310 false (.node 8392194 true .nil (.node 39410425724315759946837386939886539615414029362504906027823100463148119933784379510941019187129377705422649019968038 true (.node 550296894980 true (.node 1768574188336919796986097141483813535183871478807501617953121960485457432 true .nil .nil) (.node 410113 true .nil .nil)) .nil)) (.node 293377 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 1376058798131378694 true (.node 550296894980 true (.node 1570809427699535611437233342639413002057494514544568435219 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659781071759888520321733562625771911847314216491285250666390110754808949700774003097140655219017600937751167526 true .nil (.node 17595945190404 false (.node 508901502585126104346494019909017866287585894017372549542760762680085632565799679554759318071081960161826 true .nil (.node 598966769849861597855550538102137609918453914033293697714256822489163548811365707937221832445093088160175026841075238 true .nil (.node 1755277963246536876817957387314229541385729003317605367999727572893888149552130291069511406810851291841904952541735152452793978112538299076584741175544117064344643426102398177888251892848228315426373100661872311750349730799166215053878142963280 true .nil .nil))) .nil))) (.node 479446110764548549954622219981015153972366145107105120463236761304877807903144953300127098427144880673 true .nil (.node 548800742120444819062616581206475253805373863099726444792116412181649406751821776367663699028431865424364238290469 true .nil (.node 768268546657020181162125356278336832706147529583588285373377055937783531388037371469808892234863082929222200303168727476054272354791201761414763696667758131 true .nil (.node 989563601917508267686177452138318992126334186066946450634293584457119253263598160924275613712424167825668898624225388366967902521786593662083969566163791312978251073327492329379387 true (.node 550296894980 true .nil (.node 1630849968299827470003113540550023188581902 true .nil .nil)) .nil))))) .nil) (.node 1880658152215124702655656999554900861358286567981194199571 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) (.node 2762036542436363051803436037091148270101623033138321420769455192932133028256935571335252668815651527085603 true (.node 550296894980 true .nil (.node 458241 true .nil .nil)) .nil)) (.node 278017 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427699535611437233342639413002057494514544568435219 false (.node 563500254498309 true .nil (.node 479446110764548549954622219981015153972366145107105120463236761304877807903144953300127098427144880673 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) (.node 22305510482409290092591635902881814645050894 true .nil .nil)) (.node 199699447281110829676039 false (.node 513 false (.node 1173475364982359168181805048985323277392028159783944440994929193494912878547441469776187533163277101922830070403024266889765744547692195064087094601589126502432271035097998937817987416637 true .nil (.node 1337571069314801379783554034206815317619759163969001468808401919778364366775167789861324991417192959032290386299342796370761585463620454964646969094806139630488651047152617902394157249952099601984 true .nil .nil)) (.node 1776664966374990907534613768466558650657758095910601234 true (.node 513 false (.node 8392194 true .nil (.node 28275593751498778834430170953515173356001644077612414915287013118580359704 false (.node 8392194 true .nil (.node 74767000082316697594294533133329581915441675401055294952492114549161840637275724989517199497439310367713043854590030250321555141173463117146309830314892237318849366030473527855210881328873951986241 true .nil .nil)) .nil)) .nil) .nil)) .nil)) .nil)
def atlas43Trie_2 : WordTrie := (.node 4620131368315126790 false (.node 235763494121977870573766155997228130906931726 false (.node 19490763254721014530765240438325771 false (.node 540674 false (.node 30302984311370219869261910778182342537977545347180851515091599545595563845535807340493787565496996385440235299819660194128374422812488960485717343495868672135498517253757714465074762651098788538195367625657052562341209931128698367717260776871203056191999885722534591804214875 true .nil (.node 14849 true (.node 1428642851986395147600458025029199232489951759 false (.node 2475420483998927692148446603414684198546520143506376300585277019734561713120224085709203919472527485666554325606879685533620757454573820892819156965805011763765 false (.node 8392194 true .nil (.node 34183095351194779437230936990474966203154558950848194585771956208996727523073281699657392981020192 true .nil .nil)) (.node 1527711670810608429880539722133003 true (.node 550296894980 true .nil (.node 1730059967053744722425053413056299862261554482704 true .nil (.node 414209 true .nil .nil))) .nil)) .nil) .nil)) (.node 1994521120868418363560541766764089904930336088319766620226978325 false (.node 8392194 true .nil (.node 17595945190404 false (.node 1173475364982359168181805048985323277392028159783944440994929193494912878547441469776187533163277101922830070403024266889765744547692195064087094601589126502432271035097998937817987416637 true .nil (.node 1337571069314801379783554034206815317619759163969001468808401919778364366775167789861324991417192959032290386299342796370761585463620454964646969094806139630488651047152617902394157249952099601984 true .nil .nil)) .nil)) .nil)) (.node 19811273050870861294285294089 false (.node 1946246244744291960127127506376839353225317260919427734806990357 true .nil (.node 204289 true (.node 550296894980 true (.node 1768574188307994912189435316524058217294353129665505224465604636131200536 true .nil .nil) (.node 210433 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1768574188307994912189435316524058217294353129665505224465604636131200536 true .nil .nil) .nil)) .nil) .nil)) .nil)) .nil)) (.node 224255328297755393308511366665 false (.node 513 false (.node 777889026139358628924743493428873205582343763842588655259824587306037147256101987841874811801614649962596293830794201434645927360381444856163598896 false (.node 8392194 true .nil (.node 94778432531710335759569572443266755729943764995678420306629558748498952395033954691236238277201296449453755522559481361358123865517126709200502075277195530442349004932517391499665825269201801895968483525215468728422676203029067 true .nil .nil)) (.node 956206247102842397293299192403775386425249891390291765329059494399131691409230337929998946226185226834007153833609494066946742118956863895086 true .nil (.node 1152834996086406726294750372138916863095025825257441915094504837372916988750895875410117068569220639902820487872375175680362161698436808033017248664796722 true .nil (.node 1212267507686365324288735116615477585245364517395219066266832736082736575988158221480100195112369828984228544046959412643229995059099932741936241431087126859316 true .nil .nil)))) (.node 1442432273301237764487586313 true (.node 550296894980 true (.node 1608508853923402192847356456183262927703535883665997918069268 true (.node 550296894980 true (.node 1428642851986395147600458025029199232489951759 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722055179 true (.node 550296894980 true (.node 1299343104582599688810135689016843 false (.node 513 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1748153860430753372528138497819184948563974444205981345074657285914314790822834971406876320939546819884168266052674402333358419164733584390334150144382433090038936444734354313492325314058066832108466489076458278082266136814002829458256940764752 true .nil .nil)) (.node 1694359747290602595840355520880153274898061346320 false (.node 1946246244744291960127127506376839353225317260919427734806990357 true .nil (.node 456193 true .nil .nil)) .nil)) .nil) (.node 1649913756421799395012906468445110189687310 false (.node 8392194 true .nil (.node 39410425724315759946837386939886539615414029362504906027823100463148119933784379510941019187129377705422649020008998 true (.node 550296894980 true .nil (.node 457217 true .nil .nil)) .nil)) (.node 310785 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) .nil) .nil) .nil) .nil) .nil)) .nil)) .nil)
def atlas43Trie_3 : WordTrie := (.node 7080330720157549664605166138881750970362932021108354966314415027501343256 false (.node 697584189221326206336428648319394142224910 false (.node 19033948490938490752700430115338 false (.node 513 false (.node 1155742191955743665257113884898077146699895547398314976482988991490192028385063753550601821251940657401379 true .nil (.node 469775520003735811945217869888411382096352449325177246001434460762393389626618520246585441390111 true .nil (.node 2242512831460592166433660173146055858939713261712612391263960000165690618399220242768584228995643707348398509800543927732818453355000455013897188440227347787955559232208166831045029215323204139185745308551762465525275814186410185652725118654693513367123 true .nil .nil))) (.node 1376058798131397126 true (.node 550296894980 true (.node 1570809427699535611437233342639413002057494514544568435219 false (.node 537395715 false (.node 8392194 true .nil (.node 17595945190404 false (.node 508901502585126104346494019909017866287585894017372549542760762680085632565799679554759318071081960161826 true .nil (.node 598966769849861597855550538102137609918453914033293697714256822489163548811365707937221832445093088160175026841075238 true .nil (.node 1755277963246536876817957387314229541385729003317605367999727572893888149552130291069511406810851291841904952541735152452793978112538299076584741175544117064344643426102398177888251892848228315426373100661872311750349730799166215053878142963280 true .nil .nil))) .nil)) (.node 479446110764548549954622219981015153972366145107105120463236761304877807903144953300127098427144880673 true .nil (.node 548800742120444819062616581206475253805373863099726444792116412181649406751821776367663699028431865424364238290469 true .nil (.node 732677981049556904947400432852112610536716012557590756772400909364493876827275630445298092112410624436590385726135947681478760103980256806769145676337 false (.node 8392194 true .nil (.node 33630076124663755767835302333286563360951153283755559498094451907332300923803119914782197122865492397602 true .nil .nil)) (.node 989563601917508267686177452138318992126334186066946450634293584457119253263598160924275613712424167825668898624225388366967902521786593662083969566163791312978251073327492329379387 true (.node 550296894980 true .nil .nil) .nil))))) .nil) (.node 1880658152215124702655656999554900861358286567981194222099 true (.node 545263107 true .nil (.node 2762036542436363051803436037091148270101623033138321420769455192932133028256935571335252668815651527132707 true .nil .nil)) (.node 295425 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) (.node 19811273050870861294285095433 false (.node 537395715 false (.node 8392194 true .nil (.node 33630076084996548226967011180955029136655437117796941840248528127013734767525984018648987571149495864866 true .nil (.node 35843573390862364142296664205325943047496181013936627627558070247162004074244030006631541544278049164834 true .nil .nil))) (.node 388275698790593821639230605923493342589155130878516798655567634768573255345204482189299229 true .nil .nil)) .nil)) (.node 1555299728679492444995034733343146508 false (.node 8392194 true .nil (.node 17595945190404 false (.node 815675763473104113683391833365674150416711694515006241777725826459015207721214398003281722659689883199179371399918860563535287927839333921496601834032690 true .nil (.node 956206247102842397293299192403775386425249891390291765329059494399131691409230337929998946226185226834007153833609494066946742118956863895086 true .nil .nil)) .nil)) (.node 211457 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1608508853923402192847356456183262927703535883665997918069268 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1395159280435266542172055579704096107205134 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722144267 true (.node 550296894980 true .nil (.node 426497 true .nil .nil)) .nil)) (.node 469775520003735811945217869888411382096352449325177246001434460762393389626618520246585441390111 true .nil .nil)) .nil) (.node 469775520003735811945217869888411382096352449325177246001434460762393389626618520246585441390111 true .nil (.node 2242512831460592166433660173146055858939713261712612391263960000165690618399220242768584228995643707348398509800543927732818453355000455013897188440227347787955559232208166831045029215323204139185745308551762465525275814186410185652725118654693513367123 true .nil .nil))) .nil) .nil) .nil)) .nil) .nil))) .nil)
def atlas43Trie_4 : WordTrie := (.node 4620131368315126790 false (.node 386938348206837956865077315370878836362404623473807403775861155396842223401284264119181918274585120 false (.node 21944648532782029213159258465292447121496259506704 true (.node 550296894980 true .nil (.node 384513 true .nil .nil)) (.node 19811273050870861294285095433 false (.node 537395715 false (.node 8392194 true .nil (.node 33630076084996548226967011180955029136655437117796941840248528127013734767525984018648987571149495864866 true .nil (.node 35843573390862364142296664205325943047496181013936627627558070247162004074244030006631541544278049164834 true .nil .nil))) (.node 388275698790593821639230605923493342589155130878516798655567634768573255345204482189299229 true .nil .nil)) .nil)) (.node 246831423057056346785426786159890955 false (.node 1274236949953330168064601152539299678690688397277497844829210509238716596761 false (.node 19490763254721014530765240439390731 true (.node 513 false (.node 8392194 true .nil (.node 106525812721053882466457679429250678900485346250956254322056177741162571526491336280835820130344765744830784708703175121231966860879796621743561584324498282398149346625395121984049600148703601321772872153778339495291369262975010833866079123957354066 true .nil (.node 16385 false (.node 6040715046236499141669931904019064854243107049041563257219264039879191 false (.node 8392194 true .nil (.node 32599540091663290080439016732260195717828661997597070996436626188760742322371493898376711710 true .nil .nil)) (.node 14849 true (.node 1428642851986395147600458025029199232489951759 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722185227 true .nil .nil)) .nil) .nil)) .nil))) (.node 1996128058912677353836083728856431284376866066235671986368414229 false (.node 8392194 true .nil (.node 32599540091663290080439016732260195717828661997597070996436626188760742322371493898376711710 true .nil .nil)) .nil)) (.node 32599540091542795685014115416729820253601399264316021440461004418149030104582982950121901598 true .nil .nil)) (.node 1527711670810608429880539721973259 true (.node 550296894980 true (.node 1299343104582599688810135689016843 false (.node 513 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1748153860430753372528138497819184948563974444205981345074657285914314790822834971406876320939546819884168266052674402333358419164733584390334150144382433090038936444734354313492325314058066832108466489076458278082266136814002829458256940764752 true .nil (.node 1173475364982359168181805048985323277392028159783944440994929193494912878547441469776187533163277101922830070403024266889765744547692195064087094601589126502432271035097998937817987416637 true .nil (.node 2142062278779003659208351540710966228525917331663254051984636726394735463678398529786364783597284463545903615010261392117850215931264661199450783785810728187076287012693852170474193066477531223441692290599591640275823263426473385932037249327005812660375124 true .nil (.node 1275607175173570041450075182158294026965865291565896481331254882601131788993041791783642760674660643608370195674269482012521348441715674366614312262350215559471751258041971113580853700592190 false (.node 8392194 true .nil (.node 29649108993573268511758147852740293105385718894621040200335143453035641534680602 true .nil .nil)) .nil))))) (.node 1776664966374990907534613768466558650657758095910635026 true (.node 513 false (.node 8392194 true .nil (.node 28275593751498778834430170953515173356001644077612414915287013118580359704 false (.node 8392194 true .nil (.node 29169441243575834171152705982486976104009331921210150710441931228013300754778599460380 true .nil (.node 17595945190404 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1173475364982359168181805048985323277392028159783944440994929193494912878547441469776187533163277101922830070403024266889765744547692195064087094601589126502432271035097998937817987416637 true .nil (.node 2142062278779003659208351540710966228525917331663254051984636726394735463678398529786364783597284463545903615010261392117850215931264661199450783785810728187076287012693852170474193066477531223441692290599591640275823263426473385932037249327005812660375124 true .nil .nil))) .nil))) .nil)) .nil) .nil)) .nil) .nil) .nil)) .nil)) .nil)
def atlas43Trie_5 : WordTrie := (.node 7784905955312845782070559074240202328479374984367518674651213297573638350044760063516 false (.node 843327537704598350770618997993372956939505477844972768155966898710 false (.node 19490763254721014530765240438359563 false (.node 553662979 true .nil (.node 1994521120868418363560541766764089904930336088319766620226978325 false (.node 8392194 true .nil (.node 29169441243575834171152705982486976104009331921210150710441931228013300754778599460380 true .nil (.node 17595945190404 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1173475364982359168181805048985323277392028159783944440994929193494912878547441469776187533163277101922830070403024266889765744547692195064087094601589126502432271035097998937817987416637 true .nil (.node 2142062278779003659208351540710966228525917331663254051984636726394735463678398529786364783597284463545903615010261392117850215931264661199450783785810728187076287012693852170474193066477531223441692290599591640275823263426473385932037249327005812660375124 true .nil .nil))) .nil))) .nil)) (.node 19811273050870861294285359625 false (.node 1856085057014743766905906206490363457894627819938113913363 false (.node 8392194 true .nil (.node 29169441243575834171152705982486976104009331921210150710441931228013300754778599460380 true .nil (.node 17595945190404 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1748153860430753372528138497819184948563974444205981345074657285914314790822834971406876320939546819884168266052674402333358419164733584390334150144382433090038936444734354313492325314058066832108466489076458278082266136814002829458256940764752 true .nil .nil)) .nil))) (.node 284161 true (.node 550296894980 true (.node 1686643780048365509213862720989282815260270242372040962663273464342 false (.node 8392194 true .nil (.node 29169441243575834171152705982486976104009331921210150710441931228013300754778599460380 true .nil (.node 17595945190404 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1748153860430753372528138497819184948563974444205981345074657285914314790822834971406876320939546819884168266052674402333358419164733584390334150144382433090038936444734354313492325314058066832108466489076458278082266136814002829458256940764752 true .nil .nil)) .nil))) .nil) (.node 303617 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) .nil)) (.node 1649913756421799395012906468445110189687310 false (.node 8392194 true .nil (.node 39410425724315759946837386939886539615414029362504906027823100463148119933784379510941019187129377705422649019865638 true (.node 550296894980 true (.node 1768574188336919796986097141483813535183871478807501617953121960485457432 true .nil .nil) (.node 5262417070897665255627351363409387666574111148348808551045069736087318594228742458699758246563356633204599588081178805810547766883531129825250144665884421120040379265770497897538574909 true (.node 513 false (.node 8392194 true .nil (.node 117330016491498209295479004875014681980526994002688951628538625746142496860377978832027168716852388731310087622994991903099998213252379625498054888803747549803610331402018666484118336294460985381026965471354578736055988704872478314823469631590699513155156 true .nil .nil)) (.node 8576200639699724149185906731517752932840206966257471301320425285160688922348090212644822894632018413604928494500350040549948552058551814232626226741969203057240377806156705221358517478831764393430926665599606158511517462804378725820408751197777 true .nil .nil)) (.node 285185 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1768574188336919796986097141483813535183871478807501617953121960485457432 true .nil .nil) .nil)) .nil) .nil))) .nil)) (.node 217601 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1330527339092582081341578945553236492 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1748153860430753372528138497819184948563974444205981345074657285914314790822834971406876320939546819884168266052674402333358419164733584390334150144382433090038936444734354313492325314058066832108466489076458278082266136814002829458256940764752 true .nil (.node 1173475364982359168181805048985323277392028159783944440994929193494912878547441469776187533163277101922830070403024266889765744547692195064087094601589126502432271035097998937817987416637 true .nil (.node 2142062278779003659208351540710966228525917331663254051984636726394735463678398529786364783597284463545903615010261392117850215931264661199450783785810728187076287012693852170474193066477531223441692290599591640275823263426473385932037249327005812660375124 true .nil .nil)))) .nil) .nil)) .nil) .nil))) .nil)
def atlas43Trie_6 : WordTrie := (.node 4620131368315126790 false (.node 457298018643142637054072183057624697023655112575474988738538808394044461291608141578434894933897438530888794813989 false (.node 3503361382996907550552209755254139400448887023620857384934376229231637241731653796913483000575720897406535385895751126207193567543949774951698619547370827956079170532631944233738507114775103 false (.node 8392194 true .nil (.node 29649108993573268511758147852740293105385718894621040200335143453035641534680602 true .nil .nil)) (.node 1368692903954134598151 false (.node 19490763254721014530765240438437387 true (.node 545263107 true .nil (.node 2091406978835722653988858643626422336152232094145987603571124010487319 true .nil .nil)) (.node 19811273050870861294285437449 false (.node 1856085057014743766905906206490363457894627819938113913363 false (.node 8392194 true .nil (.node 29169441243575834171152705982486976104009331921210150710441931228013300754778599460380 true .nil (.node 31089344112015005746910826425470798901750319652404384829148508459071478729921173392924 true .nil .nil))) (.node 385537 true (.node 550296894980 true .nil (.node 427521 true .nil .nil)) .nil)) .nil)) .nil)) (.node 279368977863102956576941180856835098170265291154960 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1395159280435266542172055579704096107205134 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722040843 true (.node 550296894980 true (.node 1299343104582599688810135689016843 false (.node 513 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1748153860430753372528138497819184948563974444205981345074657285914314790822834971406876320939546819884168266052674402333358419164733584390334150144382433090038936444734354313492325314058066832108466489076458278082266136814002829458256940764752 true .nil .nil)) (.node 1694359747290602595840355520880153274898061308432 false (.node 1856085057014743766905906206490363457894627819938113913363 false (.node 8392194 true .nil (.node 29169441243575834171152705982486976104009331921210150710441931228013300754778599460380 true .nil (.node 31089344112015005746910826425470798901750319652404384829148508459071478729921173392924 true .nil .nil))) (.node 415233 true (.node 550296894980 true .nil (.node 461313 true .nil .nil)) .nil)) .nil)) .nil) (.node 1649913756421799395012906468445110189687310 false (.node 8392194 true .nil (.node 39410425724315759946837386939886539615414029362504906027823100463148119933784379510941019187129377705422649019971110 true (.node 550296894980 true (.node 1768574188336919796986097141483813535183871478807501617953121960485457432 true .nil .nil) (.node 416257 true .nil .nil)) .nil)) (.node 296449 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) .nil)) (.node 518819385049356661508772903397553229894797506790441429709302520827929376903888120614733576334079002604683811 true .nil (.node 605752144129330914371301959048694030626586598311401709911745572055340939110424947308322318848022039349821141621109964327 true .nil (.node 808534660465931674248802414889773105684196441066100407984740367356818503419842241810219654370478827781097230716508074437699605068268324645376006881326662195 false (.node 24707477798582147652918209135410598674911167494156773717111048725 true .nil (.node 74767000082040605535815152365140614864156798954122728269939046357072603695843922655696603906077166219145897281256163270037574115778913771052612114500991494411031460748768721392820662382536965346881 true .nil .nil)) (.node 1092925110725512136700245945386941183945855781445620488237176442598339508134502682069181385025425903672405608016305517221106358266194971099541377983612377779018000612078550049179010110013 true (.node 513 false (.node 541081091 true (.node 1608508853923402192847356456183262927703535883665997918069268 true (.node 550296894980 true .nil .nil) .nil) (.node 360954726238724 true .nil .nil)) (.node 1630849968299827470003113540550023188581902 true .nil .nil)) .nil))))) .nil) (.node 518819385049356661508772903397553229894797506790441429709302520827929376903888120614733576334079002604683811 true .nil (.node 605752144129330914371301959048694030626586598311401709911745572055340939110424947308322318848022039349821141621109964327 true .nil .nil))) .nil) .nil)) .nil)
def atlas43Trie_7 : WordTrie := (.node 5326648808639166887728004807683211788 false (.node 19033948490938490752700430116362 false (.node 513 false (.node 808534660465931674248802414889773105684196441066100407984740367356818503419842241810219654370478827781097230716508074437699605068268324645376006881326662195 false (.node 24707477798582147652918209135410598674911167494156773717111047701 true (.node 545263107 true .nil .nil) (.node 25113772174280357424227198681043235224244567517714295069203 false (.node 904115622104581 true (.node 550296894980 true .nil .nil) (.node 3657894412187139855888760354163251924494442070953382637710506751643879865515766309319940495502984038452458317250799311488361175813305737774 true (.node 545263107 true .nil (.node 4167627745958753388576898082917135682286553149663104586208616187389456215239601142203750297201415740121687335946540373276973758630825976408105014085553715 true .nil .nil)) .nil)) .nil)) (.node 1092925110725512136700245945386941183945855781445620488237176442598339508134502682069181385025425903672405608016305517221106358266194971099541377983612377779018000612078550049179010108989 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809664411917305394363842100325181332889883205082767891 true (.node 513 false (.node 541081091 true (.node 2605762555924645894340239576057963496699056971681830015948476068584613115407259070269547528326688 true .nil .nil) (.node 469775520003735811945217869888411382096352449325177246001434460762393389626618520246585441390111 true .nil .nil)) (.node 1376058798131585542 true .nil .nil)) (.node 337863909425668 true .nil .nil)) .nil) (.node 337863909424644 true .nil .nil)) (.node 1555299728679492444995034733343146508 false (.node 8392194 true .nil (.node 57598401724126325563847751344139819273791214259326592928299115491390727306140741253796751612489438926010200199868924022961637719950790286734169009668890935171223094 true .nil .nil)) .nil)) .nil)) (.node 1376058798131379718 true (.node 550296894980 true (.node 1570809427699535611437233342639413002057494514544568435219 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659781071759888520321733562625771911847314216491285250666390110754808949700774003097140655219017600937751167526 true .nil (.node 17595945190404 false (.node 508901502585126104346494019909017866287585894017372549542760762680085632565799679554759318071081960161826 true .nil (.node 598966769849861597855550538102137609918453914033293697714256822489163548811365707937221832445093088160175026841075238 true .nil (.node 1755277963246536876817957387314229541385729003317605367999727572893888149552130291069511406810851291841904952541735152452793978112538299076584741175544117064344643426102398177888251892848228315426373100661872311750349730799166215053878142963280 true .nil .nil))) .nil))) (.node 479446110764548549954622219981015153972366145107105120463236761304877807903144953300127098427144880673 true .nil (.node 548800742120444819062616581206475253805373863099726444792116412181649406751821776367663699028431865424364238290469 true .nil (.node 732677981049556904947400432852112610536716012557590756772400909364493876827275630445298092112410624436590385726135947681478760103980256806769145676337 false (.node 8392194 true .nil (.node 16122381315 false (.node 518819385049356661508772903397553229894797506790441429709302520827929376903888120614733576334079002604683811 true .nil (.node 605752144129330914371301959048694030626586598311401709911745572055340939110424947308322318848022039349821141621109964327 true .nil .nil)) .nil)) (.node 989563601917508267686177452138318992126334186066946450634293584457119253263598160924275613712424167825668898624225388366967902521786593662083969566163791312978251073327492329379387 true (.node 550296894980 true .nil (.node 1630849968299827470003113540550023188581902 true .nil .nil)) .nil))))) .nil) (.node 1880658152215124702655656999554900861358286567981194200595 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) (.node 2762036542436363051803436037091148270101623033138321420769455192932133028256935571335252668815651527089699 true (.node 550296894980 true .nil (.node 462337 true .nil .nil)) .nil)) (.node 281089 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427699535611437233342639413002057494514544568435219 false (.node 563500254498309 true .nil (.node 479446110764548549954622219981015153972366145107105120463236761304877807903144953300127098427144880673 true .nil .nil)) .nil) .nil)) .nil) .nil))) .nil)) (.node 22305510482409290092612886552054728048512526 true .nil .nil)) .nil)
def atlas43Trie_8 : WordTrie := (.node 4620131368315126790 false (.node 272821267444436481033392554658191766975519654415 false (.node 537395715 false (.node 16122381315 false (.node 555535566572182431914165150683014057539056313272741404494039259894315421645979123232499249170721498106380835 true .nil (.node 656248349877853995690178777804491871326445315374578326252373859069137973826524950281870612313730089351182464785546493479 true .nil .nil)) (.node 17595945190404 false (.node 508901502585126104346494019909017866287585894017372549542760762680085632565799679554759318071081960161826 true .nil (.node 598966769849861597855550538102137609918453914033293697714256822489163548811365707937221832445093088160175026841075238 true .nil .nil)) .nil)) (.node 479446110764548549954622219981015153972366145107105120463236761304877807903144953300127098427144880673 true .nil (.node 548800742120444819062616581206475253805373863099726444792116412181649406751821776367663699028431865424364238290469 true .nil (.node 989563601917508267686177452138318992126334186066946450634293584457119253263598160924275613712424167825668898624225388366967902521786593662083969566163791312978251073327492329379387 true (.node 550296894980 true (.node 1570809427659572453952496539242691135563173002811177173523 false (.node 537395715 false (.node 8392194 true .nil (.node 33630076084996548226967011180955029136655437117796941840248528127013734767525984018648987571149495864866 true .nil (.node 35843573390862364142296664205325943047496181013936627627558070247162004074244030006631541544278049164834 true .nil .nil))) (.node 388275698790593821639230605923493342589155130878516798655567634768573255345204482189299229 true .nil .nil)) .nil) (.node 1630849968299827470003113540550023188581902 true .nil .nil)) .nil)))) (.node 358591457016665350655706861444047536130651782373510550834096660 true (.node 550296894980 true (.node 1608508853964324466111726942861506118993721111680971242694164 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1395159280435266542172055579704096107205134 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722104331 true (.node 550296894980 true .nil (.node 1730059967053744722425053413056299862261554482704 true .nil (.node 386561 true .nil .nil))) .nil)) (.node 518819385049356661508772903397553229894797506790441429709302520827929376903888120614733576334079002604683811 true .nil (.node 605752144129330914371301959048694030626586598311401709911745572055340939110424947308322318848022039349821141621109964327 true .nil (.node 808534660465931674248802414889773105684196441066100407984740367356818503419842241810219654370478827781097230716508074437699605068268324645376006881326662195 false (.node 24707477798582147652918209135410598674911167494156773717111048725 true .nil (.node 74767000082040605535815152365140614864156798954122728269939046357072603695843922655696603906077166219145897281256163270037574115778913771052612114500991494411031460748768721392820662382536965392961 true .nil .nil)) (.node 1092925110725512136700245945386941183945855781445620488237176442598339508134502682069181385025425903672405608016305517221106358266194971099541377983612377779018000612078550049179010110013 true (.node 550296894980 true (.node 1608508853923402192847356456183262927703535883665997918069268 true .nil .nil) (.node 1630849968299827470003113540550023188581902 true .nil .nil)) .nil))))) .nil) (.node 518819385049356661508772903397553229894797506790441429709302520827929376903888120614733576334079002604683811 true .nil (.node 605752144129330914371301959048694030626586598311401709911745572055340939110424947308322318848022039349821141621109964327 true .nil (.node 808534660465931674248802414889773105684196441066100407984740367356818503419842241810219654370478827781097230716508074437699605068268324645376006881326662195 false (.node 24707477798582147652918209135410598674911167494156773717111047701 true .nil (.node 25113772174280357424227198681043235224244567517714295069203 false (.node 904115622104581 true .nil (.node 3657894412187139855888760354163251924494442070953382637710506751643879865515766309319940495502984038452458317250799311488361175813305831982 true .nil .nil)) .nil)) .nil)))) .nil) .nil) .nil) .nil)) .nil)
def atlas43Trie_9 : WordTrie := (.node 4620131368315126790 false (.node 358591457016665350655706861444047536130651782373510550834096660 false (.node 884293016176136920257684739476149697584761079696836050955487545222981144 false (.node 3268466329302990172932799239425852681487869191655543245662099632667192489324553468328790994303805057772176301591971185379965947233220459952162771816640319572579933497420320674332968521278 true (.node 513 false (.node 541081091 true (.node 1608508853923402192847356456183262927703535883665997918069268 true .nil .nil) (.node 337863909424644 true .nil .nil)) (.node 1630849968299827470003113540550023188581902 true .nil .nil)) (.node 1376058798131439110 true (.node 550296894980 true (.node 1570809427699535611437233342639413002057494514544568435219 false (.node 563500254498309 true .nil (.node 479446110764548549954622219981015153972366145107105120463236761304877807903144953300127098427144880673 true .nil .nil)) .nil) (.node 1880658152215124702655656999554900861358286567981194317331 true .nil (.node 344577 true (.node 545263107 true .nil .nil) .nil))) .nil)) (.node 1880658152215124702655656999554900861358286567981194173971 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 8621596591391472187747163896756029782313054248406384511802428316055718182060953114112140422460204445034434084597286 true .nil (.node 14849 true .nil .nil)) .nil)) (.node 16357847990906328064437009830996934589657127044948710771774566087766391550927733501229646640939565881255331690622220008688134166942009562682527590207156141358774654963165132675819280970067663805209476836959878980421554386987405487546473133568875720519831836030364164118919341022658135882800855523198030230477879732956700266093996654 true .nil .nil)) .nil)) (.node 664807614719076203319072301810532570099538142166140491013205952929669278714148843140490187284578587808178739015168990891214304240722476 true (.node 550296894980 true (.node 1299343104582599688810135689016843 false (.node 513 false (.node 1173475364982359168181805048985323277392028159783944440994929193494912878547441469776187533163277101922830070403024266889765744547692195064087094601589126502432271035097998937817987416637 true .nil (.node 1337571069314801379783554034206815317619759163969001468808401919778364366775167789861324991417192959032290386299342796370761585463620454964646969094806139630488651047152617902394157249952099601984 true .nil .nil)) (.node 1776664966374990907534613768466558650657758095910691346 true (.node 513 false (.node 8392194 true .nil (.node 29649108993571583515091450937753126416942779940326515582211995067828519240207898 true .nil .nil)) (.node 2091406978835722653988858643626422336152232094145987603571124010487319 true .nil .nil)) .nil)) .nil) .nil) (.node 494681271697995735636397815899780874239624053996087162149583856648096543616966815277891474680351 false (.node 2858593017117440426864401975804404637240601041127375731032142303113207824759557595156760452586607398638209847980523032906856040106305638929294299184262443766347465271 false (.node 24707477798582147652918209135410598674911167494156773717112099349 true (.node 545263107 true .nil (.node 3593765281117060402900906880767741344953045999987669975172628765844296990907211002842453531345601739917861721257901727880470072875 true .nil .nil)) (.node 66406435978585958622324583058418858584698795292420603489059553755080495766173996487613994446325845051825844857835781607163929160844265529271854604679559451671687471574113334725709372 true .nil .nil)) (.node 2052194318681980306238132269057431594100108951559260584123090887190 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 6964470311512700143885717710145141005167698942090986258378999090641526158106599442353693 true .nil (.node 14849 true (.node 1608508853964324466111726942861506118993721111680971242694164 true .nil .nil) .nil)) .nil)) (.node 2332883461424639446774182825724854670424089066074691251601727554295645926976392731 true .nil .nil)) .nil)) (.node 559310140304338004252562590441842001979103185792592760159474878507610027723424954049807015096605866447488203300 true (.node 550296894980 true (.node 1025 false (.node 3777652367669360661789224769122096394237607016199910574000687784758364036926561587412094934136490956785837344447743085160023668848287779233704396977530032346490517509688 true .nil (.node 1914684695984188254351155331067588928829685473870700667145493077854373848766724004009370869224069109997750804536865434893528462528187806029666694749528223035192933635815314629926132077400727455708221157459060904390333453470295627 true .nil .nil)) .nil) .nil) .nil)))) .nil)
def atlas43Trie_10 : WordTrie := (.node 4302832643 false (.node 1074791427 false (.node 348059554817655411888005158133787495142755754574352 false (.node 24128396287677878567302938608799412768467937006012474333116948 false (.node 513 false (.node 1914684695984188254351155331067588928829685473870700667145493077854373848766724004009370869224069109997750804536865434893528462528187806029666694749528223035192933635815314629926132077400727455708221157459060904390333453470295627 true .nil (.node 2320105270631475196654185186492760421491461565667184764962060284590729869235604043306165619689131948034716784992001208533260592417110975992335622507317681882635125272811595671453888819385772212028585724396031517138213821051853706515707870799 true .nil .nil)) (.node 1436909120680503814 true (.node 550296894980 true .nil (.node 449025 true .nil .nil)) .nil)) (.node 25113772174280357424227198681043235224244567517714331468307 false (.node 537395715 false (.node 8392194 true .nil (.node 101767567022714286122088464098317784499798507881709013890365090594703501412230884164954977041761919484955679656856834862897608174405188592437046246387063614134616641921059659135250245337527343270657055555178575881844268715890611332081230 true .nil .nil)) (.node 1780613342887815129697770225646936535000498879186330682548980075287869048586686176911394150913747536499774092664969666628712435823096300940258182399429442919189466509719547113887054088233463998887346414652999474333531006537 true .nil (.node 2106846811939114503584457930611090257570824777269428889847391195078856820855767931705289618240250013516423408229258842996392148215101570404806285038103733587102515226352778163368303162587564980434945757146913691225418722953516856393293 true .nil (.node 4205255023666165754790474672415222493098232509098596084398048208957405794111884717362829027419236891691460927901348875556990029606397443559456064029318145463501627474303962204769478571521641887954043725778154986514288575186159199718332276923624177053519814038042762674371512068675803121218611268319074560613 true .nil .nil)))) .nil)) (.node 824130242922685218851963756968276880476556526591953255225876752061179442945616092656193459913579296796948558954071421969960 true (.node 550296894980 true (.node 2584774072073082856045199027620818046143216831638039821382537101850597946924419804125223079868726185786751364930566142504 true .nil .nil) .nil) (.node 3284780013911780276768143809734284841250246313214071049217769982658847521035424484409318280072122146768400564231204123770689114812354655445214360863811680080088953510688230952675507842476997385856900226688954702822758239239444598066407109017715513916456070186391985493168046861158898861663 true .nil .nil))) (.node 193696754724868 false (.node 203681377795 true (.node 550296894980 true (.node 1854484448084299063044308259131792737812443246677134795110695128843853770757658 true (.node 550296894980 true (.node 2350838323683122705429206184900269225775331247969064902556771031438303144767395516532092495913036132900671012 true .nil .nil) (.node 1730059967053744722425053413056299862261554482704 true .nil (.node 251393 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2350838323683122705429206184900269225775331247969064902556771031438303144767395516532092495913036132900671012 true .nil .nil) .nil)) .nil) .nil))) .nil) (.node 1376058798131342854 true (.node 550296894980 true .nil (.node 1880658152215124702655656999554900861358286567981194157587 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2710332057257735281785404775260318532875872547325596862861978719093397288866248738318792280124307204778202680503035584485264938 true .nil .nil) .nil)) .nil) (.node 236033 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 214529 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1854484448084299063044308259131792737812443246677134795110695128843853770827290 true (.node 550296894980 true (.node 2350838323683122705429206184900269225775331247969064902556771031438303144767395516532092495913036132900671012 true .nil .nil) (.node 1730059967053744722425053413056299862261554482704 true .nil (.node 318977 true (.node 545263107 true .nil .nil) .nil))) .nil) .nil)) .nil) .nil))) (.node 199754242 false (.node 563500254498309 true .nil (.node 304084685906693859078818011477523688801462604360532497 true (.node 550296894980 true (.node 2710332057257735281785404775260318532875872547325596862861978719093397288866248738318792280124307204778202680503035584485264938 true .nil .nil) .nil) .nil)) .nil)) .nil)) .nil)
def atlas43Trie_11 : WordTrie := (.node 4302832643 false (.node 303963558805851965817621238385996697023732162762877288235850828280971799 false (.node 927248433729908947296106708425534243411284816914563881917958359178442807431706 true (.node 550296894980 true .nil (.node 1555299728679492444995034733343146508 false (.node 8392194 true .nil (.node 32072139834989838059544204231705254621403366212617477717053999497459332389071419970082784627658272 true .nil (.node 34183095351103445501412086729491485868658997886165947586202359821926433072041315172031862675607072 true .nil .nil))) (.node 266753 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 1827586097122866803782244297589497454770303941388275218 true .nil .nil)) (.node 299953725356911108997948483445647463065743374 false (.node 254203932163 true (.node 550296894980 true (.node 3868315175384927705357141115701109440693164936722634909231235939236277506326486986123605861516059068919249453375949920262525102329891275434976613070444610781043471332233785 true (.node 545263107 true .nil (.node 2332883461424639446774182825724854670424089066074691251601727554295645926976392731 true .nil .nil)) .nil) (.node 1436909120680422918 true (.node 550296894980 true .nil (.node 3179822298988651004273113160009612205763425858063207292399409141897276131787998488028965341711284441330557218419812903 true .nil (.node 349697 true (.node 545263107 true .nil .nil) .nil))) (.node 289281 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 249037314 false (.node 563500254498309 true .nil (.node 642669826581449545593022064062911056873361860110760454737029652368701111730641610252394825584618984686458034218533 true (.node 550296894980 true (.node 1768574188365844681783014749207606754918911817553575611553267315506915864 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809705334190569764850520343516471518117898178407392787 true (.node 550296894980 true .nil .nil) (.node 1139616172195813840481774300471495770213477944828384227596734163913802971143087386396906746139295878701699191675236319146236035608434529348670038092244094203925512233646440304348731 true .nil .nil)) .nil) (.node 1139616172195813840481774300471495770213477944828384227596734163913802971143087386396906746139295878701699191675236319146236035608434529348670038092244094203925512233646440304348731 true .nil .nil)) (.node 1880658152215124702655656999554900861358286567981194323475 true .nil .nil)) .nil) (.node 3066781278071079392838340087549648424888259603442025380458482543369258829200622405555461619766159605644050923785766 true .nil .nil)) .nil)) .nil)) (.node 808534660465931674248802414889773105684196441066100407984740367356818503419842241810219654370478827781097230716508074437699605068268324645376006881326662195 false (.node 24707477798582147652918209135410598674911167494156773717111048725 true (.node 545263107 true .nil .nil) (.node 24525168138945661547096873711956284398676335466517866002 false (.node 316541839875 true (.node 545263107 true .nil .nil) (.node 302593 false (.node 926106927289861 true .nil (.node 3657894412187139855888760354163251924494442070953382637710506751643879865515766309319940495502984038452458317250799311488361175813305740846 true (.node 545263107 true .nil (.node 4167627745958753388576898082917135682286553149663104586208616187389456215239601142203750297201415740121687335946540373276973758630825976408105014085553715 true .nil .nil)) .nil)) .nil)) .nil)) (.node 1092925110725512136700245945386941183945855781445620488237176442598339508134502682069181385025425903672405608016305517221106358266194971099541377983612377779018000612078550049179010110013 true (.node 513 false (.node 541081091 true (.node 1025 false (.node 1570809664411917305394363842100325181332889883205082767891 true (.node 550296894980 true .nil .nil) (.node 360954726238724 true .nil .nil)) .nil) (.node 360954726238724 true .nil .nil)) .nil) (.node 672545140622593962321090973984902458531167703409932220673516370302173215088670786593008808347175259107362 false (.node 373533096451 true .nil (.node 411436756844270397165063 true .nil .nil)) (.node 337863909425668 true .nil .nil)))))) (.node 5121 false (.node 8705 false (.node 577024252557921798 true .nil (.node 17324546 true (.node 550296894980 true .nil (.node 31233 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 17921 false (.node 577024252557921798 true .nil (.node 24673794 true (.node 550296894980 true .nil (.node 40449 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 25089 false (.node 577024252557921798 true .nil (.node 34120194 true (.node 550296894980 true .nil (.node 47617 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 34305 false (.node 577024252557921798 true .nil (.node 43564546 true (.node 550296894980 true .nil (.node 55809 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 43521 false (.node 577024252557921798 true .nil (.node 50912770 true (.node 550296894980 true .nil (.node 65025 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 50689 false (.node 577024252557921798 true .nil (.node 59310594 true (.node 550296894980 true .nil (.node 75265 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 58881 false (.node 577024252557921798 true .nil (.node 68758018 true (.node 550296894980 true .nil (.node 85505 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 68097 false (.node 577024252557921798 true .nil (.node 79254018 true (.node 550296894980 true .nil (.node 95745 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 78337 false (.node 577024252557921798 true .nil (.node 89750018 true (.node 550296894980 true .nil (.node 105985 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 88577 false (.node 577024252557921798 true .nil (.node 100246018 true .nil .nil)) .nil)))))))))) .nil))
def atlas43Trie_12 : WordTrie := (.node 5121 false (.node 92978913795 false (.node 550296894980 true .nil (.node 116225 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) (.node 98817 false (.node 577024252557921798 true .nil (.node 110742018 true (.node 550296894980 true .nil (.node 126465 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 109057 false (.node 577024252557921798 true .nil (.node 121238018 true (.node 550296894980 true .nil (.node 136705 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 119297 false (.node 577024252557921798 true .nil (.node 131734018 true (.node 550296894980 true .nil (.node 146945 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 129537 false (.node 577024252557921798 true .nil (.node 142230018 true (.node 550296894980 true .nil (.node 156161 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 139777 false (.node 577024252557921798 true .nil (.node 152724994 true (.node 550296894980 true .nil (.node 164353 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 150017 false (.node 577024252557921798 true .nil (.node 162170370 true (.node 550296894980 true .nil (.node 171521 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) .nil))))))) (.node 19033948490938490752700430110218 true (.node 550296894980 true (.node 1428642851986395147600458025029199232489951759 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722019339 true (.node 550296894980 true (.node 1299343104582599688810135689016843 false (.node 513 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1748153860430753372528138497819184948563974444205981345074657285914314790822834971406876320939546819884168266052674402333358419164733584390334150144382433090038936444734354313492325314058066832108466489076458278082266136814002829458256940764752 true .nil .nil)) (.node 1694359747290602595840355520880153274898061266448 false (.node 1856085057014743766905906206490363457894627819938113913363 false (.node 8392194 true .nil (.node 29169441243575834171152705982486976104009331921210150710441931228013300754778599460380 true .nil (.node 17595945190404 false (.node 355436760896874331101101416316598101042387835965572803113791519398048042520 true .nil (.node 1748153860430753372528138497819184948563974444205981345074657285914314790822834971406876320939546819884168266052674402333358419164733584390334150144382433090038936444734354313492325314058066832108466489076458278082266136814002829458256940764752 true .nil .nil)) .nil))) (.node 366081 true (.node 550296894980 true (.node 1768574188307994912189435316524058217294353129665505224465604636131200536 true .nil .nil) (.node 406017 true .nil .nil)) .nil)) .nil)) .nil) (.node 1649913756421799395012906468445110189687310 false (.node 8392194 true .nil (.node 39410425724315759946837386939886539615414029362504906027823100463148119933784379510941019187129377705422649019929126 true (.node 550296894980 true (.node 1768574188336919796986097141483813535183871478807501617953121960485457432 true .nil .nil) (.node 5262417070897665255627351363409387666574111148348808551045069736087318594228742458699758246563356633204599588081178805810547766883531129825250144665884421120040379265770497897538710077 true .nil (.node 367105 true (.node 545263107 true .nil .nil) .nil))) .nil)) (.node 275969 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 2350838323683122705429206184900269225775331247969064902556771031438303144767395516532092495913036132900671012 true .nil .nil) .nil)) .nil) .nil))) .nil)) .nil) (.node 1376058798131362310 true (.node 550296894980 true (.node 1570809427699535611437233342639413002057494514544568435219 false (.node 537395715 false (.node 8392194 true .nil (.node 16122381315 false (.node 555535566572182431914165150683014057539056313272741404494039259894315421645979123232499249170721498106380835 true .nil (.node 656248349877853995690178777804491871326445315374578326252373859069137973826524950281870612313730089351182464785546493479 true .nil .nil)) (.node 17595945190404 false (.node 508901502585126104346494019909017866287585894017372549542760762680085632565799679554759318071081960161826 true .nil (.node 598966769849861597855550538102137609918453914033293697714256822489163548811365707937221832445093088160175026841075238 true .nil (.node 1755277963246536876817957387314229541385729003317605367999727572893888149552130291069511406810851291841904952541735152452793978112538299076584741175544117064344643426102398177888251892848228315426373100661872311750349730799166215053878142963280 true .nil .nil))) .nil))) (.node 479446110764548549954622219981015153972366145107105120463236761304877807903144953300127098427144880673 true .nil (.node 548800742120444819062616581206475253805373863099726444792116412181649406751821776367663699028431865424364238290469 true .nil (.node 768268546657020181162125356278336832706147529583588285373377055937783531388037371469808892234863082929222200303168727476054272354791201761414763696667758131 true .nil .nil)))) .nil) .nil) .nil)) .nil))
def atlas43Trie_13 : WordTrie := (.node 16122381315 false (.node 207980306721359770897927 false (.node 1376058798131362310 false (.node 3499400747371303464147293861178362718092178312542549227022920419650005161022571516787879741262191399042241858812053549462562688365346217712382598930432761560206638660538448334853794757994816574368927871642783223460204548706718792827220436939707986 true (.node 513 false (.node 541081091 true (.node 1570809427659572453952496539242691135563173002811177173523 false (.node 563500254498309 true .nil (.node 388275698790593821639230605923493342589155130878516798655567634768573255345204482189299229 true .nil .nil)) .nil) (.node 8818843866919818795879119667168542760818864587141420904246456848067514845389641971759773976200978541898353744490162409989412205777110212442731813466318833868601097373786233069440409407554793516638884157863493154076714199829537804110891682469199965537620045851089728935934056039185257346557956252763792273084040356713106121898232390348584039868396108533462321082870342008605331084988549276418121474415078444711218393402449071757 true .nil .nil)) (.node 1555299728679492444995034733343146508 false (.node 8392194 true .nil (.node 32072139834989838059544204231705254621403366212617477717053999497459332389071419970082784627658272 true .nil (.node 34183095351103445501412086729491485868658997886165947586202359821926433072041315172031862675607072 true .nil .nil))) .nil)) (.node 1880658152215124702655656999554900861358286567981194180115 true (.node 513 false (.node 8392194 true .nil (.node 16385 false (.node 8222195235625717342135585686450986654580168007284531127741268459373205358563378444094660394982484976583195172 false (.node 1975171129540953785086882824266357702367313654406945059161247253 true .nil (.node 454145 true .nil .nil)) (.node 14849 true .nil .nil)) .nil)) (.node 2762036542436363051803436037091148270101623033138321420769455192932133028256935571335252668815651527040547 true (.node 550296894980 true (.node 1768574188336919796986097141483813535183871478807501617953121960485457432 true .nil .nil) (.node 4200667376722325038653075755819033441340865179655240990070608785530555123086865397531088712565590360417870355998909156494615266354649523667701777842225286708 true .nil (.node 407041 true .nil .nil))) .nil)) (.node 259585 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1570809427699535611437233342639413002057494514544568435219 false (.node 537395715 false (.node 8392194 true .nil (.node 36976659781071759888520321733562625771911847314216491285250666390110754808949700774003097140655219017600937751167526 true .nil (.node 39410425724356123522976221504040418493533985899487433877870432715659014342919254991338368103418902907788205123912230 true .nil .nil))) (.node 479446110764548549954622219981015153972366145107105120463236761304877807903144953300127098427144880673 true .nil (.node 548800742120444819062616581206475253805373863099726444792116412181649406751821776367663699028431865424364238290469 true .nil (.node 768268546657020181162125356278336832706147529583588285373377055937783531388037371469808892234863082929222200303168727476054272354791201761414763696667758131 true .nil .nil)))) .nil) .nil)) .nil) .nil))) (.node 220673 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851986395147600458025029199232489951759 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722094091 true (.node 550296894980 true (.node 2350838323683122705429206184900269225775331247969064902556771031438303144767395516532092495913036132900671012 true .nil .nil) (.node 1730059967053744722425053413056299862261554482704 true .nil (.node 369153 true (.node 545263107 true .nil .nil) .nil))) .nil)) .nil) .nil)) .nil) .nil)) (.node 322072860180324785181320016872963311853184161486238225 true (.node 550296894980 true (.node 35108948200186696646651282213150444495459683690438246415012730738170954828956979544987091573861817259423061940477971178387995147336197489491032311611762897327043010598866103290215293190251315464100285010815857756516651712287761391653008779227522492769767805553335744228886889639708076681767135605381503837096804344307978277209847895618733933263453577784712746838607991677640006289261602285372267311791956023286090059521111974732155192550083631538769558 true .nil .nil) .nil) .nil)) .nil)
def atlas43Trie_14 : WordTrie := (.node 16122381315 false (.node 322072860180324785181320016872963311853184161486238225 false (.node 2126642999438507713121662593944919987480329074545611350304173923099772816939408110628526281665641713246689071650427992955063764736608476782943511132974650225629458511084216132245001789 true .nil (.node 1436909120680457734 true (.node 550296894980 true .nil (.node 399873 true .nil .nil)) (.node 307713 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil))) (.node 1330447468548844531460417669823307816759133009847285152646903502672826222432826762997289973814261318911077420032360930652964000827674211487549322385022917778699533739664451131155155903627549712241745920814162453987185224 true .nil .nil)) (.node 17595945190404 false (.node 187093234142724 false (.node 577024252557921798 true .nil (.node 194708994 true (.node 550296894980 true .nil (.node 203265 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 369611252786797391317952832158925398587016642077180938270948134176895271448 false (.node 19490763254721014530765240439389707 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851986395147600458025029199232489951759 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722180107 true (.node 550296894980 true .nil (.node 464385 true .nil .nil)) .nil)) .nil) .nil)) .nil) (.node 20286743604091761965367503342090 true (.node 550296894980 true .nil (.node 265729 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 294360833695601186367763616701547857030903310 false (.node 577024252557921798 true .nil (.node 244047362 true (.node 550296894980 true .nil (.node 270849 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 2706013395729749415927059785555642267015438361035147335779789268770808806100003288576943221958829951067205455739625022000275639484302781869509254459427117249635281553504671951527722313848628189907740017823193116865154059607246727383864953020036816331056412046193004491944341230655535877833142321021792145053245031 true .nil (.node 1015837926872547188465205403056226467847573101470910678114072820571399151716516163474081387558453703549602242985032874264389934329975173776676411366180072651284283958 false (.node 24707477798582147652918209135410598674911167494156773717112098325 true (.node 545263107 true .nil .nil) (.node 25716502706463086002408651449388272869626437138139475778336276 true (.node 550296894980 true .nil (.node 431617 true .nil .nil)) .nil)) (.node 636639200514763933550888769914035296946231541286256848404111373348509424253443050235453814469759359841826 false (.node 577024252557921798 true .nil (.node 360579586 true (.node 550296894980 true .nil (.node 437761 true .nil .nil)) .nil)) (.node 899827014003217349915409441862539797749931241026212546045730108306877772041589330826878434025899078745561640298664707566098320518007526096430 true (.node 550296894980 true .nil (.node 400897 true .nil .nil)) (.node 341165668682244 true (.node 550296894980 true .nil (.node 421377 true .nil .nil)) (.node 1212267507686365324288735116615477585245364517395219066266832736082736575988158221480100195112369828984228544046959412643229995059099932741936241431087126858292 true .nil .nil))))))))) (.node 187093234137604 false (.node 577024252557921798 true .nil (.node 187359746 true (.node 550296894980 true .nil (.node 197121 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 198345476838446597 false (.node 577024252557921798 true .nil (.node 197856770 true (.node 550296894980 true .nil (.node 206337 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 369611252786797391317952832158925398587016642077180938270948134176895271448 false (.node 19490763254721014530765240439375371 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1428642851986395147600458025029199232489951759 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722136075 true (.node 550296894980 true .nil (.node 1730059967053744722425053413056299862261554482704 true .nil (.node 418305 true .nil .nil))) .nil)) .nil) .nil)) .nil) (.node 20286743604091761965367493888522 true (.node 550296894980 true .nil (.node 247297 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 294360833695601186367763616701547857030895118 false (.node 577024252557921798 true .nil (.node 231448066 true (.node 550296894980 true .nil (.node 252417 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 307152614765476975613899247048343002179321429519 false (.node 577024252557921798 true .nil (.node 247195138 true (.node 550296894980 true .nil (.node 271873 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true .nil .nil)) .nil) .nil)) .nil)) (.node 1644488545285462712289974838407317797979685655259921908232753766386245484202733795968595492294961930523301462251436502704815245036430097714547363334690226509279750621768898866459801786314764205704732618589302767865184860126850929581354259636281672274 false (.node 24707477798582147652918209135410598674911167494156773717112139285 true .nil (.node 25716502706463086002408651449388272869626437138139475824515604 true .nil .nil)) (.node 1330447468548844531460417669823307816759133009847285152646903502672826222432826762997289973814261318911077420032360930652964000827674211487549322385022917777073312766828398717606905954864556968655441785516151504308602440 true .nil .nil)))))))))
def atlas43Trie_15 : WordTrie := (.node 808534660465931674248802414889773105684196441066100407984740367356818503419842241810219654370478827781097230716508074437699605068268324645376006881326662195 false (.node 24707477798582147652918209135410598674911167494156773717111014933 false (.node 545263107 true .nil (.node 4043171412655286797694976498260407058644527733475812798009984590531614577390353094887029619506012627795282050787239283443132655889727992030482992 true .nil .nil)) (.node 25113772174280357424227198681043235224244567517714295050771 false (.node 3657894412187139855888760354163251924494442070953382637710506751643879865515766309319940495502984038452458317250799311488361175813305716270 true (.node 513 false (.node 8392194 true .nil (.node 57598401724126325563847751344139819273791214259326592928299115491390727306140741253796751612489438926010200199868924022961637719950790286734169009668890935171223094 true .nil .nil)) (.node 4167627745958753388576898082917135682286553149663104586208616187389456215239601142203750297201415740121687335946540373276973758630825976408105014085553715 true .nil .nil)) (.node 300545 true (.node 550296894980 true (.node 3124800113588237419252383276384570837348179178067784371918855500216778484459207341129339320016063026253110086543347196257117829976118571833221680 true (.node 550296894980 true .nil .nil) .nil) (.node 315905 true (.node 545263107 true .nil .nil) .nil)) .nil)) .nil)) (.node 940410128494749828756587581067196978973412733956380178520030617984708589588569083196028969100472491783685695157384245414499038893184613683428686131167911622454925049360952 true .nil (.node 1092925110725512136700245945386941183945855781445620488237176442598339508134502682069181385025425903672405608016305517221106358266194971099541377983612377779018000612078550049179010092605 true (.node 550296894980 true (.node 1608508853923402192847356456183262927703535883665997918069268 true (.node 550296894980 true (.node 1428642851986395147600458025029199232489951759 false (.node 2595666509429659603722249545622155898175115905997342035762507436245187782896752090896614209064824980810292868527559473138101919368687198816508740334575956015154466359 true .nil (.node 1527711670810608429880539722226187 true .nil .nil)) .nil) (.node 1376058798131538438 true (.node 550296894980 true .nil (.node 466433 true .nil .nil)) .nil)) .nil) (.node 297473 true (.node 513 false (.node 8392194 true .nil (.node 16792066 true (.node 1608508853923402192847356456183262927703535883665997918069268 true .nil .nil) .nil)) .nil) .nil)) (.node 1015837926872547188465205403056226467847573101470910678114072820571399151716516163474081387558453703549602242985032874264389934329975173776676411366180072651284283958 false (.node 24707477798582147652918209135410598674911167494156773717112064533 true (.node 545263107 true .nil .nil) (.node 25716502706463086002408651449388272869626437138139475753125396 true (.node 550296894980 true .nil (.node 389633 true .nil .nil)) .nil)) (.node 636639200514763933550888769914035296946231541286256848404111373348509424253443050235453814469759359822370 false (.node 577024252557921798 true .nil (.node 332225026 true (.node 550296894980 true .nil (.node 392705 true .nil .nil)) .nil)) (.node 688686223997536217416797157360540117535915728291770593969680763189425372250798885471241019747507465326231075 false (.node 577024252557921798 true .nil (.node 363727362 true (.node 550296894980 true .nil (.node 438785 true .nil .nil)) .nil)) (.node 899827014003217349915409441862539797749931241026212546045730108306877772041589330826878434025899078745561640298664707566098320518007526064686 true (.node 550296894980 true .nil (.node 358913 true (.node 545263107 true .nil .nil) .nil)) (.node 337863909383684 true (.node 545263107 true .nil .nil) (.node 341165668640260 true (.node 550296894980 true (.node 3124800113588237419252383276384570837348179178067784371918855500216778484459207341129339320016063026253110086543347196257117829976118571833221680 true .nil .nil) (.node 378369 true .nil .nil)) (.node 1212267507686365324288735116615477585245364517395219066266832736082736575988158221480100195112369828984228544046959412643229995059099932741936241431087126816308 true (.node 550296894980 true .nil (.node 443905 true .nil .nil)) (.node 4973829874323356427273246752483845379494373429053151003136427107190398732316566226093476396534496774712418773315380601499830227604043652347005878835281266848968132252228418933423220090863037985463235663265047502358176332532768475600984969269974627108098240715268627821042959937803419088370186679233193729540755604170427253355 true .nil .nil)))))))))))

def atlas43Trie : Fin 16 → WordTrie
  | ⟨0, _⟩ => atlas43Trie_0
  | ⟨1, _⟩ => atlas43Trie_1
  | ⟨2, _⟩ => atlas43Trie_2
  | ⟨3, _⟩ => atlas43Trie_3
  | ⟨4, _⟩ => atlas43Trie_4
  | ⟨5, _⟩ => atlas43Trie_5
  | ⟨6, _⟩ => atlas43Trie_6
  | ⟨7, _⟩ => atlas43Trie_7
  | ⟨8, _⟩ => atlas43Trie_8
  | ⟨9, _⟩ => atlas43Trie_9
  | ⟨10, _⟩ => atlas43Trie_10
  | ⟨11, _⟩ => atlas43Trie_11
  | ⟨12, _⟩ => atlas43Trie_12
  | ⟨13, _⟩ => atlas43Trie_13
  | ⟨14, _⟩ => atlas43Trie_14
  | ⟨15, _⟩ => atlas43Trie_15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def W_Atlas43 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas43Trie c) ∧ w = decWord ns
def B_Atlas43 (w : Word) : Prop := ∃ (c : Fin 16) (ns : List Nat), TrieMem ns (atlas43Trie c) ∧ w = invWord (decWord ns)

theorem Atlas43_inv_iff (w : Word) : B_Atlas43 w ↔ W_Atlas43 (invWord w) := by
  constructor
  · rintro ⟨c, ns, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, ns, hm, rfl⟩
  · rintro ⟨c, ns, hm, hw⟩; exact ⟨c, ns, hm, by rw [← hw, invWord_invWord]⟩

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem atlas43Trie_0_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_0 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_1_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_1 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_2_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_2 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_3_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_3 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_4_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_4 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_5_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_5 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_6_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_6 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_7_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_7 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_8_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_8 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_9_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_9 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_10_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_10 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_11_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_11 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_12_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_12 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_13_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_13 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_14_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_14 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true
private theorem atlas43Trie_15_ok : checkTrie33 m4_15 atlas43EntryNat atlas43Trie_15 true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true := Eq.refl true

private theorem atlas43Trie_all_ok : ∀ c : Fin 16, checkTrie33 m4_15 atlas43EntryNat (atlas43Trie c) true [0] (some (Int.ofNat 1, Int.ofNat 0, Int.ofNat 0)) m4_1 false [] = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas43Trie_0_ok
    | 1, _ => exact atlas43Trie_1_ok
    | 2, _ => exact atlas43Trie_2_ok
    | 3, _ => exact atlas43Trie_3_ok
    | 4, _ => exact atlas43Trie_4_ok
    | 5, _ => exact atlas43Trie_5_ok
    | 6, _ => exact atlas43Trie_6_ok
    | 7, _ => exact atlas43Trie_7_ok
    | 8, _ => exact atlas43Trie_8_ok
    | 9, _ => exact atlas43Trie_9_ok
    | 10, _ => exact atlas43Trie_10_ok
    | 11, _ => exact atlas43Trie_11_ok
    | 12, _ => exact atlas43Trie_12_ok
    | 13, _ => exact atlas43Trie_13_ok
    | 14, _ => exact atlas43Trie_14_ok
    | 15, _ => exact atlas43Trie_15_ok
    | _ + 16, h => exact False.elim (by omega)

private theorem h7_W_in_Atlas43 : ∀ i : Fin 7, W_Atlas43 (atlas43H7U i ++ atlas43H7V i)
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, _, (TrieMem.here _ _ _), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨3, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨15, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨4, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))))))))), by rfl⟩
  | ⟨_ + 7, h⟩ => False.elim (by omega)

private theorem h7_B_in_Atlas43 : ∀ i j : Fin 7, Atlas43H7Edge i j → B_Atlas43 (atlas43H7U i ++ atlas43H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))), by rfl⟩
  · exact ⟨⟨11, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  · exact ⟨⟨7, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  · exact ⟨⟨2, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _)))))), by rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.here _ _ _))))))), by rfl⟩
  · exact ⟨⟨7, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨0, by decide⟩, _, (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _))))))))), by rfl⟩
  · exact ⟨⟨11, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))), by rfl⟩
  · exact ⟨⟨7, by decide⟩, _, (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.child _ _ _ _ _ (TrieMem.sib _ _ _ _ _ (TrieMem.here _ _ _)))))))))))), by rfl⟩
end

/-- `[机证]` 43RD ATLAS FAMILY CROWN JEWEL (`Asym_L17R4_zc4e1_zc16e14(2611)`, `106`c / `131` AST, `1,678` UNFILTERED WORDS):
    FIRST `e14`-CONTAINING DORMANT-`e14` SIDE-A SHARP ONSET: over EVERY `[OrderedFieldK K]`,
    `(W_Atlas43, B_Atlas43)` is `P_d`-sound and satisfies EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`
    with 100% constructive foundations! -/
theorem theorem_Atlas43_AsymL17R4Zc4E1Zc16E14_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymL17R4Zc4E1Zc16E14.isClosed 0 = true ∧
    utAsymL17R4Zc4E1Zc16E14.astSize = 131 ∧
    (∀ w, B_Atlas43 w ↔ W_Atlas43 (invWord w)) ∧
    (∀ w, W_Atlas43 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas43 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas43 B_Atlas43) ∧
    SignedPromiseCertifies (atlas43Rep3 K) W_Atlas43 B_Atlas43 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas43 B_Atlas43) ∧
    NonNegPromiseCertifies (decNfaToNonNeg K atlas43NFA4Dec) W_Atlas43 B_Atlas43 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas43 B_Atlas43) ∧
    NFAPromiseCertifies atlas43NFA4 W_Atlas43 B_Atlas43 := by
  have hlb := theorem_Atlas43H7_universal_lower_bounds K W_Atlas43 B_Atlas43 atlas43H7U atlas43H7V h7_W_in_Atlas43 h7_B_in_Atlas43
  have hnfa : NFAPromiseCertifies atlas43NFA4 W_Atlas43 B_Atlas43 := by
    constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie33_sound m4_15 atlas43EntryNat rfl rfl atlas43EntryNat_inv_sound (atlas43Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_15 (fun k => (atlas43EntryNat k).nfaOp) ns hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie33_sound m4_15 atlas43EntryNat rfl rfl atlas43EntryNat_inv_sound (atlas43Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_15 (fun k => (atlas43EntryNat k).nfaOp) (invWordNat ns) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utAsymL17R4Zc4E1Zc16E14_isClosed, utAsymL17R4Zc4E1Zc16E14_astSize, Atlas43_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_decNfa_compiles_to_nonneg K atlas43NFA4Dec W_Atlas43 B_Atlas43 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrie33_sound m4_15 atlas43EntryNat rfl rfl atlas43EntryNat_inv_sound (atlas43Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, ns, hmem, rfl⟩
    have hc := checkTrie33_sound m4_15 atlas43EntryNat rfl rfl atlas43EntryNat_inv_sound (atlas43Trie_all_ok c) hmem
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie33_sound m4_15 atlas43EntryNat rfl rfl atlas43EntryNat_inv_sound (atlas43Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas43Rep3 atlas43MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (atlas43EntryNat k).matOp.toMat3Op) ns hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, ns, hmem, rfl⟩
      have hc := checkTrie33_sound m4_15 atlas43EntryNat rfl rfl atlas43EntryNat_inv_sound (atlas43Trie_all_ok c) hmem
      have hpd := pd_of_checkPdNatWord hc.1
      unfold atlas43Rep3 atlas43MatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (atlas43EntryNat k).matOp.toMat3Op) (invWordNat ns) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

end Track74A1Atlas43SideA
