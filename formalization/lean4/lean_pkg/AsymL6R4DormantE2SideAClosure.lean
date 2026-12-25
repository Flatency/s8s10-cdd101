/-!
# Sprint 63E Pillar 2A (19th Atlas Family — HISTORIC FIRST `e2`-CONTAINING SIDE-A ONSET FAMILY!)
# + Pillar 1 (`W = 884` `pre_K4` `Z26` Bottleneck):
# `Asym_L6R4_n4e1_n4e2(2512)` (`64`c / `79` AST, `1,800` Unfiltered Words)
# Exact Side-A Closure `r_K = 3 < 4 = r_+ = r_NFA` Over Every `[OrderedFieldK K]` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* **HISTORIC SCIENTIFIC MILESTONE**: Machine-proves that syntactic `e2` presence alone does NOT
  force `r_K = 4`! In `utAsymL6R4N4E1N4E2 = ((L_6 x)(R_4 y))[x := n4_e1, y := n4_e2]`, the `L_6(n4_e1)`
  branch triggers `H_7` onset BEFORE `R_4(n4_e2)` activates its `e2` core, yielding EXACT Side A
  `r_K = 3 < 4 = r_+ = r_NFA` across all `900` pos + `900` neg = `1,800` unfiltered words over
  EVERY `[OrderedFieldK K]`, with exact order-4 `SL_3(Z)` relation `M[-1]^4 = I_3` (`rfl`).
* Also machine-proves Sprint 63E Pillar 1's universal Boolean-rank `>= 3` obstruction
  `theorem_CplH7jK1_W884_Z26_boolRank_ge_3` on `W[867]`'s newly discovered `26`-letter
  upper-triangular fooling block `Z26` inside `Cpl_H7jK1_n4e1(2373)` (`W = 884`, `pre_K4`),
  newly forcing `boolRank >= 3` on `{-43, -7, 94}` (violated by `w790` on letter `94`).
-/

namespace Track63EAsymL6R4SideA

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
-- FAST ZERO-MUL `FastMat3Op` + WEIGHTED-BST + `revKilled` KERNEL ACCELERATOR
-- ============================================================================

inductive FastMat3Op where
  | id | zero | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12 | s13 | s14 | s15 | s16 | s17 | s18
  | mat (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Int)

def FastMat3Op.toMat3Op : FastMat3Op → Mat3Op
  | .id => .id
  | .zero => .zero
  | .s1 => .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0)
  | .s2 => .mat (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s3 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s4 => .mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)
  | .s5 => .mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0)
  | .s6 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s7 => .mat (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 3)
  | .s8 => .mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1)
  | .s9 => .mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 4) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1)
  | .s10 => .mat (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 2)
  | .s11 => .mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s12 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s13 => .mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
  | .s14 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 1)
  | .s15 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s16 => .mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1)
  | .s17 => .mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)
  | .s18 => .mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0)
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
      | .s2 => withStrictInt (Int.neg v0) fun u1 => withStrictInt (Int.sub v2 (Int.add v0 v1)) fun u2 => some (v1, u1, u2)
      | .s3 => withStrictInt (Int.add v0 v1) fun u0 => some (u0, v1, v2)
      | .s4 => withStrictInt (Int.sub (Int.add v1 v2) v0) fun u1 => withStrictInt (Int.sub v2 v0) fun u2 => some (v0, u1, u2)
      | .s5 => withStrictInt (Int.sub (Int.sub v1 v0) v2) fun u1 => some (v0, u1, v1)
      | .s6 => withStrictInt (Int.add v0 v1) fun u0 => withStrictInt (Int.sub v2 v0) fun u2 => some (u0, v1, u2)
      | .s7 => withStrictInt (Int.add v2 v2) fun d2 => withStrictInt (Int.sub v1 d2) fun u0 => withStrictInt (Int.sub (Int.sub (Int.add v1 v1) v0) (Int.add d2 d2)) fun u2 => some (u0, v2, u2)
      | .s8 => withStrictInt (Int.neg v2) fun u0 => withStrictInt (Int.add v0 v2) fun u2 => withStrictInt (Int.add u2 v1) fun u1 => some (u0, u1, u2)
      | .s9 => withStrictInt (Int.sub (Int.sub v2 v0) (Int.mul v1 (Int.ofNat 3))) fun u0 => withStrictInt (Int.sub v2 (Int.mul v1 (Int.ofNat 5))) fun u2 => some (u0, v1, u2)
      | .s10 => withStrictInt (Int.add v0 v1) fun t => withStrictInt (Int.mul t (Int.ofNat 3)) fun t3 => withStrictInt (Int.sub t3 (Int.add v2 v2)) fun u0 => withStrictInt (Int.sub v2 t) fun u1 => withStrictInt (Int.sub (Int.add t3 v1) (Int.mul v2 (Int.ofNat 3))) fun u2 => some (u0, u1, u2)
      | .s11 => withStrictInt (Int.add v0 v1) fun u1 => some (v0, u1, v2)
      | .s12 => withStrictInt (Int.sub v0 v1) fun u0 => withStrictInt (Int.sub (Int.add v2 v1) v0) fun u2 => some (u0, v1, u2)
      | .s13 => withStrictInt (Int.sub v2 v1) fun u0 => withStrictInt (Int.add v0 v2) fun u1 => withStrictInt (Int.sub (Int.add v2 v2) v1) fun u2 => some (u0, u1, u2)
      | .s14 => withStrictInt (Int.sub (Int.add v0 v1) (Int.add v2 v2)) fun u2 => some (v0, v2, u2)
      | .s15 => withStrictInt (Int.add v0 v1) fun u0 => withStrictInt (Int.add u0 v2) fun u2 => some (u0, v1, u2)
      | .s16 => withStrictInt (Int.sub (Int.sub v1 v0) v2) fun u0 => withStrictInt (Int.sub v2 v1) fun u1 => withStrictInt (Int.add (Int.add v0 v1) v2) fun u2 => some (u0, u1, u2)
      | .s17 => withStrictInt (Int.sub v1 v0) fun u1 => withStrictInt (Int.add v0 v2) fun u2 => some (v0, u1, u2)
      | .s18 => withStrictInt (Int.add (Int.sub v0 v1) v2) fun u0 => withStrictInt (Int.sub v1 v2) fun u1 => withStrictInt (Int.sub v1 v0) fun u2 => some (u0, u1, u2)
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
      int_add_eq, int_sub_eq, int_mul_eq, int_neg_eq, int_ofNat_eq, int_negSucc_eq,
      Int.add_mul] <;> try rfl
    all_goals exact congrArg some (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

def fastStep63 (k : Nat) (s : Stack) : Stack :=
  match k with
  | 1 => fastAtomNeg 1 s
  | 2 => fastAtomPos 1 s
  | _ => fastStep55 k s

theorem fastStep63_eq (k : Nat) (s : Stack) : fastStep63 k s = stepLetter (decLetter k) s := by
  cases k with
  | zero => exact fastStep55_eq 0 s
  | succ k1 => cases k1 with
    | zero => simp [fastStep63, decLetter, stepLetter, fastAtomNeg_eq]
    | succ k2 => cases k2 with
      | zero => simp [fastStep63, decLetter, stepLetter, fastAtomPos_eq]
      | succ _ => unfold fastStep63; exact fastStep55_eq _ s

def invNatFast63 (k : Nat) : Nat :=
  match k with
  | 1 => 2
  | 2 => 1
  | _ => invNatStrict k

theorem invNatFast63_eq (k : Nat) : invNatFast63 k = invNat k := by
  cases k with
  | zero => rfl
  | succ k1 => cases k1 with
    | zero => rfl
    | succ k2 => cases k2 with
      | zero => rfl
      | succ _ => unfold invNatFast63; exact invNatStrict_eq _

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
-- SECTION 6: 19TH ATLAS FAMILY `Asym_L6R4_n4e1_n4e2(2512)` (`64`c / `79` AST, `1,800` WORDS)
--   HISTORIC FIRST `e2`-CONTAINING SIDE-A ONSET FAMILY (`r_K = 3 < 4 = r_+ = r_NFA`)
-- ============================================================================

def utN4E1Body : UTerm := (.lam (.lam (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0))))) (.var 1))))))
def utN4E2Body : UTerm := (.lam (.lam (.lam (.lam (.app (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0))))) (.var 2))))))
def utLeftChain6 (idx : Nat) : UTerm := .app (.app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)) (.var idx)
def utRightChain4 (idx : Nat) : UTerm := .app (.var idx) (.app (.var idx) (.app (.var idx) (.var idx)))

/-- `64`-cell / `79`-AST closed UTLC term `utAsymL6R4N4E1N4E2` (dormant-`e2` Side-A onset). -/
def utAsymL6R4N4E1N4E2 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain6 1) (utRightChain4 0))) utN4E2Body)) utN4E1Body

theorem utAsymL6R4N4E1N4E2_isClosed : utAsymL6R4N4E1N4E2.isClosed 0 = true := rfl
theorem utAsymL6R4N4E1N4E2_astSize : utAsymL6R4N4E1N4E2.astSize = 79 := rfl

/-- 7-vertex, 12-edge `H_7` conflict graph inside `Asym_L6R4_n4e1_n4e2(2512)` (`chi = 4`, directed `K_3` on `(0, 1, 6)`). -/
def AsymL6R4H7Edge (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 1) ∨
  (i = 0 ∧ j = 3) ∨
  (i = 0 ∧ j = 5) ∨
  (i = 0 ∧ j = 6) ∨
  (i = 1 ∧ j = 6) ∨
  (i = 2 ∧ j = 1) ∨
  (i = 2 ∧ j = 4) ∨
  (i = 2 ∧ j = 5) ∨
  (i = 4 ∧ j = 1) ∨
  (i = 4 ∧ j = 5) ∨
  (i = 5 ∧ j = 3) ∨
  (i = 6 ∧ j = 3)

theorem asymL6R4H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, AsymL6R4H7Edge i j → c i ≠ c j) : False := by
  have n01 : (c 0).val ≠ (c 1).val := fun h => hc 0 1 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n03 : (c 0).val ≠ (c 3).val := fun h => hc 0 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n05 : (c 0).val ≠ (c 5).val := fun h => hc 0 5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n06 : (c 0).val ≠ (c 6).val := fun h => hc 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n16 : (c 1).val ≠ (c 6).val := fun h => hc 1 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n21 : (c 2).val ≠ (c 1).val := fun h => hc 2 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n24 : (c 2).val ≠ (c 4).val := fun h => hc 2 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n25 : (c 2).val ≠ (c 5).val := fun h => hc 2 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n41 : (c 4).val ≠ (c 1).val := fun h => hc 4 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n45 : (c 4).val ≠ (c 5).val := fun h => hc 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n53 : (c 5).val ≠ (c 3).val := fun h => hc 5 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have n63 : (c 6).val ≠ (c 3).val := fun h => hc 6 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩)))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_AsymL6R4H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, AsymL6R4H7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨6, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
    exact (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge 0 1 (Or.inl ⟨rfl, rfl⟩)
        · exact hedge 0 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact hedge 1 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v AsymL6R4H7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact asymL6R4H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def asymL6R4H7U : Fin 7 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.pos 215, .pos 191, .neg 192, .neg 245, .neg 1]
  | ⟨2, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 53, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨4, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 68, .neg 49, .neg 54, .neg 59, .pos 1, .pos 54, .pos 49, .neg 58, .neg 73, .pos 1, .pos 58, .neg 49, .neg 54, .pos 1, .pos 49, .neg 53, .neg 62, .neg 85, .neg 1, .neg 4, .neg 10, .pos 1, .pos 4, .neg 18, .pos 1, .pos 1, .pos 1, .pos 1, .pos 53, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨5, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 58, .neg 49, .neg 54, .pos 1, .pos 49, .neg 53, .neg 62, .pos 1, .pos 53, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .pos 18, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 59, .pos 54, .pos 49, .neg 75, .neg 81, .pos 1, .pos 75, .neg 49, .neg 54, .neg 59, .neg 1, .neg 4, .neg 10, .pos 1, .pos 4, .neg 18, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨6, _⟩ => [.pos 4, .neg 9, .pos 1, .pos 1, .pos 1, .pos 1, .pos 58, .neg 49, .neg 54, .pos 1, .pos 49, .neg 53, .neg 62, .pos 1, .pos 53, .neg 49, .neg 1, .neg 1, .neg 1, .neg 1, .pos 17, .neg 18, .pos 1, .pos 64, .pos 59, .pos 54, .pos 49, .neg 77, .neg 84, .neg 103, .neg 111, .pos 1, .pos 103, .pos 84, .pos 77, .neg 49, .neg 54, .neg 59, .neg 64, .neg 1, .pos 18, .neg 17, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 53, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨_ + 7, h⟩ => by omega
def asymL6R4H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 9, .neg 4]
  | ⟨2, _⟩ => [.pos 18, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 59, .pos 54, .pos 49, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 9, .neg 4]
  | ⟨3, _⟩ => [.pos 18, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 85, .pos 62, .pos 53, .neg 49, .neg 1, .pos 54, .pos 49, .neg 58, .neg 1, .pos 73, .pos 58, .neg 49, .neg 54, .neg 1, .pos 59, .pos 54, .pos 49, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .pos 9, .neg 4]
  | ⟨4, _⟩ => [.pos 17, .neg 18, .pos 1, .pos 64, .pos 59, .pos 54, .pos 49, .neg 77, .neg 84, .neg 103, .neg 1, .pos 111, .pos 103, .pos 84, .pos 77, .neg 49, .neg 54, .neg 59, .neg 64, .neg 1, .pos 18, .neg 17, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 53, .neg 1, .pos 62, .pos 53, .neg 49, .neg 1, .pos 54, .pos 49, .neg 58, .neg 1, .neg 1, .neg 1, .neg 1, .pos 9, .neg 4]
  | ⟨5, _⟩ => [.pos 9, .neg 4]
  | ⟨6, _⟩ => [.pos 18, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 192, .pos 62, .pos 53, .neg 49, .neg 1, .pos 54, .pos 49, .neg 58, .neg 1, .pos 73, .pos 58, .neg 49, .neg 54, .neg 1, .pos 59, .pos 54, .pos 49, .neg 68, .neg 1, .neg 1, .neg 1, .neg 1, .pos 18, .neg 4, .neg 1, .pos 10, .pos 4, .pos 1, .pos 95, .pos 83, .pos 68, .neg 49, .neg 54, .neg 59, .neg 1, .pos 64, .pos 59, .pos 54, .pos 49, .neg 77, .neg 1, .pos 84, .pos 77, .neg 78, .neg 89, .pos 1, .pos 78, .neg 49, .neg 54, .neg 59, .neg 64, .neg 1, .pos 17, .neg 18, .pos 1, .pos 64, .pos 59, .pos 54, .pos 49, .neg 77, .neg 84, .neg 104, .neg 143, .neg 1, .pos 9, .neg 4]
  | ⟨_ + 7, h⟩ => by omega

structure PairEntry where
  matOp : FastMat3Op
  nfaOp : Nfa4Op
  invKill : Bool

inductive PairTree where
  | leaf (v : PairEntry)
  | node (mid : Nat) (lo hi : PairTree)

def getPairTree (t : PairTree) (k : Nat) : PairEntry :=
  match t with
  | .leaf v => v
  | .node mid lo hi =>
      match Nat.blt k mid with
      | true => getPairTree lo k
      | false => getPairTree hi k

private def asymL6R4EntryNat_sub_0 : PairTree := (.node 1 (.leaf ⟨.id, .id, false⟩) (.leaf ⟨.s2, .id, false⟩))
private def asymL6R4EntryNat_sub_1 : PairTree := (.node 8 (.node 7 (.node 5 (.node 4 (.leaf ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 2)), .id, false⟩) (.leaf ⟨.s18, .id, false⟩)) (.leaf ⟨.id, .id, false⟩)) (.leaf ⟨.s5, .id, false⟩)) (.node 9 (.leaf ⟨.s3, .id, false⟩) (.node 17 (.node 11 (.leaf ⟨.id, .id, false⟩) (.node 14 (.node 13 (.node 12 (.leaf ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)), (.mat m4_6 m4_15 m4_11 m4_5), false⟩) (.leaf ⟨(.mat (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), .id, false⟩)) (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 1)), .id, false⟩)) (.node 15 (.leaf ⟨(.mat (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 3) (Int.negSucc 4) (Int.negSucc 0) (Int.ofNat 8) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0)), .id, false⟩) (.node 16 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 18 (.leaf ⟨.s14, (.mat m4_8 m4_13 m4_11 m4_5), false⟩) (.leaf ⟨.s16, .id, false⟩)))))
private def asymL6R4EntryNat_sub_2 : PairTree := (.node 34 (.node 21 (.node 20 (.leaf ⟨.s10, .id, false⟩) (.leaf ⟨.s9, .id, false⟩)) (.node 31 (.node 29 (.node 26 (.node 25 (.node 23 (.node 22 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 24 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 1)), (.mat m4_6 m4_5 m4_9 m4_7), false⟩))) (.leaf ⟨(.mat (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0)), .id, false⟩)) (.node 27 (.leaf ⟨(.mat (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1)), .id, false⟩) (.node 28 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.leaf ⟨.id, .id, false⟩)) (.node 33 (.node 32 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.s13, .id, false⟩)))) (.node 36 (.node 35 (.leaf ⟨.s11, .id, false⟩) (.leaf ⟨.s7, .id, false⟩)) (.node 37 (.leaf ⟨.s8, .id, false⟩) (.node 60 (.node 47 (.node 45 (.node 40 (.node 39 (.node 38 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), .full, true⟩)) (.node 43 (.node 41 (.leaf ⟨.zero, .zero, false⟩) (.node 42 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 44 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.leaf ⟨.id, .id, false⟩)) (.node 59 (.node 52 (.node 49 (.node 48 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 50 (.leaf ⟨.id, .full, true⟩) (.node 51 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 55 (.node 53 (.leaf ⟨.zero, .zero, false⟩) (.node 54 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 57 (.node 56 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 58 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.leaf ⟨.id, .id, false⟩))) (.node 65 (.node 63 (.node 61 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), .id, false⟩) (.node 62 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 64 (.leaf ⟨.id, .id, false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), .id, false⟩))) (.node 79 (.node 77 (.node 70 (.node 68 (.node 67 (.node 66 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.node 69 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 73 (.node 71 (.leaf ⟨.zero, .zero, false⟩) (.node 72 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 75 (.node 74 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 76 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 78 (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 3)), (.mat m4_14 m4_3 m4_1 m4_7), false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 3)), (.mat m4_13 m4_1 m4_1 m4_7), false⟩))) (.node 80 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 1)), (.mat m4_14 m4_8 m4_3 m4_7), false⟩) (.node 81 (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2)), (.mat m4_1 m4_13 m4_8 m4_7), false⟩) (.node 88 (.node 85 (.node 83 (.node 82 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 84 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 87 (.node 86 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1)), .full, true⟩))) (.node 93 (.node 90 (.node 89 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 91 (.leaf ⟨.zero, .zero, false⟩) (.node 92 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 95 (.node 94 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 96 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))))))))))))
private def asymL6R4EntryNat_sub_3 : PairTree := (.node 99 (.leaf ⟨.id, .id, false⟩) (.node 106 (.node 105 (.node 101 (.node 100 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 103 (.node 102 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 104 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.leaf ⟨.s15, (.mat m4_0 m4_4 m4_12 m4_3), false⟩)) (.leaf ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 2) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 3)), (.mat m4_9 m4_1 m4_4 m4_4), false⟩)))
private def asymL6R4EntryNat_sub_4 : PairTree := (.node 112 (.node 109 (.leaf ⟨.id, .id, false⟩) (.node 110 (.leaf ⟨.id, .full, true⟩) (.node 111 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, false⟩)))) (.node 118 (.node 115 (.node 113 (.leaf ⟨(.mat (Int.ofNat 5) (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_4 m4_2 m4_11 m4_7), false⟩) (.node 114 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨.id, .id, false⟩)) (.leaf ⟨.s4, .id, false⟩)))
private def asymL6R4EntryNat_sub_5 : PairTree := (.node 137 (.node 128 (.node 127 (.node 124 (.node 123 (.node 121 (.node 120 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, false⟩) (.leaf ⟨.id, (.mat m4_14 m4_1 m4_10 m4_7), false⟩)) (.node 122 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_4 m4_4 m4_10 m4_15), false⟩)) (.node 125 (.leaf ⟨(.mat (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_7 m4_1 m4_0 m4_2), false⟩) (.node 126 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.leaf ⟨.id, .id, false⟩)) (.node 129 (.leaf ⟨.s6, .id, false⟩) (.node 135 (.node 131 (.node 130 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, false⟩) (.leaf ⟨.id, (.mat m4_0 m4_0 m4_2 m4_5), false⟩)) (.node 133 (.node 132 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 134 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.leaf ⟨.id, .id, false⟩)))) (.node 155 (.node 153 (.node 146 (.node 145 (.node 140 (.node 138 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.node 139 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩))) (.node 143 (.node 141 (.leaf ⟨.zero, .zero, false⟩) (.node 142 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 144 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.leaf ⟨.id, .id, false⟩)) (.node 147 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), (.mat m4_12 m4_10 m4_1 m4_4), false⟩) (.node 150 (.node 149 (.node 148 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 2)), (.mat m4_12 m4_4 m4_3 m4_3), false⟩)) (.node 151 (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 15) (Int.ofNat 3) (Int.ofNat 3) (Int.negSucc 14)), (.mat m4_15 m4_11 m4_7 m4_1), false⟩) (.node 152 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))))) (.leaf ⟨.id, .id, false⟩)) (.node 156 (.leaf ⟨.s12, .id, false⟩) (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 2) (Int.ofNat 3) (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 2)), (.mat m4_4 m4_0 m4_8 m4_1), false⟩))))
private def asymL6R4EntryNat_sub_6 : PairTree := (.node 193 (.node 169 (.node 165 (.node 162 (.node 161 (.node 159 (.node 158 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 160 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨(.mat (Int.negSucc 801) (Int.ofNat 805) (Int.ofNat 805) (Int.ofNat 666) (Int.ofNat 0) (Int.ofNat 5957) (Int.ofNat 1295) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_12 m4_12 m4_6 m4_7), false⟩)) (.node 163 (.leaf ⟨(.mat (Int.negSucc 9) (Int.ofNat 55) (Int.negSucc 54) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 121) (Int.negSucc 10) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_4 m4_12 m4_6 m4_13), false⟩) (.node 164 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.leaf ⟨.id, .id, false⟩)) (.node 181 (.node 178 (.node 177 (.node 170 (.leaf ⟨(.mat (Int.ofNat 142) (Int.negSucc 188) (Int.negSucc 257) (Int.ofNat 35) (Int.negSucc 69) (Int.ofNat 1505) (Int.ofNat 70) (Int.negSucc 104) (Int.ofNat 0)), (.mat m4_15 m4_1 m4_6 m4_4), false⟩) (.node 171 (.leaf ⟨(.mat (Int.ofNat 4) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 15) (Int.negSucc 1) (Int.ofNat 10) (Int.ofNat 45) (Int.negSucc 14)), (.mat m4_0 m4_12 m4_0 m4_0), false⟩) (.node 174 (.node 173 (.node 172 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨(.mat (Int.ofNat 644) (Int.ofNat 159) (Int.ofNat 159) (Int.negSucc 3477) (Int.ofNat 276501) (Int.ofNat 276501) (Int.negSucc 3477) (Int.negSucc 92166) (Int.ofNat 92167)), (.mat m4_10 m4_13 m4_8 m4_4), false⟩)) (.node 175 (.leaf ⟨(.mat (Int.ofNat 880) (Int.ofNat 1030) (Int.ofNat 1030) (Int.negSucc 9006) (Int.ofNat 6180) (Int.negSucc 1029) (Int.negSucc 6075) (Int.negSucc 31929) (Int.negSucc 31929)), (.mat m4_3 m4_1 m4_11 m4_7), false⟩) (.node 176 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))))) (.leaf ⟨.id, .id, false⟩)) (.node 179 (.leaf ⟨.s17, .id, false⟩) (.node 180 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 189 (.node 182 (.leaf ⟨.id, (.mat m4_2 m4_12 m4_14 m4_11), false⟩) (.node 183 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 6) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 21) (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 21)), (.mat m4_15 m4_1 m4_3 m4_1), false⟩) (.node 187 (.node 184 (.leaf ⟨(.mat (Int.ofNat 8) (Int.ofNat 0) (Int.negSucc 5) (Int.ofNat 27) (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 26) (Int.ofNat 54) (Int.negSucc 26)), (.mat m4_14 m4_14 m4_10 m4_7), false⟩) (.node 185 (.leaf ⟨.id, (.mat m4_4 m4_15 m4_1 m4_5), false⟩) (.node 186 (.leaf ⟨(.mat (Int.ofNat 236) (Int.negSucc 160) (Int.negSucc 238) (Int.ofNat 966) (Int.negSucc 160) (Int.negSucc 963) (Int.ofNat 3861) (Int.negSucc 160) (Int.negSucc 2898)), (.mat m4_12 m4_12 m4_8 m4_4), false⟩) (.leaf ⟨.id, (.mat m4_0 m4_1 m4_15 m4_1), false⟩)))) (.node 188 (.leaf ⟨(.mat (Int.negSucc 9) (Int.ofNat 2) (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 4) (Int.ofNat 10) (Int.negSucc 39)), (.mat m4_14 m4_13 m4_9 m4_2), false⟩) (.leaf ⟨(.mat (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 4)), (.mat m4_4 m4_4 m4_7 m4_4), false⟩))))) (.node 190 (.leaf ⟨.id, (.mat m4_6 m4_10 m4_11 m4_5), false⟩) (.node 191 (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 17) (Int.ofNat 17) (Int.negSucc 1) (Int.ofNat 17) (Int.negSucc 16) (Int.ofNat 5) (Int.negSucc 16) (Int.ofNat 17)), .id, false⟩) (.node 192 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))))) (.node 245 (.node 206 (.node 195 (.leaf ⟨.id, .id, false⟩) (.node 203 (.node 201 (.node 196 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.node 198 (.node 197 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 2) (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 3)), (.mat m4_9 m4_11 m4_9 m4_7), false⟩)) (.node 199 (.leaf ⟨.id, (.mat m4_2 m4_3 m4_15 m4_3), false⟩) (.node 200 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.leaf ⟨.id, .id, false⟩)) (.node 205 (.node 204 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 2)), (.mat m4_12 m4_12 m4_8 m4_10), false⟩)))) (.node 215 (.node 208 (.node 207 (.leaf ⟨(.mat (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)), .id, false⟩) (.leaf ⟨.id, (.mat m4_3 m4_13 m4_10 m4_0), false⟩)) (.node 209 (.leaf ⟨(.mat (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_4 m4_1 m4_12 m4_0), false⟩) (.node 211 (.node 210 (.leaf ⟨(.mat (Int.ofNat 29) (Int.ofNat 30) (Int.negSucc 89) (Int.ofNat 89) (Int.ofNat 89) (Int.ofNat 89) (Int.ofNat 89) (Int.ofNat 0) (Int.negSucc 88)), (.mat m4_9 m4_8 m4_8 m4_8), false⟩) (.leaf ⟨.id, (.mat m4_14 m4_1 m4_11 m4_7), false⟩)) (.node 212 (.leaf ⟨.id, .full, true⟩) (.node 213 (.leaf ⟨.zero, .zero, false⟩) (.node 214 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))))) (.node 226 (.node 217 (.leaf ⟨.id, .id, false⟩) (.node 222 (.node 220 (.node 219 (.node 218 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.node 221 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 810) (Int.ofNat 1459) (Int.ofNat 11233) (Int.negSucc 479) (Int.negSucc 851) (Int.ofNat 0) (Int.negSucc 1679) (Int.negSucc 3035) (Int.ofNat 0)), (.mat m4_15 m4_7 m4_5 m4_7), false⟩))) (.node 224 (.node 223 (.leaf ⟨(.mat (Int.ofNat 14) (Int.negSucc 4) (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 38) (Int.ofNat 38) (Int.negSucc 21) (Int.negSucc 21) (Int.ofNat 0)), (.mat m4_0 m4_3 m4_11 m4_0), false⟩) (.leaf ⟨(.mat (Int.negSucc 12) (Int.ofNat 21) (Int.ofNat 12) (Int.negSucc 0) (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 10) (Int.negSucc 2)), (.mat m4_11 m4_10 m4_7 m4_8), false⟩)) (.node 225 (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_1 m4_13 m4_15 m4_8), false⟩) (.leaf ⟨(.mat (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2)), (.mat m4_14 m4_8 m4_11 m4_8), false⟩))))) (.node 238 (.node 234 (.node 228 (.node 227 (.leaf ⟨(.mat (Int.ofNat 0) (Int.negSucc 3) (Int.ofNat 5) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_0 m4_12 m4_9 m4_3), false⟩) (.leaf ⟨.id, (.mat m4_14 m4_4 m4_15 m4_2), false⟩)) (.node 230 (.node 229 (.leaf ⟨(.mat (Int.ofNat 556) (Int.ofNat 330) (Int.ofNat 100) (Int.ofNat 345) (Int.ofNat 161) (Int.ofNat 23) (Int.ofNat 230) (Int.ofNat 92) (Int.ofNat 23)), (.mat m4_8 m4_0 m4_9 m4_0), false⟩) (.leaf ⟨(.mat (Int.ofNat 51) (Int.negSucc 109) (Int.ofNat 10) (Int.negSucc 88) (Int.negSucc 88) (Int.negSucc 88) (Int.ofNat 89) (Int.ofNat 0) (Int.ofNat 89)), (.mat m4_14 m4_8 m4_8 m4_8), false⟩)) (.node 231 (.leaf ⟨.id, (.mat m4_0 m4_13 m4_0 m4_15), false⟩) (.node 233 (.node 232 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩))))) (.node 237 (.node 235 (.leaf ⟨.zero, .zero, false⟩) (.node 236 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨(.mat (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 5) (Int.negSucc 4)), .id, false⟩))) (.node 241 (.node 239 (.leaf ⟨(.mat (Int.negSucc 8) (Int.negSucc 13) (Int.ofNat 23) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_9 m4_9 m4_10 m4_15), false⟩) (.node 240 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 242 (.leaf ⟨.id, (.mat m4_2 m4_13 m4_5 m4_7), false⟩) (.node 243 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2)), (.mat m4_11 m4_12 m4_7 m4_2), false⟩) (.node 244 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))))))) (.node 332 (.node 273 (.node 249 (.node 247 (.leaf ⟨.id, .id, false⟩) (.node 248 (.leaf ⟨.id, (.mat m4_14 m4_14 m4_15 m4_7), false⟩) (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 0)), (.mat m4_4 m4_13 m4_11 m4_6), false⟩))) (.node 259 (.node 252 (.node 250 (.leaf ⟨.id, .full, true⟩) (.node 251 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, (.mat m4_14 m4_1 m4_9 m4_1), false⟩))) (.node 253 (.leaf ⟨(.mat (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 2) (Int.negSucc 2) (Int.ofNat 3) (Int.negSucc 3) (Int.ofNat 0)), (.mat m4_1 m4_9 m4_5 m4_1), false⟩) (.node 256 (.node 254 (.leaf ⟨(.mat (Int.negSucc 10) (Int.ofNat 21) (Int.ofNat 14) (Int.negSucc 0) (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 10) (Int.negSucc 2)), (.mat m4_14 m4_8 m4_15 m4_10), false⟩) (.node 255 (.leaf ⟨(.mat (Int.negSucc 4) (Int.negSucc 3) (Int.negSucc 4) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_13 m4_15 m4_0), false⟩) (.leaf ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_10 m4_0 m4_10 m4_8), false⟩))) (.node 258 (.node 257 (.leaf ⟨.id, (.mat m4_0 m4_8 m4_15 m4_0), false⟩) (.leaf ⟨(.mat (Int.ofNat 2) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 2)), (.mat m4_2 m4_15 m4_11 m4_8), false⟩)) (.leaf ⟨(.mat (Int.negSucc 35) (Int.negSucc 21) (Int.ofNat 22) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_5 m4_6 m4_1 m4_5), false⟩))))) (.node 261 (.node 260 (.leaf ⟨.id, (.mat m4_14 m4_13 m4_11 m4_3), false⟩) (.leaf ⟨.id, (.mat m4_8 m4_8 m4_12 m4_5), false⟩)) (.node 270 (.node 269 (.node 264 (.node 262 (.leaf ⟨.id, .full, true⟩) (.node 263 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 267 (.node 265 (.leaf ⟨.zero, .zero, false⟩) (.node 266 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 268 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 4) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 4)), (.mat m4_14 m4_8 m4_15 m4_11), false⟩)) (.node 271 (.leaf ⟨(.mat (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_8 m4_13 m4_0 m4_7), false⟩) (.node 272 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))))) (.node 293 (.node 283 (.node 276 (.node 275 (.node 274 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, (.mat m4_4 m4_12 m4_2 m4_3), false⟩)) (.node 279 (.node 277 (.leaf ⟨.id, (.mat m4_14 m4_13 m4_11 m4_15), false⟩) (.node 278 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 281 (.node 280 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 282 (.leaf ⟨(.mat (Int.negSucc 901669) (Int.negSucc 2348600) (Int.negSucc 2348600) (Int.ofNat 450834) (Int.negSucc 4697201) (Int.ofNat 4697202) (Int.ofNat 450838) (Int.negSucc 4697201) (Int.negSucc 4697201)), (.mat m4_14 m4_13 m4_11 m4_6), false⟩) (.leaf ⟨(.mat (Int.negSucc 2) (Int.negSucc 3) (Int.ofNat 7) (Int.negSucc 19755) (Int.ofNat 28644) (Int.ofNat 7898) (Int.negSucc 4651) (Int.negSucc 93039) (Int.ofNat 11630)), (.mat m4_8 m4_10 m4_6 m4_2), false⟩))))) (.node 286 (.node 285 (.node 284 (.leaf ⟨(.mat (Int.negSucc 161903) (Int.ofNat 331701) (Int.negSucc 331700) (Int.ofNat 38063) (Int.negSucc 5638916) (Int.negSucc 5638916) (Int.ofNat 57137) (Int.ofNat 1879639) (Int.ofNat 1879639)), (.mat m4_10 m4_12 m4_11 m4_7), false⟩) (.leaf ⟨(.mat (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 7) (Int.ofNat 169) (Int.negSucc 169) (Int.negSucc 13) (Int.negSucc 4651) (Int.negSucc 4651) (Int.ofNat 4652)), (.mat m4_0 m4_6 m4_15 m4_14), false⟩)) (.leaf ⟨.id, (.mat m4_2 m4_9 m4_10 m4_6), false⟩)) (.node 287 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_14 m4_13 m4_14 m4_2), false⟩) (.node 289 (.node 288 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 290 (.leaf ⟨.id, .full, true⟩) (.node 292 (.node 291 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_6 m4_15 m4_11 m4_2), false⟩)) (.leaf ⟨.id, (.mat m4_12 m4_15 m4_15 m4_5), false⟩))))))) (.node 309 (.node 299 (.node 296 (.node 295 (.node 294 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨(.mat (Int.negSucc 1828) (Int.negSucc 7151) (Int.negSucc 5177) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 56436) (Int.ofNat 0) (Int.negSucc 4702) (Int.negSucc 4702)), (.mat m4_15 m4_10 m4_10 m4_2), false⟩)) (.node 297 (.leaf ⟨(.mat (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 9747) (Int.negSucc 13873) (Int.ofNat 22760) (Int.negSucc 8444) (Int.negSucc 12029) (Int.ofNat 0)), (.mat m4_4 m4_1 m4_4 m4_4), false⟩) (.node 298 (.leaf ⟨(.mat (Int.ofNat 245699) (Int.ofNat 225250) (Int.negSucc 225249) (Int.negSucc 418138) (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 331907) (Int.ofNat 1465927) (Int.ofNat 0)), (.mat m4_14 m4_13 m4_10 m4_6), false⟩) (.leaf ⟨(.mat (Int.ofNat 297) (Int.ofNat 127) (Int.ofNat 127) (Int.negSucc 296) (Int.ofNat 762) (Int.ofNat 0) (Int.negSucc 441) (Int.negSucc 1650) (Int.ofNat 1651)), (.mat m4_1 m4_4 m4_11 m4_8), false⟩)))) (.node 308 (.node 306 (.node 304 (.node 302 (.node 300 (.leaf ⟨.id, .full, true⟩) (.node 301 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩))) (.node 303 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩))) (.node 305 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩))) (.node 307 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, (.mat m4_14 m4_11 m4_11 m4_7), false⟩))) (.leaf ⟨.id, (.mat m4_10 m4_13 m4_11 m4_7), false⟩))) (.node 321 (.node 312 (.node 311 (.node 310 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, (.mat m4_0 m4_1 m4_1 m4_1), false⟩)) (.node 314 (.node 313 (.leaf ⟨.id, .full, false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩)) (.node 317 (.node 315 (.leaf ⟨.zero, .zero, false⟩) (.node 316 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 319 (.node 318 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 320 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))))) (.node 327 (.node 323 (.node 322 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 324 (.leaf ⟨.id, .full, true⟩) (.node 325 (.leaf ⟨.zero, .zero, false⟩) (.node 326 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 330 (.node 328 (.leaf ⟨.id, .full, true⟩) (.node 329 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, (.mat m4_8 m4_4 m4_8 m4_2), false⟩))) (.node 331 (.leaf ⟨.id, (.mat m4_12 m4_12 m4_8 m4_7), false⟩) (.leaf ⟨(.mat (Int.ofNat 24) (Int.ofNat 63) (Int.ofNat 4) (Int.negSucc 561) (Int.ofNat 562) (Int.negSucc 561) (Int.negSucc 280) (Int.negSucc 280) (Int.ofNat 281)), (.mat m4_8 m4_4 m4_8 m4_12), false⟩)))))))) (.node 441 (.node 382 (.node 362 (.node 347 (.node 340 (.node 334 (.node 333 (.leaf ⟨(.mat (Int.negSucc 14) (Int.negSucc 489) (Int.ofNat 980) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_4 m4_13 m4_11 m4_11), false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 338 (.node 337 (.node 335 (.leaf ⟨.zero, .zero, false⟩) (.node 336 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨(.mat (Int.negSucc 6414) (Int.ofNat 4847) (Int.negSucc 4846) (Int.ofNat 96) (Int.ofNat 38776) (Int.ofNat 232656) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_14 m4_5 m4_2 m4_3), false⟩)) (.node 339 (.leaf ⟨(.mat (Int.ofNat 9) (Int.ofNat 14) (Int.ofNat 21) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_6 m4_12 m4_9 m4_5), false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩)))) (.node 345 (.node 342 (.node 341 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 343 (.leaf ⟨.zero, .zero, false⟩) (.node 344 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 346 (.leaf ⟨.id, (.mat m4_14 m4_5 m4_2 m4_5), false⟩) (.leaf ⟨.id, (.mat m4_6 m4_13 m4_11 m4_7), false⟩)))) (.node 353 (.node 351 (.node 349 (.node 348 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 350 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 352 (.leaf ⟨.id, .full, false⟩) (.leaf ⟨(.mat (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_1 m4_13 m4_0 m4_3), false⟩))) (.node 358 (.node 356 (.node 354 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.node 355 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 357 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, false⟩))) (.node 360 (.node 359 (.leaf ⟨.id, (.mat m4_14 m4_14 m4_11 m4_7), false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩)) (.node 361 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))))) (.node 376 (.node 373 (.node 368 (.node 364 (.node 363 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 366 (.node 365 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 367 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 370 (.node 369 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 371 (.leaf ⟨.zero, .zero, false⟩) (.node 372 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 375 (.node 374 (.leaf ⟨(.mat (Int.negSucc 38) (Int.ofNat 7) (Int.negSucc 6) (Int.negSucc 116) (Int.negSucc 116) (Int.negSucc 116) (Int.ofNat 78) (Int.ofNat 78) (Int.negSucc 77)), (.mat m4_11 m4_9 m4_8 m4_0), false⟩) (.leaf ⟨(.mat (Int.negSucc 89) (Int.ofNat 38) (Int.negSucc 37) (Int.negSucc 50) (Int.negSucc 74) (Int.ofNat 37) (Int.negSucc 52) (Int.negSucc 38) (Int.ofNat 1)), (.mat m4_6 m4_13 m4_3 m4_7), false⟩)) (.leaf ⟨.id, (.mat m4_14 m4_13 m4_14 m4_7), false⟩))) (.node 378 (.node 377 (.leaf ⟨.id, (.mat m4_10 m4_0 m4_7 m4_6), false⟩) (.leaf ⟨.id, (.mat m4_1 m4_1 m4_14 m4_12), false⟩)) (.node 381 (.node 379 (.leaf ⟨.id, (.mat m4_6 m4_13 m4_11 m4_4), false⟩) (.node 380 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨(.mat (Int.negSucc 1658) (Int.negSucc 6479) (Int.negSucc 4673) (Int.negSucc 862) (Int.negSucc 1725) (Int.negSucc 1725) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 31068)), (.mat m4_6 m4_12 m4_2 m4_6), false⟩))))) (.node 403 (.node 386 (.node 384 (.node 383 (.leaf ⟨(.mat (Int.ofNat 180) (Int.ofNat 65) (Int.ofNat 130) (Int.negSucc 41) (Int.ofNat 65) (Int.negSucc 129) (Int.negSucc 8) (Int.negSucc 49) (Int.ofNat 20)), (.mat m4_14 m4_1 m4_12 m4_14), false⟩) (.leaf ⟨(.mat (Int.ofNat 550) (Int.ofNat 582) (Int.negSucc 1580) (Int.negSucc 1141) (Int.ofNat 0) (Int.ofNat 3372) (Int.negSucc 3059) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_2 m4_0 m4_12 m4_0), false⟩)) (.node 385 (.leaf ⟨(.mat (Int.negSucc 1568) (Int.negSucc 2235) (Int.ofNat 2096) (Int.negSucc 27617) (Int.negSucc 1247) (Int.negSucc 30391) (Int.ofNat 501075) (Int.ofNat 0) (Int.ofNat 534480)), (.mat m4_0 m4_0 m4_12 m4_3), false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 394 (.node 392 (.node 390 (.node 388 (.node 387 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 389 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 391 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 6836) (Int.negSucc 164) (Int.ofNat 13919) (Int.negSucc 7674) (Int.ofNat 175) (Int.ofNat 0) (Int.negSucc 1924) (Int.ofNat 0) (Int.ofNat 0)), (.mat m4_14 m4_13 m4_10 m4_7), false⟩))) (.node 393 (.leaf ⟨(.mat (Int.negSucc 51) (Int.ofNat 24) (Int.ofNat 24) (Int.ofNat 42) (Int.ofNat 24) (Int.negSucc 23) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_4 m4_13 m4_3 m4_4), false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 400 (.node 398 (.node 397 (.node 395 (.leaf ⟨.zero, .zero, false⟩) (.node 396 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨.id, .full, true⟩)) (.node 399 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, false⟩))) (.node 401 (.leaf ⟨.id, (.mat m4_0 m4_5 m4_2 m4_2), false⟩) (.node 402 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))))) (.node 427 (.node 412 (.node 405 (.node 404 (.leaf ⟨.id, (.mat m4_14 m4_13 m4_11 m4_7), false⟩) (.leaf ⟨.id, (.mat m4_15 m4_12 m4_9 m4_7), false⟩)) (.node 409 (.node 407 (.node 406 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 408 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 411 (.node 410 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨(.mat (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_4 m4_0 m4_5 m4_1), false⟩)))) (.node 419 (.node 416 (.node 414 (.node 413 (.leaf ⟨.id, .full, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 415 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 417 (.leaf ⟨.zero, .zero, false⟩) (.node 418 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 422 (.node 421 (.node 420 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.node 424 (.node 423 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 425 (.leaf ⟨.zero, .zero, false⟩) (.node 426 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))))) (.node 430 (.node 428 (.leaf ⟨.id, (.mat m4_14 m4_13 m4_3 m4_7), false⟩) (.node 429 (.leaf ⟨.id, (.mat m4_6 m4_13 m4_11 m4_6), false⟩) (.leaf ⟨.id, (.mat m4_14 m4_5 m4_1 m4_7), false⟩))) (.node 435 (.node 431 (.leaf ⟨.id, (.mat m4_2 m4_15 m4_9 m4_15), false⟩) (.node 432 (.leaf ⟨.id, .full, false⟩) (.node 433 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 43413720) (Int.ofNat 37625479) (Int.negSucc 0) (Int.ofNat 5705070045) (Int.negSucc 6622084303) (Int.negSucc 0) (Int.ofNat 78432939327) (Int.ofNat 68817001091)), (.mat m4_12 m4_13 m4_11 m4_4), false⟩) (.node 434 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 438 (.node 436 (.leaf ⟨.id, .full, true⟩) (.node 437 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 2087) (Int.ofNat 1638) (Int.negSucc 2085) (Int.ofNat 264) (Int.ofNat 0) (Int.negSucc 263) (Int.negSucc 2903) (Int.ofNat 12012) (Int.ofNat 2904)), (.mat m4_14 m4_5 m4_13 m4_7), false⟩))) (.node 439 (.leaf ⟨.id, (.mat m4_5 m4_13 m4_15 m4_7), false⟩) (.node 440 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))))))) (.node 572 (.node 498 (.node 472 (.node 456 (.node 448 (.node 446 (.node 443 (.node 442 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 445 (.node 444 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, (.mat m4_14 m4_12 m4_11 m4_1), false⟩))) (.node 447 (.leaf ⟨.id, .full, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 452 (.node 450 (.node 449 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 451 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 455 (.node 453 (.leaf ⟨.zero, .zero, false⟩) (.node 454 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨(.mat (Int.ofNat 5) (Int.negSucc 2) (Int.negSucc 4) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 25) (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0)), (.mat m4_8 m4_8 m4_8 m4_0), false⟩)))) (.node 463 (.node 458 (.node 457 (.leaf ⟨(.mat (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_0 m4_13 m4_0 m4_15), false⟩) (.leaf ⟨.id, .full, false⟩)) (.node 460 (.node 459 (.leaf ⟨.id, (.mat m4_14 m4_13 m4_11 m4_15), false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 461 (.leaf ⟨.zero, .zero, false⟩) (.node 462 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 467 (.node 464 (.leaf ⟨.id, .full, true⟩) (.node 465 (.leaf ⟨.zero, .zero, false⟩) (.node 466 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 470 (.node 469 (.node 468 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.node 471 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))))) (.node 484 (.node 478 (.node 475 (.node 473 (.leaf ⟨.zero, .zero, false⟩) (.node 474 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 476 (.leaf ⟨.id, .full, true⟩) (.node 477 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 482 (.node 480 (.node 479 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 481 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 483 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.negSucc 76) (Int.ofNat 19) (Int.negSucc 17) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_0 m4_0 m4_8 m4_0), false⟩)))) (.node 490 (.node 487 (.node 485 (.leaf ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_0 m4_12 m4_0 m4_3), false⟩) (.node 486 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 489 (.node 488 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨(.mat (Int.negSucc 6540) (Int.ofNat 3936) (Int.ofNat 6539) (Int.ofNat 37303) (Int.ofNat 37303) (Int.ofNat 37303) (Int.ofNat 37303) (Int.ofNat 37303) (Int.negSucc 37302)), (.mat m4_12 m4_3 m4_11 m4_5), false⟩))) (.node 494 (.node 491 (.leaf ⟨(.mat (Int.ofNat 7216752) (Int.negSucc 267089794) (Int.negSucc 15262273) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1)), (.mat m4_4 m4_14 m4_14 m4_3), false⟩) (.node 492 (.leaf ⟨.id, .full, true⟩) (.node 493 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 496 (.node 495 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 497 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))))))) (.node 534 (.node 515 (.node 506 (.node 502 (.node 500 (.node 499 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 501 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 504 (.node 503 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 505 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, false⟩)))) (.node 510 (.node 507 (.leaf ⟨(.mat (Int.negSucc 537) (Int.negSucc 359) (Int.ofNat 360) (Int.negSucc 695) (Int.ofNat 360) (Int.ofNat 360) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0)), (.mat m4_14 m4_13 m4_11 m4_7), false⟩) (.node 508 (.leaf ⟨.id, .full, true⟩) (.node 509 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 512 (.node 511 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 513 (.leaf ⟨.zero, .zero, false⟩) (.node 514 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))))) (.node 524 (.node 519 (.node 516 (.leaf ⟨.id, .full, true⟩) (.node 517 (.leaf ⟨.zero, .zero, false⟩) (.node 518 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 522 (.node 521 (.node 520 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.node 523 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 529 (.node 526 (.node 525 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 527 (.leaf ⟨.zero, .zero, false⟩) (.node 528 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 533 (.node 532 (.node 530 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 5) (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 2)), (.mat m4_8 m4_12 m4_8 m4_0), false⟩))))) (.node 556 (.node 546 (.node 539 (.node 536 (.node 535 (.leaf ⟨(.mat (Int.negSucc 1) (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0)), (.mat m4_0 m4_13 m4_3 m4_6), false⟩) (.leaf ⟨(.mat (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 0) (Int.negSucc 6) (Int.negSucc 6) (Int.negSucc 0) (Int.ofNat 7)), (.mat m4_4 m4_5 m4_1 m4_5), false⟩)) (.node 537 (.leaf ⟨.id, .full, false⟩) (.node 538 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 542 (.node 541 (.node 540 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.node 543 (.leaf ⟨.zero, .zero, false⟩) (.node 544 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 551 (.node 548 (.leaf ⟨.id, .full, true⟩) (.node 549 (.leaf ⟨.zero, .zero, false⟩) (.node 550 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 553 (.node 552 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 555 (.node 554 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩))))) (.node 564 (.node 561 (.node 559 (.node 557 (.leaf ⟨.zero, .zero, false⟩) (.node 558 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 560 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 562 (.leaf ⟨.id, .full, true⟩) (.node 563 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 568 (.node 567 (.node 565 (.leaf ⟨.zero, .zero, false⟩) (.node 566 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨.id, .full, true⟩)) (.node 570 (.node 569 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 571 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))))))) (.node 681 (.node 622 (.node 590 (.node 579 (.node 575 (.node 573 (.leaf ⟨.zero, .zero, false⟩) (.node 574 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 576 (.leaf ⟨(.mat (Int.ofNat 35) (Int.ofNat 163) (Int.ofNat 326) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)), (.mat m4_8 m4_0 m4_0 m4_0), false⟩) (.node 577 (.leaf ⟨(.mat (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1)), (.mat m4_0 m4_13 m4_0 m4_13), false⟩) (.node 578 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 584 (.node 581 (.node 580 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 582 (.leaf ⟨.id, .full, true⟩) (.node 583 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 588 (.node 587 (.node 585 (.leaf ⟨.zero, .zero, false⟩) (.node 586 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.leaf ⟨.id, .full, true⟩)) (.node 589 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))))) (.node 605 (.node 598 (.node 594 (.node 592 (.node 591 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 593 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 596 (.node 595 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 597 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 602 (.node 600 (.node 599 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 601 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 603 (.leaf ⟨.zero, .zero, false⟩) (.node 604 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 612 (.node 607 (.node 606 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 609 (.node 608 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 610 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 615 (.node 614 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 618 (.node 617 (.leaf ⟨.id, .id, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 619 (.leaf ⟨.zero, .zero, false⟩) (.node 620 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))))))) (.node 654 (.node 637 (.node 628 (.node 625 (.node 624 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 627 (.node 626 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩))) (.node 632 (.node 630 (.node 629 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 631 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩))) (.node 634 (.leaf ⟨.zero, .zero, false⟩) (.node 636 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 647 (.node 642 (.node 640 (.node 638 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 641 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 645 (.node 643 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.id, .id, false⟩)) (.node 646 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 651 (.node 649 (.node 648 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 650 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 652 (.leaf ⟨.id, .full, true⟩) (.node 653 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))))) (.node 669 (.node 663 (.node 659 (.node 656 (.leaf ⟨.zero, .zero, false⟩) (.node 658 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 661 (.node 660 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 662 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 666 (.node 664 (.leaf ⟨.id, .full, true⟩) (.node 665 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 667 (.leaf ⟨.zero, .zero, false⟩) (.node 668 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 674 (.node 672 (.node 671 (.node 670 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.node 673 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 678 (.node 676 (.node 675 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 677 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 679 (.leaf ⟨.zero, .zero, false⟩) (.node 680 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))))))) (.node 747 (.node 710 (.node 696 (.node 688 (.node 684 (.node 683 (.node 682 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.node 686 (.node 685 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 687 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 692 (.node 689 (.leaf ⟨.zero, .zero, false⟩) (.node 690 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 694 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)))) (.node 702 (.node 699 (.node 698 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 700 (.leaf ⟨.id, .full, true⟩) (.node 701 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 706 (.node 704 (.node 703 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 705 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 708 (.node 707 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 709 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))))) (.node 728 (.node 720 (.node 716 (.node 712 (.node 711 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 715 (.node 713 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .id, false⟩)) (.leaf ⟨.id, .full, true⟩))) (.node 718 (.node 717 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 719 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 724 (.node 722 (.node 721 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 723 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 726 (.node 725 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 727 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))))) (.node 739 (.node 732 (.node 730 (.node 729 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 731 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 735 (.node 733 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .id, false⟩)) (.node 736 (.leaf ⟨.id, .full, true⟩) (.node 737 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .id, false⟩))))) (.node 743 (.node 741 (.node 740 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 742 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 745 (.node 744 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 746 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))))) (.node 792 (.node 769 (.node 758 (.node 751 (.node 749 (.node 748 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 750 (.leaf ⟨(.mat (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1)), .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 753 (.node 752 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 757 (.leaf ⟨.id, .id, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 765 (.node 761 (.node 759 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .id, false⟩)) (.node 762 (.leaf ⟨.id, .full, true⟩) (.node 763 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .id, false⟩)))) (.node 767 (.node 766 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 768 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))))) (.node 782 (.node 773 (.node 771 (.node 770 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩)) (.node 772 (.leaf ⟨.id, .full, true⟩) (.leaf ⟨.zero, .zero, false⟩))) (.node 776 (.node 775 (.leaf ⟨.id, .id, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 781 (.node 777 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .id, false⟩)) (.leaf ⟨.id, .full, true⟩)))) (.node 786 (.node 784 (.node 783 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 785 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 790 (.node 789 (.node 787 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .id, false⟩)) (.leaf ⟨.id, .full, true⟩)) (.node 791 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))))) (.node 810 (.node 802 (.node 796 (.node 794 (.node 793 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 795 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 798 (.node 797 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 801 (.node 799 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .id, false⟩)) (.leaf ⟨.id, .full, true⟩)))) (.node 806 (.node 804 (.node 803 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 805 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 808 (.node 807 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 809 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))))) (.node 818 (.node 814 (.node 812 (.node 811 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 813 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 816 (.node 815 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 817 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)))) (.node 822 (.node 820 (.node 819 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 821 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩))) (.node 824 (.node 823 (.leaf ⟨.zero, .zero, false⟩) (.leaf ⟨.id, .full, true⟩)) (.node 825 (.leaf ⟨.zero, .zero, false⟩) (.node 1024 (.leaf ⟨.id, .id, false⟩) (.leaf ⟨.id, .id, false⟩)))))))))))))))
private def asymL6R4EntryNat_tree : PairTree := (.node 97 (.node 3 (.node 2 asymL6R4EntryNat_sub_0 (.leaf ⟨.s1, .id, false⟩)) (.node 19 asymL6R4EntryNat_sub_1 asymL6R4EntryNat_sub_2)) (.node 119 (.node 107 asymL6R4EntryNat_sub_3 asymL6R4EntryNat_sub_4) (.node 157 asymL6R4EntryNat_sub_5 asymL6R4EntryNat_sub_6)))
def asymL6R4EntryNat (k : Nat) : PairEntry :=
  match k with
  | 1 => ⟨.s2, .id, false⟩
  | 2 => ⟨.s1, .id, false⟩
  | _ => getPairTree asymL6R4EntryNat_tree k

-- Soundness of `invKill` flag: verify once for all k < 1024 (binary divide-and-conquer depth 10!)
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

def checkTreeInvKillFalseGe (bound : Nat) : PairTree → Bool
  | .leaf v => !v.invKill
  | .node mid lo hi =>
      if Nat.ble mid bound then checkTreeInvKillFalseGe bound hi
      else checkTreeInvKillFalseGe bound lo && checkTreeInvKillFalseGe bound hi

theorem checkTreeInvKillFalseGe_sound (bound : Nat) :
    ∀ (t : PairTree), checkTreeInvKillFalseGe bound t = true → ∀ k, bound ≤ k → (getPairTree t k).invKill = false
  | .leaf v, h, _, _ => by simp only [checkTreeInvKillFalseGe, Bool.not_eq_true'] at h; exact h
  | .node mid lo hi, h, k, hk => by
      unfold getPairTree
      unfold checkTreeInvKillFalseGe at h
      cases hle : Nat.ble mid bound with
      | true =>
        rw [hle] at h; simp only [ite_true] at h
        have hmb : mid ≤ bound := Nat.ble_eq.mp hle
        have hnotlt : Nat.blt k mid = false := by
          cases hb : Nat.blt k mid; rfl
          have hkm := Nat.blt_eq.mp hb; omega
        rw [hnotlt]; exact checkTreeInvKillFalseGe_sound bound hi h k hk
      | false =>
        rw [hle] at h; simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
        cases Nat.blt k mid with
        | true => exact checkTreeInvKillFalseGe_sound bound lo h.1 k hk
        | false => exact checkTreeInvKillFalseGe_sound bound hi h.2 k hk

theorem asymL6R4EntryNat_invKill_sound : ∀ k : Nat, (asymL6R4EntryNat k).invKill = true →
    (asymL6R4EntryNat (invNat k)).matOp.toMat3Op = .zero ∧ (asymL6R4EntryNat (invNat k)).nfaOp = .zero := by
  have hlo : checkInvKillPow2 asymL6R4EntryNat 10 0 = true := Eq.refl true
  have hhi : checkTreeInvKillFalseGe 1024 asymL6R4EntryNat_tree = true := Eq.refl true
  intro k hk
  by_cases hlt : k < 1024
  · have hc := checkInvKillPow2_sound asymL6R4EntryNat 10 0 hlo k (Nat.zero_le k) (by omega)
    unfold checkInvKillEntry at hc
    rw [hk] at hc; simp only [ite_true, Bool.and_eq_true] at hc
    exact ⟨FastMat3Op.toMat3Op_eq_zero hc.1, Nfa4Op.eq_zero_of_isZeroOp hc.2⟩
  · have hge : 1024 ≤ k := by omega
    have heq : asymL6R4EntryNat k = getPairTree asymL6R4EntryNat_tree k := by
      cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
    rw [heq] at hk
    rw [checkTreeInvKillFalseGe_sound 1024 asymL6R4EntryNat_tree hhi k hge] at hk
    cases hk

def okStep63 (k : Nat) (ok : Bool) : Bool :=
  match k with | 0 => false | _ => ok

theorem okStep63_eq (k : Nat) (ok : Bool) : okStep63 k ok = (if ok then Nat.ble 1 k else false) := by
  cases k with
  | zero => cases ok <;> rfl
  | succ n => cases ok with
    | false => rfl
    | true =>
      have hb : Nat.ble 1 (n + 1) = true := Nat.ble_eq.mpr (Nat.succ_le_succ (Nat.zero_le n))
      simp [okStep63, hb]

theorem hit_m4_0 (acc : Mask4) : acc.hit m4_0 = false := by
  rcases acc with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

-- Single-pass forward evaluator with strict SINGLE `match fE k` lookup (no duplicate call-by-name lookup!)
def jointFwdKilled (fE : Nat → PairEntry) :
    List Nat → Bool → Stack → Option (Int × Int × Int) → Mask4 → Bool → List Nat →
    (Bool × Stack × Option (Int × Int × Int) × Mask4 × Bool × List Nat)
  | [], ok, stk, mst, m4, rk, inv => (ok, stk, mst, m4, rk, inv)
  | k :: rest, ok, stk, mst, m4, rk, inv =>
      let ok' := okStep63 k ok
      let stk' := fastStep63 k stk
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
                  withStrictNat (invNatFast63 k) fun ik =>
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
          have ih := jointFwdKilled_spec fE rest (okStep63 k ok) (fastStep63 k stk) (stepFastMat3 opM mst) (stepMask4 opN m4) true []
          refine ⟨?_, ?_, ?_, ?_, fun _ => Or.inl rfl, fun hf => absurd (ih.2.2.2.2.2 hf).1 (by decide)⟩
          · rw [ih.1, okStep63_eq]; cases ok <;> simp [List.all]
          · rw [ih.2.1, fastStep63_eq]; rfl
          · rw [ih.2.2.1]; exact evalMat3Step_of_fast _ opM k rest hfkM mst
          · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, hfkN]
        | false =>
          cases ikill with
          | true =>
            have ih := jointFwdKilled_spec fE rest (okStep63 k ok) (fastStep63 k stk) (stepFastMat3 opM mst) (stepMask4 opN m4) true []
            refine ⟨?_, ?_, ?_, ?_, fun _ => Or.inr ⟨k, List.Mem.head _, hfkI⟩, fun hf => absurd (ih.2.2.2.2.2 hf).1 (by decide)⟩
            · rw [ih.1, okStep63_eq]; cases ok <;> simp [List.all]
            · rw [ih.2.1, fastStep63_eq]; rfl
            · rw [ih.2.2.1]; exact evalMat3Step_of_fast _ opM k rest hfkM mst
            · rw [ih.2.2.2.1, evalNfa4AuxNat_cons, hfkN]
          | false =>
            simp only [withStrictNat_eq, invNatFast63_eq]
            have ih := jointFwdKilled_spec fE rest (okStep63 k ok) (fastStep63 k stk) (stepFastMat3 opM mst) (stepMask4 opN m4) false (invNat k :: inv)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1, okStep63_eq]; cases ok <;> simp [List.all]
            · rw [ih.2.1, fastStep63_eq]; rfl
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

def asymL6R4MatOp (l : SignedLetter) : Mat3Op := (asymL6R4EntryNat (encLetter l)).matOp.toMat3Op
def asymL6R4Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K asymL6R4MatOp
def asymL6R4NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_10 (fun l => (asymL6R4EntryNat (encLetter l)).nfaOp)

private def mulMat3Int (a b : Mat3Op) : Mat3Op :=
  match a, b with
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8, .mat b0 b1 b2 b3 b4 b5 b6 b7 b8 =>
    .mat (a0*b0 + a1*b3 + a2*b6) (a0*b1 + a1*b4 + a2*b7) (a0*b2 + a1*b5 + a2*b8)
         (a3*b0 + a4*b3 + a5*b6) (a3*b1 + a4*b4 + a5*b7) (a3*b2 + a4*b5 + a5*b8)
         (a6*b0 + a7*b3 + a8*b6) (a6*b1 + a7*b4 + a8*b7) (a6*b2 + a7*b5 + a8*b8)
  | _, _ => .zero

/-- `[机证]` Exact order-4 `SL_3(Z)` relation `M[-1]^4 = I_3` (pure definitional equality `rfl`). -/
theorem theorem_AsymL6R4_Mneg1_order4 :
    let m := asymL6R4MatOp (.neg 1)
    let m2 := mulMat3Int m m
    mulMat3Int m2 m2 = .mat 1 0 0 0 1 0 0 0 1 := rfl

def asymL6R4Chunk_0 : List Nat := [
  1246091442796401623707533712346802807381654821853286594221280512270643418774594408914636518812169464812113744194725951104441200949200090276414383470486776633542897738118468811218809893622673312035771755080826003556699566948636217421910692935567541984410765447191559920956471147710942788245080036397890020103569813647252712877767884656546639065459077906209922450854468433260229164715475270562325384323394013568459448427607611969030073005811441080044937198175238060489109329859277063215572181354019205718514923734526157986254464527703990704719837763283936856431653119097380910891680256725833665925231717566952715570417599965040506418155224002733577917576269073414249402991002192754198417688797750663246907064396370008017853983231730,
  346220092205332201720434140212634397642711719775802060027424955309892922588320841828971191099858245207581492248062457745551814863665473277979054202025835800617407459516248477683167117351682559926893162961719125042511117374961275253175648682753108581239760617763774672834625861965844309621665998902186636753660743508322271332021787312008658036631013445150581766627816526718101177898616803383469882565237948515880795549244473802735375374337197412338863721242892876325453722210434865680288182494993118669166323956745458908084872963230641140546878897890973653491552095932,
  20107471337335301520074242738756442515705007929473187687389321844326465318157437375364566479651247187779816412377242111427613400955841823857898650266077548648138657047341728390498288223588601368611063336516,
  2818480690635615228437822736058063349585677191708487985989382957938654975236484198463166653952243130682407600606289749227955622676747693886912206857954100453650740781996612353740762944151206449838247841732327485046534504076088196998437568484913621005161513131751423603244683699139669053149959316926738677754739908645628029089385652674274218163649234036467312108525314217837247515760103417918276227,
  182339593226348150682525585995729710996194087297227293676806363012200381771109188410713037169409846858518586660879868821435691179536713674591008696779668772088237646857492501464828421208691237343377631326378906649054418941353696462347560050700265241614614482885666804386995733560043990328984338063953508,
  4379594679025580848990109463703444250876752089752414152744295442152202290340154620669928990875287139176016421872525006526038664205130769661488251187772899706092708458894440976184522753714452627445778170951540271182446496232542248857245968276463920237547739719283891522850200817341167279322487336275714789359725766722999704171,
  108213622513442086144346844045129122177054249163867259956284604320765343302565105267668572956836512377952236491220504420074972730927481447834557346327422658317168259276386646159097124453424462512806691584223642908433092289017835128715854,
  47605068912971277659001622760213795864526199903885403488170345810766590388999159210238212697933573847146291285120701475453481,
  15127180138469576604090797927531296833964921081090904623539931647936766831544334182393096482769048280115052194624087583533622599364006252929048213811492465888952649941560,
  4283448697487749864413817624963263640001770071153501820850536750198992066401493072639600939249184,
  9870945844142465369940167626310068178033945598971187202054859199471034262954202991581507508657128238191857568871974,
  201107185894400961802853175463355524126672790363208330883129662473590011447889435177952797,
  6067680071937680515010056
]
def asymL6R4Chunk_1 : List Nat := [
  1080812039516364251891545570106667121542584985652713127341346011313572196185952425345266659031392857830926449049934900182129080816254085882165122496709524219044450241594750038181755013458566511172994277397591339793993566374543707620934061948050499885410802864547548316761774827187341300534471931133863684910594212720176467907591444248457459320500345228118212931012258008461384178804337635878348396481664709490154656728120804277454008497139290971606042237568293694751797519118063201244888450479408372685162432745521258149708244582370653152542993904525104452909815260244673661117673803891751311168761929594459254036533800268441018953732808740510529844296982496004592074406266143923556228751884000798550145822101228,
  215453286067059407987924258805441239220781583745090567773450576136422037948680763950471368123812363976269205486161820893501861975609496786459041457587091504191436884915863057696093003608929203405576718382875198100108763399658042224891177890063935192377088351995621300200872823843686618931660419427506547763503343256386210633535848939905076845624247519976583467196631041316151489975257851049194224581153034846939324983379072522148250663033411550470753493918120942192558497359360790500265229153789127525666472,
  21590233662619932448270889652760562892337225313595738778893643180084123394382804321881834258629288336640976977759256430164316161700961238512725004312031676355937716859698711410558025485579593251283786868506393008711,
  4085015008437871817828660945201147726911400203472654158497371771879654463656073049376032286,
  164470367406473581966565367030450116926970035502561930744502658103454221573520993852387039211913052689037815240911065431622471181494358072719281583906138690553849576759596097936293714794459821719092777819893483044993523032832493871960523002392589059836999333780004827211019902300505673261988642900825796809645485600996855403,
  30814610162555020464827447039568540425080164395494263212973380437063085454494526162048977344937027104260520116556643889932778495193036954573286716004942868687803403000047329507037825217689911656382623215059268124410474518900321318964174062861006172347639533142,
  32311460665811293355676422068076845403665901240062808311484375354215800929109511752901371867898499636948084915982197955222150575475102669750725883430684900174632734323231926388053601988266224154743814403880988183062848825078383622997652507965921500108438239787607640,
  140263176514608842330857413352163616481228041385741685793521865780191875594241822562210238076482814973949638381122356045933998644920894950521409210813367573792829994607114278848059559129851750060609,
  346997696390003159635687652650410784906314701975857503638247927459213126701218999148263912536868917955697162938386067295660500535403269493461520289481315321396,
  15127180360099746652757783286785250482694283822468752587214133939706412828692810589548190002705021154167024170037171756430528087263096756320805422286600312537606819679800,
  3804466695001229460982921204393448668669615094687143593477551162428611123546223131,
  27345410700857969318940248240156704922001172354521113050484244,
  6362423699066011801769698412042,
  348831081160196
]
def asymL6R4Chunk_2 : List Nat := [
  471250367066758610686229927782856087415157187535104597063226596012497488926333711732115030828165873350410642659016826118535249804993941869319593370821597289900158178223143675072922204957832051715027829319412324874675688072348782892058829933734380267679892188218236667424220782695518978633328087251780705623577666358683204186190822115801485830760654020873049461549276387804122859132898553680512162412794429171851451740282137352893236805178332987575507081770508637254230032969135117870397989253603846335857027605490428957208046671246279811690865360719321726019413664504105178416603035615378670682033992238793,
  1361885198698871433538623280296458621622032164279441534022530518317352626424757092064416202327557651746164825496682794008997397800020265161450513365185114810384622928415081788751501628179406532979334171983992588878512215230353862085209464426074170670956813465960168520349416103926084683359,
  96195464603508576668372432742952262913919481150463310388710517335199902143462904117989133039836502315661842362074624113965314852707286634599696013553740473583531667024952984321886313611553171824582142452211275237452094917884002722783809947318265134517581428125513678108060616046972081962538184729827766499394669211995218740570589290623619900270175688671068385716325746773704939195198232278317985744045702,
  96195467399616553358724322491826629978528021427415109544305568643107165061029356324578646547599867584967812831454881973961413772766952405996733330510731655307950431029385971157643135361102294191239217755064427880635314332869579899742026456338242234392803781326312791228032894345332100575817869814691687562618372090519137407574530312553161844924045415758050349291740961903346387519455622437903097796759174,
  17440451285703156239089107645118362897261313857068667509883925273252502765743724595361767788115189039857624936065513765535324296651637126613776133025723133824689533151670772747823944320574,
  32311460665811292971120473676802320869370881926242942122900301354239700296943272545702597985363948139901752969859280314888663872683590882415231838466823912391518002397854706631832866082641548125476010753691723347832927911751904386128964087386649386983939025016552024,
  226097738765240473911260894758426032044024166062650792080156524668694514846429959173900150364048231007475259168296797450354974568410581162534912941104211734886708463120611287974423610121759448747132210484503148998214599241,
  154220993526609982475123968508594294688758025131493135663893560879827361352235313617952741891806115076897993932274405108483961384436147947987315077736701260237188762865090150169375826481855252172870367794169413,
  17859022116560031818787595215841828025298283870257509853187125021213490788125566211310305746141622041083089211690230967579763011482798417854540180568695602271908219034299629994457680306863679,
  94700427765239198079405057222297931070315085582873060972621330393460015042479470366391122467406037834688292058866437334646909324114345418550590070153910428465544874991843942487236612674361157919192076620179272262,
  273732916883823712815933477925003022461120666582281939143582816784702190318127061669583131992312270680467094591754661988910772778,
  9193034697456718767006106326645303683387064932818698884970377385123664758126607628332613216135892821880355,
  2482530352324310247825503753,
  22089446849658020395134217656833547
]
def asymL6R4Chunk_3 : List Nat := [
  154580151756546997946746225357312987487560691903455664078027583098581196244389514839796842597216773514761395296494217857457989677487284313425143305760578906234531999014984748921126932253664983222718156492049965980735066157461531729699179659690348776954159062443240152711085653665946434527641267113460835302388741055949838466617735578302566064188197656880052484510401747453482554394388009126090549018485623165273838542683824730160319576814573766959621103530919595674,
  40959642507266510572442264770687718414572594109254802522854981793582575079822787926009595936490065750296993302680998590189904973941467826275012425767343385778646710368166012033066473157765326952337741005171562235439737077605780622445414955212325626814276455799710085558588143225629079599405090402,
  24891843857270520915271272290324674653996691688599251302317346439379514162655138030285416625098303261796906255794112159595773900421590535618366883340925937843725162976073424008526289387943586331986930391260456280959286732614484507213,
  59862584588858454818182615322989986932502311154052404436253033581825141274890223371372116338174112166623139719338942175964156002910213592462493564582537377825619774128423613143643032465090973995268080884778674531845285866961386259381693017048780245354733629403590871601936213376247944762416112517469706688572243950400453964239372950481400761970,
  1570146732385697610747554858464505156765346540417887243553037368954715500264579139089094725723300638085779099271354317830005120979276642987229679342505719614911484887995922253179348395715569740349708794495532612256617799433087650319089656497474347479054904523600283572989479817718110429835388924634922501733,
  158154386484903866883747884996185103196638256030921329749769058777844673047117984561250164192718539480132708702977795967282661327361615088178122787841924427157123525601019932686810254488276314161739634594549238136826223685883312930985453133941626667794692334281749885747904631270280798,
  97608719742385889266764647801397201732898735184682632573038269867413029103926796448977232277112701173787465503556446700804131924228981649144756316540808468666786821158652673838164991695858846316843350110223730253080137938680743503196137329652128190225308245,
  801894734766727377990810778093850446549961960714652406630477363285522924011465526954834669449460766716816503090401947331179520293822314215759422123998618258300341331815978713049379983841475289744985471399165371135584536241969564564017742,
  32311460665811293138926905106962621844768858461169789991818157179683734924620980028997667724662448784856287800988575986073610615718466460145982340620895282277716251868794366839544138945726086302090874364521481505538215567095556639016823317347769564639094610258314840,
  4491521501416914801827583229913479134578496054129854325300172423376658305019011923316983461261713879586,
  16632510701394410283902147626672772464751656795865792265978276452040759550879069253576269515442371702110909540411510125166423986122201033227763751673257956539322724251073343723161148,
  10598847304086154143600595854847238003649892252501223316672109983363257089138993119471668260705262266797095398506032229212713,
  43942380791095569791413178869335713884767366074661637412846999421957383264344961274446694649656806097954718645763172973096,
  5535720585732
]
def asymL6R4Chunk_4 : List Nat := [
  279674355101749527860346810105929858475746360034142872753467868243498875383370118533030591096044344428774132289542855558927308513238777366315064150634654632560152167497776265107737780828533827267380555391807712681962372654857047298393548113159034092421144462027254077208378542234872879462211043043601242765925843880562367828805095712978967967302735802683332157735602115636829156213019676520869400568999764876675333983977218925443489912987911112707671572463590763841329013355618842710703639006985824411834742866044212789527903424305193154227,
  40959642507266510483809150165366507480378793322811787685226208815748168736415238920804789415231130646251525436781581769698837918815475819035268241797307421091843677880862572395926163504556662212474622278708823121590424774720240333635199507857176156052591626759265543756026353365518342608881978978,
  15786693782196817796679935728957177357986597793808120252062588589776200334251267137872380859722404987267498108675617333774443749784912262292651517968894463352453112152763472206597611607704630330865533475073979854116711042147124848111937879850778722069891149480535,
  14426403177709175654751674340647962968475995724163059869988917215657528347241951819962706589801704540681019480633849580357825537632345763030065018625312948334104118,
  97608719742385889266236947023111679236063157719936658736478490901364787301070602030616196248078092753405721099185634789641374422815512656035023321373910969095044539135651226904268626918926845647458443862966146569264092843834517801095276520279953425785964117,
  254563423013112186673406082838990062371243773256730735818248836615519646850745142347439488257824105513008469389050662810034842830059817055825310034975330143299366186933342796179656516654874962206695359258544521620095850227108607324718670,
  32311460665811293138926905106962621844768858461169792542806775365173861893532052264899025050501465059979745479652521094361720910907304599402507119857997969900099836899113915094617356816792817715963371371134752709769090515626587167344973132863152910484408781135430232,
  27368872394361618085743804387491774049020144769207913987870952842716698088521582222246550996445849342738188625206254853484491600354796354737585878627880283539055495568617723985181906505872711759099132401037312263706634183257081590373173969145425,
  84662068798578822270317491110837653083084505104586655274896576466221930198855283007123809465015782151932574511491973440206169138959482093780662817269708452840901780105389324065449086055332288313556054840285484414993219138193991933563519567,
  7786803092902909739595504339770912155553141603305933215312528723947916592491362534940,
  631907989461435141258506700481209253953594831656779755621590884932836635325231313632402833999186508255911396961228899931583376363778295642291818222252040667320300087083171202646023183054408090359593082888563269,
  44996997930081863466407095162199771018001782860453516710755327408084360462689240345033415321248569444305631893261489124694569,
  8561680543848869687226386694435576041351482122159696983398365526354824077676119021851353807851040,
  5518522877444
]
def asymL6R4Chunk_5 : List Nat := [
  147419120556399343439813828809082972991524402526336349561717589472371288532628550376698343846527837290536303802961557252367009809005054772782462411652163416132480620398506878777625019315400107596128612987565961819396082074605495195101909312906597878412398397868385460578046468416162905242577807534657321264637700134229505983941779688170019210994908956957909744758742095844912696850465868190376394117213320905862954271580376377849309064296842968791573513375384,
  28025724680042022014108913156879801180960501584066894449536215198761605418540280365527684201261838582410138100711295628442283835228084828209939295972758233846503522545055683315346045260856989155850869212932427770697811709625542611314327297205472850,
  15786693782196817796679935728957177357986597793808120252062588589776200334251267137872380859722404987267498108675617333774443749784912262292651517968894463352453112152763472206597611607704630330865533475073979854116711042147124848111937879850778722069891140030039,
  54444703518000510319491345692758829438846361112202798209412352281856457261610761063025609661833227274531640495257496171793030572490891865384203033867335302320189084174942032600045639574367325261003256496017393953811262646905782581773283431873590028132907534148653730790339314476356217984702334808081961329894286448358782643557371502,
  54444703518000510036738068082634293443106272295321588135107733141139819715825240477518297134246466969358966325333819807486268346288276372239562641623832493045012980568257665134061667716142270169096490365551256871616258706246120311642545358788025831417147002198870753349977099117140208235972237527020438024101235649879712141617684078,
  266929095849397124253253456718976843640989310786449688041356092102955129216166938382108708839436169262408368798093187806695095355372802729129080295234291780338360090954995076152942754629584462359554556880838492860440674760190461041734833797712,
  1887467701243477474217141906442387400236157115939936490877471217730974955276553887398346266353910782213761447273067816605058545686549227693173597793621945968293499432531403546515108454715613665053138472367854775153089058538637134996937974851505554776856872256301188818290375022260024187972439116170922596,
  23738712174673577279219688616171960276313972749455341776088366160941114841063279958643790753034973975972317113983136649704077291622228755521230702747873587059837916851804257164083206776568795703117427345657229526440692903820875,
  26727414447618767661859183972159935594746235126179603503780227385465525477071857638912647457466649748767762329302983255355948828471480815173423709597539339393608882391228246079279205572141320077245246485388000257526009944586993740598802703952,
  86129537308114958122621650764551523351219627219192775412539346958463475808547943393771328786471208493724508869580495753871583789703576838210410732831608510506396435219696819500333571285756961588369986,
  15861998040875874705724956401568651781893539761243341645657197476796921842481862402634849655891690430802395091542736329467117833550950057606321857548847428218917278574126829114,
  41906719962211198607838801259165914525833190401467991340001997591091511105909284325649433409110076575974406945260070,
  179861435744436618880030834236054159248834076957562599786547555603339121507976730,
  6086589152182431326945800
]
def asymL6R4Chunk_6 : List Nat := [
  408744537406696877955411130268044493144654119866965820646204952265327551534588548565979224485583230558347971969453843904657901375978031983000540528998959380596043918495253728540817475671016778984562791316771245062989127768163218495290856952772956072333827317650253748066072042012113698713812812896521627102264297806934193769092344727102779334709903849185082745940344838805215290129811993664649069789492654118653440244668466067652122773314789406942808316939511454052552186758342140997990197554337840826245550068505077791343853065873401099461391499558209301541714626825627272950483240617667,
  831913566336599700331200986418130085154766707125193490007511791111536764311154532288830681482052751069002656839470039046648211333045597262476333202095986358883816316328738080001044436396680228246710905685470222269437431423430287148151194984179844984009968629395632492625630623764003391251717208239375557703573817892449220729966105918319877784718734897336057116137915338435282996357015982140225348982581571028877974320400615817774032069651169520949953765345829806311473826951044284186301333245604,
  165979174101271577517063546880276298893055966971745164845036589105035756771240017054510565500494054943765909016250616765367550230200938574668270957298309279209405878839530652631857398543974256973523882950248947877562506932684734021166931860129903330109192149672203494089317407125874402527968903956234783410611217754714663039767229541822488619393555863584903313391448478263108775285616339544856930029585761713192394708480831661347566397535351734380779574146177879715844228765,
  65819607824174251242614986039312628381979067487420593067013717434666442039539693898828047901251804998500834741203555497428916284521275900802371468607234129258998710416682357349473071253770512901551185884556485305177733162323905037705168852016454516843177107715007095940706974485967262563639232201068147041739230113155712593395467791867462657718815765182070,
  399480126090395053393161149196386892935307406806193318322507835478220320920795792300082070295733043831799452421098541353923463166970192694451445130533544147183978876460309523897011918585660701441663635842307341292934236560221072332229048499895426079263288283503367211413504338597557207086972513,
  37252577846872109911002197427607076156882077740042829494787031779774973202708323316108823597685484265059316010872952504015457394551166369507148009044388591024267071983412146513254834729507021075888144821517581790830039179328122780276387506526155774123905925865623073663831189293633118,
  32311460665811293138926905106962621844768858461169792542806775365173861893532052264899025050501465059979745479652521094361720910907304599402507119857997969900099836899113915094617356816792817715963371371134752709769090515626587167344973132863152910484408781125979736,
  5970256123353261841069976554001303870310103444897806793926259455028163059016102108874943122072053487623225195334814078573018608561110910510,
  60742055420933383288373145765982903665734338175346309487921848690463423541627641690985850343025298187293805044518023825527986172073848948468202064649053596922415710871754327391814839384828677946945,
  678506037204494146232606640090915302065812125900123636767401250569558126308136703921572284481055735890893362155537976294051809744921794694565668438237343533850676207732043086833414558919126034183066292718549039653588552,
  14772636853974195854482200370699774270778093264664841485821825896200651156233495476315589301187256752329315144142821738000137576415156999236272515308901135082279591479,
  231860799348621629672679113547940705464766578610593278880502415940498561694240209579093052926145785416414755,
  27590158502483065624943856705778044753137738623769134610,
  2102786
]
def asymL6R4Chunk_7 : List Nat := [
  7876572797509073497528516494336624958712279721516315990201634880529538967131065222595794335494960031635435050179832838643939924570131778607770493600609905971109958010695230712513207255678388759199928907674567307057245607131052106046747079082437735418300915713124565634088290738923642383954299708142447325192579604503599874447978158384225031971128262778895977743196287266147247321289518055340699244604880636593849815355320519694420668385683743738049586006218910497920914093320309295920896823878837473965046238889,
  39062159068361769268457665224731176771710008725409319422583562654100498661671663924280058945065844986972095553699498164832671660769804752742297943854432825370933195439034463847600326152270563629425438522139861695569556069350227705256275951142030857613872698333620004020135427754123694458464,
  17440451285703156001329474679212009224625884795952730430868763351572385624868453113738032377104512466321500031892315999910282337519824501379261934434525855302419140533920941567558930140734,
  4596295214090329635680137615677849140104402990851891542731400048657553091816645858322156167181172499465348247597850720903212674384072159005098114644495767942195659949045235729352817150334911759671728058085193119528010957192720747905892058740655970262438340752515010017098335945527047493642903644766877644852930896021001919326937209772830190820791231060528894307025348868091126883480403920057310193118853,
  210223238171921753066995483889561023883353949434015983163608706918606687216456052446224421641594665613210207586563037385460523380966299012974806895922819545461044429864875654150724980541970149191428861762495021217160687982408911646774629692044339731606869400313298914029654720052811121659839266500960281597823070489955946,
  34694166711412472342297577321029657301663114954778883201121753158433893785768230236604269306932280057710735173718588766637808493706761621530128734848950471362700909231565283885591297640118481929548171515680911668177504793216203188410672224094237190886196880598909452413602395,
  124761812487155019758725773861992093218499354558276491498201995435418882358882670811882260881736023001994924998568510538765499010243472359566929134774640493909399726172784638118892513206733365946489229692321820947807950469500323507246066373787626177054292,
  49917532740487770442565285587413941212441424590416540848011708528870388283735182368034744119290914688529644069592529679075760555563,
  17440451285703156039069099129362315704634709725102618167430878051496081648118531999183039724649884271603492324450324127825100808653665801341669389791143517367065623126838951538052695082558,
  234149178934537599751865073459098090979114797154955832563417983007681778989451222311407424703911055181382468169109030,
  13120737255766631021457802047900021065691579347798751572741525496701624375153686975434359018564398164040906276945910816453190433921256995064714939613746,
  10598847395294750482176390357939922995046525481356095069779841064903208164672208033782012705531918507152278389965685784577577,
  74858293486815832503029712555530,
  3645101448905636516474376
]
def asymL6R4Chunk_8 : List Nat := [
  140589829021834701003850773629267666782602000165526632706453281265639298343911732119816838332027283164378729357353192153406559812506461522432528176251095930499163409314659985209113436184577490120361964572009636868553726641950286352108341101238546026857828179991275509933032039795290878924747872373109081635671077857815992405048511282094177470112310738680196057864137072358215716515309332404734755485122239470877492358809951479501864695216874018858602134,
  399164589630492894812401334156364784927566431805405389438821938825227845586226100752528172197205458761592736378087830714242192044562648705846665985447542891944337066283504957095465279967079805188989485492716205087970436174074628432025557659988609606125358293157179274375443334610039670504218869020687081650543502212942628708747643579818052881021937729574857973860491647938717570768747748746356024724736375894766980300521317758905428087436193298215127154776322731857309814893067144351467508675849600746667297377987013454138461607854292581547253371352446883430398351668894670164937674434,
  449034111384538665171826573925324928184247323121649105400885322530883049574735548041117239999437553980977063857359837262032731686343159544905417074131361235581218954455721804340714291129532263082082981550057143595773809989457149358919070953955249358735319820123466427631797197117012266258387505929450145317194656038689041387161614278052894337471533978333837915190317385809795368377055241804226712551488078926717128330,
  24308441266865743181262184257194205429262415564430186345693372964599628718316141821389819822811634277823096863986429032410048028938813279302936393927350655753727573636764415953042075739056560957115303642501503835763336373121060428,
  62770469497846843133013639335413400503214179578310770296956043183668805274971743537261051379797330906137211944815536240329691744257904410833722545732588146696262831752741540679285224135121720662943083048114808926636031162008671299647699376385633047019355937306610954486080154274985080596026032634340485163589615403994976301857394894885114420807091828,
  15861998040875874791535100828507051776660155442281694180322190746821585708182332803424825393830239348088823954118275834021791806095967561182372290547755409254674652595663501882,
  33881022179113742521774977852568024708655385698026253126095462068785318465103925601285087643778324706571771603438835943947152927032245238999640992922304674509127053451291804069497310059140773443749077845976945128133999074144369658503942202707911269559725273786107159397978,
  8767160876901242521777068072199621587709150721799598076751421935637112956372157142397589475268588065,
  8977572737946872381153095654504478583136171717725726424063924530163036012073314179270035264921665553954,
  17031690708694488352573008743135288262651714201219091275393605252469530857205930911360078569547292748530472957315665214137804995997236650328197651451772937538480791721115707578149231165,
  64221861474404192310189178402348736609495312333407163066719108456682477575555859057174767303393371999391801756880576531774978003637468678859633120061854245894556239269432,
  7426074225414577630789383487996128513824045948983826805263933809149249359280666,
  6441092646586475705176110503134780122706647857116382458023444,
  5586757312487571508118163000253313851592206
]
def asymL6R4Chunk_9 : List Nat := [
  121942238443871042895836805828164011938065091270755392859521298808377302348493486883326198524840575785017426827786259878066872723528690074492603216917629575221907440486115599302362092537086552998999757065999005400594225752554477847469807606515368078896246851430527564984170940442050698988020449840290888746108374808451138894709320689281072595500121784755319753612917916561653607539461269608967539773136221721833727705563225627588300432,
  260467040447284959126586848968574645440789274903147362874325242120305891485295395081877555552145136586414137664760489803109841126393470351568308842973415399115584913520340813629955591779303189407035771668536548995394974216110317468698809894279139346438273768307259034041577615825934066858791348646386694571344769974784337190093063954022541784829536686768862688433767359830186295899130889036571778704435817184141452851263865060220379433409691449065915818807146791071801872190393368311308350333553942111239661252191113234115694956208,
  105768031870872305802291917845862217261140451275124545052007956626732408534842788647486341963345019414652106781377207636251775672916052887027997490248075081740961012549470466655882585714398236309587198633154803888794657044148578082561854780483655999968746343865599883377413596108544484067951424148705465085873164879815364694861069130774122663243831152753483593849932567112855537541973950383199733558730447253054426762,
  57089409436090903108770957301130282337667761949589161335232766706299916529550765391704670274900543371794833869303648162807613375578130333387845577795541169958030096832833615538331353156410289893551922982478045866593559302787901156648122369912013266583446389524525301205379702537381921638220625497011544347557208406839191403898881426067056,
  57089409436090902997588078896754594153041424936020729423274374376521442634880172238242459962057587413795963928248331212118960972559385866344886195477452618822005685714108231323078661064889632748521481196236105712727037901651402138053039873906504676351282942960427543137247186397280170236498886786926238834757300881053264802943177133533808,
  21084211865017701085651403595175388506811817944059553105651220585129738561004702728948162646601422527897384853744557796784781019308745088428305328811291572015239485820906929964157657870303071303006913508123813446,
  37252577846872109911002197427607076156882077740042829494787031779774973202708323316108823597685484265059316010872952504015457394551166369507148009044388591024267071983410721446796747512174216397375312848463772158723467336717427191959392582537491676208892151901230557891882581621753438,
  28698342072363030542447527072644916409303553622084499916325084363531883948585247094300348622092122708387981415128366723522163886634604613797208664741098340983833330003300202054142015105784086823368692381845676128165852902853385292715067278936379180627,
  19175978982291509170603029955631678119378097466920077979459115833593812292249143004523767028631529881950060932222246818432923665500813503150137269242386318131291481196940039164530937330551042834697794,
  19175978982291509299238012590942468868694768423432900654437998226858525211452156496144994815057130580002563172413349763268938438272079232331510812743699583252066321754161391770270193840872147267882562,
  53123078713693348857611427745246218505355123129515136339599039361955093668430083102248056554659365184191754536171836629087869787674150131679104560,
  384020807873147286249915400204338613394351826263338725425104436893668689759118254585380231365887144804456736101234701609151671983309325686692384304,
  271510189343857197584678198986250,
  3654556568306812523130376
]
def asymL6R4Chunk_10 : List Nat := [
  178218781145512904362529203951137382797399094910325409763890264532383218187371275396852283237528167720252299738885867291582666756300905806210220000612956486440078518958490842667130226883390095419960156015209651378697993346911537034804428388236661289846574925497914407871829970975505740857592367307928814929423866684545220543636286277065233659869158794680883968112354672553799388521257035872162963379858393681043241569656765919689939477671281070928662754129146494755475778277695557280,
  62770470957677245751381640845433138521579531708068194474892367200220135129962507892254156716269563015812247295426702852212942427782963823250222595956226976706699047469392047845259018849094514796921220904736834086729985346166556623244551285807014819208339847648002526866169382025945413145123206363037616158502192670273364817916152450160947570103305844,
  33881023163931444238397567124992621663015875978550711664722916026543097687613265026233879175653844842136232816007630286281670998278199849662616703207868894767991960194156505699630746970929226769080195007027642426159364754167686694671487692659751158239217912981867305387610,
  4706606299228497546936460918454117519466908662632336939756953649825334366020245358921887915193520639452516605540199138204889778569289890821220469395963666372808355787822321386857284761942949641903849531479237754396683220165346045855633468150431713548736860930575370257508696008219696633490333332241282708329401237525505965390783702807378115400490220605981587770393957240925313928683933614138685637753877126,
  2624914693306773182412444368058874597387087709930248545472866816389053105596903896390615640163648063952482864825324853163171208162557048617780401239128876899975110573690954925250972569129622028989948184911466655364757873188786392098700225804851968777516403358198165524047504830304225024906880517421978225703108970677133676679232765617104450393141465295541390877706291356903731371983982208,
  1394570443467644347943550239023573628540960936222148130839071250756969089458951262273962191183419035388072781308603181065213335347220751525325325685949557565833853878697043751681537667255712289770838192111608411011596508395882354775254491572299950767059776989143212564838485272494237703628384,
  29387102712653780207710118619489023333250336724634623316369260711303792138417227172940030578941743422513421145218017011468857384272712157646662696264443147707251700589253062633821448617170678403464848839459414910516398408868081937404521190743846010490452,
  73432639134829119529662507831238507417073850977684114161516772899368094910786597291244015053925024098222975844938257780774701803201969457862976256284038815010038330397284787826681588706078592912899246565927549810530650697,
  28698342072363030598338178395823147543780658762431015055776623849655968467527760194178003882703408309190507275755322767872722003551248146765202254312128433502341319777423904148911172514258970435899409036758706208958905008095602652510812295847637571155,
  652892747013508363591836216332431109223220399124399798026523574539179836989909108174379479992237387232979488009686690171892716997478051715461455768893364719376362603926198665858279811890774996544,
  468026632331938164702619459802485812454300403581543742631333893386042086259043949849904618617886605434388521195773352274604043698829922765229617612716850682301006506640952,
  384020807873147286249915400204338613394351826263338725425104436893668689759118254585380231365887144804456736101234701609151671983309325686701834800,
  22822044210519067119807389007370,
  74858293486739659659070367862282
]
def asymL6R4Chunk_11 : List Nat := [
  147419120556399344396820409486546012699903469516047904376906777200044397299985901838133117508151403267574465987597081513719853346290828619216180541994373384178215973995905383632170294050281680682034431623698444981797365292985379116367147498690573020872533404326683759601764160706363374004819040992799423732373584488184652926700690119861525454948838950437355509290783274332361332009420520813021968381177628306960982528543664752800134129081939481806515650271896,
  260467040447284959633852129384847891079620797998629868984701238160309927138034106231550903006789010825870155498036400405206210977376987129680171418992823992700159729693280075494305288224897888626234757073815322546190283823776714396986581582476417918742932578083559619985710718193681939852876689365122981395079351643659667540757106067462427596217659243024619795628524902865472840571811078026644918112312736946857291352541430508897231977433033748036647303291659099539921368998610202000636022873274668319979615885913227042926768426672,
  18287638647357472507250055241229411784721311775800930264278644400138365828982063092190971037854544759318657379033286965218944065239391111394182958529658373284490206315982098255369789333830635072,
  293008429330127728012696122392528556784653190704785369401602502707448201135519637897717407332064032315503482549224474314130662090298602657661261179018818491386549216836611080823510343157119608155045870639835287511219585189086847194728448043428742959536348712765275195211849513711678270645540890244002552952271209662701868007996610038414717810352763913203868503672,
  23182336447726912632673311897178324232831905591443723979817923326245661366258817117468862284368838707886050708056852093681384657290960125987841628707181191637249124750768609122347608489229601782170249555578877049060990127690,
  1449280099262870190713752244927556960386093753608378474824584426633127053413251342144058426776168674336353911210126397558356703325980728410207033763895111996856000707382489217665142602465879993741484660265419556300344265816999256676350887357075328896538989047028593169636650333063078905889870545097375595468642950760,
  178066009010105615900903892573950019140381429807469770821868861411289284933048819149418034131274489400375194527342507094599059085424496007824558514985052331914496862674682035187555914493096674507327476347894114696092381620616647600020330057123805903400881548345321015212539267488315997684939803611747,
  24308441266865743081319601846020190091795380251459183877065933452695184966839025871789995106896501784248427898583053913482741115209293887160002743360765499813013412935615915847289439117317963656672246737720779089046194229867449932,
  634002277670961243075073579885291529418340057921216552320445924968016315503149617637103422180567093817360511441997170637914107790810582212674535042005490926441508362129485104984475279628933430411675967663907564710786249292098601145890891632208,
  14426403177709175685969160010844513734784051018801598189868861816345946336663164160070986395407381709484913350365834550433676626359715158362804184293685604387640886,
  300972525018805523961274970982253036075946673787038981548326514267610870806776527480265383728751207473726579417332555127212197220873398126126,
  9193034697456718767006106326645303683387064932818698884970377385123664758126607628332613216135892814530083,
  254047622340286637673991,
  6057046666758796310744584,
  3245898243
]
def asymL6R4Chunk_12 : List Nat := [
  121942238443871042895836805828164011915490730496933393436261445762248347514301639281216643680867756063447162951298909227936112357771528751815740141069187236436101488575942789976535998185626268504636354552553322076533069905383734013542708624447523750292308470497752983669116667686606047160634863958929530211992042306089194599265811901496277370373197331220317455328385150857805032393872281333165229707168840485692734036342563067705429648,
  54444703518000510331272707421392497310215305756425962274144168803459436080185079463429304901574009145191312529324930351861487362764485474144318472268222204326957332639761743966188366384864117715292313807277505227419396686692594660820859499753236435010712231656862205901776788243908530304309231660884971370804020386626234242702202478,
  178218781145512904362529203951137382797399094910325409763890264532379621060771606653901282027771959456475424576126982886770733414587575671676269452615712717574432746301480646260840963620501862891796253786562806548134894867913551524842636023979595278615118097955512781842636891642286978565291541949248352511554629906808506891865049583663163214406878446811549262584577515052254768285583809387098009869007789746352566757212156457092286241650717675755581770485660279194543183725973212832,
  21084211865017701131275809771656468493511150559986778308500555565962942822061788649562777029747934970057822342052748858358025262107319737265741084538970139653016275523992735568246401472849532685725130863862105670,
  516941364992426814178031311136346420946049201591693589401145778556530075367103461007291600372890492734051329650922155951210896377862872595583182889236041741531123779494849372828435374935909187256987813922880774499952532963788328719118284904501648670120609916095928814174267449915916176436111747600767733878880859893267708856801067454648060823466144122207061675640,
  14357914353419635382455805675776333635029339836047111968503319592322474230413663271590737000627340329077396507568905810069119732123564280103039578778954177460384888342722847377360410191150305187920231245346699459730224431942453113603637476089549295187,
  173892586923931265528226457591748065566778740046357198068231309971962192317430487450603548956322743555053900905607917084569393638109859382641170424790090167885250842455744174987847572747164721198561988620990346382902716426383444921894853571409966702539923387055977553918495378406558591489199026786,
  30092392736870137179194786594187882319189407185812126789144349164915331642603680252254860899599653040478638746647664653674738956674379543265410490813054055888932805952233277286376020906236282431710795966829992245669344329911938070502179523220497320999008853,
  10548529507521886328734628117985697899095083474077990327851732560655831254815237348139436539646935269654789400038453889478100618163903146012303691685948044294655053523384336985443227215942627373961063300950132294,
  12813220274327083800472453249552066804087127610130421572001280800004320953773424231829922511270562836514137723628993999061777997958149088472475895345,
  8561680543848869685373713266638517804875374999894959671615749932305546460698651810134951051936288,
  46076925880403828189600865445876837072234699050132669209944091429385907390683852489258081861811458923398676675710395282564460074,
  38113939851569578765470502877048388586177250587384243495481574413146812767691829204279959673057809538594,
  6086589152182431317495304
]
def asymL6R4Chunk_13 : List Nat := [
  186875936658437339164405090348329473055132438515991592897764163247683995024269791728334908858482901760897020331711436960498645897018794353970103780852783723279758808076030233437775094891713742841513427496503370644211343040841181644662261734985869659616622369251094403151204301813777142048336230169883927543656425492172396366104154084131731157849614090762917527203292666725505127363885155485470763011310466896558327969382014872327740850836311007592786955594852772634051964704398710240448162,
  30814610162555020404815317143271133049653128235858817622282743461452604549046035237478606496475570439448320827557064401125630753318035726354766991275200293685737960614662471194923881281143089294359393506292289448715452783159739813307908374543626505300290309718,
  110905819787031798688953473131409334010743436804560795553818615175055105304155714155176206252124044749958803016170374669721240933713354065775082273261220456577496515616365499971562749692352657117884934475518449923348566804392233010019053962630164641015592005839595281791912230859346588000907392764711288810104871186314351680131963550349117519343131460455473253190309176114850220399681059858127996424943854736141578880945804,
  57089409436090903108770957301130282337667761949589161335232766706299916529550765392423141676766438122619289463955124305834048825580209428637106080440474981965694589127824016775625456562331792452881750683567934882511598541241877876465502447860281539348676398573091415172830716333817193767949512255289520266859532165408625542305961208712816,
  2523128519339517107052032420684393121974311708706948919106337382439247146978191732646835107436896916431117732150123470142722454232607424821438904321600973444998186117842250007023628528459176528211038805238735760935959341225095827814507521886172643909248347704897631052442412545103365620734036310139946127214318589032159482496646430553819275317383167936258622901611129,
  47223252667636271798148848364079106971434733381930531905592557853317281008648487092995519424819741995913234413589045977279714273940833891550474441242211531941263400337120693219140273609886659013863028110428442346378965938578935073895816163711589015483715796772858224249886599877979519756268770569419535094291369576,
  266098544667672908264789659897657066045288005558580988949997797515267883720809096885774618381165311810375965891485402711440206611044577867851595549904561377071890407864412662968494413887485597339904051708981889647851369371387501980386579264505760188080674045182164483232427006556,
  51115553526259476933186852441511875801540018780586537828363989533563277602544826744867577976779156613473555999320806062412868438986284,
  11380425469850941592504258819823759902681338216413685181540630436319798803191513124970696420609953538029821511147813748562982553521708,
  7786803092902909739595504339770912155553141603305933215312528723948583762485431644700,
  16632510457709461285408709886352610320684132404410504468635749105065776821570385484538606999665228778200276179312422886936760101733884782491415353927233255411563536326452743327729212,
  9639595550920376337832194947568425955111274998995300002006698436983431897416213858967086143947444107674155746853,
  5586757230635306640530878428764972673666574,
  235497549710852
]
def asymL6R4Chunk_14 : List Nat := [
  134076909086069774859703766922366813722147259737342019391295249589939577829694733379799669929006916380695487241653414618450804293828204846087195871998490419206722349566789478057251489156278441230620929061974894328023314792693578633227365844626200380862402648187998267456587857080786264877150181964952341220447893791228804057234182912136053569448185951984832691419864456620698363955242649435083845026263218732340391789028225170548528874468190195348,
  45035603206287642704124164719479739487559833610770273254438210924743978700140504360909295256276570704543863225036360574958674754988969217665042078017435139777944747111199897046873428464373412950236929222886147161063813322041576712877202914093855956125232868321429187552125794266468366264203868934891172269670,
  542848931140480095025217325395333232935595801387879531422681977875003639955352921872859950255236787592327651163445265865113142799408720052465085640703599717150236192348332118458624451962674620591995916418774094326422631000091935203022134201486859651429250695986101478611123548462619915830971741425356784753020599207702848778320032464497082029571764723209579993283094653655169391112121535005273096207835115286866539861349780938920954392743570,
  105768031870872306488910465994123650292181730633061347688758281202620280557175761006776521806091183251204293712304009362698940400501241870120758768046189052207573799680136615342398782821379255260609725377436139156431448914826135758564669880057039377099860046117574532336976030816914683697896431065606699302257527937753935219124504996151811542044498367044582903013041497824953617530110706567484826970902018361710639754,
  57089409436090903108770957301130282337667761949589161335232766706299916529550765391704670274900543371794833869303648162807613375578130333387845577795541169953937315109656918662684471573916410441654282460001635104985509745561014422780697838829784627299052829951136423081641633755081775002403234572594523542788181825732798986313533683142256,
  40959643107371252472861706972851407221027396008476360069058091700189412142879248730895248254309841607832128674514978624163177512463644123848524804523725489084271331823928803404343857591014602008357263592257866558968709089993382305676394058361203941687491327983337493597077727546220732114040524386,
  112535192028139588408714130883824138945267956495293575669836129041763083305006572122574656049115491915001046823212989786724484713184655789843791411522717334020937136503243197391899826179141830267016948351702833739969990652312658969294402081439297703255469507473665503979914843,
  124761812910794176252748024511208015946701754046797691822038429263970250729514385760913571596794400493203067472985437337548777978601521806427056156759558788081394761374810535665178081695270128813666993421768984875816044205781400505613808666155979025419860,
  62199864751035784487294101264366493353711962291554620915631973059034545706626705091569510751257905343788856365586456397340657840203621323231438914200630883248553687932676431249218395530064566217865794,
  17859022116560031938588258429376845125756010807522480054235084193626907851036783769861790179328183252366784189281379583542177861809804320644131687231082081098171250665710672522215353176810047,
  43580287478418882545945939540209559073395558392079644248088279486858798746454748873097438803445640190136677220020648970562839299320392040196487761132959283,
  50662115777676915032969882722134393156907116046520852151781383853477469595205591428262823142443777892875439485914661198296841095703961813550,
  236600285712900,
  3645077205989259955144200
]
def asymL6R4Chunk_15 : List Nat := [
  110905819787031798448962894932911868826955911811359773188563770909625599421046705311659565814321232759930362366583514928979235521847004355632188881513472381581831766670117331303090419965002824782135454655179659286543818947213883559189620193818582879664243036984234548309384805769849338679427556670330657854543794645522591894177809998060070668189476379386640673564028485691762584808921732436993451404893917833032370050043532,
  54444703518000510319491345692758829438846361112202793911005033857536423637969782549444533478152824044013601181597108010564714846540315814758561112688003533213842135427882693218519005717039883314260821596936648091269126974634819836202343534778273062313995177490305449999408041401155919212931811240394289906272216686100683118810762862,
  127865704618520522398854677478920218781797680281436792606039892540810827161635484701168296465402132378939577244844060419401187327150498297989288145844984686748818540054141631663105043379377845126431328630764620448861553022337250996627304924175630436469358355021053572621285664971662743688731610772482122533182445752248384744743184729841094789183623735756802398349661494444882359729211511194933579389136452806575716102980012163241468938047122,
  116293186161127297645059638337020272921594912014866281538085291885265333512767827928235308796146057116248647312944957465307008911043706505172169562774031495758808231509133304274192381555441428367970020726695230803851093194392927057089481841064714371128955635686656863694023243432607437639513336588671300220360725029078932275492585563997611550672538210387449877904268138631445629134616095616809704231748200081539562143564588664462,
  59862584588858454818182615322989986932502311154052404436253033581825141274890223371376482315131126119969319028521092960461835735571147526739057728740196871199995284625158425586933132181791825643813709129041846391589414285027385582633903273052325384170301009677938515013636403546220612814909765315930493895261032651651689672408278017647964065394,
  15127180138469576735026422243562895414184091544465882793437478376212862103583370625023130147390903810734050995196167373150430344464660782528015988908715381783293888929336,
  137177063532035898866166018399242772461161653537755197773795419722960171229478879792296931719691149113208285680343695586316746362292850858171004178516278551835651456916426226413938995347223241139388880944305236932063199980362634712123561225509704911618448240763997784,
  6260267284801269888261791736404816701453990387968744477570098754936000462984284437610678725523511495706182673707168000466736750072548339608454704,
  19175978982291509170603029955631678119378097466920077979459115833593812292249143004523767028631529881950060932222246818432923665500813503150137269242386318131291481196940039164530937330551042844148290,
  96973238031604938833310778595633081416002647636862014435964242322903055403498977655184509406623782742720811068279231830678435147893089708595804231837604278748717951991648197106930291378545825709252686459063575142983,
  15861998040875874791535100828507051773723728565607552021632908921304489919252763256586653709092358377647663287460730444847831823095211775294700006415589576160014867414048050746,
  11933241192309797476939712923390698710324447980787171578844211152074694326714340100915931557419743731796896915791751978518332241902566379054,
  182905920059421043154409904185154595440210678464798848729633084507068042976793,
  6075915353046409832041992
]
def asymL6R4Chunk_16 : List Nat := [
  116293180889006655342068077042240673819649309990779140758640908225798582099410382125978045647027222347732801831483866789677619933309413952874172669767159367544191721927591414540083292398519740147804186673529229629417168137972664540463913321899642737177303070880166563206524791498140687875549224081484801869988846944319882296756264724247629132015582277185328309849894983942711901508433846491179169799610589195455983467199407853198,
  42949298101699488590009220224188645024278872440705963810205185389188509125585242841628727024234743204723623969668591096853658986229530902192610363863583769745535872190540476199350870259752282836010204735843784118366251595726550444280029819716547147603183279093959058468560071411472801621561985215762020,
  110905819787031798928944050047142820326817609836264994952454295127832562011831311948826638510556467077738247520389386874390341928003623072068269496334365576911609934695073544044158738198060845036561706393958931642496746304725139411500379438300430073823228166265215263312354838953113140926036232528152981757884539737017275850278640426879791193779196175585256692222244387631351884965183046580418344674613704131873945395662476,
  29387103136292936701732369316087385062975682168676376235866041392848829825687876684253938670531931845929442967408863519771017833065278193670399108784638346800181761710662764561604066794229759744076948934355215265409326479632562667778760978448542749906516,
  14426403177709175685969160010844513734784051018801598189868861816345946336663164160070986395407381709484913350365834550433676626359715158362804183626515610318423606,
  55751376402432522579223252399505917245660473094580185368723628854742462546109521370550733525381775473783473935199183060555664809727986518014228907820307187656061770788743761676973441985369213702966003019514226336848877673809595822660600262908332999795529560766214908872200476852563149595477327688489031099896222979590533254652302807663,
  34694166711412472567523082185170684155898241084108901670935593340336320179242941845309756324019235478427556377295826713295827353912026990025577162093102190664792101291167677236791822021342692353395352638680660643824486990614044970300345254761790541051614070571135647073739355,
  71711561655106562040686042803943854899486182595394642735856223534539155186315036417230483451098656345920874848572517364037794729689423300565511846783025887643354793666983202265544665776529330845557357535212474380190280,
  143629492750959454546797991272615543276777514378999486252566390558916480608503626303703283790318402533324429702269290674928539790619302492576944714166877102327708865390243148588925438450514573764866626,
  18287638647357472582438497501022031897905442683143690089663616021722614567040579800151602772361307031583844120237585848267482438565076354169976491205583875782648297523995245640252000467908467264,
  50662115777676915032969882722135752206187365655717750845076789506888810515589299914133597498149802532985473449423789137260474648437365673518,
  12219638801893807036297211468126644441570694882235258419757266991493873647557280003497711400095744211264798675613394767468041213155963453524527,
  174432678279324572710428146538881869735918692078398560266144833094661655,
  23718362951502856595300615591661447555321358
]
def asymL6R4Chunk_17 : List Nat := [
  134076909086069775585032247189777056486703872838522560793355256333969599140574568790515168010953774634782513718943466524776008257767572285738526024559161618812618612648707128399567834469976813014635681512561314600130041867159229003348393776842292019340514498960172097434157830947718776030048114662073318378611876664232416943869379270588425110986020316122321464195678064486312180197243845201136316842510629402122528082229386615342868122789684973204,
  40959643859625497433588422895304187643766200990545699269935086673354656581182132231254994376853884385173941336829682211735886551073375191125878861258801114321285546339039284167885986510633223073973053364768026453397784367668089373803890968405776551112646208362568750408235143653420771464343209570,
  105768031870872305230108636319532174207176944572265017777840189951542919596049756008412907841721226098014770760182012791217688606973551151883243612896333827727346087669072375413580276442734828296761259135292591888746473443067434448664535186107076878427571607772055218066678805171715411948937871034390153656081174136642745028766301436135825198673296735794143149336553560494042084614576999303280037566157265022544252554,
  6793243582303213911416766554490994227895953149730454223727357531892431045372237744880144913062257679185177659422927946679116330414615098880517994472616703056925366754027325839027007734396728723361503160949344153792973208433072618468161434171923124010994494477024717968075381276631994289199541872192318486022039239081300570712264967306138021724404362624584572728369282941621749746070827569361889939633616373601627508063658676534243588410376950522549172895105909838490,
  208490959962573653581188115270087748792705788098920748666825696203286961812811777361158648450306892861498660957646010675475546731871626813823810947383081183061783704936106738142605802966290861176811190814535072383459329132029216365794918249443033146033271559365777657807863471625556455237743666854313627404988710298661373720595094180461739300988248934005,
  48356611856271976459221727381039102931187751001444935525430742898103028950709703991212280971760593968901693014662667144000343164192016888001969335887650655405320528967297759187277012208793184016599759600252733080278296663856328319641275186439114375416565515101410138638240634720302734307761365505961193472847726365289,
  254563423013112186673406082838990062371243773256730735818248836615519646850745142347436214867216209371138456199353835210882626188013773991035826743607234010598037288174078547821484438958430331954245407295177841641087442308364152248223310,
  901889219961295317448873039809055880826946173993149635901696210747854992347598123920148196452588280462637399579454212288903668519737708411796675101515934161483298363183852053822988562703407426957275769754986238185127734731739152744344224381316680795571796,
  8977572737946872332586275052121686329617064543567513483987673621028366961156019465612002676160325502498,
  50244650610817631276360505851697947791531054898299741796355842773869760674039017496992459358295096361471268995837253119854977896826344615619501889810713145973083420286273081,
  433801961952516723689788065916649528544443802273138071195219543420350992536434988897531551952472154406991404602288387459329168166842047131394765983561669406219830885810877434573980801529641988672,
  9870945759197840600833851708704874214048435372088549758412125933018534156861346615222765748656528547993636928753190,
  35496372591303269160418308225505415896118851925604272163921570790136989921044399220756473447967,
  5677379346817541
]
def asymL6R4Chunk_18 : List Nat := [
  127865704618520523505615865590816584897781533269225856857496581228711069345276280863112348177560755105633462705772251869033734802172064103101424335432572350500758628571220797236111714515994554755941563200239702426724582717095023893166234053242682445118797545573183055563272764543634896197319245658032310010412040341663341276372872399357706151497792565507020707600318242972202401504295175158474952313129733820031285667066932523917685049367186,
  32311460665811293075999625988822671608673078593043895547102750007836125852451728716752230896968487438056246491855489523888257190919635813833040616790647290369257142243544482702915486391040631989521317423074219890959372424821636660941814694652934443646815781556063832,
  596868711914731005407303861213595917110143174438704916656801022213900780055718650593072902353997252685377367251551766498008075167744181838660532473367174504179393414221735074600277047844212363778337224996230161512173768043961509808169349575777098291554900603596178365247874814512247147134804995991790236337640461209029493580998152765062185153261897885420953958150910745506848345822285608584110172772763846428190820815370562009838172562542620547767864982,
  24308441266865743181262184257194205429262415564430186345693372964599628718316141821389819822811634277823096863986429032410048031147935330588176737856217857524914982986507936917614714318025706227977332377317318534451156968648216140,
  492993702881266416719466506134363575883912278739636983300348070675401759497741185195247269032373898252536134386942058516703506830084679217894728554950753919154285220618105175326742849989631661224735944822423383341648146600423228564961667643404105151089220058853695947854154542263862795013093547752093806429198938776836177737156188925331664710185899160870518,
  158154386484903866883747884996185103196638256030043790581709143431605291386021562362634173793657753261818767529130033743612970386248777500009458149521853835212141083741276584993556657513751622440012228940479830803012367766312397582539545155866125869187393341561549760734652127837701726,
  130822242290531061998525637053112221138681179205299330349218655565689789988347755429240253586327232055339830475298974506696571889847343420396358545719881220777919169242380156581682650885336990658570300806594338471699342563451549685618842240491908459882957339222,
  214952692556323117498552153463364519686947829516131263079955425931068300281310594190999149798403762916161270490008539533262463569545532761657237753831908328646081548780807958335155239081214812695194827472746062485987068899952915569027700358720709685843,
  3073223721883505573878454454011202036595416161253852690,
  55244577580136486438955307429034818386851222909290116022758810750920509170642671677112013642297054450073198004341794062412210952212760853214945863034118205543939739019644461535674240573,
  2930854532130723536713538305890154349801202790928,
  7426074289319810622022138355728139747171427001841990439954294224633525646781978,
  26312025549395623803085190492418331957943619030544,
  6086540677632866533772808
]
def asymL6R4Chunk_19 : List Nat := [
  147419120556399343407913609453167556462384512145591041854649140325479925864815896271424306552596457101864904071262507569703320874759868863606556342546795297295361016044729966565420107908534563857850084450949583550301442055362507216851847952115155195611270990318773781464607932625682991248168833053317065908637413155207071467487990667869152082165074100476329327379361064271036764582051844551169263613802172446133383342753876482267997955544575781111142988910232,
  20492300132987958416276768637372990393129484531896602743261471814838066125892008124923664128737161867786712907296303294483482584887866798092231574381029023055583217918842247050792242207808706487726174484340885962273585099632563544322603348216293121221649674087063588901605318008498293495825166946,
  26727413826028844788993525363813873715189101009391259757469916121673363053748744163901786120948398265818674508162681564863525423955106028720857476750279519823792328979326636598093545369709885712261197356085795197908168756613591122057322565200,
  108306464635773240907181126104891927744866637504453901908025991381889751273589564604664263918089887451131643570478881513399649349329447329858478782481660602126461441031606933565979247746438141716684506323748486253270084769914290048846732385381020159436527136612857286694062942086943461957766676364775400835809169158392751802326631452501944100548622993443172122599975236646752764792044526597031533968241266786165035250315,
  85438737720881760493117022426071273912304094680291867938693154058757603409276685028460194800572909209197278961685424068140468780142300822856939090312093586349272874021888178986232712363509146508927344152405300559518895142869695429098359974571873778846705074249256500618418755516791804128463116776681275831551935641730981762818557296275683761492546696811857036006367605651456302722614935169,
  8934952872563488606199541606224820367636219893491384711637246398061677420369170930292711337958484940090637683286196915962525819978271926980740495186325968982514873145510085480081601629013567,
  124761812487155019758725773861988746389239254524050478955718606445489361513822612321958429314104692803624230902591417270550589930072019752548748287700034306064608532966909846019636992556513638841895711337732195901001256853896625324657736417861742055394900,
  118982136237292308577276014196388333528994898375481365051922448983697030548248216814996932834815576793095884671789099950505344959144710545922880805243675787511407120457836152487566220914005152610223672045596307162560402747063331375813187749436999250,
  11380425636586949803297071698055124282415508072392742424696817050679733933269944990243076108971081171525302083821926290563048231931436,
  234149178934537599751865073459098090979114797154955832563417983007681778989451222311407424703911055181382468178559526,
  4085015008437871803678338647712653900712143445146675477232613297684384279562977476350051870,
  7786803092902909780035509599327740765943758560656496839888632104980885251915107628572,
  5858139635698967781696510886044094660556280055312,
  83151608030052245857492033514507787
]
def asymL6R4Chunk_20 : List Nat := [
  110905819787031798688953473131409334010743436804560795553818615175055106729180503353467812084622528528811128450856068697876020842664838304246693447959416686964580045078604824695171456843629827707428642638791715976278830407609061976501758587104117306373861658885858870453093908971207721849654697765634795923824725381577294521766821827683408733836804750449408609581704431471898035050649556240585091232316302787422284084678284,
  47223252667636271798148848364079106971434733381930531905592557853317281008648487092995519424819741995913234413589045977279714273940833891550474441242211531941263400337120693219140273609886992452252339295589146319828334153354364032886909345543481966121016903178154016532828191507397193950896327149426310532885923432,
  195953622157557591394057896656652554526172699263961008039349188582239430031352893564702724197387205822762412968448912572814563788890225801990883440822456294906549999111700109252222936805723737764122393450519301287480503454301357665312572572255902508894211569617766031644495636683542246375037395307855121183341421111606300046872854205316366417723868808509116497036158907979389759573134355426371097306582294952205246426002455316506321784176246370465333575039294370171855239457582313118184847841956,
  22108399270522810827029391004426816401753318721122036509587090616406142355847991625606998280836391256720360425225478584488259749581784308237030404415520436588480222064331480484411418097233503489314597481244854371501640,
  14426403177709175654751674340647962968475995724163059869988915006535477062001607891095531989188482627881719301734984926316260742721439716305484445784356865348472374,
  42949298730954918432983437250764637178196022796984107735772657562617813027131751117247215833511196473774182157008218225810528023309078100808590745428269978442028896038607968958513264817355727315515228237637362891474120064589643191835538225976899447179144805748107539547401275909957168532414569458437732,
  9413667311265379613199268793215785375696599477516017001397963783764604267869072432892615456378096603940012580,
  1090317164443307516888951605007238790128966802176293133534729278805993923610459054182486451862865962328774254947556083473374050232214635914284226059430771715053814465340778303580831646680660406680088558557144413696423546688567647670407612772219578410234450454222355837763897106012,
  372585939445600207992986435651130510534578017217573639920618965794275188268909991168911339880714099214656622925087055549568678089105375053396868284224142253923421121079,
  15861998040875874791535100828507051773723728565607552021632908921305848968533012901293163541850525486890549448196719034167803217185837136493934283070292332598106831051866246714,
  7252025504506109063393007590398010065915358625921488385435912855279731568153,
  243123669537780273955659174167645473173423079933181457995401701297224050993962900751667109268062312063958786799141,
  5586757312487571508119247799079603580964366,
  6075954598588940668636680
]
def asymL6R4Chunk_21 : List Nat := [
  140589829021834701003850773629267666782602000165526632706453281265648506388427119044083232812253865191441709105354864354683527634896889877090560664728147453608060375457741338090433123620494461566348483377299584450018577775933770710532860771097826458290035082558502434012575286455752819281408384824566614099444465101738797662260425005904005914699546348307211699546542074953247876407657165080583151977027926972153163281190805029552628714705275860585301654,
  39062159068361769057139425073247925273740710503849489199123925825495593406085360558705499197205124578862296937832842838911663492800492494029991839724523263399687360718462633412077406310767883639310590568582924372926986322335590909722114659437545742320409397463588040565920173999263729075808,
  195953622157557592666137835843532148167760947242463637088556215319243060499184861517481011300803304160021454781195442934621126825893008196820825344523041738539908103790898473255327693260357053306966447060103513550738585090106310681362133115990625726613886483945719007716032652971491534907543891831845172499166999401516370506664176619086935698062568906421546455822093700665472732423215081588128930569837041025557441033998719805620729825751909366188191288895236677314405071589741921361671491466916,
  3403696027485538551758281808779836742961604226687970549772619078269600965351086582187510088741574154572921280717167259725715053432076720869306970291620291218717748582315489891379238537228875786962630634366733730042488877323052075657564239577852072118626596572559991626702238781868771113467112686199595146084827864458983865171159535418398819834705496568582044017117791723621597447641171492761293284636505967239314327172905612,
  18287638647357472586395783924591702544587497474730838755883696013885772416985092750432311238988430914294029380704502335649068400020852540836158412257693766855551361806505498841423182874212845120,
  84662068798578822269859783646646089087155864182033265394748756689992363976228659612676023325862362205016764092600808554908513334585483958746723287340083468738853363033367039912579904182190036101648310826675361004098410749036626201775229519,
  18726542410410554028188122941766377796362829488319147410013437273017503228798296695954022475620256947287865961805379369208147476629012917685375359170802136642341561516463768772003788948264965911105,
  3379045216967950326180268482304934083722982061285763982031258125846,
  782264201298634683508983547584963898931022739304972538674443254976555675885353562729180619238028120533895957612822828320615621312589343601913319162854202963484991746587065472084099109886287162563402669680593380465850653359328973436869198,
  8165054839943761509608890930518875663652688914663156083350854282073191905115870505719580190,
  7786803092902909781720506266024654943386378474460522723710133074158957712379503199772,
  38455068421934254657446014365746173952184950688918502583596777161361844335401757756810757280908832,
  171529231781422251586943468318990859268983914334833717142627437387084467736,
  77440969673965435864309256
]
def asymL6R4Chunk_22 : List Nat := [
  137294754904135450169363626700982038362309813635042907534771729563809862234458230688631820075769403112926431066601078556574248592145618855586793592708925993456841461402112586950343202714374814050132487389212086377946140296163509801823504224526840444292194200976541062318354782299774690762319446591024348427203868660337358217209568869200676756133394409414687498825938500716385212337646488613606676099637683896472103281648714544501153710805415903321749,
  39999650886002451730900649190124725014231048934819143088725568157795483476389441333993746031728579834274407522149412685732329076114714674096691822038421275174459678093912121126041477693130202101892325200362853745546618239849395139106850542199536744935816851366904380428308733619044126261205601,
  812415592125585644854688463298933367625933569817560185450516190916917609900880074766774160917130202688378035454963822065074034105219569001566123054061301925810703358669700743923644186312157826253210066686700268494450789891506761676048749082562732882840034601371591547001879823632323740498350115975745057593433330293938924783052535696675991215455672284018842452882928475738508838220299450014603179784446799301893338959009879992856108871890263406073470164272804884177707715702782538473921191587,
  5429916312417173540843556615074070460023088748946799381816399049992616840572230391092785705489484857068186203720246878101571114,
  62770469497846842793438319790137271398432160976401366945445447602421172511973769640235799847789101205586595890728594207526719701852216520119661749828990896757520383191185561084484665247468948852386823031264078692062066703997918052183002528294566602671656073969594828885718702764965833326779104127907690808711655958838985113393819270854834984520271476,
  279895443609377438960979496632557862797694007547212268087653005632948277572971463580958021480020620620499117720829362497593116307355391994499254499655592737862085455464174039436497530763767624101630095424107399403078812956350883745255854275386412626,
  461239052514466637683779579005263230915600941386332199323757167293437809406795607034175100935332564922101467500079772513941386687374192357049265775434133847371721199498046245931186679105638630976,
  70030821928815001992857463675726420800279475190815080796734593295448393736635777751201643995213531587813354344309098988318158915712327441958507662874048718401713665690413283462445962672391924653864606967980932011591,
  19175978982291509091762233924627371691575934216622236252796240894092610413348537099675450273999698180964802405464818065686532786301546737841142325036633016244210833368642378143285522369254848680969794,
  500139610675697766455334715758450162972758513809246366853447358145676056103740098877299521597558928943973380935230656652235714003594684599810098986832347567921819168170949035714427824044538439778386053429807040070,
  11653555952149948825965523837614516018299698416858902030072641355222295673021920397559396236697252452195224331313718361118462563865080365,
  349264890131187063388929709803359049505481222025390457406596794402201967167564593715160509751410377070402988557575282911013047835976236,
  33354454980911870055770516966519243951144183230847573166583088963081872176977434,
  75625946947231870961159
]
def asymL6R4Chunk_23 : List Nat := [
  7373509046641454609202079851853496974968390269918061861994984852888774422080478461654565455754769944502939760496516849776796931370531638467098248893785541603489974536678205957847903700702034729792922659337427268950899124907504251509417992599343285084224144651399492085858336503987817053491379718263043231925459312141396841728442920627447727642781660567106417987517200969522992861677068606519441895216613451479652104955307814837308337587221256186226089791066896438732642249678659928631276439859775155051984967938505593685088834665808409143258497529553923174621473267790618321443881645650044050315448998961488266608521682934456412875026506239757478269038264038445695642000177589020453041699539208722145106879167279085727914090363856347264329542760580403703571813851009650432,
  50679356355969386466543232481840670893579802749809256178566219148388784957213096440350555995739654946830835907405883730738902225609959672803071273177951092689162810482220084821931361963400492136979531383799848823146356880308368656660875664624646763340007816508956248563713966166130534245816362571637882403920635097475975319576652683232633305217295819181721431993607537054456425670262404850095952587457722932786723734212054614733216373835688459026442977907832101327038988325097072487021495046508535792402637760233967732705438418195183935522886578555069262164118812335708527541233337346490868400310298814374885551199783311656141668114130,
  24891844679121169107933186541436211736327461527010329554739408315679470379830481618013764652871325836712159017350223350025538376933549875187948978994495951986272335065021498466974899512698587201433260952741641687893770055471359285837,
  116293180889006655593716436222232829967013102051671403347264714967962156544118029758052841302845258022506460631939821731200727177498327066417057755388303719175668303460880090197510936988085153627998733282775235377423736235768463565514341899009511807419750419593092652815798346693920651089962259267001965652445055123720474356591787246089318621769256018399120901289652345948200933084737702873416079220302580650505107791258990939790,
  180837081388008543547999645911557091420342354650998378691137497174887748170601044010347362547055660773105222186752867141973667313464511572695783473022670600224313685579306409027989559010113057906803105483301591704467626713801281830048850321343422870399845654170738246294007175682356770190492278571539632070649872198441430425591610973807,
  13120737255766630993065664379941621277597779243298280734842466532741988113501831003653970849813025188845699328166270386115280394970927663301573004073522,
  130822242290531061998525637053112221138681179206025213735793730640181038944521994575546651869655416964537186113925600792753759720599839213991588295289549834227277226916189894656739061863120541824262854863841946538203729070076220271138288800616189642607939910230,
  10350436909467529767750381208925706049850122540386811591581876039944539223312702441327638177356774921794044039800111527464,
  30092393436718173305833411501798011138448133793006965350985390880723571221326312610491733148001284685076150604895354508200604106302049185201703714393317951308053493943947529418679194753391523676009202378436298544213134069936804750985719732827210865973249621,
  130630262675330827320793097235414773673962837116596943985552145993975574190523746136919393137455424799639058719093417641838704383308604529419772374920536824541184592178793445777634220838462,
  14426403177709175639142773799511498311306731703774259263497876851758448394759272926089442676940680422196596820451974353515759351967926757066672378231348764728788534,
  8561680543848869640909457256433187799088539641921533092487023945835463486820239511294664208551456,
  171529231781422251586943468318990859268983914334833717142627437387093918232,
  3385960574774789
]
def asymL6R4Chunk_24 : List Nat := [
  110905819787031799648915780790254200728774750380292935714087403470318763305521130773441698129343868568814793483672888921501404129395990195203744745962800731607608904573398053841534997213793953043216329896902029653160583187861209767372915286513466508783851119557408368443407464187067580636863043585835751911129849326662166963619171002234565143031027349698914731066670127922741901733583708485177971546907667777435954307927692,
  42949298101699488590009220224188645032229792176991348065686804832792822874123781063498253467851480787807397574498550598823840389776139019461517517938864960674585598707891362362286204324758425059638602625034800589700112432561895435321487057092544545862141474565785767009905944007211034988680375740403300,
  17031691104794439550631180228962309953533649139280121207787885644409019031443946638277359375588509417218907366809962121995474696294889252099324366254952234742032997771684199044999033405,
  143963984918358733827943192196370090785384448169499271891408160016014287634470995101123656993824807581415505943013261697124936398186702876296879958230989816690124432115927182524500868580819683769202734450662790709530832489215518764849103989477168116048898028919738208844624683863646995365755644780757941780203159391778101254122542521727420246926919450793490310491480445781814717894325993175287563975689389847987964562816408246292133512896272869186264089239,
  15127180138469576604090797927531296833964921081090904623539931647936766831544334182393096482769048280115052194624087583533622599364006252929048213811491798718958580811320,
  86693958449744714004336418454165595225247604922402063764222726850552180711658147443380247885683058897937166430823227960226317654615535573756644646236245471988585843746167848870481821882562596968087870286515569668196772607013505230617835316816,
  143840576570168074689488898908330939399564002834047842917961797569547162920895410862275279038294162917052410960286540919810530301694169972047594466549799318401224640318243323186233194712061442834589107853635126715458377983815871427763923933900078265196261516869570017627738,
  8561680543848869650172918039257442956747217501757419996827560484020618121457184709372645971941920,
  108213622513442086144346844045129122177054249163869799080438345204616916770447935629340046867193317288604006079744866577063365624109950598344425477038299469608057353411321609016876328722935986241290309076118848931497654658175575594649166,
  678506037204494146232606640090915302065812125900123636767401250569558126308136703921572284481055735890893362155537976294051809744921794694565668438237343533850676207732043086833414558919126034183066292718549039663039048,
  457057258136658363967401816213365051224902737872601311163412005259806724860290202110805577715536072940976458126185650349125308409266439543914052956252240060630951790135,
  50662115777676915032969882722134393156907116046520852151781383853477469595205591428262823142443777892875439485914661198296841095703952363054,
  156004927504384114933548942934968053367796450706767897957094932,
  4732167678158996016647
]
def asymL6R4Chunk_25 : List Nat := [
  91739143947132660251744664808442609848345692332796158673311080366696829976416601924282222029081426701616154588125471272437660711413206513722757067663095777172739795069746588837982963357658329489029854593435692813685407725872743098178221883313683957089224961324286609192546587351971388019506067584495675977095319549795810155980673107713993958016011445635995560614219418504634894021326247021350227588,
  300298052172976244220744651488066657343100277099905794981340092627088850943152579866271771298624729851773720475220562234549717714003349764578735323000352675648577382268547930013472417670173623576948158148203167686091800056536808137728044932855138189206897730017331223231220801183322341364453810474476537525499275681267325540530072060153306033166472698168252185289819561944160357179928449563607655228652422138596165664992947233079462322323488537901901176965613941785957934777364490489911758860868470532215079269725015766080485934610188313309303803574,
  30814610162555020471495461472448391494849952958271617832083813544871281374220677517254313665990643807033975297676587926998522431982118538167484387145967225196852820473805397836734074736958250477368334255317804764631177499382100382883706601061956923081017195094,
  354225455581919814063487201535074680304280955575641318810595742035953566487453952875152687580558272879080158256145375878758194581389009706497936582622309543263150101668793272049431891924083650294163674675765733686329337954615939139956639298673889066877546888337800608240559544037832279726075737392905249171324084412956736037341975669407959735308489553738988621315331941810463438749568640,
  18287638647357472586395783924591702541202027781907702490023014436536007520634786052661101071739088333395037803906386663587952145561909660439144092318510741260134414741571361371855907736668174912,
  200484502956315758769031032456933044322351407465001026002040556252698800308640901598493365934962612192692654146537613852602991572258390135265988130749802220923012776464072678593903997651017004755691820019539753836417548749806567158024951590247013760008886287695226321409847939853552771028638877643607972376126426728,
  30814610162555020404815317143271133049653128235858817622282743461452604153110245434524756333321082532936331264358033679855591956061969579537430397787711420411355154269737484973182994054720158335898265582577880772370060670425488728774650252367864561273495634518,
  118982136237292308577276014196942206508114716430458966135194822276236063821642091428967246586162548426460159496715916325392913447832278997856841003215554424818659688182459763031367800998057079762140197720239400744155367132028809187964437944316464722,
  20107471337335301654957798290560090236460485494369577236627978428726404932123656450101734083193345755056767681076500641369490391849583753121246281983537534208118695399691535536902838776600431538671454275140,
  57928138180669196404214000442707613724810907913331792698680342741957223824115810096499406816985276167039953670600701050787946511427447924420715073276863531496442155782262400766724659973473855,
  7973686367132579614756361829711606544326408766112252764045959275500426497961070211729949,
  415691154682152377033527787910647976991552002684876525712217703821631152879806547639689123679117881801648800528935147968393731775575903566659279431331977779,
  24870506150235059357273938294525552338050138261008,
  3635647483550765504529928
]
def asymL6R4Chunk_26 : List Nat := [
  87489265391476307250026173038224107526373470449093481710724844335519950310714704707183500521500657112339804473160409609815813331430515928219959559037134193342095109270141731946469623899556533235992029197213984091835837268025149290199281681821257599361961726091493304106595996912915046663928546811137699723313321993882316689390586452145048978921977254611033230698010305759891533117819691470466,
  260467040447284959633852129384847891079620797998629868984701238160309927138034106231550903006789010825870155498036400405206210977376987129680171418992823992718832803266163196806756134900550238738493410556839241827034398583906484735405709846208559224017371725818796741409884425504570757228234215321068526090587584858741256324596158556302932940019751770796296639552189824466124180492464717864514080603456828893860078095041149069681696127409707432887822750708105274260483594959267987620401686992664858043956935511202931732821369163440,
  110905819787031798328966393437389769101464771831807363281416555018629068458347468956277573253040676376951936264628614244563879048745898372637124054636386139743029651223685235121670351951217115316104734059048564832334222137037878144442863647307414244874069326191190572339485794811736659799769477057756689760078973251504303011283653296706743791569683478787699326276183482387022949748384861204840469529505287001334508965334668,
  121942238443871042631964375952644556791112594872891228300132648983774974023471340848129555192377216700496270413250027102852999999189852045048988481373766944267913119776318234818701040624765113246724457027444391696741325115733982703217530139227075401192987646903909419441532775597071180158632724577734233417342372343245363718242419028352257828657947322527789010404192061176588226888836443723544031153175748538319464016532406817901266576,
  55751376402432522277619781716617516485740822830409306250350318736527175389005046248978736265468382176623581517141831482865938786599195005173312145022804472878093292101895849097279147741329684653154806134324487036535048915196027199121966447398938451371158530251643651430376549495951573233635571227668928536679665305476825233016508725871,
  136046699258108335164159890541836099069118529107626244341195206848463721344404019180020875017196409007667045619589364475490637900297831898678325184963519502550784606608691925418288404464187013186620640741592417852687186753874997546486561601666691493108780422741186367260205629310296600944389051243107,
  1227587993875633885966241577627235240343377028741039557192193968094684074654208853609249853070137775891062043381994507113329493940502962809416259712785354359645344389867515604216233733870186915934093729117466257819107691608596693263673773561424799912986916174052095029611525664325334416646516321,
  30092392736870137016401135993006006692881585961434004942793679753541667290910400957842598325098426408802520772073857574673571138299666156520141388106171952929218847435899762234733041558234545655703221238201066628144835002303562726256387587571659711807627861,
  223302058157479858161797593554590311984171673922496635974328978545839098921609842623699402076581000814770373156,
  15861998040875874705724956401568651781893539761243341645657197476798280891762112045249323540954340329447587530282293547387231187346658889402239892716600589800064698960432860730,
  14426403177709175717186645514181738484443238635874469784205674769786573887588713893443722289787145544003272595965182012921861153786459704219578276402525785815682614,
  490761494024094392991213902681851363280080499985920811473393568591162466638954146783785031125653456097441106489470202368496045455928285297868003320478872446788473979200004224570,
  25467398297840700781848512813594848776237268331014673,
  87190780541720154517329962288053720466957
]
def asymL6R4Chunk_27 : List Nat := [
  121942238443871042895836805828164011915490730496933393436261445762256334219795979870937269889467438256162962460569785002713623050810904065418550112152990203696953006946968512273111604292132101988410389379907994679782550093092583906710710236942692886218486578996189647141972714531951027598477899798404452697199161060585476860796878605235313373040756072623819310649921953779396491547668759721697706267061607046841124134751671332211620496,
  40959642507266510572442264770687718414572594109254802522854981793586084484661026671065887088381363473059252067316004987687583519363358788411507808775105754296151646022965149454567620889871048764664850594817659498820357782048329094131215104482998898083997270472652393020208472823882560692541815394,
  220624164932668835689280687721988004119880555548472168615657236241759114184346413269220032742351074119585215750479040103294220294806280601691922439510446005841099970632719117582951003282318709197856110685402908596566603801804514169976889956969530200914234788792431301264313337120720054422430621947325149883666346401596443929229457391566127556166669213897287263697071567185045992720310117635774747543370827399970275731864283406437834886284062734335991278373975919417258329889126410888886409173956880023059996329,
  154580151756546997946746225357312987458944289918751609367352527664079050414697531554975579910099805628918113853133899670860264764072980638941058251859986819098279850527119832415038487319553618665446939114842302905381890261208731447675304002426891299280987442762284453967320240647175692096146013165187112509561147455890549043858226326797159846749840885796080533313448550314098841221899031162644820667773417112825679799725852767502356674988771553361772598763593928346,
  9824083659352628820328626891379965072445935427469045586023573781971048195386666983775484097351628048950718034318899191807866205523376034593120915684179497219303836517097738216850149576112986298632606275,
  39062159068361769260004952726560536892018147135003847288635967524103562470040603589379708201211129333565677211924269982764185324730832525509164268761004131468253629492315700184164856170633487014869890544250423942159796760727837340497466225723100502056604858113952659998448345502677793246816,
  76999703013442578839935393811648749153365630362776097691026611659727799489172967041263484329184486068818255119581978590733613717994308328257312921858414748837394837631130192177966861784360980091608219376478871354628264093027915,
  26727413826028844846829331547622491055450917800967115830932822417031865862504752572626111423583261001789557916340452429637019078378607396489676464239327013319139393966209977022719833107244894289274691748159190258563886625840842070526532556368,
  136975758315047697588727942726722281719949259165763365032736197050968628510001779845908435621565248997997693731564800826107420551680561475118563682434929271282060541608510037937558163212745849408,
  96113004234014885924206023344433022772163476655888735571798471472796980182138724683706995637061003357896288150414735597827023404802160831600966052901834996909309219691516553944478155034168752594050663408004141647021288009,
  11933241295001547597788696409717264402738891178863515678794384747747630769175871596340634543113486340575382167011932561930115502455734943278,
  12512910316467438199179536418357325290877168365901889225458147552997874678328815885658023848752965203312662980373252122626838597855886586733938224,
  6441092646586475705176110503134780122706647857116382467473940,
  6371100169118118961095855064586,
  4203010
]
def asymL6R4Chunk_28 : List Nat := [
  3983343867472694129030972578747274691533151824396900470576420631434409870936080354567318483189080720889230477984281915057551408604148454397451743445341266252091967871467800702997025437443143973300044479743532385823117631596701832552764836159791947970300327890323017467591415172511635487232470496749131290451471397117846019044996812584334326053603809017621088498226272600743453092382301368755736836386116153039206741629772186480077149378514985475684415964244793092997143873929791346045924439478748519083834278411519742373276427316740001599590342384781481908625875066008655458404246854130326843480889552658168848025726011552829043175183066967252223932462618760944457617221561027884050515015891011313322745780601331487124491755298091998685505597200874046292905074001278741512091347912915251716231616553986018861010617684270456394465799465563728464436302443135303314668546894595875,
  22639000632053692461581918249889329705849443652798815915464981154031872213639334795730249078624642606720364627560704138860774973553433099734979256896243208973783753300780570235340534160160933440916792511560279025680123465,
  33881022179113742514443418449438438163500350529779576385366157285312547408872265235718760091354624226733321596072121959041435865875537827623083305712220079285967086576325272634253489541525345629334008098858994457398833856513664265585922547765113426263906887564932688135770,
  100868255492088609288615292035873912037226033866828216154152519425274572589983758148424573166379600252147432016654761054925293986992395790162010847108126970828325301282357100488306263181547978699133044603969890143386567880615136039045756299319197182091145378307845875132501533906952661840744254758081303548202631755289214609266682173496155054311465353300594391406862888822208145032632049216241409450026174779016,
  977200748958491446502143903852192943015498823412061004025786596747834444894761384011733352553833576516767481256850258587499480666069439641461888090445989206657174955985372790715076073343404350016,
  39062159068361769057139425073247925273740710503849489199123925825492246576825260442289863193028399538292309172770773949763772506057070740998658633298490084292951433754241054983487733926603955258210347212437771329203280861517279682464681788004430271066060005833286247676198639289659980516960,
  34694166711412472342297577321029657301663114954778883201121753158433193526743177950357807292765676304246616906590098162273673807771136947714895975481167146833047908199908393647301475488763925174247517539760573315789676725643662094893776224346497705404715303680536639551980123,
  51115553526259476933186852441511875801540018780586537828363989533563277602544826744867577976779156613473555999320806062412868448436780,
  20107471337335301520074242738756442515705007929473187687389321844326465318157437375111513535814335077495667092065874679885121365476181019879158337233104475922278615586723162952798444341310352632901639605828,
  17031690708694488282548315116417977758423715621047588311395274102448924947371488780301485265411274899496165607239833109153555300620250123914038842298020363092279823796675211638605695549,
  15861998273271951946162145367427573818258655632739406319020094121178851000717790978561193848150488638915911812643283601794638849756095168281527423017040349576589263623259426362,
  48315158631970324547738917086001957985251571163835296500220905668873693549081428873250568707986984912519395602543164641705666483850796,
  159749045764489333691954117565407286648623565523730327508065325589,
  6057046666758796320195080
]
def asymL6R4Chunk_29 : List Nat := [
  150957179449752927355711114494071658317268242304851430305891650192603683158229565580598121369963107502191246802224256253942778240797136095435087149243570276725292593757481581928974228959886043816560838622813876270842988565318115788133409340795049418248452307124152072692554665004889686046397394900367067490390177986546842473609029376263823692956703180230670790458296115607307313067902060790148979182159759069896552767324716024513947333016397199269614454346217113,
  556354221680087998528293368238164933902437026781193374628850544325504981052897104851601724288086078037810058318498589894451287552865649645470052098860798078155655552621760976625796150010733545848358969619024060388953949014335675124281216685012380655331972197968041849480070150107807636596667144269696952576906849964634308003222116759206549975762439324404551601184656325622045507120312485796715344110761000170697043817520982686983168180648327690174802951986606627417899828397591754896441805180698941786258044759496697737488713556702540595810911611340447245085841797511196368389883917059656708368271546488286505431035568022621904,
  625862206464700978725969053575907552379685489280239446688321788668963224347705239764282011658745023231822258243163145107415315427092523215655306498793458372894411628710970077584060105720292823561233734037647037837789121000464984108610983900770046618165471455316466325518155581501994064554025283477087438857977684252719310261188719033777845859266747837103164426744027592417535972909691301585299558362115285852528517143949446291379972303391909018698649296703128,
  800475489353343636960336794710209790807341359526518394604706882855298261747541281525335955561925604900975757182328550156441008098535358631320137270365366668684987299201932461750335800002237747300679957418525790319994858257943509267379168004464240112594903533236421363699934164120873649841544840186830040494651309705628286435683597390353583637617059028430110263557932591475920968175384398317503797929397231430123458767200137286592999074225460183187310724930304484234426124512488435360,
  4283448697487749879251505979275238678801163050932035780039897145300246747009176962540376864851488,
  14426403177709175626667974107473719173474556538060261863256546754737763671495590515613950904819069154367106531470144342876549785778812598873885614630833780090211894,
  30814610162555020404815317143271133049653128235858817622282743461452604153110245434524756333321082532936331264358033679855591956061969579537430397787711420411355154269737484973182994054720158335898265582577880772370060670425488728774650252367864561273486184022,
  220798573012930150303965717537525421917992349670557414140777856121771987154716757005761865589890850593237557781539841260112279851963458166538000919047081772350301233516221960912523056759530711667121299301272606443568712,
  8767161080795973555570703817982963260066094334429453740091683755038895376326186172302579924209775137,
  17440451285703156073034760952970535180955355342048349466003051778528799597778873253232720455216427774495204308291241179277112315901170329936074395086616799093660370150683232416462578424382,
  446344978649080433561915836145864307836819079953712217933019536386530004748386335229782694452177625116718789287350990557292979906873629346112840283124080515736407606,
  3989272469177609183279627584818064831198910317526666280674316687694743337483604506253853,
  27345410700857969318940248240156704922001172354521113059934740,
  6382251306781202404190401349130,
  3229103619
]
def asymL6R4Chunk_30 : List Nat := [
  91739143947132660748034550321028232339488603440326220741375635852767638201437576604404508166858875738008184915686669318365565938007980414128696565604386468071680612671227477065008489743930060093792543645792789711234632524047876271757344454166462929698970917067071739606843755686099784420754574388539978988173460097683032639570580853758487738172703036950687205985679303581498727114136940045300403844,
  1354220645849502300964437047126072680382531594605384930433434646297252354887560451528420157753741294644617031882356574616802690601755209773445838342967926524442092450374207981404903882215302591987079046296734761188657778716777433529664964929409925050371522747706517920080905907835890248988542517327973365803395144286814474230675165240364656,
  147419120556399343120811635248116853825457267886777576334896338920264468354432841172537100023207554804234887980360958921954917329678994792358052854024917487602092663342133014010631813373398694132568543634070596329132347285468205108526072540103439995228319707850829271015966668151993126854581618243522553796958795336403845982515946115710162235265591742944270772101937454934320883809589226898391843962462189604135679336361920737310572852928706755835491147335320,
  75884841285279575418103017288074766537707916800271952874590070465662508986378997109858776167742687943536073513038914127954976524785423523210500259556980353444465869480014231797698574965341524258368834941527541945109178282181103975958848202812391712377715198506969514955590547854778014882565540064755994207897676868482925172448802781531305755856385730731980433018699971038844,
  22639000105546548155994118324443779255212757824161151479684479374346671482882672287186235927469029791046861072496263965342404963670062727296744837527292045356699186212079982381735574703801148651957916144022284444503115337,
  118001701516098497054540932811105782726800284960037016758825640206212217786858209560997621919914085150393611589940902058512085370364986992400215316259825661235672271579578226067306152544274082287280016604461465401219069021673723625339747785677102936758482703776554724574493160771165,
  15127180138469576633551313398782490316076122917027548747219484912999924414168565970319108022600241975336721833066975863435886026552619029933434542367847794372436607110712,
  9870945614577406714649906947615235280130971580021028628343737136049170172514338107092691738853498967987807868423718,
  108213622513442086144346844045129122177054249163869799080438345204616916770447935629340046867193317288604004484707865210811198508671379622326743754793938243864881772868952164884309853826731075475402326940984955370465185628214434763512398,
  17440451285703156190027596122438325318121104304221171927963949407838777198278109150255654472000178957389437684845097249552908068173637031879034850811603594822432861978233078634975930836542,
  67341502617384850355848927932105941355853274951236871442598743282457053479868469061646044826039324584365409601824471700270479711627713444015771297400985282892390314809903550010,
  357647247494335552910264022838639666693612771353999828384355117467854814379586143964324361985444226120092660282957089700877360984039796269,
  8561680742964817925362015447248987558658295248466263418058284917030171265943541776698653787501088,
  6096039655391790255587848
]
def asymL6R4Chunk_31 : List Nat := [
  110905819787031799960903530778935771260674381879541553057064096747584723498764830034429157709251768443271700855080184700586958904913856686139145036192890886469766701746265127944626597229668749964742115713171343979210450584734092275359010448078780733622608438516757378161985519412408483978770118590300612750143176800605966036752694128746536924823216048661763528907565894214697595985603646805173552977670860667677637990157964,
  30668318921767097075347425826826138794727846899403016865329885199056795957059127563311343946418652047298135019211438638656490990159130022217685197687365751207319675427088739691104860550734936995446516618505669639067158115472926960734321804498909589337304013632665711859278307298986349873133722141031529604088071434669752783219232423560624364064371,
  10294528039255820756591645034370913251937598247153721796612934610038798357993780063702018285499153059437259807020306012980677153001088937140026286778371224668081199148781186157468791310419540998532139495036641207863695096333546740804750611254085064347050610383910175161857572243651446198140591252420861175069034862839148153453924915153370965622551377374497006035954405682862094960249825453499984229563666901057832464963333978039461117395863403562522230446950906683854278773630719152302270826562236466191015,
  29387102282099743332698294677322903084831394572729361737225895344794354872221494829226708180159644198265364575174790929269621220471257947249348144267058132663896537359609205936628638316317681270414478941470181516496350482727018213467975449805774506316372,
  12219639086081584740135625123550478748404624567156240055085449981693573907636092514652809772148210012749191339020218943415822004156928131871279,
  182339593226348150682525585995724819599750584122849045321593714085160227771441990809004066950425077145984199195998727264869436501227272129960377339561885366042761270335028720199238534795167276663623509614793066391785725539892788480905776500304278820541328020466384601452018227987604567015866919921127012,
  10350436668751118780674226400725775474110354468123270275931491245796970434265520779101068912693533812515752941010067394088,
  28025725090650348861417883510102294286012970661768554035538922034553329599778392003002195910398238585008069176881806384533746470424241050549448273381318281834853657927690357847779596099272418319583176786626982474934802582556588060111134649364778578,
  701038249054655022962353410434043169571683894509841042038231023304698917633567675405371532915036478008533708410107116373690959481187886648925912518986883895280423724825106116865035890721977633494575091267,
  93860355697280162035357444672297873800940895171766343331834444797653300959119848323932612926817386091695593896889390232252952543752110187110318411036948239169247284854996634711404448275555422455127600984379044577168968,
  7082056156744247132219733974998056704995467408126453501402258647734112792,
  402675002636393288826791290684664565878595860575906667351354310020215540032857182920119661484716478750478026514088278474517823601570362345050112538986034,
  78494609951231398292772384760079074828,
  23369773271571524730682766343888395
]
def asymL6R4Chunk_32 : List Nat := [
  81480727895606595324376759154930810934280483470385411484842043682485772586161927047356497982051835500020351701565468320451502996897805415298752076027108536420478587290404114822363130654726673952868506440478282774525529863253835315468712082307731897961134101472780111339350619222494041198774884976080713080092111368059754743655522648519558350748312821087819031892615946018411236702847,
  42949298101699488590009220224188645024278872440705963810205185389191322124587920702639583619586576585126578295737947245969495576399953304917385212094165291416841508380176704557143362167172463104791317372392348505187454395415674576764543266809970534788607776276845663801601124687045136403030909846649444,
  30814610162555020471495461472448391500554458105882031135249800298927165356813834739280846150087565694512060968171813706672401405378576895916277029237776417188647783901521239521819541888627871271839424078348510605227699199471723470695100905272818342586048204374,
  3924194345232975086845952061300222581183608336525790754025968269444253437700241288919831412241775103940056801820376526391790089729107024480963759085833210885993671513335262732772190447258734840034146393968461365078530299420049419654569879274029606390082488675359574079714947193808845979977245591754387489086680699898728710649786953261794705902984472081349935096035530215323560978927797741824019760071020038119546765397265046034373821172644498,
  14426403177709175685969160010844513734784051018801598189868861816345946336663164160070986395407381709484913350365835991953075786924160969615003172745446833781739062,
  12512910133139258378091492061559315946195391886995583281366793186895359308328342651312434920432022878483789346507957510075470369085878749560937008,
  29387102282099743332698294677322903084831394572729361737225895344794354872221494829594402173013764500890855615791082009811263031770756868905483908462436593481600565519767053155892909574117661036845027723286044102117462607609286410999812311065626930056788,
  33086935721790764396212656197710689693353882869824315710960000362716980151408140034971004792728063628234838953965770706147482189286505133824743304633021337778823919946989492621366888435984613534457665949574131899456357196880264829949596168157103616111040757542510437977,
  14772637197536138019472017950258551811868649605921749105679514246441448442132652675467182637112942813708861700483824139562156380595737362976566172420283645416804714039,
  55244577580136486438955307429034818386851222909290116022758810750920509170642671677112013642297054450073198004341794062412210952212760853214945863034118205543939738781882252939555245629,
  2795080692415927465709085933256006535480846,
  906752361428301301565872545954841140039778078461822030602243938946762828228430817329544508688111246331607429886981139388963809192639238050917081971199907305956793428101616695866,
  69717218621462427548167,
  5586757312487571508118163000253313861042702
]
def asymL6R4Chunk_33 : List Nat := [
  105768031870872305779404632907586849186401561520642064049916259590968893604089863647560550417990143629743898606350364300637710983767262652865011397325194613980620208715829738431981532979950701100896030294691251549735675507042953116758951359248939383808692398787939210638735920526976169203307230001701667715182810000357395838561429835845630190150397009356427594700907181150720857935995476290043861173109115896443440778,
  50705581454560635908964412000736994146226310275683922888163805270433851761380919314013430533775340090069585009717844586626655024000427766207262564780819264005828793602665010536926043527254263984790551346953572911050821274548271274187150864158438954678931364454952879164961940897840977980170988960183793832161681051018213995,
  150957179449752927649703536080043577817481740437085226859160719693291444085571477781927480101787502996946113392770668848061799473417385986947376444250385381688192510747715893582593753647201440522929703100753871937467150963184573961900828900985808025525462960333588922760289210782292887031523076119712407395204755319116227978411853608465065706325932029025234419282662924742003799148387509771671586078954913733282092597540150085599128375836301535314283766792993433,
  902853207171449035795559214071782018029212834545917984633151509542897469066454648042925948763479557507334058542723051102438823235927448064287730781764431948962449736541592056700405144269919307129641180765764617692260064297637910263597365843249864918611,
  57089409436090903121124610457094059259556324448850109817572995947256281647216149883443951129990938085154277309643963454009000765161458194446570401607994560159807251040261829905250224810209852994153670048136883936114529092217308090524628503767625934777749030605945486445056789912205401476279132688040377784931006689141765033137729099009648,
  256418951254839932698868687986893934640300805184906370730280751375521657385741617341344417669154033108269804204698447237242964721861976688714194525159993062278177471036439269880628175756772231647034626069463292036602531752381015915793233372801943358810395719848102404430609085311660104791779330668115487433870539775685666152897106447189616,
  32311460665811293075999625988822671608673078593043895547102750007836125852451728716752230896968487438056246491855489523888257190919635813833040616790647290369257142243544253043240331173922244747222859731517183908768708737552077269263607663026885709244690832772056664,
  30092392736870137172683053749578652758867348042474866418919316833069419389154810705128149176483475659023733324978985911572092129762568137983332499729467527847830054256239826879107725635909305620904426436065465872892262894312466650591206860601113094468050517,
  28025724680042022068689627339671042523223299572686538140406859228179656706570078314626956916702547176943854761479807390500705081593015768325392826476687923342130195095140531395421066908456025816308016637459674032186430671968361965342590132663708242,
  136975758315047697588727942726722281719949255892372757136594327037778931682402627629266389578500459514706325635432099497208661287432203303040867237804676821330097174928470515944936306478529136192,
  2729570988687429155098178105386354662925,
  799905627991920142851735456874353553944601335650098515759368698714631226982409050711967624313706010907799055220472413411443770926514975085676117307571084212527003791936988384826,
  5858139635698967781696510886044761830550349129232,
  23718362951502856595300615591661447564771854
]
def asymL6R4Chunk_34 : List Nat := [
  100868255492088609485058434398257111727143823166505874681392917242974179843988288544551509182795705070839622961645083981954439839111226156318933842300764989527344366478733447064199942528743563247291442041468372182912381356590214676377390534697066908123714672134852493602111122417171996028290417330495225129494247875134456859752636598787705520815474830062098110110015729830439710908567421048130384888944867151496,
  330181200162671283558694727229860110107027881182417039498788510672244050903725750717542323668168822447241030058498711987607130357897192109254145894919982868443323192983822933101601192809301156838187056717320605187567619941769424502684450777028198497790998314264918377135624320915017770313583731232159439527107805564793834758978485678061155783422381742230427339537785274508167932974988028481312338520330137380893091126993500061011883584365968427002816841709233122273344699731072530456082438895420567469311859428914794870963597700371838331582084761980746771467962,
  225919144891052887745823424227315716218757688881635500662433009911561332924770727187681313512020919675354541910488058165023830411704061077030576515437244137459539227034751046221990843200490491342061994784122239171969979119008749367472289118967686299172344660699839347455682854794035621443336368119787780897392752604265756409535522553296146615503462437474999156713251809506525278269932698890903281315594496003168175573445906208144664355916635602898124039862233548262794235778030069325461843771237414696990732499626,
  14702504297901706580705880866346114648493563564315550264029380483344383849065068306282517369578038330439010736230404427064995979689911252160232065216539859168653480850871160818820457540177395875440475973369534922872400881859590157970728240768219085475412,
  107321922329082096489053471859494199929480582706590176374960076960971602745368151426183104925033807674862637772647700890111549183338582942166484777907645463902300531484717706036184411947910855781374549165705755077770486353647697938439265360933125112248888306093127634521,
  4085015008437871803678338646853698387147684165147306271410500288199416550928655521073345054,
  838761843777255655710901358427482152181014290130637701260895792623393153464306552759352163632368594093656302126862081365318063543041366515437920381903657199234715223766220563135088188,
  25489248109845013472394305751440516524744909096686473685200521866828790206036756322216828449438106492753047951474669051494505011343431822898616325493303597491053161984816640778327769732042139159748668924313472110507085826372402907450958,
  109182159666011603384703435269089759880134457465171879150786001502807705449006155169386262101296024821640741675821727405510777491333511539015850199236191809756308807544268933486772857450687385425295780856940487305922520524011882060,
  60742055420933383288745099728212578769107322576129797860811439070990537928596059687746962002524943820156057905857585095948493529654638598531176564406744454606807891851644800901011557254752418787905,
  44626214377900935727048642089174588491157051793489555710042398194543409916369662846051777334728335554699957473301144545856347442504081449161203467400150455860,
  41906720047155823376945117160856764924705528046595101695691285984014324040671142870732044583394374367366866769835558,
  26312025549395623803085190492418331957943628481040,
  6095985410598605824200200
]
def asymL6R4Chunk_35 : List Nat := [
  96195464603508577501007008317286499998028130569820266545101077283671002585084134813565944392477088741729215791841860994008075431794388232556920018438349008836279426468660614245158313127724303233362387120989180268574567699174978712672470527120163120743164737368103764632968963032070339555704232478968343523838962625039286289551861312503309746283616682740969165362402667168705298520276333061002606033243782,
  51922515409470091182015139981644151029792123562265360139984291842903233413071259915746583973621552929498010274991881893646555679533037150398118346469183516250069834129750255467374370922905075299282469004127346025167587554108164467157880622761102247459181996911379759907910275764866039085117851323506108777701984921345531580012,
  39062159068361769183930540242544658165339272806941783604837616744754952179351080818943776526671534200908208309918958444308126706880551650465597152959712460518694432405983039021383287898771843963166928051519449183125416922112724553402691747661832826927887834407359123220827586697962077234784,
  428232299217737832233263563084912231621024439927720170403371164828188943457351253548733940123975328427292884690627896558792812047109487916236461836316619473350482252215096157320899657752214250267994730795555202944689310868982217828512409429809392815696373907833283431043054038483372243356932409493780314006413797801984358807870260935270329526301728821042013875498989277237691076236394146100396753693713143697032,
  18287638647357472586395783924591702541202027781907702490023014436536334326515465217925675003872459738655653872870161026444629052110192941913940889859377049847326546800703019011709869368226629184,
  15861998040875874791535100828507051773723728565607552021632908921304738975690174117129502524276335611788366221864054307597272063300241904503009713454434197964487144354519546426,
  124761812487155019758725773861988746389239254524050478955718606445489361513822612321958429314104692803624230902591417270550589930072019752548748287700034306064608532966909846019637840619722797236651415259336128657374024880848279398527340596117733105485396,
  14088284353231616908266500941275144290249909197005954335648086772300232587539186673536065986938999942817466178039997688900573203854839345378274603158093797389877,
  18287638647357472582438497501022031897905442683143690089663616021722614567040579800381753084049020970069083352770796510801677323758385579883049144902342921986406435491594879170012577950352805440,
  11326397313924371946536183207363194959671676203870553783735685630491816844317411811376955353719487581543588196722895468948308045295240564578146329064414143811971242419846156033210431014499463757320102268226553863850551881,
  6753975064033743956669070772870763809554150069315286455349943471638,
  6753975064033743962509368247644242623823775814687353862789579512342,
  5998734986955743008457227147309836114483557508435473,
  24870506150235059357273938294526219508044207354384
]
def asymL6R4Chunk_36 : List Nat := [
  103289093623898737096137861515335525628807378820648000628747136097014624158632783251282905888978176231749077192582362052599861198024690790231474708945388799970752281831824339874672328335855854642337295890945330242822366379769245690013609233094054944370426175122321664175346683701934565104453460582806220436552308469608371315059404382721579041870017860431054863866153682320362463504476504443177799032926804901509769,
  22003439722749933039929168845518869273053329789458444408952976455388815386647898431078354982353611000500551960044675607875903728569732931252592450906277774212639977791967158316576282793262307547211736203358442330907634451898690509876856963542269722499187229343249192751195850686545005159094651037022162533,
  35526826712486371678512719176734369076903029713693576397948675234236307236626667762282771770298654779095792817887834897037115897555723900446851824485325282675405731053122850698845488783481325495857327632057253548213764908253392064932528357472498883467465605733044951675022886492,
  105768031870872305573419068461808523188346325687943263582056632208876710228114809184242445232509655713995745674295782727929345067704538408064920686017246681764122501007428646060526609127380997770199713206785631106709067158119423875826887095098652499449733531848493444037170841881780724568131519887475977378719891756242921681959601027833929785692014642034347775976538317037844496867230983004913607390860612095864291978,
  637590573255379261320152555012139755100801171019921677760276928260917809560458113451542460929919323469706531259459658370988981442849659878380327899309926483765979105396678384627226378799584831,
  153174966020950658215736380806611959754461455626936564915350319914011491065398784216853826504119720951689235159113132796830005181482395224943087980064381768377127929885805047183901980122772782104509723971032869809736984550212691546346409694701863957242955465501179677939063879779450349761731897574547178269294040680,
  32311460665811293145918825008934044560103784273172619939895116871629065003494191743838702356782474092510581284708419033972527242812083660470886109670897080888061700969237649664282473144580465637968322917285304170972393702806845498516262902284439241451342797277330008,
  28025724680042022014108913156879801180960501584066894449536215198761605418540280365527684201261838582410138100711295628439613170541606068161336586661228848617024736331347853568498061626742272288445988654146168093911965725442759074917057889586307666,
  710493628058403776573141122211503032765582913946775537936888955588319635554964322772727433506945831373065773088595943309353210913291444345892561652490493772420879737133069236182620386348264447584026613149641754182,
  4938480117213815484177354497856702597152232626899140044889966951350820687584378559194647564536096461739253905229350,
  14426403389072176602135392046542098896208230342808221067003069924169315506739278259070125630602446800436919980777364142283968039446284189707625990045350737374480950,
  53123078713693348857611427745244793438897036115596649065906316355543991158262298237482118039411126847799756834382451780665308266610648071907853872,
  23930647830089241145365295317258944012,
  68083221310021901830,
  3237500419
]
def asymL6R4Chunk_37 : List Nat := [
  75884841285279575106107405531155700734146389617012265589872415813138496676610714800056533871272129791857957584758042664808637143752109548432908253007416600502464393197749981573016386144639029976330140332907070218239663713002818591913476824956970406437155108493820223972411881720507271075955052953546866307366010546605412552428592900086557246056385929888814038024743426199164,
  40959642507266510350859029785606016491837939257284481986460569646394867351379363033205177526208560710405111873885011012654636458626769217419992723330981705442590573635006821783808739694147534591350183787068740388793102567002709301617186393872676713830038696299557756909241258902626517631457917538,
  35526826712486371909143636157614780575639798870127515311038047580504391863544772449597190473256572976168933878777458671584565538932005280978343972248447981857554504378710730172538435023001474987607638321619123343342177447723182908318159346868728862358909311346412241520626858588,
  22108398540572800981428663507124453111144729932765392927261160185905035000569230510565797874405658325497449233888848568756694091960452907161957851171086769088259702862584166948811749189954902724083528404812171988452936,
  17440451285703156190027596122438325318121104304221171927963949407838777198278109150255654472000178957389437684845097249552908068173637031879034850811603594822432861978232411464981861647934,
  30814610162555022138499069692411977738502434661556438264116323396659334439769691336995962490672937483344294451019557950655767969216853658684935790401608732196594301565761197335998755940670820806795433886618452272789639904795639652776465837266877138602996665942,
  30814610162555020404815317143271133049653128235858817622282743461452604549046035237478606496475570439448320827557064401125630753318035726354766991275200293685737960385002796039706762893900790836667836470310098785028183223768061606276282454493711038549338375766,
  27368871757853537123153235504765430840781739828190326610875210155040630643204866634369138097749259265832507306332623287948307536259693974005428699381070861638798739421399016471265109101818771752217284350115010824769419904861022280219169337997905,
  94700427765239198261858083332204666716526486531916401281567392846386860040225127131017572549194709974573631165389022766039288982497018879003034073205395237626237829397365889446215645799801277034097813253755129414,
  17859022116560031818787595215841828025298283870257509853187125021213490788125566211085549582384088898031097773669517429948713318911207377119117667192953003692712151628863102909672015654436415,
  446344978649080433561915836145864307836819079953712217933019536386530004748386335229782694452177625116718789287350990557292979906873629346112840078828163631561051702,
  744970168910846247199676425079213039897942296834754306598909849966532762146004522882371790999272848393580927718870726797211701913285045964341719921278845716758634701367,
  74858293486815832503029722006026,
  6351273765606381490434681619978,
  5544315768324
]
def asymL6R4Chunk_38 : List Nat := [
  42745397871350215617402115071426558702264081688334125904359307017297291403159195725094346191792863235429402704825647378261121208281403525769117587983676024213139209620257951914324875161850479862033693687934066021057770870943365453004268595790123225385307220252224912377940890504733110717862345810834396661242091029885854713046037324405157888662031620320734919900690561917265933557434420865,
  53168655779297373358878267278084794373873399523635545126379250275250446544541758849941818299610673796194450808040470036498842179382341291270280872680410423593376320414156574049367036679105092600199475324105256825274852135127559688942088058647556834449794355086768299689978398704404834375263496891082210066873040536429931555076717,
  35526826712486371678512719176734369076903029713693576397948675234235590171385014221167027798501241017591929536000894427989330882513309960743345625323305081599354052185468440972863282295018018876480003953910772325694205733137027837559829761282103484042075837272016141479998848604,
  121942238443871043687454095450226387880116971272683960778709965923987454743648796904671047380028491120942557054302455777200445940181793311215805373604366636753805759974690110118748551945603840270696825743213744981673817035976132062533282130229297461584090856065357109663713685664695743054390520392456545185390382782233576177013085683244463999790120763470185247072425127161523774970639681240695555434173626419394176474561690150411191952,
  448375160777928992246840158381349807208527889760841374755134957627343973852240365154327509146581995312350167648166514951939013217347273182799407145422041066153074298761661645198700761515063831269014260202666172314787025741055916729717223480779956261180587009380060330671709080243635385280527381083851994455890320113892994137679651386084205530738,
  39999650886002451730900649190124725014231048934819143088725568157796290820078219139602712378124467287886537583236201756497527459850097915337058123074084305898785472093653377331188759077109659869233336984965749195186655591918668192140785809342327665168031378735958110749884079707185663222517345,
  439871838106600415881900385861647826114273969065029334377057235043943223387523276361632443366367878839589564800338528169576059996961777073907151961740621421214791488168125817162187860357694,
  28025725090650348861417883510626265136660931129232954583526315461879802747314415291384745767824735847402191200149674328004237249055689119765178003585461775206699628339264395831304283410570329939190147901226199450693515522860888076145736295696567890,
  701038249054655022962353410434043169571683894509841042038231023304698917633567675405371532915036478008533708410107116373690959481187886648925912518986883895280423724825106116865035890721977633494584541763,
  16632510457709461249417399529802623467097005581953638236456754733558732650869876860793151592874416610339634251070331695389843758252778817502660169402259366385522482993172435639995964,
  14772637070409908840586641455659109269717227871035618372611143602349379078901020937287808645736905523647406060316020881698783272392995010260609013806439155071468587575,
  425667742394524034082332454820503528439349250749313562329310928713350300547005796908219882953479953986570665730336355370586093896316773764709060039606168922676,
  3812252672068767321154482352650,
  3645101448905636509124104
]
def asymL6R4Chunk_39 : List Nat := [
  91739143947132660728182995079129897682963767844290373142387504451993827246031549787660042143472071919082978282101972344745557059817657682694440416056033200026072443644120933616355809770401604310916902109843743037492577233995245047545450234103147936385611713383328388657160838384517214389633312846395537080563793242610192652587584706153712939488853794651154893365213306327401237791647706420480052868,
  49517169389219371015563144666332388906280635416283950939163486330889496530458090513483894918289712875498040113038681035975259927652005307639751345345038673883385183197663344852063472355400672893170901848500284759917038588815187158084059669639080068136549571259992066423498053310669947545696160043177456564505607735873130,
  34694166711412472665120800959631787145523291125729240867988468056479866153220759273084531421176767639440644810652226277553565606468789212529300154444119613343877644854186368624867094288280070171355777168943196353851728979193259908806406648617185613552038126660095845277067867,
  72369424138335776727774636543345228707988659668228104471769400087034710871104237661227012794249237006698678505934633377032257580552505038462162265355091432041612500648512107656191420522061847933167300168540517754658869058781722999533508494198219025018420408732385172801580951552179348824864189166186631634023473311448506387735868406258712933017811653325666198695710330,
  242370892056495574485875530004485400359413181256882777020715939366598084450880831806888152184446163727710073443960267379491411819752495412469324394492454907248253488047364294021581566594208262178439973331311300533892944839043410767006912041891181180188067029783066971571695119006965899000163853010985504826191545538925283036659748293330544,
  79571025186108202201423256123504856519684283696386840137367280254846069411632311556916865334448320054632871376057550374549318831546512267419080334074882405204021254574775862494700320403565789115547523044427205398230715787848174042415483409915892715759234132576135747518689719847811202948184782611808104963161864407165238919170694965303633458052516947216992887911890791859487511166,
  53598542654351057284693336985710756680475626732872309489914598689145647375366044248826265446020700324290211901355065754384941773071844380206,
  257449744872727325649049140610934756969300652239413541167189013247046901130418532422062614734060378720371584756228921390679475754,
  5693679927209150162763573221207908506689170308015639108587512450245059069648840151772613070395752741975800688307788306504970066200108,
  616254988062423459335999466865692868853389864726064916192965200184977442618223661037416891058994739838414339800316078211075638855219672612971230963872180396938352025676633273185336588755968811584,
  15861998040875874791535100828507051773723728565607552021632908921304489919252763256586653709092358377647663287460730444847831823095211775294700006415589576160014867414057501242,
  11933241192309797476939712923390698710324447980787171578844211152074694326714340100915931557419743731796896915791751978518332241902575829550,
  24504983378011382932854062404873158743565,
  6392160877627541623122524390922
]
def asymL6R4Chunk_40 : List Nat := [
  87489265391476307439345357800404838520916638254187373958039204203669125621184233857992815537578737635760119121254887535510820137194320190792219376411354670356932947089485453303527286180455023524130178502068970811956316810557772752576329330444855887767500746777610407949739367428182461429637670816169778018686195708881757568022165802637885801188760428384696412998931928594891319551498713566850,
  42949298101699488357662358016471614348945458994646332983434878277538144427839966971906152229721667755473750588270849307605348079241023158925386289859507472766169853339900913161449697558485483506993717309790217900471515231043998757209353097553041340112328910404718782646907567382350159794211800568396388,
  169962674279702095377473072005402930066489310179067048801317467243556614933749777463816152496142822692265683024605366869130265325641955869891638373689699194905608961991789973945458209326363377176206080086467472766649847585207705402246530776156958722200236872097187951886628750360879000545666727936624889711824983481677515338221719827689506778655789190762899205779948979375886994728750239211583000314651649431468865803058661930870596894871258454589738052395616260299190533361310,
  23182336108079665361902542265646530545471696333979404654095798303095557980756884530913552105402486339816516974238837625214132975061824060376496980005234584237630816993482431139797491890857082786529247017990776582300562900554,
  85438737720881760493117022426071273912304094680291867938693154058757603409276685028460194800572909209197278961685424068140468780142300822856939090312093586349272874021888178986232712363509146508927344152405300559518895142869695431372654522404830331207633602355357816412321373879437803461218105970646318561128873095790282306466130579392740103076737034695685667261541170140010471809852900993,
  584689961768663454842108973975347150109050034922707209050132121724374819078118122388005844231443200069376834975949473953288899785358126742073290589301732860003774664320516172450798775561324451873960690574756509195072341804618,
  1932766926073320933598353312197004697841824886722494966658530526956518354203191180695906576746404640986891722007621444203579950783026409157809764140668872671532543418912157231631471057628788393014413795704683289756763195943564426236864486247941688091501437190452417349929344022794264768483777654959024952933,
  118982136237292308577276014196385141743888144039202193217962843366135941995451557466467313112358753970741492178527276297140684469107034949468800467905901053438983133598111463968465313746083452927962661825782120957801108309581930288104656815141162578,
  746025277422556575306876704773868464404127826027843989061778311707072902570107996682339305151012535604377706158469036408057805359449125854225795372506699912312315873365590813087655178667142516256877685265254392657288513108528716364,
  16632510457709461249417399529802623467097005581953638236456754733558732650869876860793151592874416610339634251070331695389843758252778817502660169402259366385522482993172435649446460,
  12219638801893806970191480794512984735275783354745008214498098109013357984467825964250198925032136618707619781177872762179924660168058938802735,
  254933644909247488543329274212013019678295279464015680498986334339438007246520854062585021913908930343363162634846772775,
  3822165863789607280387072995850,
  3635647483550765511880200
]
def asymL6R4Chunk_41 : List Nat := [
  91739143947132661343581207577978610990551119394130960984326436313315394005855688870969719307400788060883727828828679079063487464708698494488639849127148636661796022862109897009347276647948278692082072353791214321382529621151246570967281524974537073365210366925047059453428774896911792234257588498432767772897676991712086143219823732552150114673413364029114375290947352766826007823715943536249554564,
  62770469497846843119430654044919548537735543420671649078422227970246433192692866698015427221718290659619326607712859669512950776760963362711720389187375497616124401714553979239942171003495582333752784076164927537802363203312119306226025589825171305070764264285376188126821137120561079101887132076717390846479690623872999427528174677386195858713742964,
  10144081327003363596055997107151614625756761687086128192122172674367134174055292479353592906527487578851263249229735736581440940798541055446512883240307845909269520863086541783008466074563236902735197603268914337600339985106171349472863012327306093326118485903800385013932383506778629458592508567944783479360262711074032944355180526654109430470278452356603018471941372785070681246065700218980085268308076585906573694380240655422010309193142265518904112600348154181720183585541313438623416878107742536702789844975796273912457277214073452361200705006840677666489,
  77706077476126285749400051370916594775193548342201284815381171508353861219732741444241359936943148732218689682602503794202981350336564466480730698514533304971751962744973277580593886603861073344150482558437417407459012591159415982499189452682470410346708237776253722602455472996685253539219726359855434895069425883152850854501838904048178320857093655372579052509156847325579901,
  65819607824174251385042909879770441846058311565506794274900979937360029647727979343889162591266269403602718671718517666233063338078882549272023237509691596423503670719666551145735257637925675748190236955576260872304199858568138250795105428137411711763191435386174286305959504404578206666161676345101744354811245653325829772352874533432557258895441322208886,
  47223252667636271491587776819546116739540706077846480311549650507822393663591613192940250243399130226103293907139168572832851685954854302670454939311075593990095756124527796892998717395537450226197014107641625450242177964710915667242409196967033994827056314757466259120993343384112933454728277608976691811293362792,
  15127180138469576777580500146212739724355557603224671772253824974772704365630110290437550051817474014313768516994043877104649927510905965862844761911472300287038958737976,
  27368871757853537360048696366416043304901109592179618072788731530628626802502309833802588184777638886681286833696979599253796597779085772908887236960927809662968441053777419659141462294208595735828099082071077868651934870642096516570685677339217,
  84662068798578822270317491110837653083084505104586655274896576466221930198855283007123809465015782151932574511491973440206169138959482093780662817269708452840901780105389324065449086055332288313556054840285484414993219138193991933554069071,
  16632510457709461195430251883731250610850800348685498209436641501429809117902261350705240112776285185169052235509516289407312549433521007604606548101140240892079193316886517647427132,
  15861998273271951946165225626633427109481484218469421640375400974312552977446622136665601268236514761076840916072378277937339769479943307140125037835367161311457531522974748218,
  11113696910729443167280138398884515008259981852757904286351251557538932493621800188828195964377134788592250007942087928315934019115,
  9193034618345872127296264943391898846298861663871025441598264438117420446929844669273836304113761100912163,
  5641064296251909
]
def asymL6R4Chunk_42 : List Nat := [
  75884841285279575024002467411025948116833898906688023970262001430406354369072654185698359824676513544774180477115232394806639371780869803140691121719241462522381831504134686852762113891400540256414422970569611025475062532450344515914454697047129839744386622873084594389063278394977354734267562707763036003289785790110814169408320210742200825858891422977493789277656990107260,
  54444703518000510319491345692758829438846361112202798209412352281856457261610761063025609661833227274531640495257496171793030572489107472176691327439988165762054243980228631966253822645479329314521382370544592379408752016864503598847767016843147942749854628340959815561773681657723684410453807130750821883272983871740772582696160878,
  225919144891052887745823424227315716218757688881635500662433009911561332924770727187681313517225264685655703818921080915218759420138709673368644498512754118000171656399116657400237054944594004019779188301674309370489817278158076159096997436237228704977143298899409945127088099155197171721881056885025701718305399128481209870968523787064088440584397639170883597505820273759317779773854011661553539637837417388514952514456590978151275786195796975007929372930175299020903334435007445881446421494531609148864671532714,
  116293180889006654964594264965004414525337524588309237760174645595213994087780155608297712651380380272638753520619213810107814037417779131986344992714403232867187064139585622780803754890914742892640843059724262589090757294111625895148240220953219241563557239703632149251624322768003984761798388329232164661827169365207142790783147327739004531485129681032890685209356686472616316323687347233053436539467032542099351233753762500238,
  24308441832198484609634018827055056676496165097141423306111598672455807424808017519179098460940337208698214845325559862625127327355692473430808660417994522884340938760609489230618625166238816505263135638129992974271802501217566284,
  1670906192638908837249118676020439173261502911573229925025719579039633688403301084702368481370717472029990742075606564186720243103134052616411969588460159395213310303453868908823204034702134039983132499087055445873262801775636237244166674591745219940250187191809834737428037586045442132437946258507622627304417421156238995901726606958,
  10853219480372373126564257622367430745549923794812458933610759243870261566218824993298252605779939211851052522545627574725250602,
  30814610879199409465173413377841163405770889004039132519409040261860936930638144113141072574160865895908275712305415022276028154959771032705550519028461383608814925826303209882861194983152793405139295688308611520491610847399073858468302194361265125401762481750,
  20107471631932328220178113253514069266203374834262495428874598200762927538309488976223159028736859044768056210183333141415331372657340879451121015968664420906292081715428683318102649146896754136618105835076,
  56570447442059762113490234807331654028135652259113078807305022208942601390738095797362701969710126351710462855042503304731560432961805349710561860731564885570488769422885776405232802072126,
  14772636853974195934399125006522100208069876363135457059026610964261451660890843026886371624742037037059351138268346381231985821477334737120848155036186404675259131447,
  280302506889035481923515881395203095000187562580256705683028804387534848234408094994970954702004052208481896126021216741960679386667,
  2862162629033909703821814752447680378268342799,
  3654521938954999245571592
]
def asymL6R4Chunk_43 : List Nat := [
  100868255492088610161695924753307009021932345040379855812795907213802605206657181746269723707286055804447454178146371233653011703969232435341604965254010250289510535888801363254547138434457402206864929952486161146255893851649460675497163905531936173383767097603545022377820713131521380154051682392334338852085642890977018641777419163374623972299044363393584552170843533429935038898703783893659070654194666966664,
  51922515409470090901125019152292531436067840857812488684756978169579014315590639538139353259059219400156881522352262044662735849111233109375750676651066139695029328502213532742387901295283552474263033958758286362602591691441160281451729738383108374666638571448979913131698662332843692167512149698215444110831265635410157506156,
  1181247112884135427815001581887797475081361562691332987523720152095920420836462880948364471210170662448181466607536807899602423511959772459015931074855910660318366226322653486604642044682968286972829321371241351258760308327826432377516290376096514776677060565603240745561,
  83436265365101153792710645485310400505940092329203962286032871440571904774841531618111434495524156223068350907568824325095005166239090147773951889430388001430854000143582681616154153602133897713549524944631817534878514169390669871412104542754300680431467907819451169684124410000725341953917194898340960410585624970794324214381432933488368879553412976178835048262255327608298057671211648,
  189621423453512446559387276711356888693176904870525275934438192237655095425736160324193996030141436550819581459696574416262180176883363686851053851007451740031865379226640360480683816860615349994772715283380009275474665073233471605552404358184967531031643207802084782408980454101631423825566944684961475926806506034185260950746545495299067505,
  54444703518000510331272707421392497310215305756425962274144168803460401152036996664023047257853586701460895809513906739486614165957858097813897131090908302145944307775401182438285781302192467226472699269809574698549547879514271981832935830807743351869170937752874162287301936198007161493255781841762019592716843776214194396499822190,
  15127180138469576633551313398782490316076122917027548747219484912999924414168565970319108022600241975336721833066975863435886026552619029933434542367847794372436616561208,
  48747590566882588322817661706458926965274828701578653171886434110224988558335139031283929803995033875517230536711454764722422314,
  3460142302175181122022805724912767499217457129531925232620370627436055,
  16632510457709461213426088980876931404710659786179285460346947365672778268917469512013169204503198144039224225820149520657768848261963011634803556931660510832304515426440636365825596,
  457057258136658363967401816213365051224902737872601311163412005259806724860290202110805577715536072940976458126185650349125308409266439543914052956252240060630959140407,
  11933241192309797476939712923613803394263840419588742406497727659077872723136907115626453002692933276400707542548609940125237666017963951662,
  6753975162987060349030745246935055201947245983291085257521378641430,
  5203073204017776537796634249625099
]
def asymL6R4Chunk_44 : List Nat := [
  121942238443871042869449562840761947734966431542463013833238192049298836676672000861245631637133397852426977204630669646771790144210121332227425535455496500811540294657898552169396327128485876788518192826896413861453467973244171588326599855317136257824186449983370884257456073667272103427921403194864269578220584913642993836263038776638117826733353207969685287328507928242733700998589149817707849907480941375441435734189453126807850640,
  641432746353778339126984817983158226751043124109795533124528024419732943494884291107642260893562965513424130587836152835954493837898267329955358874405921221663656304510003037706046262927955613049198999024889521991600235002625291887749472357522848682666350729016606157490483636486227085388504063617198380367805445236839862527798116457695961256350610104785549134881807292474149150428603015005075792972835772207759014498773177763836699641662103828967039220544945257143510304381438459091405566310630267974889652985590620921903164046012259811149879571883059119577808390332076361197367338056985047912314325325683886616379179797685655128281400038395606,
  33881022179113742521774977852568024708655385698026253126095462068785318465103925601282548519624583822720198135556005582275679016675440328265534205161330799450693572656509639902380743957903713136597422085110187913758936302837765966351795799632575845709764571869235779304026,
  75884841285279575270315622661028465250583478636330221239434532836250495870300739277910392498164725314444104612965770070418334549903274953770916808416936256938394161812478378329883335427475373889090961515281756274256399313452697243315398886083311871722006008952979078471910505837810906018552227024402346046826014565308668002501992441437783190649527192818216785104452199648892,
  16632510457709461285408709886352610320684132404410504468635749105067201888028472535640356594669154498943916550479770962706578942166734538121513364685819090223487417990781594619612732,
  165836893962794557121492822257759790769518155954959197753006246782938950020388945775961491419858472284264875980625054262742714036130436030579624833189691172486288913049886651553021089172472988343310379096646715001590698736694554217885626289143459701982263875232331469518870438830023675743840,
  2176102102014456786561824214309775104118357929343587584395968253184152107830856976937659994786266354449467601247497765677344923250691412914892397602051549217271427677271554315168531065572210103052219740104383529888773497525121600023779689894707540175888404518008587802925995258972588138037991580522140934728602848243762794,
  5970256123353261841069976555256668759778967273682350614137743716178894484504970967873658228265913906218110883274330496236255124192174802478,
  27368872553382941243920819196931445098459424608085654895627909705833373428963009905306565268460597699442359588489740639711746790507136093145608071968553910777142049475258928315345260123004913091731210178095116527200980558649229507687278152763985,
  50244650610817631276363779242305843933401068087996569395508059415915803738828500788360555490996425260230533244195425197551422527078794567582868569874443169777750644261363257,
  47917032824342376018867975093553493300944380663203946873050539754743347810782449242584666593833061562987584110104802245955446144892067542666913881121362088294269076023,
  215937196601761160113549897026215405636249648975760935694447174612896890720237683078304770241332768,
  8361016350551580005236343210204089412752241453580335369197543864287276626896990935697211797023,
  241149490904200709
]
def asymL6R4Chunk_45 : List Nat := [
  87489265391476307609732623175744912798846977085390446798694138004297091718703794277968007252542941938992466165176089388679676744137548592186962585016379984054166790249431714109713649665165549169988206798155449637714744885070621730505348036099495799991808500700007158714876956684937344095005417796851203746572330695491758682206682746122269978865021966060544977327274085503990068295605783891586,
  641432746353778339126984817983158226751043124109795533124528024419721573634302732176652344145844245109820424628748087928132932200449314365530664962155884514895351822678364393769326922827429362317717215167555578661133902744333563676366105382368899259344182410760221258018556247736150773135391857351017065832679743084036253540937720878387067416527545176544105432052466275416046125349581135455060513058313415892063194654850958556085503888689182810497222361459259373701075014679067980805749510889659143571478135204639907389471772671495841892922456563182782847440603374838154031637758707277761298151592678156270348577091717141459586502227734106738390,
  314885330355330738328149998666019597130248913856883310833202048677069260388525802270906675360337572267380942451730695623341734826893400788066779530469766333529128322712940639147115414640859694267339228578400387083573680636350743999946011304367301943124306300720483007822241607937654997049578181117315894510086520549153129740088489060497844213097496895732054679446110131035036808545934095239332344866564499418343968294066390749071669081579034090602694400619812654477994403620275498342595044640860993502902229042013646921289183329818863382086761923562442424,
  21084211865017701126713369154034275467347894394655277252491945542236467697452253053044930417330052218220096616730066608335221020925551988252745123464145003240757617684707454548366629919672535643755723168383241798,
  15127180138469576604090797927531296833964921081090904623539931647936766831544334182393096482769048280115052194624087583535064118763166817374859466010480917650182044126776,
  40959642507266510483809150165366507480378793322811787685226208815748168733192798807210480802962015686896494577935219461140121193106159745101358828204361195953200686658877439950290369946222412319510922435214622690426959899954074343453656997021033493687569019787326972395845519182600021583063944802,
  7749836252391146233612797411386564530273220787515313985290398011691254659031774287049266472826654483181186494697258271941690318371814764024322910023553538114249033702451769,
  419494474512672820932293306218765092958711594643620809914643511814063285243533398019440120092742804374303402710284683800841527260721415817209155678119652164800032366376010085520377404,
  8361016156102411767746990272712346637448454591559980465651913254849962970731371056168172108319,
  323166787987577877599455092708031446585724784038828223606802455577266744960028526242128303050300635525860129617275872788253604441720843691814968401457,
  15861998273271951946165225626633427109481484218469421640375400974312552977446622136665601268236514761076840916072378277937339769479943307140125037835367161311457531522984198714,
  47182772101533520066151286216577881161968331827335853270982749623691169168060264949000275826494933937560244915927444769346007235115,
  39028674328896402016131953577665532497533774377282700818033886692571929754604850267664933026870783954834979,
  3394765266129413
]
def asymL6R4Chunk_46 : List Nat := [
  3746403439572064337240653006361917285493240092516525544324775419660189344547497416829187413002534127610160634149721776211484829425209089825799943556456552941229098953574483646878074776845392252412161445861813851653171268522054704283001440159733007407741174580147872131700418193808695616718993064215099312034579851317401306494608164830263682367308301345029031007184132253842915981690095192981018449243246878450587911220838258664556175,
  32311460665811293075999625988822671608673078593043895547102750007836126267620495445174367285648367749114962460076479590110204409972862658676899067736317209741396817524084883984468296492575779858811836625727581030286194521994024751618538013231091920595829362042867288,
  26727413826028844846829331547622491055450917800967115830932822417031865862504752572626111423583261001789557916340452429637019078378607396489676464463754561711015122608139327182756212135796235459076457061949635242224986909022810723664572452432,
  20107471337335301524425325175911396500982600566899593947947469301566375179908603465257735479038879262978559481989734124981935284710261411480174577933592907932398767683574851763784723041033904182050136095300,
  494532442986072318123350742849493573618807632152684102668515032855631039917913734556018648258686499472486547240890733897926859090262299972003941584869064360949909854084463561446130441061704110164412278245045267054290161454606864413712977284406316560170802906608454434842862360849102077022246893264414546755212349996128874,
  1361885198698871433538623280296458621622032164279441534022530518317352626424757092064416202327557651746164825496682794008997397800020265161450513365185114810384622928415081788751501628179406532979334171983992588878512215230353862085209464426074170670956813465960168520350083273920154007135,
  53598542654351057284693336985710756680475626732872309489914598689145647375366044248826265446020700324290211901355065754384941773071853830702,
  108213622513442086144346844045126219265410458355474650686994976573383557475109735120411017407931243697695656172552186305566177962754498755514009466788984738642138046383232371730855961837923157432699203996225135197632402015613626611422798,
  390684674040109683696453744749319826214305678981934497053402952676697899814260562899932377126759667298107783040296084359944526195961757751990674557998614188050005225712225849,
  14772636853974195902432419851104782064418868243252836546425714499938249048743080099912690068897158870512551270774614579644084865392348322163511484716734058892944511543,
  4283448697487749864413817625863943776593136525138106112049007480174611408743457023789597770909216,
  50662115777676915032969882722371589096343151484689759863015636382644902086921608362197588333546160691629937763332301407020652138936378869294,
  26312025549395623803085190492334079648556190273040,
  3635632473023520664716808
]
def asymL6R4Chunk_47 : List Nat := [
  83436265365101153792710645485310400505940092329203962286032871440571905846911028888071687303246605521278278955406037916869708784784183691071140180832061499213476523609211259449203494360118438171946656087573111852336128325323211597286712060150707023940891254159733237104695172382893380491480703884810737837161133193710337161842415673405305171955492218479034098060783714574422009917214336,
  330181200162671284201729864424489991054503408996514077216188576790261078652687125929898319660949674109491982600529380655135672030125124729168631661907586902648115207039559310964232506939536436274932562883714345154725715373179213464366702278720136434980504769096535743191018903211698023726634553145534702154538688098078483392237069575758142725793065416473416354439985619377444905847190706495262773242771199387697451082120480174848453295104292284259182856308795703941584939733851866129853602636857871718043358271981259245373463062901233730961371596059548444528314,
  54444704784201545514651273583444800985269306389167406272100071390664922177697004114031509230493095625850539453551970140767048169322884206738062843434547228351881454728136741504483496174432543762805263112076361176347784111776009610028432486080441163330285176930047856951538720280148024887742491641077366564071924352642491156114561646,
  5299167593846272686898105453049953025432227954091618317974592058710464191351186388540533090375117742420673472939186641152871169062281347339531714261531445552864777151244975581522402285166032094429693847590207136240037957856691219194933957904082355610731130337760730603609377417700139132225396406777285604373976871189604227404614562838602683030233268845416604356311935453966268131503183283712357308190290130754799656781451,
  337815719205779851973998261962017233531943600424178966582787460506787123757513598545708842518738470596929121568382981625958585315683860305968476720519949880738016516191920319378519742732736092608989623564022871739835122875813825133474650819278087845640299806391421321940883313263939996777777788610902399782644534261418907803349587578612260649362964492481296615075943160349327363710,
  13758090188702750803630804164384574101900631464061986792809052034011636223753589204571922833958112244158139103555586284503839818875752161220011135573989264948,
  33881022179113742521774977852568024708655385698026253126095462068782415553460134717146296184341480765865836822841892736595384577901500925502828101055827291829148347851473040671192847156996020677976091347422434878700856177386388764544703344088376665434292288750524062062170,
  861027915164422069354590620109350221661770662828367218621398458044908017221884391825605343593101079470953043501589823820532630191733787597930651456608230542147111641446678215694813865919036204461709194913639657680759491250646505607454091867341393,
  21084211865017701017214563477022970666990583418475117525793117194685801052272026726045855012659717777224936224766999087296371172021661343079477260908355421863830994146629405216367479547522485213665046021842931270,
  338864937880862460581726223291416782135072951148298343396726491659387819044159178855726477086786052691110510682016916279798058975852995948477535679761915443,
  287029767054372333489680262548687969280192064082182866619421495692835684592033889274850257614852149461485461633045109673410034246103596,
  36673611089643721253820433011766599609551382721823217948529030953752369246866160098703576606,
  3073223721883505563232935143283280793930860342892561938,
  6057025887114931251187208
]
def asymL6R4Chunk_48 : List Nat := [
  70673265760093531670148862089175452230634530649531880011663228099363387261154795810632904871620358705388342574944759406902489386268062096492301908328585885933101543409517017610958476630020835123212194288911823774378162210220008315491755595514048920414407298379014610251772242103681594679579597625896489263904055031719678134390656667680427885469670632982828583369337,
  1541264158575704303078082127235810381424546078617587890240310388811407540147030341100580927724705989050456338465121893911587621561353164595949731755323605297868246569004180352640514857596185750740171038653768781813331946800370856235468913455321257958109203122065913238901807044101438778668020366819795268406134066284596362823692416635313857636692295680606345138620709026459730830819141341144397152169903013667768921940176725467002336313315689944876984991293155394378532020566272663101999602859269586417433631750497140339752990087490914769042527052945555511118762026898296510,
  169962674279702094458009988631790890439909120220642901734470489690660405771671952990817040764944797794612899691871714564614727211302759771821127580348475667711177602880180459206270039194420715877702142696727290714620849692182902745404987797615797635041952846437985600383559036145834289626351024384073032549741182100945173000013371980694777182255609304449105112166141739225484393778501995923079054469887393780480947268222249290557744171346259613973235038344345397652511798595230,
  28025724680042022068689627339671042523223299572686538140406859228179656706570078314626956916702547176943854761479807390500705081593015768325392826476687923342130195070476832676435853028523700375531471723645150747947521454083188379490307139739586130,
  156851165205453474011963794574733943416065372740763221870253231954013317203511883320232747537863777357578226571335489402588689579644098126670119071518499125253934905471309359073743206636316658725343291052013265238934317992238072754827895060675000195548129053110512627874423211117974831132023303266403673170208861734505,
  54444703518000510331272707421392497310215305756425962274144168803459436080185079463428450708380640111116673764842952207573891415749986833998270417793268737945372823035882579762669376938837122756802737323744361657078982103329683420566992444246418945112821836685756746945508278176331200776833327820790069433492405253506380131496389230,
  12813219976334600690072475636026817479117469090754407855132265371652493548436584233639985836939976154525287638511728254873152281980241046003908256305,
  230803696179137606916261706618880936545547271457491819842895196877922175012634150517167231486987288682062561654099143014021346303897371198553599728601136238201235052640649713376505589734219677119156850085951667422521729801049117077205800889698229124562955538006,
  18726541974894051924417021441046560663455173307539138651815542806243957316649553715355241238897978400341856379123287908625902017090638186670055926994517888801431856664571131535618048479138270609985,
  9413667311265379715051067719052276137318330333780929994241551675992604716309242304193712250665520091329742372,
  13120737255766631021457802047900021065691579347798751572741525496701624375153686975434359018564398164040906276945910816453190433921256995064714930163250,
  405948393244289430696804480381492165030812502621949732140837601388311672734186081679383909842888556446922656766538230437884503687085843326815702569659954,
  3832080264436266854248838345226,
  3654556568306812515780104
]
def asymL6R4Chunk_49 : List Nat := [
  91739143947132660728182995079129897682963767844290373142387504451993827246031549787660042143472071919082978282101972344745557059817657683025011397061961760552162459292784531733635208193573344037918168083903936002742587798335610911434601595626678509126562643431180624075781213686397861030801616851055670884801175183967744953137014939142096943814952888400402155425731822484920520734015456458843360900,
  51922515409470090957303497522029814312969494950158049983746837047663117710542654085301723597282709231151169425923399365664991032380355025198725596744992458743456857016534851268610755369146777627825037696681609899347167063433075659424144968545192901905436004307024464971220569545912491579170276729472468678212876002902236204652,
  174041778462414945628871294062891484289553424824021391246106861300267651069326533193844550901696799794713538848035388402749337985782487143381626690963117333162543924244878172647046827603671790153612770877353959288229202200952220568202904978825900373450997248883994889882024601639412357638713497035512958143880113199762488903042841697305773563575267594213628364916438344180489675944235749157475993932882574298233705787178786246728022465830471202815945491155432137185963884571933343,
  337815719205779851973998261962008171371727901054040259180637113605454985129789307475235641079481385115699918991227508429296679097546586710451065619108495276702070333164971611070091144489368105215228724170461400686578119234672488346058501528428925578000590217912483795395431083715278892255855309859176697181013538105202785642647283719319856127240104087977966614205167365205200473726,
  3357926148078513074408144042581285095673493644496364593472295752786785185843074786238526337797874896381897626877525517111636870978463431362221049125067661883150243510032512464259751970372490287736609419980270796477173318410836342334940791944121933469920197854816321273237473966235419453518811107939073236581,
  39062159068361769057139425073247925273740710503849489199123925825492246576825260442289863193028399538292309172770773949763772506057070740998658633298490084292951433754241054983487733926603955258210347212437771329204128924726438077220385709608363027438828032784940373598087374976315398571616,
  124761812487155019758725773861992093218499354558968747840684633865529097504159922195002223844199578251397310365605927269700774880027615111662925091029428959007532259073077528245759311005851731313710635431632724052380881649368364551671220332107303003716180,
  29387102282099743180079234368169928411017173790462895451946952884318034463779688435393162426853932039846211691478376537767159314745767730976700574322433547782440280699120861557356485896713423491897676990430729129047690431937072974859753503487948937311828,
  16632510457709461249417399529802623467097005581953638236456754733558732864580390469090257482887275252591547243692087104392693498959284994659517409887198014832517672539035347089114684,
  21084211865017701131275809771656468493511150559986778308500555565962942822061788649562443591358623784897118368603380643582596303116226555433848133901669033247591777560861235304240037977113649357875375381802913350,
  1104067186107323353078748320706318765964536213846828347503869208621638326369575585195649338603929497957301875580476202203483648992605140205738512920127675073379721837969749655013879356,
  248958637606687000530594994347668964529585233851577812987291342128357428951680521545279622867987191446990694958237222,
  28673741371062846036577089738670557020292301302655230848635596981782,
  83151608030052332417898428993900043
]
def asymL6R4Chunk_50 : List Nat := [
  87489265391476307609732623175744912798846977085390446798694138004297091718703794277968007252542941938992466165176089388679676744137879163167968513576906074069815453847548993508136821404892550435962266991120699648279085250934510881866871566672236750921856352935425779090178837331578512399010077930655441128513688247792308112439671130126596077958771213322605495843431604786932436045644147199618,
  33881022179113742448459383820855721704735982058779595817198813192216773937196428631919157350916022860895970876537154662679397699391704435184788116850676554524223864648125090304458635841380854852155978832839558554396464392498813657942540718237215889084808397248631489433178,
  39281443828738810657548972843634052398204035460165633669725827134531402639869479204986594310079206293599197652533386161131034371483262815803287951478232837245458779872072756291963093524297511569218581494351399029910919344979796071695097646366143283712153390399087592341975671676568880762099267416300670804632929576030883681461174323450546429131945320587164885233963413558835412036309434332069187881906840024010007219431678305405867785212748097454000410378340935759788781342068840179341631597032278702513671348815351241806575076154396426759291415670783834494429619117848399710239786096114827755360370551431858879310540,
  100868260064924332481076477086908802749394303845525169784501800280111562865103930840475582316738808599320415774467649705238404224952759266249199788708881382405878536075450206914952742221146104642489159322871926722241149929759045659584290808665549946048774588170050175729381590685434578364831675012402382504324922983771535101281216464245298363125913883992174310391908823920444790724258804171667526706827368381064,
  153174966020950658214908272938826720921888375198505716567942250292076644826529098084237362750386307890380067376338728064770742590521499259183681949224434233261598633021950943305577076015987559284970288051261749530119563356032760093085035555585528168733571260909978750453333734220413787254856182603541913793377182312,
  32311460665811293075999625988822671608673078593043895547102750007836125852451728716752230896968487438056246491855489523888257190919635813833040616790648715435715229336203766409121483457743427433625013748997221936172594785271816801811300482626927339731734981864590936,
  30814610162555020464827447039568540425080164395494263212973380437063085454494526162048977344937027104260520116556643889932778495193036954573286716004942868690012525051332569850966692392345297137303552429455249211587546557685884225814042831135616920670696377942,
  400061106217072316105168634623303502043449015277500924982684623540938649409802816409530754177801899313262369833263190384583194824664839938038450747390580927936550586478298673722,
  116193492813775480028938524901129320214224750219655867500266460016342113473931686730043563616270572406428928927504864835691431517341660155381128337941652897821175643591965116248631925969636187715145753158041261952199083013256453448546872163336785,
  300972525018805523961274970982253036075946673787038981548326514267610871693961865287902515611299777682958040209178572210889750104785077405230,
  2862162629033909713736227205033602227080069647,
  41906719962211198607838801259165914525833190401467991340001997591091511105909284325649433409110076575974406935809574,
  35496372591303269160418308225505415896118851925604272163921570790136989921044399220756480798239,
  5508851851780
]
def asymL6R4Chunk_51 : List Nat := [
  75884841285279575434523838913198498478681301250269031670831051253637693684397841444239346018409215029500479114360166026886381864376028462318878282598113581380436460094482091123857370834264469772760952990743604317736738334366863015247790564495926406434224889229651306354708999375457792425481693856717462427726817515667562514772200229405995411682503157143235227599843908142716,
  57089409436090903108770957301130282337667761949589161335232766706299916529550765391704670274900543371794833869303648162807613375578130331603452370283834742610893538697993420824930719364930520238169279113215278932565227612955585246111575117712377247055262787501300972664441293481317231192228379713622554330367139209762810270381658906562160,
  322442578283858678141238935842897075979868055483298424400383572006395108921638327170011026009893710037375524493641317213195098145181071983481880398715598985341059533636852247331776004534605914877608792828283879996879041966729574077949917753559891235718113971139203927382782586255061045192941839638966039812380049014486449845313049412897914719999279739385853189875053091520915758182193124363750730123972867942672072986202125398933211682023575946813710211716700322907756632519227398079078406846507827676740946210424011833728197256325303343496709173843592054457,
  19175978982291509174752545524512669087393379752063363979289502431455969982060051722138605617523769310828747178233485767920514619964993338270108381584273029947418569536081994744090686580064260381571650,
  94700427765239198622803844423731435239241215836184935454984806389673215196594271431270017683480942977683717988239660277996807565182472506365588257702703462373091220073878051351142721623870702231262002444866558534,
  191196921306911238450079948861053148436628068497200560547135450340560970995667556954542248506608925693427527656143561440487734251067470157722259731874781423605325273370590607082318469729805658693832105819104685272647439513824995198811051632618139544539630356928249168739843660744528318042607042060173257477734,
  222407987213561694673770355301379726895277815280303037740496737719871117403126080156378437173743765471285210349928387234648215141591031427445961901924458925422307841443212627734738753637587012040028657385591023158517263093644965237475856292827545434088311777788649074529174041070216879388363298102843340140157123663027818,
  3222508637397718740635174257569250186655346405230746842182164,
  113470207670658356319103037198915673012485810918728639250497561673071716927236581170865400446237271654973998132028407022831377167988268111899604791396856016920795912880834853106174108155506402850437497414370815016224152013672410571362739802704,
  118807531794419289618229501898362990390490119458806424504975571830050807139308513921532169786092185676933748908680552305521545698237427613475822340588398969467729868646341351994,
  15861998040875874705724956401568651781893539761243341645657197476796921842481862402634849655891690430802395091542736329467117833550950057606321857548847428218917278574136279610,
  34154961900453754937109009373715705805971643628387914922581083098195837109225019931,
  205933758355866584886121651674476056705712937331925330824324774372956171115601940098133799454,
  5658673680004613
]
def asymL6R4Chunk_52 : List Nat := [
  75884841285279575434523838913198498478681301250269031670831051253631191903306654084635853752614482525290780176432362692922352137952581087928176729852752121924089286106037707359382359356842109517401217300794445529280076055077318829728329993401750826450208027567676265087532574452512397993197811413161565090615713104441969291084696421419828400118717975347165363151137708983932,
  33881022179113742448459383820855721704735982058779595817198813192216773501860423890897187265019628683847266721443861783003881807720765224775823276514784866079020766765616634099260897837764576048928163827858693670019944209669676922901141424645076872815617679033081426611802,
  11524262056834306105990817378159351372098629173602639976101489835045303028736006548248672691476523353057674241269598502575242744276602513037401504879997920070542505028784753744973151399566011331265618521309002471499997072875291344886678771792959776436784375495862327774021442563719100914510951211035832022574301350097919372717645700350032743834079370795437012044617654969373989049989849035889842073729572434561769664540754413084163204530405278600176324837951591830528307015154966907951777,
  14426403513218884784640642529549367003777978130782958111015150631290476994270168628385920544055608216512560254378734511290440776805075484256034357347143151414451766,
  65819607824174251242614986039312628381979067487420593067013717434666442039539693898828047901251804998500834741203555497428916284521275900802371468607237032170642501385473269582042999656505987991907422922591605562040186902005222313769879563705205433522442854676752101681138537457454386021339586610522359815342455522870011580053356023300647440638358434970230,
  109897648464980066804719094942422381347790625840459965876141227973822707111815185808574428707281206874543439214994108358874996537682588205114207525048242566395245745386535512346128143877046259387657061782164001279714581576803441741820189902258201443365293279082099650590298,
  56202145462328814243354600523128642396986410777048314795696690235069586342271825214257250116326601863242933234675289428469944537470342371574040112,
  245523209450461698197411671267447239846516277541554967086018574950262929087084324285566916212139490814563355353018354634280,
  15861998409772701142943632070871358694074348676279300086002690386408026359457472933714612736914781310799445367241243014107900388813474450352903796597339431514994239805582025274,
  121658912557485352569067009943923702159861882325817778693094985553972026510651918255648941860958398133180158882488885560854062794995125876199242076762520544734955385493853544609339,
  12813220274327083800472453249552066804087127610130421572001280800004320953773423344644584659640081462328496057504465098811835180137497317207007299121,
  26312025549395623999737086396675282402860473533968,
  196393736225000939260598804163433129029953896839070635628056311009365381357985805108764,
  5650967426540037
]
def asymL6R4Chunk_53 : List Nat := [
  116293183593595651615049200680653193281940599670414882442915267683366550158302080043768778597527089577275737626555411787072719221578313780483939189019621454142206469305626940827105056254678345597153413606198790947176246029956637103462891782072118242657843916551434039660718462874782293431300884457543134494174332045168892279041268482130201108182097110048028343578048465248129680043872580318815184184444487148644826937183954814606,
  295630923090439806489875221591580842123762490968109426341537241660861827989115297545709450127702832203237717352430091304973777634571070868498240213546002046944300284077253575854471088660029946255544660065320350631173080602069835879205421196854132748118969339228018773618658097440624705936726606007959991653776151538524790285390178956184055392703295712661110,
  11695329506382938847813786993091956061495588131602778834159171416416746090111153671767945179488672686811773515705324423517022168976208927297330689610356788068137161133943292939357940258734759052757056569694452828859536107115754088449527953723814394478989312211741124194461875100280596470020067489659166998689769432111125358332361647387885504892510566443737833078175044703358121492427502036977404924348767095899360983948545761071836721853862667204342719089975701620807268070323016871120951455569084206257631909540550627475150888387059878672510105935020985064716092317143548300991,
  783100326920632205069151150482275826708947227260402740850075550083518480479946803666830731884239029996891116299220651690605000286935853726327560667967400642871427081851541711962285140470190712641587374413247432749594273673798402894413,
  19175979615422218359085073349455330753287918555823433645185399125740242882172385494038943550724674779531555104625134715736148793131264901135257798181072243043077311650267368224261255603106584689573442,
  200484502956315758769031032456927666175085713552520574976273101976304060722753104201166092770065960867911463239568391081020866430047323588103776220610330806038377553849840416411949171715400698370543694191373514464451561535648558165588497276724198291055187441146395800360550306408854525619844721417085276608171886184,
  80740040587023565549664095501443398792239519223278309412465920347710737077159033088259899343958951664097170680270792782757089737959599849610740154350609103676920129263899972393203780062398099060538180240911039429991721554780924954189,
  861027915164422069354590620109350221661770662828367218621398458044908017221884391825605343593101079470953043501589823820532630191733787597930651456608230542147111641446678215694813865919036204461709194913639657680759491250646505607454091857890897,
  78847695885765200732571530259063144291829788223455338994876087146086553296870815574306817227057909734484343334559326470090233850255126220901182682504605923631137032159966718466439364529524267011839947514501851438538375439302988364,
  15490232461792846442588977077792047957980079187037086334504890007487249235501398202770530798355505438837813447295065685538429541748742402999345370942968285070287513540287033,
  4283448697487749864413817624963263640001770071153501820850536750198992066401493072639600931898912,
  6753975064033743999046983131164536200997226193157056270853268413974,
  171529231781422251586943468318990859268983914334833717020285882474123234840,
  83151608030052332417898429003350539
]
def asymL6R4Chunk_54 : List Nat := [
  65819607824174251385042909879770441858243060607146734626963783272339669418220728763844478204646689445820812632136589408855292051496432815643831762489921797887432302582684503478085638304230703060146353716164469106217728899403311876276521509751525463863379511512948208698788048515245956837412214126742562165193100203708131242905262546374194012754751343562358,
  49517169389219371015563144666332388906280635416283950939163486330893739140578517833468040441152146272180567049972421544691615752728497648618810984105285183191366037111770954835574270559541044163131337146123438700056232538962170959001316547018972692459087184091200017482061470011601578246969353306215516253404746714465898,
  26727413826028844846829331547622491055450917800967115830932822417031865862504752572626111423583261001789557916340455100301705557138655999198987993624556492105353101795956825006353947824112299169833478007835976104548069409377239339934151609936,
  735091883040733945357772689699287250576798011369551080496280133492747972256535858805862860497917289964276241829836479658659371528946069430784137645509190767377565587682210471597871874149688201120421446932252229,
  89589010364950218572024556334900325144201537060937946237908274534258213882361870561333975333347793281979684560983331849762623918025710066777405636860739118706388800432333695849071382881237467929012344921999078132803844598000477906076262198703589136146757548047520957168222306617844943493435038081083155761117462153098673939308645494797417749580038167310925525884834082707153994142502194678320771,
  306790734491945726726273554270468283046122439496374859108334905503385690091092969144321617947462501147211806229287791612446381795655947713176185070497942335548675165440684504082207126813296400003973617501287588431306122915683921750515799968040801790354918298223133318344196411647474047717826643554,
  9413667311265379613199268793215785375696599477516017001397963783764604267869072432892615456378096603930562084,
  110810749453764696211811168302209248527780309356006042303482856011144762854512368763300881825721593546440351920693438776899766233860606725646345693991920372369549359496429948652396504922033313211083984892134538442375579663988353650097205839,
  20107471337335301520074242738756442515705007929473187687389321844326465318157437375111513535814335077495667092065874679885121365476181019879158337233104475922278615586723162952798444341310352632901649056324,
  24308441266865743133920961142960087322945508094180916544167830834942861438495534158486588346222685314448999820127044050520813782091347179953074287314850012675381614033492015965377208492839818212014320088034473215009413511165892172,
  13120737255766630950477314217561341421339176762352744175130171108102953842607447120168567386126845631588312186540409968102990520791431751489503135534642,
  36673611089643721253820433011766599609551382721823217948529030953752369246866160098713027102,
  3073223721883505563232935143283280793930860342899912210,
  6067651211701387952918024
]
def asymL6R4Chunk_55 : List Nat := [
  79571023335553316607385652603818593049798193502414115650950319624554353889006327238903152575429784301791938234984963885263852902744642013676268235278882104291074009850851919177286486341237995132612680378336052143351088424299456951036756059843343501033009034406832133077259994622623493135697693173114641654404610881828960099893518810372636004367268503676131181308109473869863779966,
  35358164395046356494501498943265864998124118523278341540407193689846340651708503446011127297960025352403709987643402936131717574214961644696080846289870119616572915528321286204363421413061750590250630184605795252474356350819768986140567775253370736569811946436483142845254074506917179175505409590429663136896434072915603450550360764289626368086996223541430235172473,
  40959642507266510838341608585141176225789411640835466833770113018635823141096608581038506836247607350362203588308098922421170736148128807856192598291753269955775031433837287206338005638133405857197025836420261825461055528358583704110911200583990197232349092888968459604744319769625500305033099874,
  69016861093841339805388104003281811435688647907474617454308891379389487143615949307658207697152363783549002176222451569587953167488579786741411462168780738865303309860729256470319998311987138857007121173792924373168153506637000922487244691130088976155542518311121931656677880697344354060052489226433814858854855388067906109060940885436062741917071741126959959672,
  231142894798751425252795724873045824602434152666973456102738877147398453734243578822400225909358512854287621210230308658658004849767221993867240862101359420157458917954430140123666109962441913551407842972215565489215372498169375818157992955931945674701030866454462471711257831285908864033297140477307271061324563171016332471782346350,
  531772422408415381907715503962524189873011014172068106791022839137781210482096978365012404748488916147268205328100042564336854216306280015554230512226907066258643408409649187909114932276634523049877054172143027782,
  1318112571664523957873600233986105159043376037160104237795698669863783883022962383751344920507261735416572183758149910825847385536087527196616854947170139764966255032736821521785384212288033270148490648104874226218617601228448729265247239248488201769545897514327014638472306747658341988082648928721309284,
  70030821928815001992857463675726420800279475190815080796734593292175003128739635881188454298385932435596712298266034198834867547616194740629608903609800360229635969245783031012493999305711916593458085609510432425543,
  3073223721883505573878454454011202036595416161261202962,
  631045107775921622360063454070469497705871221479490474181596364989416901241061028902314896444410613594536283955523664088141454187744944755682540507005112726464872474292872471741784666886112063407681,
  13120737255766630950477314217561341421339176762352744175130171108102953842607447120168567386126845631588312186540409968102990520791431751489503144985138,
  11380425636586949803294861720670512575401153964604132086274840983465073321473033061624958994572575832749087851093873920797601063505452,
  2482530352324310256424885769,
  6096039655391790246137352
]
def asymL6R4Chunk_56 : List Nat := [
  79571023335553316607385652603818593049798193502414115650950319624554353889006327238903152575429784301791938234984963885263852902744642013676268235278882104291074009850852636242528139882353739104410094139839915425238028893347241966079169999546849700195029235482883811944914404348605699624160999792491965332551092104348519275009883037745334600557663903101520949769138284064887817854,
  35526826712486371601635746849337609242265237123266873463615062741841895491486795841821409033605222166793831549704718812975078370412609116334533667994767055733675281960978543707525590771939206476794809236459188754369381002686276553515147259869238602399956477525820505160774848092,
  371750982504337389691252026776720553665631853886985032689560393367442730508338202815180015612729604077192229929599969893358145778453964470954535211649609121194523838757025647341799979705614538541542325772125677004758815432558964455818653726377480667212995350388525074002135303737719562909277319513706076324057785039791132317498404833362363027810536060356410332377849473891376565350890406011716389833681719880485726029001599879316169539386890206787388648303257545025269257803531112695302281216482481516159803713018636430513422177871551572007294753196815238742435847296510692031,
  75884841285279577093026823050696265156347284242774233803868271399890268636288032638710605212533262991972544347398936159594706839716043520118813688767496204515086430622155437043393096414606856261845122955431786173268092919319519625515309657870031339593634290248997521353301868254437515490483091188907138316654809693214844827510230480114896479448605413167188148002254936211068,
  57089409436090902812282656477816336881398602578339129600358726386203827598341167358954225935839623348862547473553235438454721317477575685297471636503351780227167528864929567423643267504313375247147004437702590892593168443397013820021067476686005917191193095359024513524087893963882158531860671843405045277745561003992453654164075308912240,
  35526826712486371670825021944038359735730543557114149087861703741603889711805644391806443492179031940000347469253274523693276318891396409079938410978688017590187186759091262399525677803089654143549259716933007102821822114795398391612169685694237655181907742355580841647032766044,
  13758090188702750979270078681622995112942673171770259426409646381410186316846530303358240551890096574676488203100235741779835419883226352695904362201523162676,
  245523209450461698197411671267447239846516277541554967086018574950262929087084324285566916212139490814563355353018364084776,
  150606438990830061010863250496674115906990258917473765296771055546706407570542298455031974503716909254783197199486725747938599488610890079885247677069145822266767876531353049146760089880455088821315767897668,
  51450522225477254426996509944121184187802693722108487061000252841897783028560384807281208822780339466476066042056115402292656667728685637204857415551429805852416659723636192826,
  7786803092902909781720506266024654943386378474460522723710133074159624882373572310556,
  40924531296050608766547965977399184496782742233003028999698521468763988320967912959700032505995536071378555897381,
  7786803273997809742797485748495989863530026239883466967565514020889323788599102698012,
  5081126175798609900192025634314
]
def asymL6R4Chunk_57 : List Nat := [
  65819607824174251028972379612262979493882401627991039746187405665162022784062679872737304368511297666238611389906449154410735823632410716692203654746459609676379815937480559755146549114242695649816559051178975329912548945495522515545436506099264070468792874457172702847235974672552914361996527065556818889080653743355401952108974144730995531562832616902262,
  62770469497846843119430654044919548537735543420671654034148460941095879337459290861864466320070935702372948669650533572109229868262251588997934196971480674415406255571110121268243996010654545366287603863694183121907261673336875864695927758444115142031400847929484149654529002125669435710107752149969415632140499426204707037647154252569304276986236532,
  45035603206287642947757508105798832644978242948385696708249712474652821156685686686144447287802701605344089184574260529893780522022532045383902613786003604897743271992108820122415729917579570843519865514324810593163834614664849994416530000019052858516945578691024007993571557237863012111016182239882946547302,
  16632510457709461195430251883731250610850800348685498209436641501431234184360348399619738982997198981540190379559242999823961958973158326808933952449773076504629512940943626738863676,
  2857975507801031752598777387385994149130297649329389661613212774301104594710721971981295652606776690227355551304817559832713692740140098746286506260905144087592651467476139587809604057079321066016536870973438494121118867650257362195053050831178660601702973394697212981301785270381477894956295073268681692272454516484777391460708455747328180290217082521878488496513831514212760094706119884695393597932811910,
  1519680329364663373097863473977157967293808643783659067617663439741257833159853439340048208915247843860916638801069497446151438546069026681245262868025933937035940335457628113737495075596153129246771172320008961949675021552416941067276163812550349615874579683763961525537875057264868468929085967396956196325834850483310186,
  29387102282099743332698294677322903084831394572729361737225895344794354872221494829594402173013764500890855615791082009811263031770756868905483908462438802603651850760110982023067564959598581966059423704373221174156248170516136279768086921813949986901588,
  66786596230330469124658073116041584778098559561553078457579224865126612786044727212131933496843273578259193704858812521777026698700136891011818793878364906530033082242758780491346358590804974168539928716119621,
  26727413826028844846829331547622491055450917798982563342005072707021037279844707507543186182770575240161755984918212364203059606912112814692242327130440733289811935369039785429151846886348215249968788263076873086898091591778843991988159531600,
  7786803092902909764870539598959804214146317400611072619772772104333107004192685297180,
  7786803092902909781720506266024654944827897873621087169521385290856950954364136066588,
  9870945759197840600833851708704874214048435372088549758412125933018534156861346615222765748656528547993636938203686,
  196393736225000939260598804163433129029953896839070635628056311009365381357985812459036,
  3403571032273413
]
def asymL6R4Chunk_58 : List Nat := [
  69016861093841340462512715742849973049490456710514781882197019483189788222954178625282623224492178451035827322003069623108544429737841455909636360006384562362975332943267623061956791032249326096777289054840176063830729614189594166740794898522822328425440393981702271653536113029315392998294829823342487572733270890307868566385938784633748550900385030036698173048,
  57089409436090903121124610457094059259556324448850109817572995947257433926633178725055693141706450978794666853177832618043231175246762223028671628171578155914580857410433593160498844143046419861457632795635978924506277620294756323586411590178927188760075527191260770428250362691443258131783544278693140780141274855564508816264316625459824,
  40959642507266510838341608585141176225789411640835466833770113018635823141096608581038506836247607350362203588308098922421170736148128807856192598291753269955775031433837614012218684803397979789330397241680877894424829891215260610659194482058786994773215401476160591663875977409479461936591554146,
  75884841285279575270315622661028465250583478636330221239434532836250495870300739277910392498164725314444104612965770070418334549903274953770916808416939603767654262031631043661176730531345945304155543403459721534889935509809829337802606953804843834190812345311447885356850253765962926029374522423299549679005321741781119335293150828079170930414521759034004109366935865542268,
  22108398540572800933588006176214628178918708812159211451802930930514536165312158161854274921824004268773541034477210389218928700867861635351398887431701197836057620006281028848809487993554678918467593454753946176327240,
  39062159068361769268457665224731176771710008725409319422583562654097151832411563802727571474533286443237078606137303625733276960331877277544674793025340901833459823468823650215147338695124365892120527304774920978176918670816547503405430860024529975208127934889620484549177540857777988060768,
  1126525032886634280982019025695607638436662256900151240848274376007004185520613556812633963785334265182668177230393226527788566123924038371101313662391577396696439958880094038586275143321007382509893861552860913021057543691429630224714197225682212266765134211947095,
  727509930576998288280934008866418984275334274252689752537997900357942150533207541877316202147727391009356374725459694137902052649692427699552460860623872770272103990,
  21084211865017701126713369154034275467347894394655277252491945542236467697452253053044930417330052218220096616730066608335221020925551989100808332622539758944679221617463827316393581573633844101039919013530977862,
  7786803092902909764870539598959804214146317400611072619772772104333107004192694747676,
  47917032824342376018867975093553493300944380663203946873050539754743347810782449242584666593833061562987584110104802245955446144892067542666913881121362088294259625527,
  7973686367132579573345796443925414047286417001785275612480029413323349772785082004307485,
  8561680543848869687226386694435576041351482122159696983398365526354824077676119021851353817301536,
  5526048515588
]
def asymL6R4Chunk_59 : List Nat := [
  3249486998552958709162452778618499359732478628835545355073278535728590249917738082994003907986424225734987109503426758367020136240515661348211790996877914567226001760191850641494299888790101224153029779250825361374177606169472418386029305553454507068720005947538048810420087912823653931228788195781971667760474341381770913782425923314760021042801441588436717727142570092751825539751239079762546628184257251114621577,
  49517169389219370747685450699131518779819336755573738751179674310282720866766585863246300944384784126431352159836065334952102517234070882201910664225641383833913162329650514614754349421138560389881296094860526271615188816173356237220395674923870503592907312091078093295153116747725286096847949015739037040767113118107242,
  35526826712486371678512719176734369083479876371514077807900225583502945385642349336653557628247895873117531254480327583167257259910280379731585095099728624892075458477054184547180073054415720855866654125536407142666449958400894479942931846838445856232766211300475993562818823772,
  371432311312267150951435155836842467974741707273683671513139240801092046933148516090016104532471471542454356023595893657444752645952620895678643493983086156619641886446479928703966163488732933472813889365929930008206956997022741458051983207519719875848310579537391441643996433943983965968464575496426057938236471352383958439678656565764079512163185615540017049971385731663460138606211321826946,
  28025725331826296919801655692791576626196628243668903923579855710941898842649447698853407855020276732347405493106664421943918924587459249650092014592786094796847645361578884720313684633577785639837521345706653193683896375832807414260465051820377682,
  150827776417640559085605511661706069180143600492519178945263999396901408563634455073007749360711816083735244301919969314206095110176827907568339427005596528542886337316160412205894733428993923320598061276069235937030900599004357278026435733416513078934369679378902792249798575708,
  13758090188702750979270078681622995112942673171770259426409646381410186316846530303358240551890096574676488203100235741779835419883226352695904362201532613172,
  8977572737946872342299717705932412505814170339122788430593454687352376086525560971870819570299628949026,
  157922297371248622054526943752800557761288217734648970919827006340943218024688961144783607697209461838743545786648992937870464897369652676405753468230456649729198392901740054862113108006768864765791568555373774406,
  52685334758888708533244426182780092608309958371439090750464258910103329821245834042655957834525151505796669847371525414969362721742880856348724906082791169705324591531311884899899,
  444213209039377125058342979498649117229510453527693384903904812462439416357309428631072309199331486112759198312743308758353068202846256262548240367167149471969106827070338493003756340766353396685377,
  215937196601761160113549897026215405636249648975760935694447174612896890720237683078304770248683040,
  36673611089643721253820433011766599609551382721823217948529030953752369109518591436134551070,
  258932294220147873721355784
]
def asymL6R4Chunk_60 : List Nat := [
  65819607824174251385042909879770441846058311565506794274900979937364340556156043358440032117065098528959909205508926564603939625745812320930098924564895219117517371430830112822311729297318901876733814897433784000515351957054779020353337125062645479619247928749398249925324672917699598087457128287658966760599961380990045272849388512640882348688715177152118,
  59862584588858455388147360636376716419476039848890006995170611182868227794421303101792874328406795408765428518144011852457120710072278765766954806987185588147498104107855166363842672743117196990766678637123518524751639170539819148915412510526484695197319338742186655954263906587559092846714307496626894674896821415022556308817416353106229202546,
  33881022179113742338485621806126670407921441886692119279462306392823247978567588952190837989571496421654838696248988569758849979940845421567598011219661690608402072100880856684857139707922674928472277374811042842356800754632268397487339208263682548583802817718041994426970,
  229238234765030201885954870765728226265033910088989995629451480251881306335306420722483014241274231632040627116097811486924442965782135585837074486645755337875747624121917990135258058414269772174717179050883015403263146393747517335763393777339189881325118055991983586190308150265296865018295359527732080954665675347076417414586871677375156655921871327620662052261497,
  10301298347189342117904910271004398055345477816258850999538329129188867127057965922499937447980966988615532190627429278229090670227208781783026640110893267561276055571953478273122097556104749391192642986970693,
  3895773895681258981541310257270544778333343542733389942710465334969377418140983494172,
  227745778906687175345940843828612840340764482847030310646268659425148024220801106080131519665913615842596055398326668528279772304989216181704664987570645939632443229637849730800372483724889100328989345162845207714321677407892444403175276843855406524506431260455576652317874218055902084493684017257311580303520894630940750443,
  8977572737946872342299717705932412505814170339122788430593454687352376086525560971870819570299638399522,
  103200552476350866455408901257638094117216347851245590801843491655668599977578780298688558600072783654873109670896662955299794108091382870122136174710065420366036565104452660638144029030776272266313308208013441511412626220835764812,
  2930854532130723546865896657327754130540667613712,
  8977572737946872379210426762278750445765001215889857232624156601017220685573549520351083495120873473570,
  10350436820396634905859956889499255862939347902833225895187607405628180751112297968234051035844982682419038475103547098664,
  8361016350551580005236343210204089412752241453580335369197543864287276626896990935697204446751,
  5668577879837189
]
def asymL6R4Chunk_61 : List Nat := [
  65819607824174251385042909879770441846058311565506794274900979937360029647727979343889162591266269403602718671718517666233063338078882549272023237509691596423503670719666551145735257637925675748190236955576260872304199858568138250795105428137411711763191435386174286305959504404578206666161676345101744354811245653325829772352874533432556591725447252821622,
  69016861093841340268362262274341207635325144613426293474295266879495845930610135216413212277458154570747241580799261656944826404413153101629712703259518939954865824000205945037395138012091665075465203356974634913942001715944677171509615345608131074281306849528275757601441385166549883169313274286920498652503953248029989401947616038100522147453380532919967873656,
  37252577846872110015796950002735985498013932047823528419729280901930426502635121536546698874359654711597172298725856072921095791993463928132734401276310699706029921618558285483201165578677824368639544730318623805374904899672628942987864737771943958441924537037554340922620539720175198,
  59862584588858454818182615322989986932502311154052404436253033581825141274890223371372116338174112166623139719338942175964156002910213592462493564582537377829911366816585341246721336967336076135421101193274899422609208039480126243233461562152859223021005890526816687869412982587717103321214969023431208695953730766710670499901346545366515846770,
  1126635757792161711522782972685393487129153237235959566620327160126127219208828184008953754602423181519046428825404569729345075557385791363646166028352348913844520004034335490614559320231616844345781718970032735814,
  33881022179113742338485621806126670407921441886692119279462306392820345066923798072510094069935068383004746529726566471044599005276827826011134600375169088464076047740315216445339032847083138350582169628607563772671713267439807801638036827842108261939584768610827699568218,
  137177063532035898866166018398604200392713756166375950620262300978448737226821735996971028144536663679660018080467097492333864565968567974388202722961725209233761477802578841446346866248489686165357821995987070539531892082207485871285506126253313061672520058172701272,
  29387103136292936701732369316087385062975682168676376235866041392848829825687876684253938670531931845929442967408863519771017833065278193670399108784638346800181761710662764561604066794229759744076948934355215265409326479632562667778760065344065468632660,
  20107471337335301520074242738756442515705007929473187687389321844326465318157437375364566479651247187779816412377242111427613400956689887067057045021781470252071413420109755342152374202521033323089852646980,
  4709701649869742855241159912889756297019781078455266129005953599014602858843615447169578324404344136239416868,
  8561680669287100552858831499775044294930086735189037352226295253882960645719255513643802335135264,
  3543185717427385468951353063055699066298599469320446157192782435674228248,
  7973686367132579616481798416409246662027651557847575269079176267939455879550538046147101,
  6075954598588940678087176
]
def asymL6R4Chunk_62 : List Nat := [
  65819607824174251385042909879770441846058311565506794274900979937358701160008770951328217196063601860260197110405781366455166389889901407066350536242918639887816428546798385029201159665582674463368496615973302709956604303919331195566197808927275484563140818858036997895538471093940592262711886302786715415895108919170129478559604451464438643163155549231734,
  87489265391476307609732623175744912798846977085390439891419888306989399067214891883101525173719577592042475797662616877055375937424096976395324250221946378699630799069937954235084443795069490979341899569364779309052147466168244254983426294106288328826233865741907194143301869802181670455928579872954588652826502393711077907387688540755822713089580477071409150380653324634550699382572894391938,
  28025724680042022014108913156879801180960501584066894449536215198761605418540280365527684201261838582410138100711295628439613170541606068161336586661229073044573128207076495497848221663121300839787158455911481884356949386543042256885711027626315346,
  16632510457709461213426088980876931404710659786179285460346947365672778268917469512013169204503198119375525506834933955728776710570430931131837333883981925758016151418062943558831676,
  2818480690635615228437822736058063349585677191708487985989382957938654975236484198463166653952243130682407600606289749227955622676747693886912206857954100453650740781996612353740762944151206449838247841732327485046534504076088196998437568484913621005161513131751423603244683699139669053149959316926738677754739908645628029089385652674274218163649234036467312108525314217837247515760103417908825731,
  39062159068361769268457665224731176771710008725409319422583562654097151832411563802727571474533286443237078606137303625733276960331877277544674793025340901833459823468823650215147338695124365892120527304774920978176070607607389108649726938420597218835359907937966354993427796602930578067040,
  33881022179113742338485621806126670407921441886692119279462306392823247978567588952193377113725237305506412164131818931430323890297650332296026371447076136834418960646537985427335882678790062889674790954579055618345942249953004505938207755395560772377725454804869831476826,
  29387102282099743339057408783386603827333405454894655067523778481362628557230156496342637597265286172342420651023110013354237262377323772720127432434623101454035943312727809849976582916246369562217574186357414302411469072179627021974784690645016915037780,
  228661307553259374757680735799900479471791794096636555237712874030939237295728478846668187726418944834324862205477,
  7786803092902909739595504339770912156994661002466497661123780922937035523714825850396,
  8165054839943761580282773521754603165723135986005356066198781758013439041184561906385017374,
  8561680543848869640909457256433187799088539641921533092487023945835463486820239511294664218001952,
  33058573111242865361662868620367176734021726926420137438850077605002550334710999597596,
  21571725439119160542123259430410
]
def asymL6R4Chunk_63 : List Nat := [
  1306621611109311321586700845610474351396828636854629906418266961647279087544899269677065408055278593311397904208081728967184989539719748593690004506566141951523166715467836492264948797819670982407653570601543357239006646647874974729674756415345248165435478774091437371849472968839521144638989529895006617480655439153570485315460042490151923947887281839683876454142936868553459649284703506978340474816352284425160888130931216195908427391632533194105880669517280277870480317330916560673117375819801604930802606056450814345928198651475403728379257943244609369675368846643029429365133578582900922814513555833156192177735688949107964152938195883367062338079866033562240481362537953581291333888144069008645276769492048387126883816242776159988,
  100868257837945621640260083253526687542840460368189366878208304975783745972754412749899220224445482698979093006681945719649819861294457058468274070396985276963473858896659426954895783178320309289883854186701045904641030016461592230348358839302316677462512739322573022665503804785518034695894558064272554602307182436735862977040801837418615000982206461294124081784884653906321574961286128695541600302051649756808,
  35526827885470812906633048407996518621368258776653612012893275710688018536097022354778256888382489604346782995800901025960817767341908677355514068317219734187144922851613816079564464002684915396358897800271915053645942525185280417603694646041537697552520181124854166406150330972,
  65819607824174251370800117495805560527504585177874200300511256579770552772155713374765594193603862556027414489958240098560288588989810740224276983422070254197409925327996498556442259132372988564498063253205227254074243075024605677115673724298562027125875967322465831429172393334003742625591024023584840203627316442290377177134854775557712752867125211696758,
  75884841285279575927148487666910737085149949552930942202520675301126817597395255316641953063421043683807314143166507611526348974938051236797588572768098930636476526118140185452238355986050410801367786085860553865011634992829364602303352979799687560476438684482953521699736055167342012586728685815779276569221587366404086623626726918037132131580282599485661425588655706700412,
  34694166711412472154609276729473710497711556491972730142169401746248033348529969226250336327613510024196860446440004066349669381403471693835401830784173146587213872886082781640027169635413133670996141699694145303215834385858363188877349711710318860226134803057487564358168155,
  9870945614577406693290036474115035366106437493735835043257871272524753684785080495392807144787012959162915996321318,
  31554161723639298452434658189297301380909863839438847885209057504817003093299702765637896187281091550491967067129565669485992750412039318739079593874392001673571728350740397069259311045454094902686956345129425102993254320852166688695071861020896851338252742709847,
  26727414217615460263650783071618543692702984718619868916840939771599178244092182814681073039813885626977937058186795579959472609867830936195136048537517631583704106413409768591528700323884794097759028562966744734134058170815071566511654047312,
  218068416169413923986130462455654601547042650314938121068680643111170995039354285515292943179524555039948323,
  8561680543848869685373713266638517804875374999894959671615749932305546460698651810134951042485792,
  10853219639384221843047010155160659187753888528083890904639894099159113763302539246902535121462045691984619148380945242496029226,
  8977572946735076920904400709614554378307680598455760629853884165159828865356942507407708227585483442722,
  6067680071937680524460552
]

def asymL6R4Chunk : Fin 64 → List Nat
  | ⟨0, _⟩ => asymL6R4Chunk_0
  | ⟨1, _⟩ => asymL6R4Chunk_1
  | ⟨2, _⟩ => asymL6R4Chunk_2
  | ⟨3, _⟩ => asymL6R4Chunk_3
  | ⟨4, _⟩ => asymL6R4Chunk_4
  | ⟨5, _⟩ => asymL6R4Chunk_5
  | ⟨6, _⟩ => asymL6R4Chunk_6
  | ⟨7, _⟩ => asymL6R4Chunk_7
  | ⟨8, _⟩ => asymL6R4Chunk_8
  | ⟨9, _⟩ => asymL6R4Chunk_9
  | ⟨10, _⟩ => asymL6R4Chunk_10
  | ⟨11, _⟩ => asymL6R4Chunk_11
  | ⟨12, _⟩ => asymL6R4Chunk_12
  | ⟨13, _⟩ => asymL6R4Chunk_13
  | ⟨14, _⟩ => asymL6R4Chunk_14
  | ⟨15, _⟩ => asymL6R4Chunk_15
  | ⟨16, _⟩ => asymL6R4Chunk_16
  | ⟨17, _⟩ => asymL6R4Chunk_17
  | ⟨18, _⟩ => asymL6R4Chunk_18
  | ⟨19, _⟩ => asymL6R4Chunk_19
  | ⟨20, _⟩ => asymL6R4Chunk_20
  | ⟨21, _⟩ => asymL6R4Chunk_21
  | ⟨22, _⟩ => asymL6R4Chunk_22
  | ⟨23, _⟩ => asymL6R4Chunk_23
  | ⟨24, _⟩ => asymL6R4Chunk_24
  | ⟨25, _⟩ => asymL6R4Chunk_25
  | ⟨26, _⟩ => asymL6R4Chunk_26
  | ⟨27, _⟩ => asymL6R4Chunk_27
  | ⟨28, _⟩ => asymL6R4Chunk_28
  | ⟨29, _⟩ => asymL6R4Chunk_29
  | ⟨30, _⟩ => asymL6R4Chunk_30
  | ⟨31, _⟩ => asymL6R4Chunk_31
  | ⟨32, _⟩ => asymL6R4Chunk_32
  | ⟨33, _⟩ => asymL6R4Chunk_33
  | ⟨34, _⟩ => asymL6R4Chunk_34
  | ⟨35, _⟩ => asymL6R4Chunk_35
  | ⟨36, _⟩ => asymL6R4Chunk_36
  | ⟨37, _⟩ => asymL6R4Chunk_37
  | ⟨38, _⟩ => asymL6R4Chunk_38
  | ⟨39, _⟩ => asymL6R4Chunk_39
  | ⟨40, _⟩ => asymL6R4Chunk_40
  | ⟨41, _⟩ => asymL6R4Chunk_41
  | ⟨42, _⟩ => asymL6R4Chunk_42
  | ⟨43, _⟩ => asymL6R4Chunk_43
  | ⟨44, _⟩ => asymL6R4Chunk_44
  | ⟨45, _⟩ => asymL6R4Chunk_45
  | ⟨46, _⟩ => asymL6R4Chunk_46
  | ⟨47, _⟩ => asymL6R4Chunk_47
  | ⟨48, _⟩ => asymL6R4Chunk_48
  | ⟨49, _⟩ => asymL6R4Chunk_49
  | ⟨50, _⟩ => asymL6R4Chunk_50
  | ⟨51, _⟩ => asymL6R4Chunk_51
  | ⟨52, _⟩ => asymL6R4Chunk_52
  | ⟨53, _⟩ => asymL6R4Chunk_53
  | ⟨54, _⟩ => asymL6R4Chunk_54
  | ⟨55, _⟩ => asymL6R4Chunk_55
  | ⟨56, _⟩ => asymL6R4Chunk_56
  | ⟨57, _⟩ => asymL6R4Chunk_57
  | ⟨58, _⟩ => asymL6R4Chunk_58
  | ⟨59, _⟩ => asymL6R4Chunk_59
  | ⟨60, _⟩ => asymL6R4Chunk_60
  | ⟨61, _⟩ => asymL6R4Chunk_61
  | ⟨62, _⟩ => asymL6R4Chunk_62
  | ⟨63, _⟩ => asymL6R4Chunk_63
  | ⟨_ + 64, h⟩ => absurd h (by omega)

def W_AsymL6R4 (w : Word) : Prop :=
  ∃ c : Fin 64, ∃ v ∈ asymL6R4Chunk c, decWord (unpack55Word v) = w

def B_AsymL6R4 (w : Word) : Prop :=
  ∃ c : Fin 64, ∃ v ∈ asymL6R4Chunk c, invWord (decWord (unpack55Word v)) = w

theorem AsymL6R4_inv_iff (w : Word) : B_AsymL6R4 w ↔ W_AsymL6R4 (invWord w) := by
  constructor
  · rintro ⟨c, v, hmem, rfl⟩; exact ⟨c, v, hmem, (invWord_invWord _).symm⟩
  · rintro ⟨c, v, hmem, heq⟩; exact ⟨c, v, hmem, by rw [← invWord_invWord w, heq]⟩

def checkAsymL6R4Packed (v : Nat) : Bool := checkJointKilled m4_10 asymL6R4EntryNat v

section
set_option maxRecDepth 16384
set_option maxHeartbeats 80000000
private theorem asymL6R4Chunk_0_ok : asymL6R4Chunk_0.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_1_ok : asymL6R4Chunk_1.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_2_ok : asymL6R4Chunk_2.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_3_ok : asymL6R4Chunk_3.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_4_ok : asymL6R4Chunk_4.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_5_ok : asymL6R4Chunk_5.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_6_ok : asymL6R4Chunk_6.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_7_ok : asymL6R4Chunk_7.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_8_ok : asymL6R4Chunk_8.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_9_ok : asymL6R4Chunk_9.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_10_ok : asymL6R4Chunk_10.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_11_ok : asymL6R4Chunk_11.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_12_ok : asymL6R4Chunk_12.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_13_ok : asymL6R4Chunk_13.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_14_ok : asymL6R4Chunk_14.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_15_ok : asymL6R4Chunk_15.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_16_ok : asymL6R4Chunk_16.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_17_ok : asymL6R4Chunk_17.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_18_ok : asymL6R4Chunk_18.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_19_ok : asymL6R4Chunk_19.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_20_ok : asymL6R4Chunk_20.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_21_ok : asymL6R4Chunk_21.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_22_ok : asymL6R4Chunk_22.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_23_ok : asymL6R4Chunk_23.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_24_ok : asymL6R4Chunk_24.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_25_ok : asymL6R4Chunk_25.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_26_ok : asymL6R4Chunk_26.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_27_ok : asymL6R4Chunk_27.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_28_ok : asymL6R4Chunk_28.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_29_ok : asymL6R4Chunk_29.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_30_ok : asymL6R4Chunk_30.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_31_ok : asymL6R4Chunk_31.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_32_ok : asymL6R4Chunk_32.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_33_ok : asymL6R4Chunk_33.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_34_ok : asymL6R4Chunk_34.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_35_ok : asymL6R4Chunk_35.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_36_ok : asymL6R4Chunk_36.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_37_ok : asymL6R4Chunk_37.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_38_ok : asymL6R4Chunk_38.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_39_ok : asymL6R4Chunk_39.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_40_ok : asymL6R4Chunk_40.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_41_ok : asymL6R4Chunk_41.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_42_ok : asymL6R4Chunk_42.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_43_ok : asymL6R4Chunk_43.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_44_ok : asymL6R4Chunk_44.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_45_ok : asymL6R4Chunk_45.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_46_ok : asymL6R4Chunk_46.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_47_ok : asymL6R4Chunk_47.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_48_ok : asymL6R4Chunk_48.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_49_ok : asymL6R4Chunk_49.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_50_ok : asymL6R4Chunk_50.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_51_ok : asymL6R4Chunk_51.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_52_ok : asymL6R4Chunk_52.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_53_ok : asymL6R4Chunk_53.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_54_ok : asymL6R4Chunk_54.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_55_ok : asymL6R4Chunk_55.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_56_ok : asymL6R4Chunk_56.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_57_ok : asymL6R4Chunk_57.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_58_ok : asymL6R4Chunk_58.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_59_ok : asymL6R4Chunk_59.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_60_ok : asymL6R4Chunk_60.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_61_ok : asymL6R4Chunk_61.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_62_ok : asymL6R4Chunk_62.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_63_ok : asymL6R4Chunk_63.all checkAsymL6R4Packed = true := Eq.refl true
private theorem asymL6R4Chunk_all_ok (c : Fin 64) : (asymL6R4Chunk c).all checkAsymL6R4Packed = true := by
  rcases c with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact asymL6R4Chunk_0_ok
  | 1, _ => exact asymL6R4Chunk_1_ok
  | 2, _ => exact asymL6R4Chunk_2_ok
  | 3, _ => exact asymL6R4Chunk_3_ok
  | 4, _ => exact asymL6R4Chunk_4_ok
  | 5, _ => exact asymL6R4Chunk_5_ok
  | 6, _ => exact asymL6R4Chunk_6_ok
  | 7, _ => exact asymL6R4Chunk_7_ok
  | 8, _ => exact asymL6R4Chunk_8_ok
  | 9, _ => exact asymL6R4Chunk_9_ok
  | 10, _ => exact asymL6R4Chunk_10_ok
  | 11, _ => exact asymL6R4Chunk_11_ok
  | 12, _ => exact asymL6R4Chunk_12_ok
  | 13, _ => exact asymL6R4Chunk_13_ok
  | 14, _ => exact asymL6R4Chunk_14_ok
  | 15, _ => exact asymL6R4Chunk_15_ok
  | 16, _ => exact asymL6R4Chunk_16_ok
  | 17, _ => exact asymL6R4Chunk_17_ok
  | 18, _ => exact asymL6R4Chunk_18_ok
  | 19, _ => exact asymL6R4Chunk_19_ok
  | 20, _ => exact asymL6R4Chunk_20_ok
  | 21, _ => exact asymL6R4Chunk_21_ok
  | 22, _ => exact asymL6R4Chunk_22_ok
  | 23, _ => exact asymL6R4Chunk_23_ok
  | 24, _ => exact asymL6R4Chunk_24_ok
  | 25, _ => exact asymL6R4Chunk_25_ok
  | 26, _ => exact asymL6R4Chunk_26_ok
  | 27, _ => exact asymL6R4Chunk_27_ok
  | 28, _ => exact asymL6R4Chunk_28_ok
  | 29, _ => exact asymL6R4Chunk_29_ok
  | 30, _ => exact asymL6R4Chunk_30_ok
  | 31, _ => exact asymL6R4Chunk_31_ok
  | 32, _ => exact asymL6R4Chunk_32_ok
  | 33, _ => exact asymL6R4Chunk_33_ok
  | 34, _ => exact asymL6R4Chunk_34_ok
  | 35, _ => exact asymL6R4Chunk_35_ok
  | 36, _ => exact asymL6R4Chunk_36_ok
  | 37, _ => exact asymL6R4Chunk_37_ok
  | 38, _ => exact asymL6R4Chunk_38_ok
  | 39, _ => exact asymL6R4Chunk_39_ok
  | 40, _ => exact asymL6R4Chunk_40_ok
  | 41, _ => exact asymL6R4Chunk_41_ok
  | 42, _ => exact asymL6R4Chunk_42_ok
  | 43, _ => exact asymL6R4Chunk_43_ok
  | 44, _ => exact asymL6R4Chunk_44_ok
  | 45, _ => exact asymL6R4Chunk_45_ok
  | 46, _ => exact asymL6R4Chunk_46_ok
  | 47, _ => exact asymL6R4Chunk_47_ok
  | 48, _ => exact asymL6R4Chunk_48_ok
  | 49, _ => exact asymL6R4Chunk_49_ok
  | 50, _ => exact asymL6R4Chunk_50_ok
  | 51, _ => exact asymL6R4Chunk_51_ok
  | 52, _ => exact asymL6R4Chunk_52_ok
  | 53, _ => exact asymL6R4Chunk_53_ok
  | 54, _ => exact asymL6R4Chunk_54_ok
  | 55, _ => exact asymL6R4Chunk_55_ok
  | 56, _ => exact asymL6R4Chunk_56_ok
  | 57, _ => exact asymL6R4Chunk_57_ok
  | 58, _ => exact asymL6R4Chunk_58_ok
  | 59, _ => exact asymL6R4Chunk_59_ok
  | 60, _ => exact asymL6R4Chunk_60_ok
  | 61, _ => exact asymL6R4Chunk_61_ok
  | 62, _ => exact asymL6R4Chunk_62_ok
  | 63, _ => exact asymL6R4Chunk_63_ok
  | _ + 64, h => omega

private theorem h7_W_in_AsymL6R4 : ∀ i : Fin 7, W_AsymL6R4 (asymL6R4H7U i ++ asymL6R4H7V i)
  | ⟨0, _⟩ => ⟨⟨6, by decide⟩, asymL6R4Chunk_6[13]'(by decide), List.getElem_mem (l := asymL6R4Chunk_6) (n := 13) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨11, by decide⟩, asymL6R4Chunk_11[12]'(by decide), List.getElem_mem (l := asymL6R4Chunk_11) (n := 12) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨62, by decide⟩, asymL6R4Chunk_62[9]'(by decide), List.getElem_mem (l := asymL6R4Chunk_62) (n := 9) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨42, by decide⟩, asymL6R4Chunk_42[6]'(by decide), List.getElem_mem (l := asymL6R4Chunk_42) (n := 6) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨62, by decide⟩, asymL6R4Chunk_62[2]'(by decide), List.getElem_mem (l := asymL6R4Chunk_62) (n := 2) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨4, by decide⟩, asymL6R4Chunk_4[3]'(by decide), List.getElem_mem (l := asymL6R4Chunk_4) (n := 3) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨37, by decide⟩, asymL6R4Chunk_37[0]'(by decide), List.getElem_mem (l := asymL6R4Chunk_37) (n := 0) (by decide), by rfl⟩
  | ⟨_ + 7, h⟩ => by omega

private theorem h7_B_in_AsymL6R4 : ∀ i j : Fin 7, AsymL6R4H7Edge i j → B_AsymL6R4 (asymL6R4H7U i ++ asymL6R4H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨27, by decide⟩, asymL6R4Chunk_27[14]'(by decide), List.getElem_mem (l := asymL6R4Chunk_27) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨21, by decide⟩, asymL6R4Chunk_21[9]'(by decide), List.getElem_mem (l := asymL6R4Chunk_21) (n := 9) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, asymL6R4Chunk_27[14]'(by decide), List.getElem_mem (l := asymL6R4Chunk_27) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨20, by decide⟩, asymL6R4Chunk_20[3]'(by decide), List.getElem_mem (l := asymL6R4Chunk_20) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨23, by decide⟩, asymL6R4Chunk_23[2]'(by decide), List.getElem_mem (l := asymL6R4Chunk_23) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, asymL6R4Chunk_13[12]'(by decide), List.getElem_mem (l := asymL6R4Chunk_13) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨20, by decide⟩, asymL6R4Chunk_20[4]'(by decide), List.getElem_mem (l := asymL6R4Chunk_20) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, asymL6R4Chunk_13[12]'(by decide), List.getElem_mem (l := asymL6R4Chunk_13) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨42, by decide⟩, asymL6R4Chunk_42[6]'(by decide), List.getElem_mem (l := asymL6R4Chunk_42) (n := 6) (by decide), by rfl⟩
  · exact ⟨⟨42, by decide⟩, asymL6R4Chunk_42[6]'(by decide), List.getElem_mem (l := asymL6R4Chunk_42) (n := 6) (by decide), by rfl⟩
  · exact ⟨⟨5, by decide⟩, asymL6R4Chunk_5[1]'(by decide), List.getElem_mem (l := asymL6R4Chunk_5) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨62, by decide⟩, asymL6R4Chunk_62[2]'(by decide), List.getElem_mem (l := asymL6R4Chunk_62) (n := 2) (by decide), by rfl⟩
end

/-- `[机证]` 19TH ATLAS FAMILY CROWN JEWEL (`Asym_L6R4_n4e1_n4e2(2512)`, `64`c / `79` AST, `1,800` UNFILTERED WORDS):
    HISTORIC FIRST `e2`-CONTAINING SIDE-A ONSET FAMILY: over EVERY `[OrderedFieldK K]`,
    `(W_AsymL6R4, B_AsymL6R4)` is `P_d`-sound and satisfies EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`! -/
theorem theorem_AsymL6R4_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utAsymL6R4N4E1N4E2.isClosed 0 = true ∧
    utAsymL6R4N4E1N4E2.astSize = 79 ∧
    (∀ w, B_AsymL6R4 w ↔ W_AsymL6R4 (invWord w)) ∧
    (∀ w, W_AsymL6R4 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_AsymL6R4 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_AsymL6R4 B_AsymL6R4) ∧
    SignedPromiseCertifies (asymL6R4Rep3 K) W_AsymL6R4 B_AsymL6R4 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_AsymL6R4 B_AsymL6R4) ∧
    NonNegPromiseCertifies (nfaToNonNeg K asymL6R4NFA4) W_AsymL6R4 B_AsymL6R4 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_AsymL6R4 B_AsymL6R4) ∧
    NFAPromiseCertifies asymL6R4NFA4 W_AsymL6R4 B_AsymL6R4 := by
  have hlb := theorem_AsymL6R4H7_universal_lower_bounds K W_AsymL6R4 B_AsymL6R4 asymL6R4H7U asymL6R4H7V h7_W_in_AsymL6R4 h7_B_in_AsymL6R4
  have hnfa : NFAPromiseCertifies asymL6R4NFA4 W_AsymL6R4 B_AsymL6R4 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_10 asymL6R4EntryNat asymL6R4EntryNat_invKill_sound (List.all_eq_true.mp (asymL6R4Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_10 (fun k => (asymL6R4EntryNat k).nfaOp) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_10 asymL6R4EntryNat asymL6R4EntryNat_invKill_sound (List.all_eq_true.mp (asymL6R4Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_10 (fun k => (asymL6R4EntryNat k).nfaOp) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utAsymL6R4N4E1N4E2_isClosed, utAsymL6R4N4E1N4E2_astSize, AsymL6R4_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K asymL6R4NFA4 W_AsymL6R4 B_AsymL6R4 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointKilled_sound m4_10 asymL6R4EntryNat asymL6R4EntryNat_invKill_sound (List.all_eq_true.mp (asymL6R4Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointKilled_sound m4_10 asymL6R4EntryNat asymL6R4EntryNat_invKill_sound (List.all_eq_true.mp (asymL6R4Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_10 asymL6R4EntryNat asymL6R4EntryNat_invKill_sound (List.all_eq_true.mp (asymL6R4Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold asymL6R4Rep3 asymL6R4MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (asymL6R4EntryNat k).matOp.toMat3Op) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointKilled_sound m4_10 asymL6R4EntryNat asymL6R4EntryNat_invKill_sound (List.all_eq_true.mp (asymL6R4Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold asymL6R4Rep3 asymL6R4MatOp
      rw [← decWord_invWordNat hpd.1]
      rw [intMat3Rep_eval_decWord K (fun k => (asymL6R4EntryNat k).matOp.toMat3Op) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)]
      rw [intEqZero_true hc.2.2.1]; rfl

-- ============================================================================
-- SECTION 7: PILLAR 1 — UNIVERSAL `W[867]` `Z26` BOOLEAN-RANK >= 3 OBSTRUCTION
--   ON `Cpl_H7jK1_n4e1(2373)` (`W = 884` `pre_K4`, `W = [867, 624, 330]`, `B = [401, 117, 203]`)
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


/-- Concrete 6-word `Z26` Hankel bottleneck on `Cpl_H7jK1_n4e1(2373)` (`W = 884`, `W[867]`). -/
def cplW884Z26 : Word := [.pos 94, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1]
def cplW884Z26_P0 : Word := []
def cplW884Z26_P1 : Word := [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 94, .neg 101, .pos 1]
def cplW884Z26_P2 : Word := [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .pos 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 72, .pos 1, .pos 56, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 49, .neg 61, .neg 86, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 49, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 52, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 94, .neg 130, .pos 1]
def cplW884Z26_T0 : Word := [.pos 164, .pos 52, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 49, .neg 1, .pos 61, .pos 49, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 87, .pos 72, .pos 56, .neg 36, .neg 44, .neg 50, .neg 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 1, .pos 73, .pos 65, .neg 66, .neg 80, .pos 1, .pos 66, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 95, .neg 129, .neg 1, .pos 4, .neg 2]
def cplW884Z26_T1 : Word := [.pos 76, .pos 52, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 49, .neg 1, .pos 61, .pos 49, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def cplW884Z26_T2 : Word := [.pos 164, .pos 52, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 49, .neg 1, .pos 61, .pos 49, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 87, .pos 72, .pos 56, .neg 36, .neg 44, .neg 50, .neg 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 1, .pos 73, .pos 65, .neg 66, .neg 80, .pos 1, .pos 66, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 7, .neg 8, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 65, .neg 73, .neg 95, .neg 129, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 95, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 8, .neg 7, .pos 1, .pos 54, .pos 50, .pos 44, .pos 36, .neg 66, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 110, .pos 80, .pos 66, .neg 65, .neg 73, .neg 1, .pos 89, .pos 73, .pos 65, .neg 36, .neg 44, .neg 50, .neg 54, .neg 1, .pos 7, .neg 2, .neg 1, .pos 5, .pos 2, .pos 54, .pos 50, .pos 44, .pos 36, .neg 16, .neg 99, .pos 1, .pos 16, .neg 32, .neg 40, .neg 47, .neg 299]
private def cplZ26_w02_nat : List Nat := [188, 146, 130, 71, 87, 99, 107, 1, 16, 13, 2, 2, 2, 2, 72, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 328, 104, 86, 71, 1, 88, 72, 97, 1, 122, 98, 71, 87, 1, 100, 88, 72, 111, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 174, 144, 112, 71, 87, 99, 1, 108, 100, 88, 72, 129, 1, 146, 130, 131, 159, 2, 132, 71, 87, 99, 107, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 189, 257, 1, 16, 3, 1, 10, 4, 2, 190, 146, 130, 71, 87, 99, 107, 1, 16, 13, 2, 108, 100, 88, 72, 131, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 220, 160, 132, 129, 145, 1, 178, 146, 130, 71, 87, 99, 107, 1, 14, 3, 1, 10, 4, 108, 100, 88, 72, 31, 197, 2, 32, 63, 79, 93, 597]
private def cplZ26_w10_nat : List Nat := [4, 7, 2, 2, 2, 2, 98, 71, 87, 2, 72, 85, 103, 2, 86, 71, 1, 1, 1, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 187, 201, 2, 188, 146, 130, 71, 87, 99, 107, 1, 16, 13, 2, 2, 2, 2, 72, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 328, 104, 86, 71, 1, 88, 72, 97, 1, 122, 98, 71, 87, 1, 100, 88, 72, 111, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 174, 144, 112, 71, 87, 99, 1, 108, 100, 88, 72, 129, 1, 146, 130, 131, 159, 2, 132, 71, 87, 99, 107, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 189, 257, 1, 8, 3]
private def cplZ26_w21_nat : List Nat := [4, 7, 2, 2, 2, 2, 130, 71, 87, 99, 107, 2, 100, 88, 72, 111, 143, 2, 112, 71, 87, 99, 2, 88, 72, 97, 121, 171, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 98, 71, 87, 2, 72, 85, 103, 2, 86, 71, 1, 1, 1, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 187, 259, 2, 188, 146, 130, 71, 87, 99, 107, 1, 16, 13, 2, 2, 2, 2, 72, 85, 1, 1, 1, 1, 16, 3, 1, 10, 4, 2, 152, 104, 86, 71, 1, 88, 72, 97, 1, 122, 98, 71, 87, 1, 100, 88, 72, 111, 1, 1, 1, 1, 8, 3]
private def cplZ26_b00_inv_nat : List Nat := [4, 7, 2, 258, 190, 146, 130, 71, 87, 99, 107, 1, 16, 13, 2, 108, 100, 88, 72, 131, 1, 160, 132, 129, 145, 2, 130, 71, 87, 99, 107, 2, 100, 88, 72, 111, 143, 173, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 112, 71, 87, 99, 2, 88, 72, 97, 121, 2, 98, 71, 87, 2, 72, 85, 103, 327, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 71, 1, 1, 1, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 187]
private def cplZ26_b01_inv_nat : List Nat := [4, 7, 2, 2, 2, 2, 112, 71, 87, 99, 2, 88, 72, 97, 121, 2, 98, 71, 87, 2, 72, 85, 103, 151, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 71, 1, 1, 1, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 187]
private def cplZ26_b11_inv_nat : List Nat := [4, 7, 2, 2, 2, 2, 112, 71, 87, 99, 2, 88, 72, 97, 121, 2, 98, 71, 87, 2, 72, 85, 103, 151, 1, 3, 9, 2, 4, 15, 2, 2, 2, 2, 86, 71, 1, 1, 1, 1, 14, 15, 2, 108, 100, 88, 72, 129, 145, 187, 1, 202, 188, 146, 130, 71, 87, 99, 107, 1, 16, 13, 2, 2, 2, 2, 72, 85, 1, 104, 86, 71, 1, 88, 72, 97, 1, 1, 1, 1, 8, 3]
section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private theorem cplZ26_w02_pd : fastCheckPdNatWord cplZ26_w02_nat = true := Eq.refl true
private theorem cplZ26_w10_pd : fastCheckPdNatWord cplZ26_w10_nat = true := Eq.refl true
private theorem cplZ26_w21_pd : fastCheckPdNatWord cplZ26_w21_nat = true := Eq.refl true
private theorem cplZ26_b00_pd : fastCheckPdNatWord cplZ26_b00_inv_nat = true := Eq.refl true
private theorem cplZ26_b01_pd : fastCheckPdNatWord cplZ26_b01_inv_nat = true := Eq.refl true
private theorem cplZ26_b11_pd : fastCheckPdNatWord cplZ26_b11_inv_nat = true := Eq.refl true
private theorem cplZ26_w02_eq : decWord cplZ26_w02_nat = cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T2 := Eq.refl _
private theorem cplZ26_w10_eq : decWord cplZ26_w10_nat = cplW884Z26_P1 ++ cplW884Z26 ++ cplW884Z26_T0 := Eq.refl _
private theorem cplZ26_w21_eq : decWord cplZ26_w21_nat = cplW884Z26_P2 ++ cplW884Z26 ++ cplW884Z26_T1 := Eq.refl _
private theorem cplZ26_b00_eq : invWord (decWord cplZ26_b00_inv_nat) = cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T0 := Eq.refl _
private theorem cplZ26_b01_eq : invWord (decWord cplZ26_b01_inv_nat) = cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T1 := Eq.refl _
private theorem cplZ26_b11_eq : invWord (decWord cplZ26_b11_inv_nat) = cplW884Z26_P1 ++ cplW884Z26 ++ cplW884Z26_T1 := Eq.refl _
end

/-- `[机证]` SPRINT 63E PILLAR 1 CROWN THEOREM (`W[867]` `Z26` BOOLEAN-RANK >= 3 BOTTLENECK):
    1. All 6 words of the `Z26` Hankel block inside `Cpl_H7jK1_n4e1(2373)` (`W = 884`, `pre_K4`,
       `W = [867, 624, 330]`, `B = [401, 117, 203]`) are exact `P_d`-sound (`W ⊂ P_d`, `B ⊂ ¬P_d`);
    2. For ANY promise language `(W, B)` containing this 6-word block, EVERY certifying
       `PromiseSafeNFA k` AND EVERY certifying `NonNegLinearRep K k` over EVERY `[OrderedFieldK K]`
       must embed `HasBoolTri3` and forbid `HasBoolRankLe2` (`boolRank >= 3`) on EVERY ONE of the
       26 letter occurrences (16 distinct letters, newly forcing `{-43, -7, 94}`) inside `cplW884Z26`! -/
theorem theorem_CplH7jK1_W884_Z26_boolRank_ge_3 (K : Type) [OrderedFieldK K] :
    cplW884Z26.length = 26 ∧
    (ValidWord (cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T2) ∧ inPd (cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T2)) ∧
    (ValidWord (cplW884Z26_P1 ++ cplW884Z26 ++ cplW884Z26_T0) ∧ inPd (cplW884Z26_P1 ++ cplW884Z26 ++ cplW884Z26_T0)) ∧
    (ValidWord (cplW884Z26_P2 ++ cplW884Z26 ++ cplW884Z26_T1) ∧ inPd (cplW884Z26_P2 ++ cplW884Z26 ++ cplW884Z26_T1)) ∧
    (ValidWord (cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T0) ∧ ¬ inPd (cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T0)) ∧
    (ValidWord (cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T1) ∧ ¬ inPd (cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T1)) ∧
    (ValidWord (cplW884Z26_P1 ++ cplW884Z26 ++ cplW884Z26_T1) ∧ ¬ inPd (cplW884Z26_P1 ++ cplW884Z26 ++ cplW884Z26_T1)) ∧
    (∀ (W B : Word → Prop),
      W (cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T2) →
      W (cplW884Z26_P1 ++ cplW884Z26 ++ cplW884Z26_T0) →
      W (cplW884Z26_P2 ++ cplW884Z26 ++ cplW884Z26_T1) →
      B (cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T0) →
      B (cplW884Z26_P0 ++ cplW884Z26 ++ cplW884Z26_T1) →
      B (cplW884Z26_P1 ++ cplW884Z26 ++ cplW884Z26_T1) →
      (∀ {k : Nat} (A : PromiseSafeNFA k), NFAPromiseCertifies A W B →
        ∀ L R : Word, ∀ a : SignedLetter, cplW884Z26 = L ++ a :: R →
          HasBoolTri3 (fun u v => A.trans u a v) ∧ ¬ HasBoolRankLe2 (fun u v => A.trans u a v)) ∧
      (∀ {k : Nat} (nn : NonNegLinearRep K k), NonNegPromiseCertifies nn W B →
        ∀ L R : Word, ∀ a : SignedLetter, cplW884Z26 = L ++ a :: R →
          HasBoolTri3 (fun u v => nn.rep.mat a u v ≠ FieldK.zero) ∧ ¬ HasBoolRankLe2 (fun u v => nn.rep.mat a u v ≠ FieldK.zero))) := by
  have hw02 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplZ26_w02_pd); rw [cplZ26_w02_eq] at hw02
  have hw10 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplZ26_w10_pd); rw [cplZ26_w10_eq] at hw10
  have hw21 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplZ26_w21_pd); rw [cplZ26_w21_eq] at hw21
  have hb00 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplZ26_b00_pd); rw [cplZ26_b00_eq] at hb00
  have hb01 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplZ26_b01_pd); rw [cplZ26_b01_eq] at hb01
  have hb11 := pd_of_checkPdNatWord (checkPdNatWord_of_fast cplZ26_b11_pd); rw [cplZ26_b11_eq] at hb11
  refine ⟨rfl, ⟨hw02.2.1, hw02.2.2.1⟩, ⟨hw10.2.1, hw10.2.2.1⟩, ⟨hw21.2.1, hw21.2.2.1⟩,
    ⟨hb00.2.2.2.1, hb00.2.2.2.2⟩, ⟨hb01.2.2.2.1, hb01.2.2.2.2⟩, ⟨hb11.2.2.2.1, hb11.2.2.2.2⟩, ?_⟩
  intro W B hW02 hW10 hW21 hB00 hB01 hB11
  exact ⟨fun A hA => (theorem_hankel_block_cut_rank3 A W B cplW884Z26_P0 cplW884Z26_P1 cplW884Z26_P2 cplW884Z26 cplW884Z26_T0 cplW884Z26_T1 cplW884Z26_T2 hA hW02 hW10 hW21 hB00 hB01 hB11).2,
    fun nn hnn => theorem_hankel_block_nonneg_rank3 K nn W B cplW884Z26_P0 cplW884Z26_P1 cplW884Z26_P2 cplW884Z26 cplW884Z26_T0 cplW884Z26_T1 cplW884Z26_T2 hnn hW02 hW10 hW21 hB00 hB01 hB11⟩

end Track63EAsymL6R4SideA
