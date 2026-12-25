/-!
# Sprint 60E Pillar 2A (13th Atlas Family) & Pillar 3 (Universal `e1`/`e2` Bifurcation Mechanism Theorem)
# `Cpl_H7jK1_ZeroC4e1(1890)` (`38`c / `44` AST, `1,324` Unfiltered Words): Exact Side A `r_K = 3 < 4 = r_+ = r_NFA`
# + Universal Parametric `obs15` 3-Factor Rank-4 Theorem Over EVERY `[FieldK K]` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* Certifies the 13th Global Unfiltered Atlas family `utCplH7jK1ZeroC4E1` (`38` cells / `44` AST,
  `662` pos + `662` neg = `1,324` unfiltered words) as exact Side A `r_K = 3 < 4 = r_+ = r_NFA`
  over EVERY `[OrderedFieldK K]` (with `M[-1]^4 = I_3` proved by `rfl`).
* Machine-proves Pillar 3's **General Parametric `obs15` 3-Factor Rank-4 Theorem**
  (`theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field` & `theorem_general_factor_list_obs_forces_rK_gt_r`)
  over EVERY `[FieldK K]` (char `0` AND finite characteristic), and instantiates it directly on
  both `DblH7_n4e1_n4e2(2669)` (`theorem_dblH7_obs15_instantiation_rK_ge_4_every_field`) and
  `Cpl_H7jK1_n4e2(2042)` (`theorem_cplH7E2_obs15_instantiation_rK_ge_4_every_field`) — complementing
  `theorem_CplH7jK1ZeroC4E2_rK_ge_4_every_field` in `ZeroC38CoupledE2SideBClosure.lean`!
-/

namespace Track60EZeroC38E1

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
-- SECTION 6 (PILLAR 2A): 13TH ATLAS FAMILY `Cpl_H7jK1_ZeroC4e1(1890)` (`38`c / `44` AST, `1,324` WORDS)
--   EXACT Side A `r_K = 3 < 4 = r_+ = r_NFA` OVER EVERY `[OrderedFieldK K]`!
-- ============================================================================

/-- Zero-Church `k = 4, end = 1` body (`utZeroC4E1Body`): ZERO Church numerals! -/
def utZeroC4E1Body : UTerm :=
  .lam (.lam (.lam (.lam
    (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2))))
          (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0)))))
                      (.app (.var 1) (.var 0))))))))

/-- `38`-cell / `44`-AST closed UTLC term `utCplH7jK1ZeroC4E1`: strictly smaller than `Cpl_H7jK1_n4e1` (`40`c / `47` AST)! -/
def utCplH7jK1ZeroC4E1 : UTerm := .app utDrvH7jK1 utZeroC4E1Body

theorem utCplH7jK1ZeroC4E1_isClosed : utCplH7jK1ZeroC4E1.isClosed 0 = true := rfl
theorem utCplH7jK1ZeroC4E1_astSize : utCplH7jK1ZeroC4E1.astSize = 44 := rfl

def ZeroC38E1H7Edge (i j : Fin 7) : Prop :=
  (i = 1 ∧ j = 3) ∨
  (i = 2 ∧ j = 1) ∨
  (i = 2 ∧ j = 4) ∨
  (i = 3 ∧ j = 0) ∨
  (i = 4 ∧ j = 0) ∨
  (i = 5 ∧ j = 1) ∨
  (i = 5 ∧ j = 2) ∨
  (i = 5 ∧ j = 4) ∨
  (i = 6 ∧ j = 0) ∨
  (i = 6 ∧ j = 3) ∨
  (i = 6 ∧ j = 4)

theorem zc38E1H7_not_3_colorable (c : Fin 7 → Fin 3)
    (hc : ∀ i j, ZeroC38E1H7Edge i j → c i ≠ c j) : False := by
  have n13 : (c 1).val ≠ (c 3).val := fun h => hc 1 3 (Or.inl ⟨rfl, rfl⟩) (Fin.ext h)
  have n21 : (c 2).val ≠ (c 1).val := fun h => hc 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Fin.ext h)
  have n24 : (c 2).val ≠ (c 4).val := fun h => hc 2 4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Fin.ext h)
  have n30 : (c 3).val ≠ (c 0).val := fun h => hc 3 0 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
  have n40 : (c 4).val ≠ (c 0).val := fun h => hc 4 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (Fin.ext h)
  have n51 : (c 5).val ≠ (c 1).val := fun h => hc 5 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (Fin.ext h)
  have n52 : (c 5).val ≠ (c 2).val := fun h => hc 5 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) (Fin.ext h)
  have n54 : (c 5).val ≠ (c 4).val := fun h => hc 5 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) (Fin.ext h)
  have n60 : (c 6).val ≠ (c 0).val := fun h => hc 6 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) (Fin.ext h)
  have n63 : (c 6).val ≠ (c 3).val := fun h => hc 6 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))) (Fin.ext h)
  have n64 : (c 6).val ≠ (c 4).val := fun h => hc 6 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩))))))))))) (Fin.ext h)
  have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt; have b3 := (c 3).isLt
  have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
  omega

theorem theorem_ZeroC38E1H7_universal_lower_bounds (K : Type) [OrderedFieldK K]
    (W B : Word → Prop) (u v : Fin 7 → Word)
    (hdiag : ∀ i : Fin 7, W (u i ++ v i))
    (hedge : ∀ i j : Fin 7, ZeroC38E1H7Edge i j → B (u i ++ v j)) :
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  let idx3 : Fin 3 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  have hrk : ∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
    exact (theorem_triangular_Km_rank_ge_m K 3 W B (fun i => u (idx3 i)) (fun i => v (idx3 i))
      (fun i => hdiag (idx3 i))
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
        dsimp only at hij
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge 5 2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
        · exact hedge 5 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        · exact hedge 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)))).1
  have hnn : ∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B := by
    intro r hr nn hcert
    rcases theorem_nonneg_promise_ge_chromatic K nn W B u v ZeroC38E1H7Edge hcert hdiag hedge with ⟨c, hc⟩
    exact zc38E1H7_not_3_colorable (fun i => ⟨(c i).val, by have := (c i).isLt; omega⟩)
      (fun i j hij heq => hc i j hij (Fin.ext (by simpa using congrArg Fin.val heq)))
  exact ⟨hrk, hnn, fun r hr A hA => hnn r hr (nfaToNonNeg K A) (theorem_nfa_compiles_to_nonneg K A W B hA)⟩

def zc38E1H7U : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 35, .neg 43, .neg 49, .neg 53, .pos 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 71, .pos 1, .pos 56, .neg 35, .neg 43, .neg 49, .pos 1, .pos 43, .pos 35, .neg 48, .neg 62, .neg 85, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 51, .pos 1, .pos 42, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 53, .pos 49, .pos 43, .pos 35, .neg 64, .neg 72, .neg 93, .neg 129, .neg 1]
  | ⟨1, _⟩ => [.pos 167, .pos 46, .pos 39, .pos 31, .neg 15, .neg 1, .pos 110, .pos 15, .neg 35, .neg 43, .neg 49, .neg 53, .neg 6, .pos 1, .pos 53, .pos 49, .pos 43, .pos 35, .neg 64, .neg 72, .neg 88, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 64, .neg 35, .neg 43, .neg 49, .neg 53, .pos 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 71, .pos 1, .pos 56, .neg 35, .neg 43, .neg 49, .pos 1, .pos 43, .pos 35, .neg 48, .neg 62, .neg 122, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 51, .pos 1, .pos 42, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 53, .pos 49, .pos 43, .pos 35, .neg 64, .neg 72, .neg 93, .neg 181, .neg 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 35, .neg 43, .neg 49, .pos 1, .pos 43, .pos 35, .neg 48, .neg 62, .pos 1, .pos 48, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 51, .neg 77, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨3, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 51, .pos 1, .pos 42, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 53, .pos 49, .pos 43, .pos 35, .neg 64, .neg 72, .neg 93, .neg 100, .neg 1]
  | ⟨4, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 48, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 51, .pos 1, .pos 42, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 53, .pos 49, .pos 43, .pos 35, .neg 64, .neg 72, .neg 93, .neg 100, .neg 1]
  | ⟨5, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 42, .neg 35, .neg 1, .neg 1, .neg 1, .neg 1]
  | ⟨6, _⟩ => []
  | ⟨_ + 7, h⟩ => by omega
def zc38E1H7V : Fin 7 → Word
  | ⟨0, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 93, .pos 72, .pos 64, .neg 35, .neg 43, .neg 49, .neg 53, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 77, .pos 51, .pos 42, .neg 35, .neg 1, .pos 43, .pos 35, .neg 48, .neg 1, .pos 62, .pos 48, .neg 35, .neg 43, .neg 1, .pos 49, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 49, .pos 43, .pos 35, .neg 61, .neg 1, .pos 69, .pos 61, .neg 35, .neg 43, .neg 49, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .pos 51, .pos 42, .neg 35, .neg 1, .pos 43, .pos 35, .neg 48, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨3, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 93, .pos 72, .pos 64, .neg 35, .neg 43, .neg 49, .neg 53, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨4, _⟩ => [.pos 4, .neg 2]
  | ⟨5, _⟩ => [.pos 7, .neg 2, .pos 1, .pos 1, .pos 49, .pos 43, .pos 35, .neg 61, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨6, _⟩ => [.pos 2, .neg 4]
  | ⟨_ + 7, h⟩ => by omega

private def zc38E1PairOpNat_d8 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id)
private def zc38E1PairOpNat_d64 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8
private def zc38E1PairOpNat_lo_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) ((.mat 1 1 (-1) 0 0 (-1) 0 1 0), .id) ((.mat 2 1 (-1) 1 (-1) (-1) 0 1 0), .id) (.id, .id) ((.mat 1 0 0 (-1) 1 1 0 0 1), .id) (.zero, .zero) ((.mat 1 0 (-1) 0 1 0 0 0 1), .full) ((.mat 1 (-1) (-2) 2 (-1) (-2) (-1) 0 1), (.mat m4_8 m4_1 m4_4 m4_5))
private def zc38E1PairOpNat_lo_8_0_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 (-1) 1 1 1 0 1), (.mat m4_0 m4_0 m4_7 m4_4)) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 1 0 0 1), .id) ((.mat 0 1 1 0 0 (-1) (-1) 3 4), .id) ((.mat 1 0 (-2) 1 (-1) (-1) 0 0 (-1)), .id) ((.mat (-1) 3 3 0 1 0 (-3) 8 8), .id) (.id, .full)
private def zc38E1PairOpNat_lo_8_0_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_0_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 1 0 1 0 0 0 1), .id) ((.mat 1 0 0 0 1 0 (-1) 0 1), .id) (.id, .full)
private def zc38E1PairOpNat_lo_8_0_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_0_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_0_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_0_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 1 0 0 0 1 0 1 0 1), .id) (.id, .full)
private def zc38E1PairOpNat_lo_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_lo_8_0_0 zc38E1PairOpNat_lo_8_0_1 zc38E1PairOpNat_lo_8_0_2 zc38E1PairOpNat_lo_8_0_3 zc38E1PairOpNat_lo_8_0_4 zc38E1PairOpNat_lo_8_0_5 zc38E1PairOpNat_lo_8_0_6 zc38E1PairOpNat_lo_8_0_7
private def zc38E1PairOpNat_lo_8_1_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 1 0 0 1), .id) ((.mat 1 0 0 0 1 0 1 0 1), .id) (.id, .full)
private def zc38E1PairOpNat_lo_8_1_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 (-1) 1 0 0 0 1), .id) ((.mat 1 0 (-2) 1 (-5) 5 1 (-2) (-2)), (.mat m4_3 m4_8 m4_0 m4_0)) ((.mat 1 0 0 0 1 0 1 0 1), .id) ((.mat 1 0 (-1) 0 1 0 0 0 1), .id) (.id, .full)
private def zc38E1PairOpNat_lo_8_1_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 0 0 (-1) 1), (.mat m4_1 m4_8 m4_0 m4_14)) ((.mat 3 (-1) 2 0 (-5) 0 2 0 (-4)), (.mat m4_5 m4_2 m4_1 m4_1)) ((.mat 1 0 0 0 1 0 0 1 1), .id) ((.mat 1 (-1) 0 0 1 0 0 0 1), .id) (.id, .full)
private def zc38E1PairOpNat_lo_8_1_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 0 0 0 1 0 (-1) 0 1), .id) ((.mat 1 0 0 0 1 0 0 1 1), .id) (.id, (.mat m4_5 m4_2 m4_5 m4_12)) ((.mat 2 0 1 0 (-1) 1 (-1) (-1) 0), (.mat m4_0 m4_10 m4_1 m4_3)) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 1 0 0 1), .id)
private def zc38E1PairOpNat_lo_8_1_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 1 0 0 1 1 0 0 0 1), .id) ((.mat 1 0 0 0 1 0 (-1) 0 1), .id) ((.mat 1 0 0 (-1) 0 1 1 0 0), .id) ((.mat 1 0 0 0 1 (-1) 0 0 1), (.mat m4_0 m4_8 m4_11 m4_2)) ((.mat (-5) 4 0 (-6) 0 7 0 0 (-5)), (.mat m4_6 m4_4 m4_8 m4_4)) ((.mat 10 2 (-5) 3 0 (-2) 1 1 0), (.mat m4_8 m4_5 m4_0 m4_6)) (.id, .full)
private def zc38E1PairOpNat_lo_8_1_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 0 0 1 1 0 0 0 1), .id) ((.mat 1 0 0 (-1) 1 0 0 0 1), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 0 0 1 1), .id)
private def zc38E1PairOpNat_lo_8_1_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 (-1) 0 0 1 0 0 0 1), .id) (.id, .full) (.zero, .zero) (.id, .full) ((.mat 1 0 0 0 1 0 0 (-1) 1), .id) ((.mat 1 0 0 0 1 (-1) 0 0 1), .full) (.zero, .zero) ((.mat 1 0 1 0 1 0 0 0 1), .full)
private def zc38E1PairOpNat_lo_8_1_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 27 (-2) 397 (-29) (-1) 397 30 1 (-397)), (.mat m4_5 m4_11 m4_4 m4_4)) ((.mat (-3) (-1) 0 0 5 (-5) 2 (-3) (-2)), (.mat m4_0 m4_12 m4_2 m4_0)) ((.mat 6 (-14) 18 (-12) (-10) (-21) 10 1 12), .id) ((.mat 1 0 0 0 1 1 0 0 1), .id) ((.mat 1 0 1 0 1 0 0 0 1), .full) (.zero, .zero) ((.mat 1 0 0 0 1 0 0 (-1) 1), .id)
private def zc38E1PairOpNat_lo_64_1 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_lo_8_1_0 zc38E1PairOpNat_lo_8_1_1 zc38E1PairOpNat_lo_8_1_2 zc38E1PairOpNat_lo_8_1_3 zc38E1PairOpNat_lo_8_1_4 zc38E1PairOpNat_lo_8_1_5 zc38E1PairOpNat_lo_8_1_6 zc38E1PairOpNat_lo_8_1_7
private def zc38E1PairOpNat_lo_8_2_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 1 (-1) 0 0 1), .id) ((.mat 1 0 0 (-1) 1 0 0 0 1), .id) ((.mat 0 (-1) 1 1 0 0 (-1) (-2) 1), (.mat m4_1 m4_8 m4_5 m4_2)) (.id, .full) ((.mat 2 0 (-1) (-1) 1 (-3) (-7) (-7) 7), .id) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_2_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-974) 836 (-1614) (-529) 0 0 4232 0 (-3174)), .id) ((.mat 1 0 0 1 1 0 0 0 1), .id) (.id, .full) (.zero, .zero) ((.mat 4 (-7) (-7) (-2) 0 0 0 (-7) 0), .id) ((.mat 1 1 0 0 1 0 0 0 1), .id) ((.mat 1 (-1) 0 0 1 0 0 0 1), .id)
private def zc38E1PairOpNat_lo_8_2_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 0 0 1 0 (-1) 0 1), .id) (.id, .full) ((.mat 0 0 0 1 (-2) (-2) 0 (-1) 0), .id) (.id, .full) (.id, (.mat m4_1 m4_6 m4_4 m4_0)) (.id, .full) (.zero, .zero) ((.mat (-167) (-2921) 1380 0 0 (-2049) (-6147) (-6147) (-1366)), .id)
private def zc38E1PairOpNat_lo_8_2_3 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 0 0 0 1 0 0 0 0 0), .id) ((.mat 30822627256131 (-233120427916207) (-33748714982418) (-7252382883794) 54851865392047 0 (-43514297302771) 329111192352289 1), (.mat m4_3 m4_2 m4_2 m4_2)) ((.mat 0 0 0 1 0 0 0 0 0), .id) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 0 1 0 1), .id) ((.mat 1 0 (-1) 0 1 0 0 0 1), .id) ((.mat 1 0 (-1) 0 1 0 0 0 1), .full)
private def zc38E1PairOpNat_lo_8_2_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 1 0 0 0 1 0 1 0 1), (.mat m4_8 m4_11 m4_14 m4_1)) ((.mat (-1) (-1) 4 (-5) 5 0 4 2 0), (.mat m4_2 m4_0 m4_4 m4_0)) (.id, .full) (.id, (.mat m4_3 m4_4 m4_0 m4_8)) ((.mat (-129) 91 (-182) 1831 0 0 0 0 0), .id) (.id, .id) ((.mat 5 0 22 0 0 0 0 0 0), (.mat m4_1 m4_6 m4_4 m4_8))
private def zc38E1PairOpNat_lo_8_2_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) ((.mat 2 (-1) 0 1 0 0 (-1) 2 3), (.mat m4_1 m4_2 m4_4 m4_9)) ((.mat 0 0 0 798524626314756 2395573878944268 798524626314757 0 (-4719503757932494) 4719503757932494), (.mat m4_1 m4_14 m4_0 m4_0)) ((.mat 1 0 0 0 1 1 0 0 1), (.mat m4_2 m4_7 m4_10 m4_1)) ((.mat 1 1 (-2) 1 0 (-1) 0 1 0), .id) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 (-1) 0 0 1), .id)
private def zc38E1PairOpNat_lo_8_2_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) ((.mat 1 0 1 0 1 0 0 0 1), .full) (.zero, .zero) ((.mat (-59) 19 (-95) 0 0 0 0 0 0), .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_2_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-4) (-1) 1 (-2) 0 1 1 0 (-1)), (.mat m4_11 m4_15 m4_0 m4_1)) ((.mat 23 18 (-34) 3 (-2) 1 12 2 (-6)), .id) ((.mat 1 0 0 0 1 0 0 1 1), .id) ((.mat 1 2 (-2) 354 355 527 (-1475) 0 0), (.mat m4_2 m4_2 m4_4 m4_1)) ((.mat 3 2 (-3) (-2) (-3) 0 (-3) 2 3), (.mat m4_0 m4_0 m4_8 m4_8)) (.id, (.mat m4_1 m4_1 m4_8 m4_4)) (.id, .full)
private def zc38E1PairOpNat_lo_64_2 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_lo_8_2_0 zc38E1PairOpNat_lo_8_2_1 zc38E1PairOpNat_lo_8_2_2 zc38E1PairOpNat_lo_8_2_3 zc38E1PairOpNat_lo_8_2_4 zc38E1PairOpNat_lo_8_2_5 zc38E1PairOpNat_lo_8_2_6 zc38E1PairOpNat_lo_8_2_7
private def zc38E1PairOpNat_lo_8_3_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) ((.mat (-1) 0 1 0 0 0 0 0 0), (.mat m4_6 m4_1 m4_13 m4_2))
private def zc38E1PairOpNat_lo_8_3_1 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 0 0 0 0 0 0 1 0 0), (.mat m4_0 m4_0 m4_8 m4_3)) ((.mat (-526) 0 1983 1054 0 (-1983) (-438) 0 0), (.mat m4_8 m4_8 m4_4 m4_14)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_7 m4_4 m4_0)) ((.mat (-1) 1 2 0 0 0 0 0 0), .id) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_2 m4_15 m4_14 m4_1)) ((.mat 0 0 1 0 0 (-1) 1 0 0), (.mat m4_0 m4_0 m4_8 m4_8)) (.id, (.mat m4_6 m4_0 m4_8 m4_1)) ((.mat (-6) 9 (-11) 9 0 0 0 0 0), (.mat m4_4 m4_0 m4_5 m4_0))
private def zc38E1PairOpNat_lo_8_3_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat (-15) 4 245 (-80) (-5) 0 70 15 0), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_3_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) ((.mat 1 (-1) 0 0 1 0 0 0 1), .id) (.id, .id) (.id, .id) (.id, .full)
private def zc38E1PairOpNat_lo_8_3_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-1054) (-1) 0 2107 2 (-5949) (-876) 6 0), (.mat m4_8 m4_8 m4_4 m4_14)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_7 m4_0 m4_0)) ((.mat 1 0 0 0 1 0 0 (-1) 1), (.mat m4_1 m4_14 m4_1 m4_8)) ((.mat 591 925 1776 (-591) (-925) (-1776) 0 0 0), .id) ((.mat (-1) 0 5 0 (-1) 0 2 (-1) 0), (.mat m4_1 m4_6 m4_4 m4_8)) (.id, (.mat m4_0 m4_4 m4_8 m4_1)) ((.mat (-1) 1 2 0 0 0 0 0 0), (.mat m4_1 m4_6 m4_4 m4_8))
private def zc38E1PairOpNat_lo_8_3_5 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_7 m4_3 m4_2)) ((.mat 1 0 0 (-1) 1 0 0 0 1), .id) ((.mat 1 0 (-1) 0 1 0 0 0 1), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_3_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 0 (-1) 0 1), .id) (.id, .id) ((.mat (-1) 0 1 0 0 0 0 0 0), (.mat m4_0 m4_1 m4_4 m4_8)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_8 m4_8 m4_0)) (.id, .full)
private def zc38E1PairOpNat_lo_8_3_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat 7814 (-24259) (-48518) 7816 24259 (-48518) (-7817) (-24259) (-48518)), (.mat m4_5 m4_2 m4_7 m4_10)) ((.mat 0 (-1) 0 1 (-1) 0 1 1 1), .id) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 0 0 (-1) 1), .id)
private def zc38E1PairOpNat_lo_64_3 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_lo_8_3_0 zc38E1PairOpNat_lo_8_3_1 zc38E1PairOpNat_lo_8_3_2 zc38E1PairOpNat_lo_8_3_3 zc38E1PairOpNat_lo_8_3_4 zc38E1PairOpNat_lo_8_3_5 zc38E1PairOpNat_lo_8_3_6 zc38E1PairOpNat_lo_8_3_7
private def zc38E1PairOpNat_lo_8_4_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 0 1 0 1 0 0 0 1), .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (-11) 24 (-125) 12 (-1) 125 19 25 125), .id) (.id, (.mat m4_0 m4_2 m4_2 m4_8)) (.id, .full)
private def zc38E1PairOpNat_lo_8_4_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat 781424095078223 (-781424046765443) (-2047218350909554) (-185000340797718) 185000356817119 0 (-1085845044388724) 1085845076427526 0), (.mat m4_5 m4_2 m4_0 m4_13)) ((.mat (-30991) 82180 55960 (-1) (-1) (-1) 3455 (-23460) 5865), .id) ((.mat (-1) 0 3 0 0 0 0 0 0), (.mat m4_4 m4_2 m4_0 m4_8)) ((.mat 0 0 0 (-22) 0 0 17 0 0), .id) (.id, .full) (.zero, .zero) ((.mat (-1) 0 1 0 0 0 0 0 0), .id)
private def zc38E1PairOpNat_lo_8_4_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_2 m4_12 m4_0)) ((.mat (-1) 0 1 0 0 0 0 0 0), (.mat m4_8 m4_0 m4_1 m4_8)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_8 m4_8 m4_0)) (.id, .id) (.id, (.mat m4_5 m4_2 m4_4 m4_8)) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_4_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_4_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-3) 11 2 0 0 0 0 0 0), (.mat m4_1 m4_1 m4_5 m4_1)) ((.mat 0 0 0 0 0 0 1 0 0), (.mat m4_0 m4_0 m4_12 m4_7)) (.id, (.mat m4_5 m4_7 m4_4 m4_8)) ((.mat 0 0 0 1 0 0 1 0 0), .id) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_4_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-1) 0 1 0 0 0 0 0 0), .id) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_2 m4_6 m4_0)) (.id, (.mat m4_1 m4_4 m4_4 m4_10)) ((.mat (-4098) 0 895 0 0 0 0 0 0), .id) ((.mat (-1) 0 1 0 0 0 0 0 0), (.mat m4_1 m4_0 m4_4 m4_8)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_8 m4_8 m4_0)) (.id, (.mat m4_9 m4_7 m4_4 m4_12))
private def zc38E1PairOpNat_lo_8_4_6 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_1 m4_0 m4_0)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_4_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) ((.mat (-781839570022301) 0 2231404625435607 185127689457852 0 0 1085975581667155 0 0), (.mat m4_0 m4_2 m4_4 m4_0)) ((.mat 0 0 0 1 0 0 0 0 0), .id) ((.mat 457285546 202414356 (-427350570) 2245723183 2245723183 (-2245723183) (-118195957) 0 118195957), .id)
private def zc38E1PairOpNat_lo_64_4 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_lo_8_4_0 zc38E1PairOpNat_lo_8_4_1 zc38E1PairOpNat_lo_8_4_2 zc38E1PairOpNat_lo_8_4_3 zc38E1PairOpNat_lo_8_4_4 zc38E1PairOpNat_lo_8_4_5 zc38E1PairOpNat_lo_8_4_6 zc38E1PairOpNat_lo_8_4_7
private def zc38E1PairOpNat_lo_8_5_0 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 717 (-1900) (-1296) 1 (-1) (-1) 1 1 (-1)), .id) (.id, .full) (.zero, .zero) ((.mat 1 0 0 0 1 1 0 0 1), (.mat m4_2 m4_2 m4_0 m4_12)) ((.mat 0 0 0 (-1422926) (-2068903) 0 1422926 0 2068903), .id) ((.mat 1 0 0 0 1 1 0 0 1), (.mat m4_5 m4_14 m4_4 m4_11)) ((.mat (-81437) (-63207) (-6279) (-17021) (-13305) 13305 17021 13305 13305), .id) (.id, .full)
private def zc38E1PairOpNat_lo_8_5_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, (.mat m4_1 m4_2 m4_0 m4_8)) (.id, (.mat m4_9 m4_2 m4_4 m4_8)) ((.mat (-1) 0 1 0 0 0 0 0 0), .id)
private def zc38E1PairOpNat_lo_8_5_2 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_4 m4_12 m4_0)) (.zero, .zero) (.id, .full) (.id, (.mat m4_1 m4_6 m4_4 m4_8)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_1 m4_14 m4_4 m4_0)) (.id, (.mat m4_5 m4_2 m4_4 m4_8)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_14 m4_0 m4_0)) (.id, .full)
private def zc38E1PairOpNat_lo_8_5_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, (.mat m4_2 m4_0 m4_8 m4_0)) ((.mat 1 (-1) 0 0 1 0 0 0 1), .id) (.id, (.mat m4_8 m4_0 m4_2 m4_1))
private def zc38E1PairOpNat_lo_8_5_4 : T8 (Mat3Op × Nfa4Op) := T8.mk ((.mat 1 (-1) 0 0 1 0 0 0 1), (.mat m4_2 m4_2 m4_4 m4_8)) (.id, .full) ((.mat 0 0 0 0 0 0 1 0 0), (.mat m4_1 m4_0 m4_6 m4_8)) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_5_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-1) 1 2 0 0 0 0 0 0), (.mat m4_5 m4_4 m4_4 m4_0)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_0 m4_2 m4_4 m4_0)) (.zero, .zero) (.id, .full) ((.mat (-1) 0 1 0 0 0 0 0 0), .id) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_1 m4_2 m4_6 m4_8)) (.id, .full)
private def zc38E1PairOpNat_lo_8_5_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_5_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) ((.mat (-1) 1 2 0 0 0 0 0 0), (.mat m4_5 m4_2 m4_4 m4_14)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_11 m4_6 m4_4 m4_0)) (.id, (.mat m4_0 m4_2 m4_4 m4_8)) ((.mat 0 0 0 1 0 0 0 0 0), (.mat m4_1 m4_2 m4_4 m4_0)) ((.mat 0 1 2 0 0 0 0 0 0), (.mat m4_1 m4_0 m4_0 m4_4)) ((.mat 0 1 0 1 0 0 (-1) (-1) (-1)), (.mat m4_0 m4_0 m4_8 m4_7)) (.id, .full)
private def zc38E1PairOpNat_lo_64_5 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_lo_8_5_0 zc38E1PairOpNat_lo_8_5_1 zc38E1PairOpNat_lo_8_5_2 zc38E1PairOpNat_lo_8_5_3 zc38E1PairOpNat_lo_8_5_4 zc38E1PairOpNat_lo_8_5_5 zc38E1PairOpNat_lo_8_5_6 zc38E1PairOpNat_lo_8_5_7
private def zc38E1PairOpNat_lo_8_6_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_6_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_6_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_6_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_6_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_6_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_6_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_6_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_64_6 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_lo_8_6_0 zc38E1PairOpNat_lo_8_6_1 zc38E1PairOpNat_lo_8_6_2 zc38E1PairOpNat_lo_8_6_3 zc38E1PairOpNat_lo_8_6_4 zc38E1PairOpNat_lo_8_6_5 zc38E1PairOpNat_lo_8_6_6 zc38E1PairOpNat_lo_8_6_7
private def zc38E1PairOpNat_lo_8_7_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_7_1 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_7_2 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_7_3 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id)
private def zc38E1PairOpNat_lo_8_7_4 : T8 (Mat3Op × Nfa4Op) := T8.mk (.id, .id) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_7_5 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_7_6 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full) (.zero, .zero) (.id, .full)
private def zc38E1PairOpNat_lo_8_7_7 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .full) (.zero, .zero) (.id, .id) (.id, .id) (.id, .full)
private def zc38E1PairOpNat_lo_64_7 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_lo_8_7_0 zc38E1PairOpNat_lo_8_7_1 zc38E1PairOpNat_lo_8_7_2 zc38E1PairOpNat_lo_8_7_3 zc38E1PairOpNat_lo_8_7_4 zc38E1PairOpNat_lo_8_7_5 zc38E1PairOpNat_lo_8_7_6 zc38E1PairOpNat_lo_8_7_7
private def zc38E1PairOpNat_lo_512 : T512 (Mat3Op × Nfa4Op) := T512.mk zc38E1PairOpNat_lo_64_0 zc38E1PairOpNat_lo_64_1 zc38E1PairOpNat_lo_64_2 zc38E1PairOpNat_lo_64_3 zc38E1PairOpNat_lo_64_4 zc38E1PairOpNat_lo_64_5 zc38E1PairOpNat_lo_64_6 zc38E1PairOpNat_lo_64_7
private def zc38E1PairOpNat_hi_8_0_0 : T8 (Mat3Op × Nfa4Op) := T8.mk (.zero, .zero) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id) (.id, .id)
private def zc38E1PairOpNat_hi_64_0 : T64 (Mat3Op × Nfa4Op) := T64.mk zc38E1PairOpNat_hi_8_0_0 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8 zc38E1PairOpNat_d8
private def zc38E1PairOpNat_hi_512 : T512 (Mat3Op × Nfa4Op) := T512.mk zc38E1PairOpNat_hi_64_0 zc38E1PairOpNat_d64 zc38E1PairOpNat_d64 zc38E1PairOpNat_d64 zc38E1PairOpNat_d64 zc38E1PairOpNat_d64 zc38E1PairOpNat_d64 zc38E1PairOpNat_d64
private def zc38E1PairOpNat_tbl : T1024 (Mat3Op × Nfa4Op) := T1024.mk zc38E1PairOpNat_lo_512 zc38E1PairOpNat_hi_512
def zc38E1PairOpNat (k : Nat) : Mat3Op × Nfa4Op := getT1024 zc38E1PairOpNat_tbl (.id, .id) k

def zc38E1MatOp (l : SignedLetter) : Mat3Op := (zc38E1PairOpNat (encLetter l)).1
def zc38E1Rep3 (K : Type) [OrderedFieldK K] : LinearRep K 3 := intMat3Rep K zc38E1MatOp
def zc38E1NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_14 (fun l => (zc38E1PairOpNat (encLetter l)).2)

private def mulMat3Int (a b : Mat3Op) : Mat3Op :=
  match a, b with
  | .mat a0 a1 a2 a3 a4 a5 a6 a7 a8, .mat b0 b1 b2 b3 b4 b5 b6 b7 b8 =>
    .mat (a0*b0 + a1*b3 + a2*b6) (a0*b1 + a1*b4 + a2*b7) (a0*b2 + a1*b5 + a2*b8)
         (a3*b0 + a4*b3 + a5*b6) (a3*b1 + a4*b4 + a5*b7) (a3*b2 + a4*b5 + a5*b8)
         (a6*b0 + a7*b3 + a8*b6) (a6*b1 + a7*b4 + a8*b7) (a6*b2 + a7*b5 + a8*b8)
  | _, _ => .zero

/-- `[机证]` Exact order-4 `SL_3(Z)` relation `M[-1]^4 = I_3` (pure definitional equality `rfl`). -/
theorem theorem_ZeroC38E1_Mneg1_order4 :
    let m := zc38E1MatOp (.neg 1)
    let m2 := mulMat3Int m m
    mulMat3Int m2 m2 = .mat 1 0 0 0 1 0 0 0 1 := rfl

def zc38E1Chunk_0 : List Nat := [
  2100738,
  3653374822590312074975752,
  8875412321819486722199075229194,
  9758619049146911407961923919643894257550862,
  10050063900555777440396701041231568693805774370397233649704201555213013802367573483500222735018397168434001140223190864763359986653705441727814893889566495479822656840695704600172260319335337618919244432964,
  12370519295112431656597000580368425066590192026936186353667492216234318360,
  141523633857436832876229449968867975638027469354859244894029332,
  13679438127151196274696721380872689138347301144232738746222493287289774550522939929894120793545856695117295169347691207370409917116300913624089712857946872005264491181605154884535302729785877311694849854756759471165080268173600313553465074404945,
  598437407126254831223977951775977220137861101588370117696003412317332058683542582249857874909143117948047581658906878560281616988389361746176306734193921679449420462167918267642057496074825611876929,
  18079534204440345899614832123980451718525557450622111606325485771677381439301586686159431241604967374960216028876625675816,
  816866494193667664794215331791903915691385870830933679567879206387253746669794110417318023283765000936622140359459262488014255290154842657508719925704497078198587428551312943139047445207861317641367449669232222179295064405117893130540918826475077547603,
  1224700040614346320672856789850916175090168892623739326071429041959124572311523172655616694614522319036069180605843663735619375176468247048715980231857710247171798625220648144756790224545170833238700838726002713407645320872729839796891290177755035090997844,
  16149830029036980338781588369055575829019572427583694630947654818848166622984816229782149233425184394403617160683071651733492939925784951522839163376317246781925264113261286807607057669402059823145583360133538732988391710078459388502723921257036058761460579573963352,
  55432657697420059690116258897493955293698716394979254636282031257493551129176058260428394047222677968897249036234685172246870179908522469035216402949978804879638217581167216343040129852093768626749395081870464408069368034288136869658004947016322333189975895921313921873285969139091213206904624169239531874301395343356114312382936234681395545150738214795728231612727317201534247578410673560042182904525659205044018058626700,
  55432657697420059666117201206056922939462673361511001661682616028316801848515183038536608633706158782361210707650786068867781696119830126252995364655382790931482124400472522820992449820439859079730071674204079434658381508378238757189671975102088807947572469055626125277604405196686834302322268920883825676471838656116253686763214165642856435858539337724462194788149366469690176128221958437936255119505890452998288501114508,
  32126742950034518342469229003034445262897296290342499314967526380762973684856754591507689779096944645210636686271083082862314710434105353805345151055939463566123529969220168410157740555251148877934543204887260748757264401786555784100882785799965624907267923248402851049964044317557206285685766310942632128006184803649088967028805348449235587143617347189,
  60948851696840145879127566971664957731682398694507564711710665887384936683445080322483554326379591650408235532027911783490355486979286144070262353739689976440791149914356928028120477416973790105478420314135695166989607096280100155503778248322548036468081453499073135573044751644092853307638314512886469215089402315891571342262731478779114468276716732628742924402341648228953688534057254668171419171765197923196142903272984746391504528,
  2566552687658022974423611021570566244289578971321789235908982931957164197942859800715158578056477502282619517289880187871558279624150963131680681407776235393135735312455123810290904760585982700638227095505448826715979199635524414329849536084983151788848637989923349736247861599631783594114019822859811389379126876118145091113756301439701730681551022955125,
  12149781738158790236175147832693590949271959351518866538147727948332436364876098310581294886195617676484420758548004384716852131028539687036200494772169947984584846380622876995382367993992825585017204559690585050846840970184492620,
  1443278167581890839375392108973949624728645544287455969781558548366663322941001609399396879913576480258430943881491535827569355944898570345866907627196007532111413212174161328345440632963397336490662973732781633645835744201972776317193733971419670960258304285409239781503367252646408281598847557334618041179023899469329466987,
  124155003622738565113488870573469688749527015329013952665331593887288454704276678655930468696585400668672049601034208059477467598493041647571803571325420039616141320560409461891034289886796337113512216834751978619803148883736965831459557045206236336086305396149422668840215654416433689806796861589318315810525810138350207975171500494994349625951237643340628619257994134723921932707011641226325701831326996108450099956257147920445566009713099437775758527525944215957933374273368113298961974835996606866180105426033582003979950,
]
def zc38E1Chunk_1 : List Nat := [
  3632090698161368428709384,
  3402470445854213,
  3711681004048472057790261453212166662974732575434931108337399212394782964844058,
  7928102506121443306856614975515650699022173925938464388414181509182064957254167810441077332939570488486538126438947169088491264707613863032958985815307239065357742656026838586,
  4279276847808216927711871878901712585009346507233859418247864727399402804866987099453631152260640,
  11520943879254564323087223414674797157375320817284459577563800085,
  14955040177902381202574835619536356250486086629732576810185666095265609337468648201899497012901408,
  19523946504490481745327720388993741622686769493572399438292584716857715852013174036369858058153748588796606197651592982652536758370813983896398607533260682861765621928712786985932651188548025232861729743361487287183630554890774216354770387698643216996222875547476897281704904121596189345376,
  557338266751034959427991837054469827690963727970020955145362217274803722913882306078316527334175182458057610000396965593361870374893175201654719872580768241965603513799531634563633702925886,
  8717040891680573010104900693494994050570867932181240503185090508438629238592638564552169063092447064840287774157593504982593176779411504525570025242115737216978391003691512417009935181374,
  20472341729892611590445278736255468405012984752019647045720565846912896463776195097809098526088191638896667422934275849290135702334427423234071741895571186854442662265734603776244858212183466291272777639681780428054431029331647963597632829029435379848933709291886552963099789736443352499223534178,
  12739969535871591630687591813814514823223794047072589764947456813688577181336046546567673956124478779199432903787918342735310022178523910224067836418987633648372025552755273732554227621267461664877490960696581548517347253380240407266894,
  22509577779820757087486212671954290252977165303109389826773208849182051138990574586647227784379901287852082006018935050609768186172140326289070944156786565765806626746427742243925843361275422274756525488846749828945838658652292477228005413377825743003303391823347103113557533643845137570941567893196444272230,
  55432657697420059690116258897493955293698716394979254636282031257493551129176058260428394047222677968897249036234685172246870179908522469035216402949978804879638217581167216343040129852093768626749395081870464408069368034288136869658004947016322333189975895921313921873285969139091213206904624169239531874301395343356116541191253742733685626602815858804335167826950227686927624103565189860896978379612896108426597039605388,
  6876533206744167946207338174579731710558177374430166941111651872087058407021945168899492830787180981967017631047411179548724977828348313425421001106275698228,
  28534279783473798079038130697671297741732864438969042330158425672215760543949214500918438901091744035944127255673715340241098232215311955332895005986303558185796101879868782488536130260065721932851079292975533787081317248056577597514930383919904980372215924992326460438727219859700058763447379583708211742780697278724672772666985747061360,
  14688184845942469411774862662318039947194019476085747981884413052122278542427281674166945387738255595457856409081778847190666188032145763127596538623728127242027232363768634253523445345472467034099444614452657990898068692255130749321869510511774930048596,
  3315646751060549292166845548250687595178416357484411297271803260267989999430771019967904893309743989996842261270039092059540420357540783605936450479688500965879393870821585420298249673803878986693492842977064789323164034846847479896041958396377715300038790537568699122907387990029446848162537204024803459678941047025416885396543621626290158069191007139007874455578535340271666831531647,
  7928102506121443334315805767773804122472458869291912523891064860669755650999690979517572451677817356717860463122263524020995305132985368851507744505552818244230178027997238842,
  3389600235353859211511139951701464403565667308778710167058643307032614849346014264810707527736624863460243524782221641149526975134534754970244937586943283416490343437309474347399680515701629285534368383466223676057579502786737142936668258919936318218623035382823206946209033763490230329111619710755141358011692278235198881875414765089407588012529780819092581349514355870341873586222464445969418240454856443785072851544373231632784015,
  1780738434083967967441125797658041755735493390974535311720041924114170400330684288270597170254547000039962127328086379906418855249530757289895131843280149520241731515668543531299552702163517040764240367813705083726934549119394476963049667645371939634218492618279676477542815076047358086357188986067388068276920034877109902687861549139281401662663664900807138521087547569304663741118899806852287432327355726107436587843242136031633341147846827145250612904747874021708833093162036855999529574310023509576420842681915759379539276480798536335302440841229788141763924755681696708515265492817020046534516224953830917474211289559358924408601897538093961610834898082100718375799966348575466109034435430570798039045202494139588937456,
]
def zc38E1Chunk_2 : List Nat := [
  3303374596612,
  2792358433480559956791272525161205801682446,
  62627897503988167808519,
  5173328270594455336633972615425833670603984625087412193499125061942953630609671870537003629021607529940613093487984772648,
  7210567224430127103193986148218926466124255936856363866262643874415869267525781197618594216295197435861094781834774458820338282089612568474181531370404892069418550,
  210728751411579686223067550504485266702744925153003507478818486877790897749884529179,
  409141245628953408840817138111891472583763260474590814023392872728019746339002369485080588065693579350522248082092542632371068501479486425351101115994349107,
  19523946504490481939740446792846172719014153244037291570396962973510955563017171458596695697898302220403658071765387355330454775725316956956866280975925681006894413290479381912263626409319850974794850706881544700549426073585548947722884810347245779271433105214752947260123516283145276098144,
  14688184845942469418133976768381740684180451742198506172778847775449354554093254238798868367952372785918010157262316150371506310655981575127582301768738381898585658073382779345831460331882323306944312317772887035349046033976115814356808761327313031428692,
  439312067355264460419756719526722265862135956086174246303122641831583778342057726551232371416650455716918494008246548462879872537607530452939731152696207929623184950,
  7560827737924044954085346611458668741169102890149349967230404900270976911208295537911729685526365463616835099234504602564562819835018838653049763614921657570412752541240,
  10538255804589174848841886249819341713339324864089673551967746849229634618729702294111104305327934623705540573763295198371312146380363996836002637265237192700370867433538830057725534378064703485776567381767751238,
  1057347376234610325807437699509220121569153203133027835500023480520224395353842401273939764225409913974422209313185486279873469015753413809008690478864503052487262915370039233492437355136344834543063099524047307837164427498860046160760248848579771674610955012600747792985,
  93403843446303887266741491412746772810588591288472844060608074571825416151564300238014973843041929758268794890101032776623079126495510466732890414975288164519418312808935861961078304783753570862416016351156602694533437279092651947483011524713028495588114927311168303709364285487840000912571938077835611894376483815117189120745983435989985502099068735037953894014672428038524935868645237398454664135334680343549111299251666471581449112070401456139337084264546906976041403749077272861083298,
  53236138907880251804012069259972584690189751480410876755625389856097763168088485154826966764449235602529117719875256915048291157843451299132043162965017205373665292254126609795476882048553282293825175342992463072522159111712409692340859086003756380105261411739519209766811338332,
  41702896623605037870258687050880406695558815142344274076201667473403570291700465368371240255782182844224771483479769164973261947484234527584758181620542117658942676867466681857029812305391304643492956192559880146053567722144539755484128526277747571278494938064191307501361608099000200811753035202101546761009149036858126660932767164351142683395407341343603376745953606012509861433050752,
  13358826619261199025536378684404216718435947149221578794929544894933493588010933614003566499325901714666921634008009591612802262177278522261201064595745048388973292994051074982987905806754590503220238775282865887321220099655368712628996146768,
  11050162118552898410133828640773899783701038804389804096621859446182566587917708297784918553154231549753824872461916951866090441981355940748733016253453964987829879228759454548843629300224351791995077759498823535696456,
  9140479870034848655249681409441804042943282759416451378042720571337730815236589683553710791058233529451064091434319136599271812001259119466083101302479551837561524507895112519090093003651422784,
  79116132799202046673762613805436498665697683570952976225027712208514835692203124370102039096805458046344505106843238319108838328820588172708276529379925425100983817636640913772883932284662267671446204334174958304302198341610246834152678890910063922017525864537356777466597179957399858039665750615701833502989588574458515617345221273703659778394841403509171708915729790046467842635584396620010685104186132088219707741263644089914801829890136043704757213173408482313883,
  426149489181441538585769304373895530199587295801419423611783140695849382717890761947527190966072470884013046124593385596553591211490097059464618913136157106975213276325823722790949231672579267754691501448646525329935148300960672281376344489089883215746923134281457871470218885110585109451224063277686486161948427703362634211137323040963743260745926400818240361731648067636879688899626318932095482345690990565425485440853050688306470144212550576587541962028494515978958642418409572689828628011855952284263673271618924418977036940863445968221171796510315852590718849352627907721545350556271847965275700805136093120754567689960354224456520349555424223397641280529990621518161185343202,
]
def zc38E1Chunk_3 : List Nat := [
  3636813064644238073923080,
  2539635200701522933232117003786,
  2792358501041318344904215945518932402636302,
  4933670302004294761327162988345379937435390481510164515823513005985329031348372585047535236118616160633751311746598,
  192773462316075845008253875118437728650418843175775024161072247916132519992709742218642900958921527760418,
  15509893093299819253770765530324516819436888533057338751562452302899190049810764666977914870450930789735071150750190661160,
  14604531423776441278285498741722558770269867223557684902531821742232775197907925748070462661151,
  13358826619261199025536378684404216718435947149221578794929544894933493588010933614003566499325901714666921634008009591308096764252301279913288253687548444054300976468816877378600137548720748233293906257823757179413579113028659819678246372944,
  9140480410057242078859708184917120018729524355105090603052710744214134317717998095237496553139252502872631594217011103474738144963095986733195025899164614286320314702043111840403214144857865792,
  5424627864666851552070309537666688984190217410618953328107270042359409741119483996303357150335531961723087706547574127263857194,
  20472341729892611590445278736255468405012984752019647045720565846912223740446294188519891583382915419283541859605567759045627288479134864900863943210879704177982246270704029564617003561952532518576499497646947720418120720180146142551315830480995693247281778260254394583714899984306096828348795490,
  226268273909912147006504222553898130450531801740529465198704203465079263640558510121593869854,
  24169475102774610097714422327182726492241133933444305507910444155748789534979969566027611045533473564554026683304456275392040527225389466766510082925155582887208994577362698384742195686139153541140399413503786869373487903374118471080168461091763257892131251117637412667936172165143052619306827272767733346483062832745,
  151148778477450801771239010827541132853050983677381309098255115225181225526965051250986484655721140619847885432640471528321875835115888892888689615522109584630733010693465668819237248637054892987058767069389493758365652624970083241628943336007482826789912144822979246758341864016421501968457935064023505250877884361204379704859687755316594668313669760583360315904831441149602956917060158067902972362144970966664,
  33128930575807676220386444666595928705037595209758185131785860165440519963745417628099732844263691969937386609616226085798564748611899983084479418137696174349920110686450988877338671774460381800550818688289411082958408,
  16537425949733867866912346489912909648916042165845703302090398534498341228154503794486021708097607591819545926130064361798562704136616587284062670328990087363791104266683653915916473743010925045042221180005779864899170772117336166962535046794989803022711364240728088153,
  13358826619261199025536378684856588431046490938099239859593282164945815946603031061161750512543666883541414539884205779381575930010153595065723015078827026370725178663117392565420755894687521877657503964969149750940670980406954030724609476176,
  11050162118552898410133828640773183626976220158050516088101217342742683778686988970984225339062916056595305690526404732315814008906216322979137106371079940201329391264615143012687422597723510266771325773469093672464968,
  8512735245781809701816813470275890122114944047682407664174885089823725461248857605786724752800756627182535912314727098307825449855308159688565043082907378522270847584954567737030199869,
  3082823455182605549917880081649368006370120664340638692973373787965660857795241340509808221883417776062054622145498470808458455516788267205124555027344543683730392728929904794676695488034628656836838111727250794554110600790170013112099931204226157404831280762548188681163700549303535127236621843515855027531876280743856747424386008104996731183909706724514088021837868772225904496659025931180881511551161239925050384063115,
  25951776281975797307208702060695505525072116997524783198477006736443845361081504325294710289873424933529797385361825759523662171453274362348472272022141701204973494863254700560710689215160821292849949819946467213162288166782881838328275223255587671425615251215073967465086260046684522445568853424184838215978998958046276748908,
]
def zc38E1Chunk_4 : List Nat := [
  3637993656264955485226504,
  3632098779888491934258696,
  3539734844253990187069621523534180286337948301325508562888164829679919640,
  68860101528798517839066084480648715,
  11050162385910170422061635479814242569858692849189829938442598700610894750713824162184256855269141306011311318983304784783560993813232774297264466261594458667597208653346461878662252934754737890860255276232704450889288,
  9651830167759777737354034843890244495774066944732241820916244,
  17053307801645824106920080034208741377659743586682543316673075594883048255699416379756153733851859075755925272756519617350955090057772,
  5688134725444603997508160272764753733363144410219683117330497326774630612489626837276999088748685060338355426395559377170502982305324,
  675696127041162243453372989702646576599923353498283513346728949364205694575412882838031604504577209400347305001908018374505245863748455479030077434200317105892221177753556916183726902296040887682136273778370730430761805098785355,
  5424627864666851552070309537666973802625138593339957781455213672050177073831749574574374486915737121650680584412094132958272042,
  12739970205639542612639047061397412477735189728593970251386711632692747021211637235803783290873261989539216212540660624306117071954986577968141016988312534758242688442850522159947336673343571132708420952203501721395513209359701108595278,
  5964441413558896985965778062560079189939313903567928918195789630158632465125679926118536678653771580924736171931348155259101178643339024942,
  598437407126254831223977951775977220137861101588370117696003412317332058683542582249857874909143117948047581658906878560281616988389361746176306734193921679449420462167918267642057496247448939529793,
  4933670421373822360170680282441214621885581754834443557046552178181835853386974710313106386162189554791704253437478,
  58533753747112662574714070799582508313844550308539468878872994165552649980337509010985809610800231005455722366617169318333060566354735601712886548573689554796616495580661756770566409545531582174655390351670344737322196164635576385540970481829391044067436472045487189467397403253886567848544,
  2365219785186280694279,
  5688134725444603997508160272957371791868284827092407051682153177155921495028412605426548082446127792550809010150560002538405426628140,
  9140480584071193120162302578020851300177030938471052749084092146555083581776136455779789761026286109353179562417356713533747361177366777489091597461854947654067077797033944755045961034471840320,
  48080166321750518536777098643258487435441206488241498089593639660649434188871186505280512237610277176989754953515869801291510380646455398414353515046673123217422331127197979466200164641086711468153132544505200314194998755627268209615757610574934414152732675289604802235571191801732273757359507428794092696289092216978183969506229052273683526514722869850240735776509594863132254669162155833590308065511046,
  71955703605637651593281237915504333310034493088963223476664745438497298611949303785970222722249180193416127719359099791389633836679957469376201087816230415320191075476614890951972422303390219596118371863224483696915971977604903142078770137750103071371069413474582381147336430524148211739542727250244804911919840583703580191980613108757818002949572210543742428376347269565769867418971286423748139417815166813171854484291402135301806755072997869791422826135,
  13358826619261199025536378684407214382571375843695071753291521874942030106014886641799893165582801700999264502714421067625155741832439765632530979174330369293909813234492064605653749023048737262281636530568499190651260350030265059101271656016,
]
def zc38E1Chunk_5 : List Nat := [
  3632098779870899742972424,
  3641556210769873267066376,
  3219370086530025389101521362621661215905940826922968370125332,
  4279276847808216927711871878901712585009346507233859418247864727399402804866987099355774615296544,
  5173328395762477155138331247839918190368866280750519870098739672152651667138003938159271536959463501569512506098871542312,
  8988967321589382120737838413464133158115732432220689,
  15882130527539014915861263903052305223103373857850714881599951158168770611006223018985384827341753128688712858368195237128745,
  206837022603663139310920421204185312331178987663234278475031846520701445367369383220911388180965970451420415524,
  629291056693682673809465942627421185932982110882441991331734647382242320641328471561923254751206570677782692948270606225827006496254778913250265116058585332606193775081594396553679278396108083130918698178949514805281352,
  15681496209631033026375163011686885155936764204860644356461780495547877873583617176789743058275423749666,
  14688184845942469360901949813510792299957164108914784183360628505703145276386321955326969667627988411953403613615995456944550700401181737791696780800609330812246790012811755407774954370942012383890155887173349520032436060809906108363139091746240929465940,
  8717040891680573010104900693495044329850605216920331924874964773658423115966918713827823966227991940333737593910537077438152060277794193822765417825528077326639422383038874384212449392190,
  25951776281975797318444284153584974539383314949162961356849724026884141989238937186126749021324707460684410085080994886303504456205075216833297423351089999583378905190210191438869633439085848233709002027331310989285445655747551061281165297186730622681548925349785768447625032294763567518609651946197310956250200687213394096748,
  7560827920857313688393565134843215924826472625127189152030620828386562982501499041015822659594395972079752993669450168437845340461118782097849524808024717025138744231480,
  54513806241669377847308358922211926722754305515940737797760399212644109484122608798542813966796017256989816545152263081011418780642315374419918794719213205200262829270830151411300906488235650746762184753706999809781272117640428604130605684434427920791726999027176936592345501743709,
  28534279783473798079038130697671297741732864438969042330158425672214707340047451977050171698114033666401083405297131326055941421196664417412586808001161725033151647425331653524637140122438467107150255675820698428704759626734742182606035085560401727187646784455489432865918364430005012641819476144577181309854713839957837680229619154383472,
  383201455662466387682399788280206570961014105548807679984936012319573741378543316090964731860949994328947037002223660720574930018444984739755946370884756018349231738591616637474970372408894,
  441284250562621440090435211550328045412551797144446890813346890583964178358497676666844738060586335390893333018657034945963914670478750769153034950193,
  23603003030053330183767942938707141856305784084873231546998544242235933876027408339077456534358357938385578055893029460418482546936572671003474059148360844401060743383331975120590447716079575786367464695866758389015300302657453790470697825169904677681574518722417291236741704606282509656503077606267907101276767848,
  580044627363239141243418738675881334174236255556445532496460325181201816485160647917370870870141192080515798390056718902213043682729041315913239835517201303019966446939707317204878502189045911671048058524991192595223539746879880911307208636266066868447428092167023185568600301145107515691600367370645574467714214006385309188074378502082451439078632411034971342726327992360475545665888776496639991912609474611362685073535792046911726621882344244731813424414681028830006378752792414024570017456274224901131735898896904261877708622799296601465612566033292900253430597071996453216774931915895932978644545305981806685649960445865037315747433703081008252743765268883005210865650131889467747072862060068967476696189812218644207,
  348519693636686850079422391245504123581680783754476633078253417813886201249485317752377046834812442026560986850975403790106903125544554590768091033979629216348647988161356498490,
]
def zc38E1Chunk_6 : List Nat := [
  3382655586943493,
  3658101805262799774947848,
  2998272037627199095768408256230560332449097956533777,
  3985387131393157809704422837963060089395704220266881788380318067408541967037121857938973,
  3219370164422276624613309620775520404169816020809707203598868,
  3891979620501130636469481193563400869341027856930617522616603476515089658110074811932,
  8371628189077025391848607373955561035929102,
  16443240569460927781269521914492044487383789101497415327981330639593017112294869292922571716398868985685214756,
  18619486336222154559841582100721523970617440456425944872281039212714764711359926057238315957955084412694002296970462202161921324963648133447415368114499130437655059964285650290771498668785594683206707158826048205859870931209705271246669171004610125099983369447624275347243192060380766,
  25803973478506077365357766174759955797020161954481437494975056598805153595395740177752540589214248013924096999075033000359563687863405115449666804059479397164465692215,
  13358826296046090065739872273762368695276713068701414325333306356427006245563754378351377151946497553538759906237824413387489312664167062204521044831395923460286222650625170264915709993888444805582578122163758641454825086355522452469185513040,
  338571601039898164662400300935395715742741651370101489580176140767596858342920993895764158842279482556307146638326421534754730038553467781983749905150011762746066486,
  20472341729892611590445278736255468405012984752019647045720565846912979377187496557789460791533284698572927785194101112323262330174592999075355956969761831300714944105835108948381774773895866146212868121571665972743099141840264720967639861569615219214818924932637679828210253742695721332901938786,
  206837022603663139310920421204185312331178987663234278475031846520701450811887196864608098985399448062360815140,
  17053307801645824106920080034208741377659743586682543316673075594883048255699416379756153733851859075755925272756519617502687699932716,
  17756926952616880276633929371376393052077461971635504221516248236000566184789299531725743400046472992230627646661409324857314538515180905472887177040679283632115748765407202466061130168421753815713530617731978403695232110600914127070088519798097962922564525137885707473845754460,
  383201455662466387682399788280206570961014105548807679984936012319573741378543316090964731860949994328948970185281386765762142071583759319047556804469869524253026099773635108756580422649406,
  1061247850039044429443289823587192990442956554163850194780895537250431371482825043848650793183715326183925166371277115153099663772125877992471982074572319159665193009866754967787948294035726700369601464911631298825177463718863686816816422861054220276073351587414,
  14688184845942469418133976768381740684180451742198506172778847775448812411319476245641701356601545944008659398902607255006951933223218347747687442229622752569802528420287815448687791160340251686394071920108954089146691324177017505096716113518834347658836,
  2011636166615370512709573917022778739061030012194683424001200392144352408972510238022942301062509338302295668983116613139761411742732382738955094572189311068300041590476792542928098917692497336974832465486435544870380782605843136271553416814046454230118909901760235747833676197652395294828546917277374447134936884377570838305311641917117178721288403074229164547507833,
  332374280583083009795591727490905879575424941782452233389142434896360589265332525017144247851192895914612757540679363050562766195627216701093364883815388095274397217064504,
]
def zc38E1Chunk_7 : List Nat := [
  3307673765380,
  3406872791529989,
  9758619049146911407961923919562530395003406,
  4081036521286752542381081694917503960412249852324947371870264696651265694423550054119774750,
  2998272110170011059020934273279756684014402349409809,
  7210567224430127050124260654698128472793699916963727799533607193171824263417215351890022365974461673882489836340435329439026813953594737410296298252067540096255542,
  6876532768659712821382183372241032542399780786102334083660793984641109194442423913558041736537838567648674321435216249492583930785180617440186974716187782708,
  13601529806603485851678520356960103754760063229453023095665561404788685457149537551900,
  13358826296046090112008516973508485486667286273664781834791317147975359760594196661236325105445647558045074185087493389858874101434817709373447614341669248827500680561825488713174171787454802370998873779864695746717732198484096903785824126544,
  7742287603634221868724641429699851573142795138941848084795900856976754774077422095279162985417986537406988971528377421481114026712986301773737485507219566741806077412288057,
  14688184845942469360901949813510792299957164108914784183360628505703145276386321955326969667627988411953403613615998419539046750470773326722586811065646407337990520792263348107366495816723483442583493383387643383029797244762906539742970784139029981955668,
  744980278562428540009096610311591343129668077466299111932164175625412447036292345352806777783292653336317272162515629732200258941190838844354860760510369025090092703238805870404077125751560370649715477049086803418791908689031968501564350944140631284118009620720956947247585883,
  192585427251716,
  250050617077783041593137711811177063668230400121697719048694473645788235164346540266875303098629241430743325077151040078293680179381804,
  119235362212772025995314032257653048953381489661314407631261599621276285875981066705997070326521957473743956096092866927182556051576756910366030493755351186504700300706342289678884572204255088771512069520073713878548279385145109755697044903559621263068190674666026784458507293627424304280187575388228461213633485699108196752793348901164642059906462956914975014888783768248693819006,
  25951776281975797307208702060695505525072116997524783198477006736443845361081504325290975518393658958260022357475997228467695910784979781765524251482727428627180476476576931300803667364758674128848640633852216504825927330780622292526390968283546828014939735393274665618684281735974563753206270251629975506049590983909720458860,
  383201455662466387682399788280206570961014105548807679984936012319573741378543316090964731861053324057032757378943731121965631449872680318534944538386288920426523113363314971216769630340670,
  73682640492172955486721742474292876004137429198793416435182664620483377693881366018392124692551849382397475857232210928939865302913974359450768251380230416175219108092190540168805100385368907237112759690142757646309718978397176560407306776121692082157499226064136459613436469523525783991587779228223155289006616025556960879364099924179208097494349905158925391507575341168927289301227523470694663812114174286335052760144253590512998717574510017347644016297624,
  25951776281975797318444284153584974539383314949162961356849724026883184105870396727289690784238245808544778441757650331356648707338077339721545878125204336311745959485554675533861411563875124634387722108770916076659952795693971769603970899711267453603355300452067851965310396261097208850942122277617257909345435934743897053804,
  675696127041162243453372989702646576599923353498283513346728949364205694575412882838031604504577209400347305001908018374505245863748455479030077434200317105892221177753556916183726902296040887682136273778370730430937726964471371,
  348519693636686850079422391245504123581680783754476633078253417813886201249485317752377046834812442347624432826120924178405567301228661264379382576796783397404055059440244622906,
]
def zc38E1Chunk_8 : List Nat := [
  3641535431127107719136776,
  2792358433480559961631698170102592145720846,
  9088422217543154403531853034760715,
  8371628189077025391848607373855505472559630,
  144920201070015316865258956768120807053340128509167750362588359189,
  4487146999967348842109701405709285869013290775894130513394721435240763980816599959706952427334413583906,
  4279276847808216886952982176881114223707567031434744115385050183227446817815191676222254356634144,
  16443240569460927781269521914492044487383789101497415328142191505188304009712658291836811455810842148605008420,
  11586935402774127044393978450350380151335402596117974327523108179496145586391901120626956336194109089355348453446513871591484596096949260725651599376135468226714409359238308898008960271311999470261453963943042000569688033866,
  6404270610533811101883033453095454453079195110527954009465549022040384269339912728312884299817663600637593894309747200038959251556869888143074699825,
  14688184845942469360901949813510792299957164108914784183360628505703145276386321955326969667627988411953403613615998419539046750470773326722586811065648636146308028844553429559444139825330419656806403868781019908184313545617702014830207687521608962934356,
  653280587507979518667982128731594637145301683396387461845264387713071891101781586928603262396119134416401020986151407604194648528152823000190099000005742026941812140975775289,
  17756925903532175597993452168199085207574310738016075966149367535318520424895879942999918240497876312138762784436408621500327454638536272640332380760352811739759368383554082766848311897271565533425937712108803474099709457711278081993431874734980184580200583590211156453338651228,
  238466851308615724175584518252541602771978760062834710766291302329516569416805037171376395706838673850939397413978429370016664106,
  67484823440407798048447846890995807040742784562358251192545735836837328204679933870284880661316163811383525444477279444859901313019562247896860761966577046741438283571366043574517105919119762564073039925747786544964061050059377928648735450798148891593621898742784357798733414569798827104037526409883271830118,
  22509577779820757087486212671954290252977165303109389826773208849178251148250016334839886308460371727630421742801228128423182033473731833347222928644341651788728798260776965369954570665582156006907332320892781860316790349916834565266673223140206858748104539141643511215931224669595602127554555622367137105510,
  383201455662466387682399788280206570961014105548807679984936012319573741378543316090964731861053324057032757378943731121965631451471771876374531069213801334426827517657801735373712969958974,
  9140479870034848524643756349581730478234344422583487466640495666809691908740053533962198089610036109899915390145949263144545069770623613472405010088529073695223183706399075534738754549409908288,
  24169475102774610108178373569236113260857122902910189104126509304049596289052066139215315491182958528906831929234462167468526128063050415107557436567921504668654836235153186632191214304301072502869853851172063571084246780438322359327199775456699965152289066884729873356698449944236510294435659682021716525168564359785,
  93403843446303887307179823626685132024547512336727615727483405526006732083258623307944486802530960898020634399652092786184194987920040729917207697281650566762730665972501369779666463038696341292703514962052826696234276754833372770666163013338601549588372740704936361882751253300267907428094352110524936855647876210098199001537353005434706797962161978881321842905995301597225393402723659264125550514718346077158599686508852430901332390256361185165901013568261284411508197135612390642673314,
  216884337813658679966087691584599818062978338332718258940341276983887445946315926604599004082809800884984417521501734,
]
def zc38E1Chunk_9 : List Nat := [
  3308749607428,
  3645101448904536995399176,
  6557972687396729315991488560665064572088976926319199082657732489660888267476092026352065451365145469425841071886887437893547667300914431624603076920882,
  7796686318774731263377338064793099,
  141523633857436832876229449968867975638027469354741597147765268,
  3891979620501130675224472094395215044531630193593322068703117588399932865634969975324,
  3985387131393157771744748742208922490205212525496952343159401959951451809904716607533597,
  12370519295112431656597000580368425066590192026936186353667624157631743512,
  6876532768659712863062142558316130436992362197783708776299576495459050237776216280460667752632967416697907037492946943828624585868743646253617738097128118836,
  40050419549314443819924379211559789060637363215365584084326502835259476614945001033184987551394545293351699060453735100612779580284143354386227419850342441793782117881802774636615372760061236912642367593377380803643151919096309218935283123792,
  24749542505241200740059568463035111928054921147846968840100294815486760483819488835612273710626276930103323323703763226001449499880578336403144976978707623739780423771386645526948912501493805154098853836326711170749979363919386467453813447759088438006903420935218461977670674020002092041418394965043245563557987976480362,
  51625685484539773004238681128301585968083397821999156532513551440384985737982376514502436512807532010936374503793926973704045355431577308339062486454269654053712379560314605777144850995801257975148103827800675700100494090819953714674033201394685365210820426284918678251657955776850729579457468502715344373721810068367784840133509645131463152008120771837008310586780461640934730447316598473751173618893208187184777,
  16149830983173960955022202480337357930763993837568254295107406720490476968542952392204591342348497157427689350389672949729460504854779087939175203283120284715656224548554021081200635461229243279115990497059081829952658254661322759666371457386137956675670034326581848,
  216884337813658679966087691584599818062978338332718258940341276983887445946315926604599004082809800884770012751993382,
  31594210220153499813448376337622078242009513302988616910570712791905581295178251230447920994475624602423512967800908683304502710695085800292668527324101914511426784485399398203799441649361101468403187232540409414,
  3082823455182605549917880081649368006370120664340638692973373787965660857795241340509808221883417776062054622145498470808458455516788267205124555027344543683730392728929904794676695488034628656836838111727250794554110600790170013112099931204226157404830733305810287582332786239133389363571503799269074946817423412691921390438081488357404022184212005476580898737227729331192807606820078710234764053768924419018721511204491,
  262197075852953430621565969300116800712978360237185532875479102134917703970634605429536247518010088380875543237371987812778868513804298230318,
  98629179953142893806263307997841805805257799776451919402553599403195129393079014797158244065148336803204998519743051144024907095107516811621660489436862054879587131134955775055227794142925284311476611225428143031494032103351555852016243890168233502108002719762492990423832415530663668564662468769678265193649736812966781722321872392962300524767583997527670,
  7560827737924044957358737219354809035317357512435629763850805905237904534557694617139890906761479731830290655194572937255740056302631394156365326322892973356541446985272,
  84950300739641431671025041966172586421223524973108956808103726440100883413159520667199546371676625220080163125796473456088456248762705154074144681800726690892343563948544551548972288436467662261478394577400492104274487023606864359559188427136724885338819822850324600842897101120131908308480298829203945256856856040120146191004513239173605610533942338581577638916783735667057472165623993109044345979226559426481441419819669423657808371857090221908028776121785480249133946758814,
  250050617077783041593137711811177063668230400311854835257204379529654511285158060684077399175847162749353038549713113305499929562580524,
]
def zc38E1Chunk_10 : List Nat := [
  3645077205989259953047048,
  2792358433480559937440239131664787993270798,
  4081036422546593568867775871430499927567589816948503097041541716163577849058689098562743838,
  3375754207853307941868717037516186484561095963149496212478941032982,
  131804155053046376329129049525473244151126099149565457,
  7928102506121443365207395238522188239016933470959702915259622652890971688039192033026646398820331774503239911953317187303118637309855726649698767485584414905056178243319191098,
  7210567224430127075098249195228894789099703183903250213817104723302468893052438015290656450522708252463290103262137130533115219016495183360809955507241118761367094,
  25803973478599899235814557001748694217058950114901827624731306790958371333018287066639618841514372827330239380244504282284705617445283023652536680040910834119971852855,
  6876532768659712863062142558316130436992362197783708776299576495459050237776216280460667752632967416697907037492948330819484655754759766585610861761330677300,
  17053307801645824106920080034208741377659743586682543316673075594883048255699416379756153733851859075755925272756519617502687696782892,
  27212409766649053637203671971995850401458020152796547067126225815673341593341399479396309945175149335816461203512751269837742707349155804266904050603572736616845478020658241123987895396147276548736649188413521343476174047625785380534606561316736170260515675712041380818384892966032398215806939249250638172119703907408429668062201454,
  441284250562621440090435211550328045412551797144446890813346890583964178358497676666844738060586335390893333018657034945963914670478750769153031800369,
  12739969535871591586562373465168724028444644381057470382150372187520509786182670034514924689713299817468627172009600437517718859228574608407648559108866240823991169387355194494569013539255745704378262608121636144708201648458297602213454,
  201989279886389784483320723832212219073416980293317007776667621903016647273968836855701174664133974243872291,
  17053307801645824106920080034412558159875773024608054462427573666654947365724375395580202673054120767324279661238424633498044104448556,
  2803811598989892036040946624461292236783374996176133839047337267371095420271777893967562906148866910427436434606987378000174845071149563596122384321774501298687385068596908963333312829522245607983530236858542406984370791897317770337485791246059450172498357324835380781168625772072704125643410975307619045852789359685003237608622738687493421392190589111525500106024979712038839696023243358546927489867713209991,
  244190055740022501555798546690602601238506250304342743824682293585424967082808358063489429203802802023361942951913911674897064231467,
  98629179953142893806263307997841805805257799776451919402553599403195129393079014797158244065148336803204998519743051144024907095107516811621660489436862054879587131134955775055227794142925284311476611225428143031494032103351555852016243890168233502108002719762492990423834348713717776107061014691710053179659825749431480541204865486518085946548946762466934,
  52864701936168727579227694413656192086204998947692647573535681548262459601541970444342367175823096953499182495879879428572686334498001912291245204983513122567916230806891451255702061723850147688521554544013145702764123395519129553689243092339058487963816228337878419004146069708085522422587951221023470086321124138527409482412738369277753772942645094815813638551853036597832903797506511368474395800986530843065321098,
  13045729490574891635342384190870950377200834282080225537419992711877372949720716529463074089854220277288157401641636479289463881681906255839376401396032035592440512965478934691786072753503816839893423055056385762709005526384543565201718863,
  302292647195902654671582902202231598107960000363826597220766831145940420324540071752253651517055101714746177680131970905204553307718829705245850059433469543988,
]
def zc38E1Chunk_11 : List Nat := [
  3636825765921087163472392,
  3636825765946375936153096,
  3539734844253990249907930860030428708951373176882192203670511758193799704,
  3375754207853307975483313300986434050732594257243393960548417238550,
  11250921757084535471764866615893356598999336735629355056214548,
  211956663343163947357699902386933291818514213924379266105706276119806290986326161459843519710866507984629648832071206,
  13358826296046090065739872273762368695276713068701414325333306356427005932324855126023043145098808263429144425335600967276411423445884108405390410035716624259886655428953584778276714905222495473481760320348206017511947815418929853964862096976,
  9814515527886501372644571820105744258816656529986926868527891905260863358834481140702128694698153644525949446263998000297054784726690498027952981428464122768836903789582504013297645727232753751591376451,
  12149781738158790236175147832693590949271959351518866538147727948332436649765217569757967023130274859375967849917130577388422327058683351738117495000837725956905165429990116219530706285307072364391952437480972077335594603726767692,
  40050419549314443819924379211562786724772791984587472869730401909302996205674569681924405194736377989585525138538697686165902196676633525599846332542755483496171125558572873500502502912671506693803594122294095525313546113746409733474302383696,
  16149830029036980331789668467084153119749089437843287468516237954821306811578297151671828418047994507990958569446154480452592736318745977565714338862818875367484581865204067321142534516055110570936848218590614486505874958697897930545796790497571570650769679542388312,
  8512735245781809580180567083490761442328192687205492953435048150652732615117033509502371856579590691160331843556788995065302653024553892642636792816714452295771971071510646058934512189,
  898154208706553986709464427527172197240023947298647167715580058498992423219260061515723218440995124933683574157670199457357009523970570237446574314425437366013564825350304191652791387586589768031524109580359273392506406388273931781144654118272296198570095486704215,
  188117176188519023808949369780916924656757135217529647290306764184447141996886864854959706528029216,
  15882130527539014915861263903242124393466648668617060838665416153757783924904070231672565148262419521179310661962651306508841,
  27212409766649053648985033700629518262608398856133501367720056221213955859680679868837165190471452281891299493619103373201496830759250994126044008658689050112791706914917776552847764931537672088102276653121782184325004303374858259534708848242262897845515704032362717440823651753542763228272926847689311992450415571171046488929213038,
  18079534204440345899614832123980451718525557450622111606325485771677381439301586691603949055248664085764649506487566075432,
  36425644383884395046993067091134243183330330080357802293589432188363822765445548641932862257267102262041316007938562598258412963590802386885322830358147659166008559516417819528967513801570720737546076429370531528807935539243129420,
  29920360958235821294525486934441378700835280061956402530388201357673260017873670487567090139282949518147694921505171764978314149484733011456205014190341880401599280376376906432664447530471588090006862285033931999285035988055738521957848810966816621088286586135952638364790764969599770219290440652707317081246055949462938690922878308740434500210,
  207971081698203066697223,
  33495472607514672000433388989976151016276952036659360472493321173844388050500715913323916675852881562548348128776172612590361048549861312806009271617846597855220584444818334109759227141949763966993986,
]
def zc38E1Chunk_12 : List Nat := [
  3387057935769093,
  3649828431581422741882376,
  68860101528798517838981422083217931,
  3891979620501130590968050308781311659005287310830544058412192575726762303659731584540,
  8778288399989630977283045325648567537222394953232,
  5173328270594455291815099275272214264835600711263424572544750297454949032290669152394756705810963006521465328028100855336,
  7928102506121443306856614975515650699022173925938464388414179058581334968329274659777735129744519125122447041783840614251116319879990487147855843137110128229022099848673887802,
  4933670302004294673743342662116396786293427669213474507176055917811809413234057483088950327515936057571131802630694,
  14688184845942469411774862662318039947194019476085747981884413052122278542427281674164831581991160881435424534580446998418294912261213519346451302101576289139743113869557480321548186581970309766213060477819352122744694706976106899048426682370889384724052,
  36425644383884395046993067091136969542979197271586120104739531515681843489505417603072060223654605569741329544320886231986884324365991525856744305832247731315133017506557432286853648920475085883282457436808265740878308293400861260,
  16149830029036980331789668467084153119749089437843287468516237954821306811578297151671828418047994507990958569446154480452592736318745977565714338862821325968214570790097218108885115729252630057632191760747636384560628716971499344160482346189716561477240091687519832,
  53236138907880251804012069259972584690189751480410876755625389856097763168088485154826966764449235602529117719875256915050213652971011107831951947967981645703381669209795069737598541492417627682384946048541992001739523552383231058721294613705496016398170897487477477140962403932,
  1873482173881838575666373518316800463070189591678495913745090730622738980662552861518172827607495093999705900422406022567079785971653072851668200057176231470238456121158592908576222991284446173324093656136128627574425919545668304219426044089762917002773759795129518721097778713006894378763201569465337737589084435605975648672610187825855965466507154586007158,
  17241987423363061809172470211010410040402944040891753775122026599744331065288460381021076409088310236655470815941158,
  23603003030053329948737378327415183256059722168620661505438257250302915303447295295369244184470777145718834716126933207915784403052364176991895979172629511747704983663072016661708279657133464053785282071628498853675039893558523603641794784114994203692171760820999336262051199398314328219713811264422651451027442280,
  56763041482158141122679049111033810199536120808013583996997376834706760098318166694012813143153716641294183144178720822852903126464714006535368735250819498962718600207700555650431753436831538030188385596606781289879897041230447944018981078515330994808894986961951046507462122901605684295664286340981553023042352623206797756674782483205635801497786536485338219326235379870280538036200822911396925612690634765914528430140647053,
  21856815706353767790482402788939994026325641335313151679733361768080092140986397267967716415680932705034659671348336948883088955120039872180520496,
  33924024909627060449675719338594230993958497494792381574948720809411092442875307651174126432526020577215883888247015511857730302578585582678506924173000882534318193342925812610394799897047430963764038336808356948949576265,
  14007744642202824991353966492063275036030246488760477230814788604213039418196915164037867580121189771159748660383062127694404830226253414946920653575665604617785312152210759413106039738345874749377650246365091546867947436480495272901878016510776914,
  23049807646536455257585881776081193219048617270384015182615765861559286594942482935553877454563727350390280186728628913476405207217827122426908163272666328538739204879418231261623685666435240158281070065094051439718344210216922576699216757705247130333087715001794314402184689536860332580081485551285115730751079,
  33495472607514672000433388989976151016276952036659360472493321173844388050500715913323916675852881562548348128776174545773418774595048524859148046197138208288805697950722128470941245613231374017234498,
]
def zc38E1Chunk_13 : List Nat := [
  3311976079876,
  3638008666792200328189448,
  64130967044083883835995656,
  62168153206138414242886000317962,
  8371628189077025391848607373955561032779278,
  5173328270594455291815099275272214264835600828010442832206023025998109713450617703357599035139373639258441419835555448360,
  6876532768659712889856325290888716185979644717404544065949090422907742808599955075933295035394148482583014497499400874635957785633428460784093955519795575348,
  226268273909912147006504222553898130450531801740529465198704203465079263640558510121590720030,
  9140479870034848718566264361681140775368270961186893736980165663419951490475408248585356645906719830631119421216854666239087224907551171088950644674780508083424892126788944854804566697433892416,
  50769938381080867580425328502632684010773204599333322720011172467788887544621098726867209888548378446542177423004136663656058618359802549255143925487384550613093503430398026368665657933747927026637570589211951486296500782023210651584316047369838159473296721211439041218138,
  19523946976869892818502500635304926550692017589694776690454142731966512634207606596797791781312668269902722009439304688152032034989072972013711575283537883474584687840915863735407075631226045046786050337974653696338962414297728947021463299067641691927829119228099477851491159293127110428256,
  44035901991778456429313157608131695112581656218730017798855512201572435675695197799101041319845185230531599120642451402883435920655539425270596802592232135327772048439031097702428275584571552292514060642596605388824933057664491410947249740597252350548564,
  675696127041162243453372989702646576599923353498283513346728949364205694575412882838031604504577209400347305001908018374505245863748455479030077434200317105892221177753556916183726902296040887682136273778370730430937726961321547,
  14955040177902381202574835619536356250486086629732576810185825602631440542434498520373939271153184,
  32897784780835346896630830200456087189174464424484146815240279735839855570948882891162480399166900009297520330801346586215282806946425894954534713938091442098208184048995052773360464861073676620133088781429439321836927332016595733200928577767841842342100933088373581723874740174315867341077895272562880667126812390347144525854599607114927472636552621852278,
  20963677931410034268615965425925599646733296386068118574817859427238805978906823780156516890714308238230187441084698469673098959190453681391689463701064895338949286160112234266874734809275869482263324303034143158327737374035607514723976016926141828965308118314891830234214184690117993152341152066147,
  20844283777574317732317354954662317301107064566910888366648848089271108695818453507316796064198517764111572744825897031674714261556492469806,
  103420190998546763015796354447144969364054002658392847839452043047804735998477221019945002928856982411757484527838089596400795753639225523532769297257575597113384216283464439460518664112928398856600396319063717668000109112510611237943941687525441961373046332790859682177060690275936974942728991280669558060848036059286318682877280916339659369353947181192681883256,
  431763348653841949213978277785968925065670461028444776828232184226806156917433950146048580051091304122015453851609035282966832337476503688511763802730605187886587423954780933916428370234417090435215347685956,
  14007744642202824985289442694013633677667636371694322277198140169755410836324820358252540833767775333824671708702303468764658769786115414423972205655930174258545353628385273848722791517436079766029061041496728060205339709538722609121876007097985618,
  33495472607514672000433388989976151016276952036659360472493321173844388050500715913323916675852881562548451458504258332967081118951252014237436967196625596022722117346895625484530925475691563224925762,
]
def zc38E1Chunk_14 : List Nat := [
  3649799572472129598260744,
  3653374822637591077062152,
  2539635262147674752580421500426,
  4487146999967348842109701405709285869013290775894130513394722822231624050702616080117428637113195169314,
  6876532768659712863062142558316130436992362197783708776299576495459050076534688964167267275355060818160333731901299601109614581123824294434366183138094225972,
  7928102506121443306856614975515650699022173925938464388414181509182064957254167810441077492238428912554209532797391860802545663656854366699829469308414181145705012409852233274,
  4279276847808216929564545306698770819878537041676663554323188524907545760383426129367141762210336,
  315319375172162581852078718073103312163373130718340621870175135105472857451924117184955774659551198181050966156950613050493160298609610443919664160488184371,
  24749542505241200740059568463035111928054921147846968840100294815486760483819488835612273710626276930103323323703763226001449499880578336403144976978707623739780423771386645526948912501493805154098853836326711170749979363919386467453815380942142545549301966857250249963680762956466790860301388058599030985339350741419626,
  10050063900555777344672712949454318817863214732088259879189468574101592819482098687903087257137886655593047077562080510984481640696829870477554814508302613928677839419383546904749535406430927980296132363844,
  211956663343163947357699902386933291818514213924379266105706276119806290987713152319913405727010560297394478152422950,
  61377089369132407271943381502747622144618421373123284131493833989986640703755196109600438522935440970635250273041746772705574870105521993443163193630040993176806554012151576511784793109763779797570386950381167976014749956502217108799173229998040270942166806655936268542730808412487774243379614306,
  24749542505241200750774654534897779979117693852580033642625545527347599872592290802310494828335733729446746559569058602575293508161167659751339677912882552948569088507536231693709637449080830345430764876365885524433000958538157883171796900789798108094615330658018790419031258128182128737783320364259736372742204886136426,
  439312067355264460419756719526722265862135956086174246303122641831583778342057726551232371416650455716918494008246548462879872537607530452939731152696207929626334774,
  14007744642202824936773252309332649517018474682726654227600697045996804172493467288624738488915127973633478544940703119862830384751191374855290654375785636307279427070254506922810442698878778117177460370252897190542072841919549176334102093593839186,
  2365219786289016696327,
  18957765657955240142034522209234926141204654929343531299899812519716859875023559204525368899520360868438340498931084290867337770,
  85547176940529030304708701241489163879603623522887776284633318498157742877184299676859112502732816415405494420842202180179719226751143517939363305570950304654778401547120337790163938239764811128844920584328439754901248278080758297481502996820310964949530568332140990226580957174957125893463842266963650836431594866725588394677556322764400,
  402110953492896584061885511303291586288875398252573587771721355828276050200158683719158712822097636872916905071222256201288506702963731892883557642559153202815528422551956897523653106982276859419201,
  39770981429677045698412596751099020667609038488716380624472705171562866083651257054816016163505864168224227733496981924533791070930214498584583939973993979987981264111853085937430200744891036428658466825055623803335186616344466615944135575358564264417717578363429670144325619878416439220551546014839038559906067438042596914380066637013839458724515507942322591146921748019921553022,
  33495472607514672000433388989976151016276952036659360472493321173844388050500715913323916675852881562548451458504258332967081118951252014239036058754465182553549629760895929888825412239848506564544066,
]
def zc38E1Chunk_15 : List Nat := [
  3638008666762513508997640,
  3375754207853307925796480837380165899446117791073118728405177599510,
  3891979620501130590968050308781311659005287310830544058412192575726762214599287642652,
  3891979620501130660059502094044120286670246463744163522445060905222612483637029897756,
  17655795121519186038117881376879791125661682712937767769305816697322915192427198660353308960074432919752368073307963943,
  5173328270594455336633972615425833668670801570979869794953203030154967620520735405838184746028513974155191312125219833384,
  3985387131393157811429859424660700205600389318239561798351992410521531254410209254850077,
  410977984371242523277583729056946975563235391997217099008473465762999074867458712930646481048861830859345694089920292558114896221532254264878,
  9140479870034848718566264361681140775368270961186893736980165663419951490475408248585356645906719830631119421216854666239087224907551171088950644674781895074284962012805065335688805104826194496,
  14007744642202824936773252309332649517018474682726654227600697045996804172493467288624738488915127973633478544940703119862830384751191374855290654375785636307279427070254506922810442698878778117177460370252897190542072841919549176333914077103397458,
  25951776281975797318444284153584974549081043947538062731599442258981396380649110183774265049329450242257963134498843225423188718471911948600781524201071193511861914820108201906183717827385773301374922542597886875754270070541856666922700440351822003112269076005257814874313050697138708200301364675951633016123246032550507841132,
  14791386693286723378916516809774091427255933814441797903124243720463258120199049077966132490041744587570164975797798,
  193688163252740,
  10538255804589174661763981476567443491913051682243123653179216848094098822965034588655707826614659246462685267245014421113842293817844462656361968616684763901642433727176650218856606157907208750358611831891696198,
  19523946504490481745327720388993741622686769493572399438292584716861011818586245130044637774504098253625824128120565426363404348231789917046833951345408883008693685754438946679090339086809503741445128059725140367145351372405456948324555631842054096122189824657542676412764046139114402093664,
  27212409766649053648985033700629518262608398856133501367720056221213061656997157928414283842895727583699107807319197910014445411208739189073558175396270607341678367768849252128598983996089993238934495170924453579319408941769718737948787347736001312253477685140418523840078647906481094773680658301896483329098006220627999243276695150,
  17655795121523775292592609496074659881372614697873155865724955238138195010855383430165582242906429682335202115523938855,
  34738201507458109900467936602723092596987912437046540464940484642980691246760937350462868506230938710164989577763021781472066650106558192683775629676928029541776859561787034824550334675728954905940292225517006114069095127626,
  52864701936168727579227694413656192086204998947692647573535681548262459601541970444342367175823096953499182495879879428572686334498001912291245204983513937959934884272207845729652890243902833547421778175496725167993835221702068388039499513738302769910767533630272135067271157381157561778477316859017930675697957051314490995179433690992493441438727726041482007365308535898315476884419389537271702558869203512208217738,
  29920360958235821294525486934441378700835280061956402530388201357668208963797596894076533310591578088988869308624441460854680045752014501494910182830186009318032918353374214514276101775880681685525701285219957301720832855795433047707759560034484551153093304305633978277307936467516203134780146932325450413026596325478865236937255187946240219762,
  22918532386105608414672875986815543176148435688817323335952296872829824083507576260408866766651942463624767343142958327016031709063660854807454350842418,
]
def zc38E1Chunk_16 : List Nat := [
  3388159598030341,
  3641556210769873270216200,
  3624688480516085951559292440099000613210059060557320768397480785592237770265,
  5688134587820908653741949901812815140781567403908941544984416217374377625022936270630637692101371341728182725157418797886319716468268,
  7041569555107545996164294529202085678623153725778078629849855695172191514827586280099795838376847527564349676700778866712528113122115692731970701008030825825845,
  8512735245781809760784976521209944761701180563482356944102948218043848397652998798140656804579049191094114837438664088248356454919605675236276019993033733296603795259063080749292454461,
  8717040891680573198817778382540522971374991474682800577258480292727422052547242409696964833393336093935958387001274017395024284589307149138132535327393843174620322746230738058651470747198,
  22667734150684948456790178665413990359663396680516415184878656046501127078333307404057163190252308516396834836474917967483713653289501741273262341236680873111691517232696,
  8512735245781809760784976521209944761701180563482356944102948218043848397652998798140656804579049191094114837438664088248356454919605675236276019993035025032502563682203241936572812861,
  13045728804732509829824094017346063178981165106153724927083306988698247980785991334006878071385554944755023852866797819605870530708871199614639072097638283211066785333915154377753327320216948275619615214181036865843527803122577421678325327,
  45852819749594229593893808539416423556179752170120058163161489860901833542469706448648964828651743667678955333215085070776483860610594453871235693550501430010738036226133067779013942723119779117267760598237250847257636890445621699620988077445032190791961945444741050021736028564341101382510704293928706338655860169370668159980286721556297248996326362190678584674239195380170351534140534468175201924,
  9651830167759777737354034843890244495774066944868581268002324,
  22509577779820757087486212671954290252977165303109389826773208849178251148250016251926475007000391365364976649741551868060922208210698706719382763068500367573654607616330693088114470160410019090345619921037841769834900464372145897154164606382836851715564359302276198752597767582849433377578854884296982796902,
  19066354008291485856515401569886354310089817615329084010487081111078367404300907261542187507796991641887249243927691949609013196689280134544011145933866132146346564280069842972620258383095073690724928190554095280096783879223445854887868547897202265798886345537973524152146531120029832799,
  27212409766649053378013241520382030568171833851893950741752390253857549441212029601582712492900223942956512319128610061126328035762808722257095973410027335250570247108094371757292337074135394473130080803006508868058464535369525697200727381016365030387665484095326375828823839420650567288091880287860242906499975104501965253696426606,
  16934325062801791754443318111230912305440382285726215029825845022687111935810454699937992467897127405934922976209056346535697293128295429541051888783233559694843395026382481958906616919042349691362823573011183055923310229954300461983789497206158229692700183967549349698138,
  16443240569460927781269521914492044487383789101497415328142366885391751339807915869994613468234973746407938596,
  32352471265437183808971137369725008119817741622260343716424409898911315246262529259978671098343039592881677279028130491703810775751767859499692571979880360459701027313048983760690628248945767903644863726121379409479,
  35122548684888175335974121758995707557280036063175339098257504820372497289936773318433902804430858691531015123205976440612431424482941765468497445852240105887528506961518877951497500196273164135393551703620,
  58125357533506440224786593071709065111619303451319370335536322593530690624771731598261990142253838086681464945584427004100611085388650477152648343682049379528678238628397661074027686835862063831304198924752697389113704095216688118082481810980964130064639723220803932536009795676466212766999275960558478112735343388045525668835144657316131264649856553281869470980940743640732104710296474997629472034654211567958754277820825462414,
  21344546588236101357892971473574212916333634116516749687448420443413615304518096391492399169739282190450250490701718560434907403833848289295919,
]
def zc38E1Chunk_17 : List Nat := [
  3315200455172,
  3658101805313377311917576,
  62168153206138414242885997168138,
  5688134725444603997510398432843989369540171840628271906651058540506031081216680410690833486316091758463621712064585872118203415529004,
  3891979620501130590968050308781311659005287310830544058412192575726762303659734734364,
  4279276847808216927711871878901712585009346507233859418247864727399402804866987099453631155410464,
  8717040891680573198817778382540522971374991474682800577258480292727705973711061332877013764252108385843834190617402417797530836719136896410646104635885428803398626648249619428376764750398,
  17053307801645824106920080034210017771009992432047361595715588807720850320621501739876908576385837371334615490926920384647711642617388,
  6876532768659712800562615093649947149906449606240902239116937650166628841204672476473772057226308305830264616473673149541342797410498533510874365577217967668,
  7560827737924044882070621977817658623712970709472946226838844959086611506897798483122150303586229791671314157193779272756455978963364930704497639075321166510160028370488,
  37928563527752919863140675307368298213585890282360445850101011704649472714391290872637219086556963560928826594572246144683287591291485939146038447032665777654147074956629183326276547124648770799716997999476235432638500706226487663131839062211280096691261635495713769256366000268524248166256512919521919897720773329464738143494083993609513705152412065565053998807421682714236,
  15509893093299819253770765530509887102994774090446348475259195462654085864164131085617739402600019063651670568322901666344,
  15401678922718739845043563137761259263643644122317905412115437705039868829599485888991687232098345162680673616895597976086444116961770696017130729872618357780850960831578488031397334379146149959854322853981269014114614246822657571086701406971913665704687613526,
  15771319605092740161355240576647819581977657003443296034869446403881560300086609271981491313951744218531967860669201205269897723661630952071230034816612226303896622987981470128254561386651298211211670576417389735162282861099034501243112384074928228437271698414167,
  6557972687396729298956092235795052091979771410085996707592767700807828967506268941156716521935187337001913632317323218722241924115310272231573167277618,
  35323729293178885401513388966249031312766518118997838280167900766550928667169753091514007489168569726568425040071570236904292620206864409183988671560987046911063473504604745489781423997879095816506622446658593196427122198621961198540447637029940453091780172921310575236902238514738890652463795328760447997896098905727695190287510310458922595693580961335628906852985,
  27706805549359480771679728560809614118243129011899697974712580863627228343184366980289233885552409601833608282500363594036190696978744414012909877054031993649340012054675723834,
  14791386693286723378916516809774091427255933814441797903124243720463258120199049077966132490041744587570164978947622,
  99720423750525261128104443951115973402916642439003417917264746378427718200498090015873571216079924393541976416618766112098847763872334806631673983027554353460946171724263687455443323639106051239684721736876809632877603998495331190222461596752767348526735186369535387770748986217252423398317395738525242358672205179984132666004827849885296,
  52864704715381267510371429190589938217835245678833753423110758916237219295700680593892675590044598799687687410900641229182484571891700831795468133061194184418744260827586605113563279552056031963096937874754710163973599351462951852301995869293900004836031915348306463457960969465768488431652792308588963017504607715748101249323021527854081737149332090929273111070712030160383439232363567576969308799383365355356939914,
  583945898814766146243843568567307520657822301051764638492334375205271549358593356831569058894849790285899350441683602827837447354138454535650984118852474489585977148116230535419160811194631961370953282,
]
def zc38E1Chunk_18 : List Nat := [
  3653341347334281832171016,
  3375754207853307931648196378841052983753798917390985817807491434006,
  4487146999967348842109701405709285869013290775894130513394722822231624050702616080117428546953239599650,
  2928000107587901424825131126249762386732814794256,
  4487146999967348842109701405709285869013290775894130513394722822231624050702616080117428637113198319138,
  8717040891680573198817778382540522974632398571475030996359958605126359637849128769286881944522662983681212895937905267752635928293853166089557628806878143287137002551875481752769594480190,
  18957765657950312467564027476626538352006988403099067163102838834393162875714091276778118447225864779020553323353058876548187690,
  33128930575807676220386444666598408314693367421192415444911177033356437722891694286838228639366757824738060248201587649189262707552870527239173731626577867294637669010263426983079634854783536997647469054014501100803656,
  10050063900555777440396701041231568693805774370397233649704201555213013802367573483730042986478854061681892295143300124742470835186892157460113540807921556711260594713895098062955904194320854524660316898884,
  14688184845942469271874097334341736012482053355353406953491486810283489439433192059670712620682132229344895662091774485238090978628713676092665798449555989349725287371942845620051493527454273301561426151496481727969848223437361913066357686801204335171156,
  56763041482158141098104014035002289090009777522187274612216899066590645055701099636483522436003751727201263915773398972573089866879662633007636623214641564004860026682128131415807155349267451190835256422064914523614204578362498577222021527888763729918823999817551239927340998914179255541077176586619083969937080811608183516434143743272046063353043731887585413085614934776866518458404815446745063338210059258338197044351124109,
  44035901991778456429313157608654705007037993211789321087363049930205191152358981252298892807212528672922230895898662425556404360926464923239645950383721044328347433439201733746703098002650942278650798663740312520193051589759384124677098841899113868428884,
  7210567224430127075098249195228894789099703183903250213817104723302469062126433762500325149384866441931424569746204334572043853751903737614033473999965042005179958,
  14007744642202824936773252309332649517018474680631361940089255468330189855388206464881126577240467266997137762179948493303468986797515486199401315713287587826735875427932217183449154094050207211413129093050191422225292573086254472571695392658294354,
  4279276847808216886952982176881114223707567031434744115385050183227446817815191676376185989764640,
  12739969535871591630687591813814514823223794048978246999104791981150633092464212778426530029245851090945014864194702542674531281150977194027443928359661961754352527049637511796434786095207313886962226658951696753088617078146087530493518,
  25343531525366989316431099102256848074655825134267984648935860259322800828906742518804336941745508551098909823123455404015956726696796893971482330372404362655357977929602178375810488889453323172144731336835042366047433709873387937644356046069768173494620290351933836927294113926125236556870256021514149617268265754690230891,
  17053307801645824106920080034210017771009992432288252547613137100105826165399803588354838904129694101710684719078034711896084224935468,
  71955703605637651842501701635051636722790458201946707033078836000922895573737655583834673294715377933851485514539947141297494617702273782452239437236400147994692935326012239902924096765684847766780897067098227142044319504996835398124911956743123021337051430894463558927988510453665215881465401891418861251419237819960605962363279694809610401638544577278648642556947542506451539439323680271538167745580562965448821980959885675426249888118476903007087361687,
  62411624137564309407247165398084630414663391549727600125658290099928453434715861083401584787415747176406169947772562509807210463193265938796888548724077077066744463282633423921267730504416471255114256951752419619258753243517629022212502336111237689873168040160635648229734366474365236706933644877817534600978545453412884317543776219993377981689334177262066051058979027783065843021463764367638575533198371321354611613374369152037300203153,
  705947274335242478502888234348547974259746304757961340226868012033369228641921251168494175930644087749748107575905348401557889714395368572999671689679516253924617979206764068911838920559984373679867752423194196765542958761546,
]
def zc38E1Chunk_19 : List Nat := [
  3632098779888491931108872,
  62168153206077244028379469973002,
  4178981296687711814520602492344831925829211972555267171370538717351503717436097636928249743903,
  2792358501041318344903117300365692718024206,
  14688184845942469360901949813510792299957164108914784183360628505703144931976509955636973785752669230080698398739745677207783283590456836011151283467783104710809765459047370777342961236114452258363893677766003474519892566209216510765765425351527415940692,
  18957765657950312467564027476626538352006988403099067163102838834393162875714091276779505438085934665036697384904819802948770346,
  544275651124057577566398278373505691104456765595723589009142790307425510658088189529605983724780451619196884766012661712267451537981616407865937375567156486294534681444855111878548537917,
  13775552337324920463297997424168597373418448320070093407411355264916325099951633324815083751493827055739427,
  18957765657950312467564027476626538352006988403099067163102838834393162875714091276779505438085934665036697384904962739462473258,
  6107588007484310585033234428423505362104411618864160690077364166088242984848347437713962534382182487288409501609693485053481463450296104170031,
  14688184845942469411774862662318039947194019476085747981884413052122278542427281674166945387738255595457856409081778847190666188032145763127596538623728127242027232363768634253523445345472467034099444614452657990898068692255130749321869510511774926898772,
  17756925903532175421176107546665427091908686173676323449665310105827043891634433781627974947836035961514977496018757831418532526207525307188608779938396050262234590780797932055062460224993976411368296850527291366876293343182343801373272686694723601548818044187666905510510069340,
  27212409766649053637203671971995850401458020152796547067126225815673341593341399479396309945175149335816461203512751269837742707349155804266904050603572736616845478020658241123987895396147276548736649188413521343476174047625785380534606561316736168327332621604498982272462861178046388126870474550431755179026148121986648305297262190,
  15681496209631033026375163011686885155936764204860644356461780495547877873583617176789743058275426899490,
  32897784780835346896630830200456087189174464424484146815240279735839855570948882891162480399166900009297520330801346586215282806946425894954534716935755577527117564113553810509551165172391519138282548178815456915600553952244546428841161329567705147806946703206202277576955768687006123257685985243995494579347233154415700422447922019474813177234010879383158,
  36171496894600791675352194123849732802976995825017567293931406296914867733423094741478535815815430760661802537006121006448565843573837043479729782591172459071797486433355281214670281586915271544300703778775096796994634009382576548084297059584715616071270930710670497752530131506256298412183280233283129621779921931758551252145524467921180837551087655029121807244330618,
  1315011655462122298926962156825307421912421311233874009676466973799762951716994787625508793520248171730498843773904000558326601671721337464170913472102840709261737897205111141413371972088501300873322465963987989723274342378950210042741843445175975603791941343381079,
  33128930575807676220386444666598408314693367421660386803581188562805189150002322926846724632849942960190702989465457370482136489787602122538679412681264709665987652600486121770708366905342498679227146184402630632625736,
  1108709082382582756993859793200579998194496389128417795637272621109974815582550649758222662212423425955643742552782784461404602646662651638195096627565825152764884198747054259298565992099447921225826932646527429862662526729044671763065338696648382663476856763949872545406902875,
  14007744642202824936773252309332649517018474682726654227600697045996804500948259311034173648479450618699458707443232972092199993516141641418167858887299853145637603669286011346048413612971764604034407497609442098745599319169157696978618801184578130,
  46953287423584490921195326834075903057418308475335945397059164826190091583316425087015420507582610865653873943960466092156132248164416670404968341830492701579244842631638732460531587069248650616448905257449035900016792468989959103772328632124589437897335864517885552604802566206241189827849092545961894797180437445625161405522770548573124769476235378062961414365586266560376070683605910438162212756101,
]
def zc38E1Chunk_20 : List Nat := [
  3641556210735788404513288,
  3645101448904536998549000,
  3891979620501130660059502094044120286670246463744163522445060905222612392377562700316,
  128714995168990601883915087427219964991334081200656,
  3891979620501130660059502094044120286670246463744163522445060905222612483637033047580,
  17655795121519186038117881376879791125661682712937767769305816697322915192427198660354600695973201342892551221796276775,
  614542047552424486142056584597091001887677842658634757159897116584221016251297335509690678467975166677522161082295513892409186031498807532470962027400962238873236108478119527884452420308699299932537791190380385551943,
  9651830167759777737354034843890244495774066944868581264852500,
  19523946976869892818502500635304926550692017589694776690454142731966512634207606596797791781312668269902722009439304688152032034989072972013711575283537883474584687840915863735407075631226045048911607572649659048088245071226544705171365227486335184415826279144448997412562488918548513031776,
  4279276847808216886952982176881114223707567031434744115385050183227446817815191676376185986614816,
  5688134725444603997508160272764753733363144410219683117330497326774630612489626837276999088748685060338355426395559377170502985455148,
  7560827737924044882070621977817658623712970709472946226838844959085335113547549609907230785595664618132106196049726867010156691777914458459824714887988584694158236583480,
  9140479870034848718566264361681140775368270961186893736980165663419951490475408248585356645906719830631119421216854666239087224907551171088950644674780508083424892126788944854804566697437042240,
  9584487820201661326576851458019012617945055980830278726133464957936220747068010288735884740936211701575988372233411992290082164666916342020868815060620885359120824507943760881262290624679022394177090,
  29920360958235821177941789028824211699588399300850275554003273769776438321922690093890633215020807264679679365873513767124025259314681438767852084252586407753476636674853407848378233368195214223562787245842134248596770660009994052518233942203728278039414206249014528991129539058190992410630526223733668175107787514039716206612295679166593899122,
  7928102506121443334315805767773804122472458869291912523891064860669755836898515258124576692729424866668378010048209571102814849982011763402864343418653737102211571821058202170,
  20963677931410033814778930755318708725243725046277449112723993349222139685738263002051921441835929088453123725806444674984799440530440318922586284455915296354578474412372139736659391010454453211631313945866975294741127591518106535288304487249247214958463729905012413890538814456215329686232740076131,
  22667734150684948456790178665684909332595740174676659209917501513246411422441576977423049769431788255257316799480826773588581642000657679963357108439189874620373756020280,
  65443331191670633272680517288837688031699561362935771315350244550175280504606831149280581753114691249585562686243017325339219148829464559141560527892943489855218045091544117806664959762767165191953610138858628019738024976179149208883597917104685418129527125298407430359951244560042022928044175629062107265323681928028597885580621917762468838354225843245714895826139870390389609005971971801050103042622069198070811791730455774781444029750574739,
  13045728804732509829824094017346063178981165106153724927083306988698248286683353885108766749947751517127695220935375403698720031898600646684102582640293848836456987698828812079549220961492289420249320098766537475162743888021593631225541199,
  46953287423584490921195326834075903057418308475335945397059164826190090482351733810588494327999950035896630658310254060048114468388715805939049506854906789900690982472664475310127286204935131780291561150581745887115408101263565103239722708090090393045809487760271890890068680391109078562081961545907576324417737443381001632696975069575106033480917030984370910173030062801195455223414279813785949215365,
]
def zc38E1Chunk_21 : List Nat := [
  3391463505821189,
  3711681004048472014396715458660590887600367153549861787521008731614544652142106,
  3624688480516086015905721200671158997966206133127364816558604040390450957849,
  6254170119663934076981734104552861424046897989486486745863272968071260108021932832495865364176152814398241145592055182632625093105001992111616560,
  211956663343163947357699902386933291818514213924379266105706276119806290987713152319913405727010560297269133821614630,
  7560827920857313688396540159623550802148134489812422801111267717011849967996627938027997983862450236264070443753954472591175004351230392097039280923042160109213817248312,
  12149781738158790278256235045326762234860585771152529409656669620722241016295990140166691258351099857504845372284301802082040104719287873534492622949682526111702637027403699478293591866170112905987873456413758727423186230126315084,
  7560827737924044882070621977817658623712970709472946226838844959085335113547549609907230785595664618132106196049726867010156691777914458459824714887988584525932955441720,
  7560827920857313688396540159623550802148134489812422801111267717011849967996627938027997983862450236264070443753954472591175004351230392097039280923042160253249842579000,
  10050063900555777444747783478386522671587091681615920502901953385366022830862764350241700235936832162403557141731809432522633688563461566640588851841669744074969479517604410590178588924244983601981428860484,
  5688134725444603997508160272957371791868284827092407051682153177155921495028412605426548082446127792550809010150560002343791866419756,
  18619486336222154487291368779101162070434377533438023376502033376237201586457626585351076999375827675790829845317759360560161897998110200077818987292048326069652418412064684822083810533246418355630515363618532694055830787812331470886474110605405928840020505501745965531492541479781982,
  29920360958235821281571742722773505362424490821931543704328155285050349148784087584480915721627345763647442515850257157871507495558943496328942119043142134918802690760758773253225034705485497377806307962697791515473360907323858779392193829873562462329324723814680896137948826392285678231107577240019985482058075301368031483166463044338214504050,
  9584487820201661326576851458019630099376386335324937305112965301613591569800081131019706263269730290547039953979297498420635292987078577455360295264540986515801304988002670755858034667561141443500610,
  41702896623605037725819612534362248952229553533875568224917142879872935952036291427614584328864522109988959871094364171327230711118186517739880434349435440716316007049170686961123688072534945603455312923017066563562875271262781280137322996144461209253065385867660608427048430728903854995647530436978997241990961482435321268277042588003585797966478927871789373181309675181780375946921600,
  7383620837816450124900607175914388264038096060316928218948715236661728319617468172800332952970103236537778759420113238601772906241949427316770277375964203013304449591,
  10538255804589174848841886249819341713339324864089673551967746849229634618729702294111104305327934623705540573763295198371312146380363996836002637265237192700370867433538830057725534378064703485776567381770901062,
  23603003030053329948737378327415183256059722168620661505438257250302915303447295295369244184470777145718834716126933207915784403052364176991895979172629511745782488535512207961799494654169023724068905115960038911553380449694178215082024078565465316599723987573052649048826745164747619484842485736108885801267365480,
  598437407126254831223977951775977220137861101588370117696003412317332058683542582249857874909143117948047581658906878560281616988389361746176306734193921679449420462167918267642057496247448942679617,
  9140479870034848718566264361681140775368270961186893736980165663419951490475408248585356645906719830631119421216854666239087224907551171088950644674781895074284962012805065335688984325226763840,
  27865507601048630659085559316871199301807957864339405559554447619945426467114467944391438868022382553436625813146448019961741680544796301611914203274866966184535941402833774848531812106363383916351951582759605561604157685330662229994565442113677982396156447647366173172997281682843267664262735869434484938098400432163817896787605887599,
]
def zc38E1Chunk_22 : List Nat := [
  3319499620868,
  4487146999967348777994032081656918585724415865138807355140799121302486525950277598453346715038121985570,
  3891979620501130673539475427698300868550492402604376746465154362703654264684689314332,
  3711681004048472057790261453212166661587741715365045092217067219271118762285594,
  197400025411661665288451968121280234138028895411993624740937981866119700472534776031890330581935644426750499,
  7041569725477428816628214120514272527907168948848194257459852580923447355624873133402315884700464304782515804985495724334544506251095227987542078758629188177461,
  7560827737924044954085346611458668741169102890149349967230404900270976911208295537911729685526365463616835099234504602564562819835018838653049763614921657570412749391416,
  7041569555107545929095355773174817323417375524968790101668653040272495815109042087483434738214746693272242505149661439480405945124024952258751462109376289596981,
  18619486336222154559841582100721523977575219785890918174115475257052720021170914440766326569020398630236224656364613727502127681697914943718449036326527508830353734220156541165094254208608935086562046583180770000110922379443661173250662033266463579268628096502932262053413890937587294,
  7560827737924044957358737219354809035317357512435629763850805905239180927907943492344103370391191473991027608925908703403863946677472736162894158082863539841678482343480,
  5297488277260776606861651197967465773102161313493183862121918403688745102871593651759017335666462585842990325904041531065897,
  17756925903532175421176107546665427091908686173676323449665310105830041555769862616257012427471725689998333226067702913827274049464713168205738794627367390611374217546143833391938046046676619142907018019332626898878805076772127138146029006282565833069740317388282238601909589596,
  29920360958235821281571742722773505362424490821931543704328155285050349148784087584480915721627345763647442515850257157871507495558943496328942119043142134918802690760758773253225034705485497377806307962697791515473360907323858779392193829873562462329324723816614079192056368790831600262895563250108921946756894184361125038951884825700979443314,
  27706805549258740305364362265052257699651802461780303669996508106904281842120380060290097152896941389259237309339752246666270570050619271513855814383076012401793820285841966650,
  8313218013458798536930481904566298947377875046564851234545786220530981895750837505651098391406988893732945226869850681941235790874324374695864299885651736838155124594682195055693372,
  13358826296046090112008516973508485486667286273664783931857903600868920459495058525590788354559134371407455138393275981111126987370719907454192091660708132219289629646261993583658608008131390163208418313016663668916367603310313630894802339408,
  300762124238984893518037265492579728646346416886862869627468499584051770975952057738712890938662189344367647271378675435866949162,
  14688184845942469271874097334341736012482053355353406953491486810281009829777419794132956985315198535694051429897675006314612567635557840090698639542926468901192981452450359278476722446023801566524281635971925179956760521961472477445348415529215304906324,
  60948851696840145905514809959067021889319718310280859497713173925713629937220054384486228477627695429384662531621665430735575054388524610034184387965987708649321393743683406879029814866354978262472479799275648732134736607211687330620092894688468863136860194843454114958714645994262914726748158740458491433548538704848689545608211790208515578051169255488115903605331963729678990309184578430469097476598580637623841253548620835490629264,
  14688184845942469411774862662318039947194019476085747981884413052122278542427281674500714255792418463555721551356486227244698663029823239805926822856849164748891686281274640239835923850917904828083402827590123995111071974364818421441279234028172807767636,
]
def zc38E1Chunk_23 : List Nat := [
  3658063713817151477384712,
  3649828431581422745032200,
  3711681093852123506058962170679937080796889724592754075156576342716348967245338,
  4178981296687711814520602492344831925829211972555267171370537425615604949012957475806542138911,
  7928102506121443365207395238522188241979527967009772506898988355139648577586526303510260310461800485096525120461528841933507264067173715603107965041012485639465139514627856954,
  13358826296046090117792097560942912141098688009486331383164960323611406236801918926616248643797868695312580231913488854854430409137140101224647363294918623893775659346844158284351746830715875569707809071093989802915049760241191532182584824400,
  14688184845942469360901949813510792299957164108914784183360628505703144931976509955636973785752669230080698398739745677207783283590456836011151283467780875902492257406757289325265317227507516044140983192372626949365376265354421035678528521968948434962004,
  12739969535871591630687591813814514823223794048978246999104791981150632793736319662116091866587456000737327981315232245708857940145382030873670968845349885948307407552651517947024733711149363550409780482598668814300320120236892013357646,
  25951776281975797307208702060695505525072116997524783198477006736443845361081504325294710289873424933529797385361825759523662171453274362348472272022141701204973494863254700560710689215160821292849949819946467213162288166782881838328275222970015335006875190198950498829843476715978837403512914059323924640869873149953898972780,
  14688184845942469418133976768381740684180451742198506172778847775451292020975248515043994514985737982354855522028694078229357673922809182406889852587771408746143084526938295254678458851370243393425100933361280020890947451536818016057036462948273120433748,
  197255156139052523909492894367394745188883769817692390406901974514664694603485192241895678382943334222370,
  16149830029036980177967150254212744668537821938731507043180781789333233569568494764332183356120118050965477983543408221364437894830837802333679787468434062113627408539996058209965338571560104444798422047240292637184807839855609289883185198340436937106349050053007960,
  29920360958235821281571742722773505362424490821931543704328155285050349148784087584480915721627345763647442515850257157871507495558943496328942119043146675081657281317590536915905943793261935183128430054750065245457094885934202396624384921419026871780526578769295077170619723079015115797700470711784072732685337769057647114581536744065644627570,
  1243011496645668681364389755753359583311218722921524305506451011105746306356143147268859903832621334851769090243143388010827814912893189367607629908295012335096477459927627258429819049225838849857184260664926277249196991452309207602309413673311825,
  23603003030053330010050001944589719309762752118902271273039105979864287991359707925204588368836953077608586429409429259160626289261644452764487985508130103113521596280705181596367029047367958292019090924358334965737590509901856314029859801006378318261352487163284488566297977244122422070938291759337288308329809512,
  8313218013458798594516578633994086681348809144025739203225535369183445700833006638999338017101879311737794737558892449933979824894109657474704366181566213092114154626578626673081916,
  363599097554651740328804650006195981632498569136202143790672085058248871997915549436962700216139198323948071587983005071257654116103530686194130658264626,
  25951776281975797060025445480711012428447564937490416280510320905545192274371596634435984388234285800593055108350623209670313557323977399209510115220567268167895221219611800180429864094671442231859039104967560201755593153108270064559507224708423784470384681968877122376503497547093738811361464796214194253765071295129770269292,
  55432657697420059690116258897493955272984492976575765622067750815143544911934490650752403305548519192038531884119643501194855211350408908432822852742890707895022745782337921699790799599536492917170544205214945333986849261429313019671183514845751108747990833620364460292616646251429224072806536005790341217606090781235879645108471047279615487488912457570231839123516544306999133719382818563277547056369475150654251978458764,
  9140479870034848718566264361681140775368270961186893736980165663419951490475408248794376946970127448077521235193944562290626741003265956324254003204666845531174446496663506692213004817032808000,
]
def zc38E1Chunk_24 : List Nat := [
  3645101448866054086334984,
  56541605959990569478,
  2792358501041318344903117300271134715943438,
  3711681004048472094749900907893385929614668077081033772185437763594890436942362,
  17241987423358580115349493532109171021153987024353288837212711618479409367604686191752539742161329436418507052535334,
  13358826296046090112008516973508485486667286273664783931857903600868920459495058525287227337447125678825483563816104694697665934683887610961025110212838742192641104669536284066929006572056520812202001811285897921059648699388281556204555736656,
  6254170119663934076981734104552861424046897989486486745863272968071260254670247632439593646843575167347723470350453629933894795493637180928651824,
  7928102506121443334315805767773804122472458869291912523891064860669755650999690979517572451677817356717860463122263524020995305132985368851507744505552818244230007603689691706,
  36171496894600791675352194123849732802976995825017567293931406296914866885270748084550855868585692463522546113199842575502306322233851095786818048834769436792136133296635549011808587929003167879667566458093554285293350250185450324682914230913860119677034664999091037283423401316433815121476898915962013909215690884465061951322771474582966534733207154871279621133829754,
  6107588007484310645850489588050106158671721272494664903573183088266865753714349396676341787410257269563156695242958257759378882196814366946863,
  171091575055942506704877241446335505913118263576988872310090995765173958713500601202204,
  22509577779820756863343599631705458885249826592083608155668504000002765543497150123453062822478792991207240531851963392351099084122317577563383695850574013832082610355897270193090007451583141386227480970875776981936843497837916622017031441848197748355262898685466276259189834109397879504004129373083821672038,
  29920360958235821281571742722773505362424490821931543704328155285050349148784087584480915721627345763647442515850257157871507495558943496328942119043146675081657281317590536915905943793261935183128430054750065245457094885934202396624384921419026871780526578771228260224727265477561037829488456721873009197384156652050740670366958525428409566834,
  66632307368960887701955030583121890883332880974413498094913969734783258785071677548915169258972408308351839485248555731368731437608303545034564806254118584117548063907880376014635172197694133020770991558659886433291741903937361750534715125348740728537799666927917169339587648372048863839,
  23603003030053330183767942938707141856305784084873231546998544242235933876027408339077456534358357938385578055893029460418482546936572671003474059148360844402983238510891783820499232719044016116083841651535218331136959746521799179030468530719433559719032291879619016949900830023668467084409823908224332544109925992,
  41702896623605037870258687050880406695558815142344274076201667473403570291700465369324882967261493482410023356488030366550795328398574449055231802027851223340574198272548502768998252822961332921835183844083355219794277533881196906251403860928184306328396694949704837818290620094608779963386837352242074143109732948442537675743876359675669381304269205750357517599202861861676099995436672,
  338571601039898164662400300935395715742741651370101489580176140767596858342920993895764158842279482556307146638326421534754730038553467781983749905150011762749216310,
  24169475102774609867507075407273147654205155500667557381568775424310185270730030382458106044898075797216086749313979604905763228725620917239701482672772620029649903270985745061589278368904667191076128841347582826163240851003928170129197858933754064580783883080703320332340428183873872096986942734768795085852101032553,
  10291266042180278476251463582042698796485893049499478860294602204262571210322758905268886843856208693486970142882111269448678714842861899593265319464608730206751983357317126484551840879201259322883465435331141,
  24749542505241200740059568463035111928054921147846968840100294815486760483819488836178234896382643171884961436234181574031621668732539389065752889929441614206078108986059297388265240509038441153632004271875783492308919700340804366396110120578471106336465510126104523027369975215371265894361456466368194499336121985533546,
]
def zc38E1Chunk_25 : List Nat := [
  3394765266128389,
  9758619049146911407961855821758464834668046,
  2600586508439218946642351616514571,
  197400025411661665288451968121280234138028895411993624740937981866119700471243040133121907441752504543056419,
  6876532935036551578738490352064719265534344676609564704550637286058054058227415169338199106152797172639175590806148168295453619385835183581584061287723816500,
  44035901991778456429313157608128399146008585196971158611486831581053626300227984454711225721707289407709222998473125624766909721665097941247593721312878434149750220417854994917948248208257462128050458893934768138408169599456078571640915248773196563875412,
  13358826296046090112008516973508485486667286273664783931857903600868920459495058525285304842319565870125574778813140254367949557728219151018903450768974396804081333963986755045036825463055375151653701921954177844139055261157105385036744492624,
  7383620837816450124900607175914388264038096060316928218948715236661728146485696527657632205335253250522409065740428421665909984272891067761469394439414905611640008247,
  4933670421373822360170680282441214621885581754834443557046552178181835853386974710313106386162189554791704250287654,
  4279276847808216929564545306698770819878537041676663554323188524907545760383426129524371927074336,
  13601529806603485851678520356960103754760063229453023095665561404788685457149540701724,
  14007744642202824936773252309332649517018474682726654227600697045996804172493467288624738488915127973633478544940703119862830384751191374855290655652178986556184470676902723833081926370721318703349635863191112894930507209364898716707811941607802450,
  9140479870034848718566264361681140775368270961186893736980165663419951490475408248585356645906719830631119421216854666239087224907551171088950644674781895074284962012805065335688984325223614016,
  26574618912743216442581710910152197657673847805465373823560687931811849613264810812003505030257447542733258990175908148107440629507145848652649370701850443619204331871636795483124299699613403212995484501750891244814463847205100737645029817713156475379673026602795408698904763483260538883983533065080628052526292507502490217555565,
  19523946504490481939740446792846172719014153244037291570396962973514251529590242557408326880604485388397905184734485448992826079280798612273591569191132625584565467461583018439003786208931885006989789758615737087331267851185988291657397447025054774733771732246365364950091561885910804994656,
  25951776281975797307208702060695505525072116997524783198477006736443845361081504325884428834709326446602445322960693178171781722911093694522271006412956273414369038048237521689438298416244718685850972787992174821611823806227900460397061086129240858942107120099411299112067718529462206431385349318538866224666928217560906204780,
  10538255804589174661763981476567443491913051752267817082485159872100192916636468531308458337170105989397116126131902303720716080064795071027006653221718143625094617926836075164455828611355401604942554824582371910,
  7560827737924044882070621977817658623712970709472946226838844959085335113547549609907230785595664618132106196049726867010156691777914458459824714887988584694158239733304,
  206787027933073091069447,
  24749542505241200740059568463035111928054921147846968840100294815486760483819488836178234896382643171884961436234181574031621668732539389065752889929441614206078108986059297388265240509038441153632004271875783492308919700340804366396112053761525213878864056048136311013380064151835964713244449559923979921117484750472810,
]
def zc38E1Chunk_26 : List Nat := [
  3322725044740,
  68860101528798446280161042888656395,
  7613951483178448499391931703818,
  3219370086530025389101521362621661215905940827003232724194836,
  11050162118552898644571755581024956186284349106383642183260844486287388477918275512062510877832300918730511850557651816490797597860452018376499932909480440766878667060520159525877953274522218572715730991524554486056520,
  7560827920857313688393565134587182608967703160085395278577321694504841213460105741524500999694135725839833420133261759541328259453181024571970895034015940540835305621048,
  8313218013458798594516578633994086681348809144025739203225535369183445700833006638809235160721727725677846520936195398680035600507427417222925800774448266633303284845901603453684284,
  4487146999967348842109701405709285869013290775894130513394721435240763980816599959706952427334416733730,
  3219370164422276624613309620775520404169816020925155929757204,
  18957765657950312467564027476626538352006988403099067163102838834393162875714091276778118447225864779020553323353058876551337514,
  21856815706353767790482402788939994026325641335313151679947182534055542071826530704888216749813024177280729606988283485446290675668567222747399728,
  27212409766649053542952778142375074548534393489581157658906953447309604891345488880588739643845480954659869317650658346905425113904749595137993386972617743370825916531296941546659794192414860138854043949179080526479784257398927413759333541170822205673670015312487776157347932546630578171785963227140938980818568911840970042107319918,
  8512735245781809760784976521209944761701180563482356944102948218043848397652998798335322129512324415219501811260305868732395340691568289254097270969922510470426125914476352457155478077,
  718289602165360171959502009654953197687822727741754970411483739571483649018630482737493017331260999587397230376071670928481722328737512979428627708934903249389525514359474214870118832701,
  27212409766649053648985033700629518262608398856133501367720056221217655563917715414906606510415212613359194548597926554956133395066656713839806811111286042798018825466330696538229356092844307650017856108237476291183189448980318522406240673232620448369094980203910962122600508309551305700816047331233964615645214461858757832417612398,
  40050419549314443819924379211562786724772791984587472869730401909302996205674569681924405194736377989585525138538697686165902194226032937807835630770261941526338732759163914555231449087972604787818583721513101629724164037284252496911827293776,
  1366705594021161135746943656949275456627167182041813111454545871289680174968942527030851841578704304931894592086521226174756853488132438291202481207346830617383926705968719258069558560671434746445532331571660179209300459660610455124887937484751147684432190037,
  43728656529993276038389026032831429557333056326337107827010718012405643688842406320002390377223445136003783585792644005313622270141463546025612862343814525912059931575066284133403868368353002686394135336799894726742386963362887300696686838438227948080441632331685557506005190134881804537371299753264195907253070978821219934421017600640435662744816592488276667999711867621224846476096096158338,
  18183092125216947812345295020235863252556094195728461789336952356166836055340049467500894301548872443572804322892456518732784269842455592569901729555825148399530405734689883122340758680031905699625898728274778524343612621763335043005973422909007570082822766050251532914078917550685,
  9140479870034848718566264361681140775368270961186893736980165663419951490475408248794376946970127448077521235193944562290626741003265956324254003204668232522034516382679627246970843443346020928,
]
def zc38E1Chunk_27 : List Nat := [
  3636825765946375933003272,
  3653374822637591080211976,
  3711681004048472094749900907893385931001658937150919788329381588007002958726682,
  9758619049146911407961923919643894260700686,
  5688134725444603997508160272764753733363144410219683117330497326774630612489626837276999088748685060338355426395559377040760608135724,
  4594838639138101004223041499444483427224291260200034414461396800523470950673310747661726908909333455182371,
  211956663343163947357699902386933291818514213924379266105706276119806290987713152319913405727010560297394478149273126,
  14688184845942469360901949813510792299957164108914784183360628505703144931976509955636973785752669230080698398739742714613287233520865247080261253202743799376748526627305696625673775781726044985447645696158333086368015081401420604298696829576159382472276,
  5173328395762477155138331248015103294045079407708187365353435941102290139523040675545915366861779868987295240140665557544,
  961651836618885068498855343486157036358375265202110163500059098187397826544695273036213406362921808953999251855916996901099509173721720625516073122402761375712782787895811664832251476706319258067254031197123647723096316893916124318602895844905807893711385173,
  26423268841969628829145960733809249031044019647841657926629689065714340955944011725233830454262482920711592289085905301923281352944364533923072594628073313126857152923192,
  11315366009398168172850411229481539641760251812188761809978380751174349677633585697581334864902885329429452082652602703046847256858404434319772287059733595684715403598382023158839315170415514693611491992781483615605943881,
  24169475102774610097714422327182726492241133933444305507910444155748789534979969566580307515998674972543907652572442943390255535869882682257338122916106745451952827794816459772949637861257447673084664773646783699108506659099962459318695079056207968697367971323980640193534948499562566372157604804656898836061065182825,
  668959321608171027116013699821152908436788923797900760929550733018185616488224345014889740693625993642394645489819041386695320092828490752194661376005879835588415632359194044986,
  6557972687396729364258122721565929590205807416348022523831453726681617433156380296160554768461309876930003553147986122842417634077088585354880063899186,
  9584487820201661534068854788195154834120394108549728412147793216750462100882217631692185380902400807682177221449653049995779364754461019684419502146763267750231436410306154022587302931196220067027522,
  1272843772565164729717135109891440213310687972271640888838605835372284217708690582803312541524604246888211548408978829323087682470802625912430213026094092631138792918965890312632134706407258982253756682920884507903177719247164628584764839601471458898,
  52864701936168727052819223074434329986841504146082369849558541638539391063936988054533325687710187437385532727737101670140643690075888286625587234441307912147070629095560982102561364527634169498735247328396103625917835979332122307721465043659050885105707154064249388978148456409861669316445685452005805924157472462235195824798992482392303129027826100090208641410758617822681451550474182291862683739351019832876205706,
  31373772412143084549728356987768803112607054626245996739704338626818299882423029076367623678613647225813920574648190005255009554056047323410932039456261309190228695424082445783531429655767718911381011426736199094058375740509922544968852670645884736228571390575587400149172973627566389865646390266063657337264240244238717658998456329884597349422996084,
  8512735245781809760784976521209944761701180563482356944102948218043848397652998798335322129512324415219501811260305868732395340691568289254097270969923802206324894337616513713236080189,
]
def zc38E1Chunk_28 : List Nat := [
  3649828431538541786307080,
  2928000036745311616961336187725156574657322223120,
  5173328270594455291815099275272214264835600711263424572544750297454948913909029560969875258176513680444078963011667101224,
  6876532768659712863062142558316130436992362197783708776299576495459050076534688964167267275355060818160333731901300988100474651009840414766359306802296784436,
  5297488277260776606861651197788076226937719071488532346981109424284315307149316032675094053846490625607180806245244459407913,
  3219370164422276624613309620775520404169816020925155926607380,
  9584487820201661534068854788195154834120394108549728412147793216750462103576681432656547116228340557062138346595363679494758884286173231893096383901563174476910371195890414418870951634046549162465858,
  7560827737924044957358737219354809035317357512435629763850805905237904534557694617139890906761479731830290655194572937255740056302631394156365326322892973185017627810360,
  155606881031364998038841114472539180417805494877828180996302286134759659032,
  11865021228670693548919980847433883723285585590124322147315454268778138125140961852005977147551571139675433452131312626746409824617584094253044463204427284102776561916604986286721229319773567720470427375474498365757940714569291,
  12370519295112431656597000580368425066590192026936186353667624157634893336,
  7928102506121443334315805767773804122472458869291912523891064860669755650999690979517572451677817356717860463122263524020995305132985368851507744505552818244230178027994089018,
  37928563527752919863140675307368298213585890282360445850101011704649472714391290873504552080031765838075464995643442640858479834058365512201590202208603488465734388726154301251034016749804659987254673435076007344568711525251154107340467857315909572381844108753744655971761365436828899282992173308817334706469623440528914574095220588209658575197655748332989878966450699372156,
  10050063900555777227176648594444395515621216695208026154998023636092117692822019578475118171949572160659795256344220389897682654901796868897447908469488506841871530222087544233403268026653997178068564389444,
  4279276847808216929564545306698770819878537041676663554323188524907545760383426129524371930224160,
  112918317993479436648615753100719893792670826079098887618977771097888061485201126666679756926889260442016503987933152904478343039655146145737288437269734622796988741872276256871685084778378043096188927076462947487643165109106735921301499709258192133983596147131241808282520762468976385100791242950985778808892195724062596348078672455956088341869654171362012943722167099155145265159647405602660241773861260629006816055988290967787099536127037826678118290201791415244836967636714238162963685526061076059836959950506,
  17756925903532175213578531118004083897434980197977311004290561863888418025671966588434549894842751180390646521646147499946821832836632727343579563922310991921373270794087908617632882960254969897701875418247466015773028513775004883498598816411154068036145466003343026375788040796,
  29920360958235820996588850632957475511390803174970937880591733214757712049333437885588904958970136070675043829984894830201379798571310560050630274490714368862010157230055399316284579134673880764967129037504095760241941554019314724994233049312516875856145780730223342241536840820953542027827721236353743130120544998054431521882750698121590741618,
  37928563527752919600407528578706306242404530348259373299406534594190376151678675641981798240980231550476146711913859645664868399490278387524642905183718588434102572713714880552850271039596438412196067312569708623409859724065887074466143991168750327610143549455820205191859127431720859553419117977982515511834010304631117838982331249565165253369660406797558757074948105176700,
  45852819749594229574042253297518088899738762107104829934117574066927432758397613821243119089514381615889459604150333398986382914114941132933453775431209178713079028915227120979231539612835969288185987118361393628415202434650321648619053094474640969523608353116073747826345979666542515004922603287434565486824258581116024686003340035749990370160629179930872010234248987983761515427104137022055384708,
]
def zc38E1Chunk_29 : List Nat := [
  3399167611805189,
  3658101805313377315067400,
  4933670302004294673743342662117208733401871405852722713989973351912449755392531728522739792450417376981618224268838,
  12149781738158790236175147832693590949271959351518866538147727948332436364876098310581294886195617676484420758548006835317582119953432837561011629985510200049345656632357904677963807573093603491794786207896251524139358033455089228,
  2792358501041318344903117300365692721174030,
  188117176188519023808949369780916924656757135074471333132379956188260146848181762694150788371973664,
  9584488052097129442680914744428918314536174114992078276085463433955637406741673441586349589037548574534205423298368468190308074225246511220908969758392240131111998067409908396788028603503714859222594,
  7041569555107545999212877097870045374443156190622253123531868593057528636006353997755694116243608046165006845439386495627220772488630743842912210452270669263413,
  250050617077783041593137711811177063668230400311646969676474668631475166292795758657012389764367192390838250132527560351100045524731436,
  16149830029036980338781588369055575829019572427583694630947654818846036355619632611802755574314069913886275318486390978318908890758414636019592451493154382191202250260433255777262181389659106489299044121099394399315596457145836100549350631635732229514366379108604504,
  9584487820201661326576851458019012617945055930550998988848725866514530872802790494858510460786936046672852827357918542470329221094460783137370432371323689966537412167834099849882943262711819879966274,
  17756925903532175597993452168199085207574310738016075966149367535318520424895879349239017481430257449031758434798928060745726279836290362753178985547107205178319554286297405811831635565031883915697064615324795418886943469764377293517086411947500466128388435491758773490891621980,
  8717040891680573198817778382540522974632398571475030996359958605126359635398528181494871242750169441711380503138496308807364874469154264183572618406097149391547620475413324516207119390270,
  8313218662871070701078044819970137996439944743971002707516247161543181920729818062481890375262342885756133512056618850268703100643839914018000488305783571971976087113065609405608508,
  392686478020406820372935069632120689735229881106028894308321636551050830273592464569490930490329723508707915108615484571570807327113019426644099260311673049624539475148395407737942487287379745344,
  67013971140270727832935915534979789787886104140958491304893281822065642063820487963308089586910341724555274959218326969049760983683883916994000851192806330413345554082857512688934850287046243346832402177521134535208447025993230352099286469700009016802799504412025998961072244694983835183482370655336272770336231545631443569745478187205508035438079107775811484135329485770633574382957705684556352883137147972218568776606175509597114327901434545812,
  14688186082119244344811040471927909851622111188007848918287304218190229285778787758728726964352001571760579580118258654996397834576895004238297468845783777996735321921458252431064673781780857193971827545605337768428924691431404804650852615090100560959060,
  14007744642202824851869675955144630444032719951012999490252959070476045073922340449974908009900618488763470412609968338602086585965374369158454505651728689842713941873609660878098134704929068996994949212171903925141267738191722934110044135421101650,
  34495827574349204588004366613591906791411502443460788799171982276848553876042092853805841733433710416175501899718028507848124938043548114403116643444359965643071023678537564095574285399793758948374494143295851498342959210983253154066721209943186550022818382935192653369868342723554626011196830380369924550460152274147087856219565235500241764996541753087370462840,
  17756925903532175421176107546665427091908686173676323449665310105830041555769862616257012427471725689998333226067702913827274049464713168205738794627367390611374215095543245599927344274183077173074625219923667953607751252073225232161018605501571937480358240926125002039434499676,
]
def zc38E1Chunk_30 : List Nat := [
  3327024210436,
  62168153206138414170318227642890,
  5173328270594455291815099275272214264835600827881462988053863141011275266105097406191115475660828559137268846659664610856,
  68860101528798517839066084483798539,
  171091575055942506704877241446335505913118263576846644908204994705671389730841987429916,
  155606881031364998038841114472539180417805494877828180996302286134756509208,
  14688184845942469418133976768381740689669171842368289548726259088140432998306476395484214238032947015902648471921799714012228978675690576314877433467982410906903202523016289443824184626789461463014504508457171237293471791730831027915861330227828487101012,
  211956663343163947357699902386933291818514213924379266105706276119806290986326161459843519710866507984629648835221030,
  302292647195902654671582902202231598107960000363575303153213494530392007859820773789709349715079037171838143084114504805304740801366608561437515855028039976500,
  16149830029036980338781588369055575829019572427583694630947654818845440263335949514839665644556477047570990893688220804961317712366995940683711870188156182611928096215300759255886361549775361284833650381286864534649529976114789025808415203514396293558275450405027416,
  9584487820201661326576851458019560074682957029381913299018871630179648917049570575572963328838871403659157347105511251470026922342393972421980571812356786856376359388780217307665180083618148752824898,
  7560827737924044957358737219354809035317357512435629763850805905237904534557694617139890906761479731830290655194572937255740056302631394156365326322892973356541443835448,
  18957765657950312467564027476626538352006988403099067163102838834393162875714091276779505438085934665036697384904962739465623082,
  67013971140270728471224849703769792544460350835646219307075320667066423715260831175684984093597312842027782478209893205475841844339788039588500624977523708526149774199612275123222480383782483147217826344915699925249754395187825648833774517808426100743871962608078738061009485385895315137032402809852558556720029981817805549425169673328221046418430904251166319415967536164900537357054084621892380745957300918850831523757204633108638534595883566740,
  1114920854423778781285699915092940620955264294795030478150320405225749531251425011246361277243712106326301992964475384046565558326046132901721571403586125520227028590484598885138440211670056027487597686127768292426405287285376963992200363046971481914231133776839336188256724720079692085036809522856911806542623584546826819208812,
  67013971140270728500237930193369077167806546388630700062066961612618319860490871607435026467963153297843799578158150637573069974197529142962923854242255242765254298403184479724738657265861969427535797711294449885236685262543795825533081547809545793398145249258869315983646007222380881278908533265150318696542387031921505224173792780393077538252185826337826878753990568060564585053044879214320963157329457280027464971380153260983820977792790562452,
  22509577779820756600182407265987188023067435424969173660056173984285713459789530568318146592959121243483721180777547939264884628884960755169314622011208368399957653713918873544327740093436816807435676571328288880408777191223236361908540252157603950171139405311145032630421411804387992642499096355378156885606,
  36171496894600791675352194123849732802976995825017567293931406296914866885270748084550855868585692463522546113199842575502306322233851095786818052130736009863311997699813592697524057613853638862510501385102527352781161324639711412793953046823211885466065142237410907650309769366516107403465982572140900697739096307989755732063279388378821346729280756470661096404949626,
  45852819749594229574042253297518088899738762107104829934117574066927432758397613820194577839499046455152039934622467287344483527394838594656873313535500811797081544791694221389847002779022315567795573586436859863810392956190095235330095943920764139019584039814000550033907036517811495978159184355469625477783745638329771667882153319230638491966086256101471568256064517146384055332952051996552070788,
  17756925903532175597993452168199085207574310738016075966149367535321518089031308188539994153511075081403673889084971459845133794516003592683402138564936308816473196900114250722701136594298231739907870499491774224521306595996489079964229757253866072021421770020535742600038667868,
]
def zc38E1Chunk_31 : List Nat := [
  3638008666792200325039624,
  57898604503030343207431,
  3219370086530025389101521362621661215905940827003232721045012,
  6876532768659712800562615093649947149906449606240902239116939775723863516210024225756428986042066455732193035167165637538502713760018094582203990998620571188,
  12667411758195130016355328594297267268188356635582654826031589326251936570905,
  188117176188519023808949369780916924656757135217373266608144735827126211741910164110083635848157728,
  14688184845942469411774862662318039947194019476085747981884413052122278542427281674166945387738255595457856409081778847190666188032145763127596538623728127242027232363768634253523445345472467034099444614452657990898068692255130749321869510350146715523668,
  9584487820201661534068854788195154830538837129226608755971864114156744795668377539286711249681895645344882045700665556553057850069302016177191433851362950102625008039635121122968964900130797100472898,
  141523633857436832876229449968867975638027469354859244897179156,
  10050064494316678199464319904338573043443254931151834824506447465100167197580819243426647308453328802233369280158311786570975307463732323821548163539656963092531233747380006332570157108594979807300818049604,
  27706805549359480771679728560809614118243129011899697974712580863627228343184366980289233885552409601833608282500363594036190696978744414012909877054031993649340012054672574010,
  17756925903532175597993452168199085207574310738016075966149367535321518089031308188539994153511075081403673889084971459845133794516003592683402138564936308816473199350714838514711838366791773709740263298900733169792360420695390985949240158034859967610803846482692979162513757788,
  7560827920857313688396540159623550802148134489812422801111267717011849967996627938027997983862450236264070443753954472591175004351230392097039280923042160253249845728824,
  8313218013458798418145085042471886400675614264945753392499657253893383796718599117802950253155994267082824568636764040301548156594786636153547322985695502761836594614955317674378812,
  35323727436133585498116471412318112554405378502103847730352109851492919169067103082297181935031182645332204840997103271693800016762948024575265967458224472062757772126900852241413856486777937113556813164610064699351774831896907040911899230704625918048094417243285678792455575299192387535027707053230009210541089692209981427586204760104735822835513393230091327766137,
  387580702573760880646449826939620407028621499013224296151550461850865197191424851505441612031129326063831327814653728270562706903992963870645888994782723882031144309008435559727285391702552504061433411560434729226412990375102410581690805419466308390607921987140305528983134431755920658771377987502716210803508536358424529872661262780605960197813989362492284600859100526246838570750356956461560441626435013463765686029412837063304650416050019113491621273863048912495386923564525385094578002432724696407340706701972669475175946542582980918788031599078931131189300729683182256857125103705904946448453498300806153565192468642730950638884269955879710206110663046507825989342,
  799916483147650118419024370948185297114659670013237306975622126203486701633051937096360673096595330319136993254483956697161337568786560032827640296256430807913337903504726122869581390041157803227541561407716601837223059912202634653180253036137683547520333881402468507563094548439631454,
  50415708480995871899835710495096805503319511273301877023402711876389990725245390471343760413160320623452513678508372952339467957048490050486625053488962512930030813385670643524164205069273022067091950656056799420583928813896373545992407235164767363602336584671193094945994737179705486133328297551995651829489750337147868901391467302336513893764960029648952245669191522760749852343180772094898084744657176760968,
  1193851718744799793842210978168391211824187238353666844673242873740231300204107060418087528088688906322195857089357888225838521311565038598111492298804870146899917852616379745850051219240298022244406977140283452751537356339984443850756890753306617319414800445283709362392848896822308739619378260084323,
  44035901991778456429313157608131695112581656218730017798855512201572435675695197799101041319845185230531599120642451402883435917961075624306235067266292385947810923293320468203448756052859340083837178887796698662145998272080231014663601037746923255110228,
]
def zc38E1Chunk : Fin 32 → List Nat
  | ⟨0, _⟩ => zc38E1Chunk_0
  | ⟨1, _⟩ => zc38E1Chunk_1
  | ⟨2, _⟩ => zc38E1Chunk_2
  | ⟨3, _⟩ => zc38E1Chunk_3
  | ⟨4, _⟩ => zc38E1Chunk_4
  | ⟨5, _⟩ => zc38E1Chunk_5
  | ⟨6, _⟩ => zc38E1Chunk_6
  | ⟨7, _⟩ => zc38E1Chunk_7
  | ⟨8, _⟩ => zc38E1Chunk_8
  | ⟨9, _⟩ => zc38E1Chunk_9
  | ⟨10, _⟩ => zc38E1Chunk_10
  | ⟨11, _⟩ => zc38E1Chunk_11
  | ⟨12, _⟩ => zc38E1Chunk_12
  | ⟨13, _⟩ => zc38E1Chunk_13
  | ⟨14, _⟩ => zc38E1Chunk_14
  | ⟨15, _⟩ => zc38E1Chunk_15
  | ⟨16, _⟩ => zc38E1Chunk_16
  | ⟨17, _⟩ => zc38E1Chunk_17
  | ⟨18, _⟩ => zc38E1Chunk_18
  | ⟨19, _⟩ => zc38E1Chunk_19
  | ⟨20, _⟩ => zc38E1Chunk_20
  | ⟨21, _⟩ => zc38E1Chunk_21
  | ⟨22, _⟩ => zc38E1Chunk_22
  | ⟨23, _⟩ => zc38E1Chunk_23
  | ⟨24, _⟩ => zc38E1Chunk_24
  | ⟨25, _⟩ => zc38E1Chunk_25
  | ⟨26, _⟩ => zc38E1Chunk_26
  | ⟨27, _⟩ => zc38E1Chunk_27
  | ⟨28, _⟩ => zc38E1Chunk_28
  | ⟨29, _⟩ => zc38E1Chunk_29
  | ⟨30, _⟩ => zc38E1Chunk_30
  | ⟨_, _⟩ => zc38E1Chunk_31

def W_ZeroC38E1 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ zc38E1Chunk c ∧ w = decWord (unpack55Word v)

def B_ZeroC38E1 (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ zc38E1Chunk c ∧ w = invWord (decWord (unpack55Word v))

theorem ZeroC38E1_inv_iff (w : Word) : B_ZeroC38E1 w ↔ W_ZeroC38E1 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; exact ⟨c, v, hm, invWord_invWord _⟩
  · rintro ⟨c, v, hm, heq⟩; exact ⟨c, v, hm, by rw [← invWord_invWord w, heq]⟩

def checkZc38E1Packed (v : Nat) : Bool := checkJointPair m4_14 zc38E1PairOpNat v

section
set_option maxRecDepth 8192

private theorem zc38E1Chunk_0_ok : zc38E1Chunk_0.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_1_ok : zc38E1Chunk_1.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_2_ok : zc38E1Chunk_2.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_3_ok : zc38E1Chunk_3.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_4_ok : zc38E1Chunk_4.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_5_ok : zc38E1Chunk_5.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_6_ok : zc38E1Chunk_6.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_7_ok : zc38E1Chunk_7.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_8_ok : zc38E1Chunk_8.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_9_ok : zc38E1Chunk_9.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_10_ok : zc38E1Chunk_10.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_11_ok : zc38E1Chunk_11.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_12_ok : zc38E1Chunk_12.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_13_ok : zc38E1Chunk_13.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_14_ok : zc38E1Chunk_14.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_15_ok : zc38E1Chunk_15.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_16_ok : zc38E1Chunk_16.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_17_ok : zc38E1Chunk_17.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_18_ok : zc38E1Chunk_18.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_19_ok : zc38E1Chunk_19.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_20_ok : zc38E1Chunk_20.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_21_ok : zc38E1Chunk_21.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_22_ok : zc38E1Chunk_22.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_23_ok : zc38E1Chunk_23.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_24_ok : zc38E1Chunk_24.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_25_ok : zc38E1Chunk_25.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_26_ok : zc38E1Chunk_26.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_27_ok : zc38E1Chunk_27.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_28_ok : zc38E1Chunk_28.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_29_ok : zc38E1Chunk_29.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_30_ok : zc38E1Chunk_30.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_31_ok : zc38E1Chunk_31.all checkZc38E1Packed = true := Eq.refl true
private theorem zc38E1Chunk_all_ok (c : Fin 32) : (zc38E1Chunk c).all checkZc38E1Packed = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact zc38E1Chunk_0_ok
  | 1, _ => exact zc38E1Chunk_1_ok
  | 2, _ => exact zc38E1Chunk_2_ok
  | 3, _ => exact zc38E1Chunk_3_ok
  | 4, _ => exact zc38E1Chunk_4_ok
  | 5, _ => exact zc38E1Chunk_5_ok
  | 6, _ => exact zc38E1Chunk_6_ok
  | 7, _ => exact zc38E1Chunk_7_ok
  | 8, _ => exact zc38E1Chunk_8_ok
  | 9, _ => exact zc38E1Chunk_9_ok
  | 10, _ => exact zc38E1Chunk_10_ok
  | 11, _ => exact zc38E1Chunk_11_ok
  | 12, _ => exact zc38E1Chunk_12_ok
  | 13, _ => exact zc38E1Chunk_13_ok
  | 14, _ => exact zc38E1Chunk_14_ok
  | 15, _ => exact zc38E1Chunk_15_ok
  | 16, _ => exact zc38E1Chunk_16_ok
  | 17, _ => exact zc38E1Chunk_17_ok
  | 18, _ => exact zc38E1Chunk_18_ok
  | 19, _ => exact zc38E1Chunk_19_ok
  | 20, _ => exact zc38E1Chunk_20_ok
  | 21, _ => exact zc38E1Chunk_21_ok
  | 22, _ => exact zc38E1Chunk_22_ok
  | 23, _ => exact zc38E1Chunk_23_ok
  | 24, _ => exact zc38E1Chunk_24_ok
  | 25, _ => exact zc38E1Chunk_25_ok
  | 26, _ => exact zc38E1Chunk_26_ok
  | 27, _ => exact zc38E1Chunk_27_ok
  | 28, _ => exact zc38E1Chunk_28_ok
  | 29, _ => exact zc38E1Chunk_29_ok
  | 30, _ => exact zc38E1Chunk_30_ok
  | 31, _ => exact zc38E1Chunk_31_ok
  | _ + 32, h => omega

private theorem h7_W_in_ZeroC38E1 : ∀ i : Fin 7, W_ZeroC38E1 (zc38E1H7U i ++ zc38E1H7V i)
  | ⟨0, _⟩ => ⟨⟨22, by decide⟩, zc38E1Chunk_22[12]'(by decide), List.getElem_mem (l := zc38E1Chunk_22) (n := 12) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨19, by decide⟩, zc38E1Chunk_19[16]'(by decide), List.getElem_mem (l := zc38E1Chunk_19) (n := 16) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨29, by decide⟩, zc38E1Chunk_29[3]'(by decide), List.getElem_mem (l := zc38E1Chunk_29) (n := 3) (by decide), by rfl⟩
  | ⟨3, _⟩ => ⟨⟨12, by decide⟩, zc38E1Chunk_12[6]'(by decide), List.getElem_mem (l := zc38E1Chunk_12) (n := 6) (by decide), by rfl⟩
  | ⟨4, _⟩ => ⟨⟨8, by decide⟩, zc38E1Chunk_8[5]'(by decide), List.getElem_mem (l := zc38E1Chunk_8) (n := 5) (by decide), by rfl⟩
  | ⟨5, _⟩ => ⟨⟨1, by decide⟩, zc38E1Chunk_1[2]'(by decide), List.getElem_mem (l := zc38E1Chunk_1) (n := 2) (by decide), by rfl⟩
  | ⟨6, _⟩ => ⟨⟨0, by decide⟩, zc38E1Chunk_0[0]'(by decide), List.getElem_mem (l := zc38E1Chunk_0) (n := 0) (by decide), by rfl⟩
  | ⟨_ + 7, h⟩ => by omega

private theorem h7_B_in_ZeroC38E1 : ∀ i j : Fin 7, ZeroC38E1H7Edge i j → B_ZeroC38E1 (zc38E1H7U i ++ zc38E1H7V j) := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨21, by decide⟩, zc38E1Chunk_21[20]'(by decide), List.getElem_mem (l := zc38E1Chunk_21) (n := 20) (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, zc38E1Chunk_2[3]'(by decide), List.getElem_mem (l := zc38E1Chunk_2) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨2, by decide⟩, zc38E1Chunk_2[3]'(by decide), List.getElem_mem (l := zc38E1Chunk_2) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, zc38E1Chunk_27[7]'(by decide), List.getElem_mem (l := zc38E1Chunk_27) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨27, by decide⟩, zc38E1Chunk_27[7]'(by decide), List.getElem_mem (l := zc38E1Chunk_27) (n := 7) (by decide), by rfl⟩
  · exact ⟨⟨8, by decide⟩, zc38E1Chunk_8[1]'(by decide), List.getElem_mem (l := zc38E1Chunk_8) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨9, by decide⟩, zc38E1Chunk_9[2]'(by decide), List.getElem_mem (l := zc38E1Chunk_9) (n := 2) (by decide), by rfl⟩
  · exact ⟨⟨8, by decide⟩, zc38E1Chunk_8[1]'(by decide), List.getElem_mem (l := zc38E1Chunk_8) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨14, by decide⟩, zc38E1Chunk_14[4]'(by decide), List.getElem_mem (l := zc38E1Chunk_14) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨22, by decide⟩, zc38E1Chunk_22[3]'(by decide), List.getElem_mem (l := zc38E1Chunk_22) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨0, by decide⟩, zc38E1Chunk_0[0]'(by decide), List.getElem_mem (l := zc38E1Chunk_0) (n := 0) (by decide), by rfl⟩
end

/-- `[机证]` 13TH ATLAS FAMILY CROWN JEWEL (`Cpl_H7jK1_ZeroC4e1(1890)`, `38`c / `44` AST, `1,324` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, `(W_ZeroC38E1, B_ZeroC38E1)` is `P_d`-sound and satisfies
    EXACT Side-A `r_K = 3 < 4 = r_+ = r_NFA`! -/
theorem theorem_CplH7jK1ZeroC4E1_exact_rK_3_vs_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utCplH7jK1ZeroC4E1.isClosed 0 = true ∧
    utCplH7jK1ZeroC4E1.astSize = 44 ∧
    (∀ w, B_ZeroC38E1 w ↔ W_ZeroC38E1 (invWord w)) ∧
    (∀ w, W_ZeroC38E1 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_ZeroC38E1 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 3, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_ZeroC38E1 B_ZeroC38E1) ∧
    SignedPromiseCertifies (zc38E1Rep3 K) W_ZeroC38E1 B_ZeroC38E1 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_ZeroC38E1 B_ZeroC38E1) ∧
    NonNegPromiseCertifies (nfaToNonNeg K zc38E1NFA4) W_ZeroC38E1 B_ZeroC38E1 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_ZeroC38E1 B_ZeroC38E1) ∧
    NFAPromiseCertifies zc38E1NFA4 W_ZeroC38E1 B_ZeroC38E1 := by
  have hlb := theorem_ZeroC38E1H7_universal_lower_bounds K W_ZeroC38E1 B_ZeroC38E1 zc38E1H7U zc38E1H7V h7_W_in_ZeroC38E1 h7_B_in_ZeroC38E1
  have hnfa : NFAPromiseCertifies zc38E1NFA4 W_ZeroC38E1 B_ZeroC38E1 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_14 zc38E1PairOpNat (List.all_eq_true.mp (zc38E1Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_14 (fun k => (zc38E1PairOpNat k).2) (unpack55Word v) hpd.1).mp hc.2.2.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_14 zc38E1PairOpNat (List.all_eq_true.mp (zc38E1Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_14 (fun k => (zc38E1PairOpNat k).2) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2.2.2] at ht; cases ht
  refine ⟨utCplH7jK1ZeroC4E1_isClosed, utCplH7jK1ZeroC4E1_astSize, ZeroC38E1_inv_iff, ?_, ?_, hlb.1, ?_, hlb.2.1,
    theorem_nfa_compiles_to_nonneg K zc38E1NFA4 W_ZeroC38E1 B_ZeroC38E1 hnfa, hlb.2.2, hnfa⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_14 zc38E1PairOpNat (List.all_eq_true.mp (zc38E1Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointPair_sound m4_14 zc38E1PairOpNat (List.all_eq_true.mp (zc38E1Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩
  · constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_14 zc38E1PairOpNat (List.all_eq_true.mp (zc38E1Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold zc38E1Rep3 zc38E1MatOp
      rw [intMat3Rep_eval_decWord K (fun k => (zc38E1PairOpNat k).1) (unpack55Word v) hpd.1]
      exact OrderedFieldK.intCast_ne_zero_of_ne_zero (intNeZero_true hc.2.1)
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointPair_sound m4_14 zc38E1PairOpNat (List.all_eq_true.mp (zc38E1Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      unfold zc38E1Rep3 zc38E1MatOp
      rw [← decWord_invWordNat hpd.1,
          intMat3Rep_eval_decWord K (fun k => (zc38E1PairOpNat k).1) (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1),
          intEqZero_true hc.2.2.1]
      rfl


-- ============================================================================
-- SECTION 7 (PILLAR 3): UNIVERSAL STRUCTURAL `e1`/`e2` BIFURCATION MECHANISM THEOREM
--   `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field` OVER EVERY `[FieldK K]`
--   (char 0 AND finite characteristic!) + CONCRETE INSTANTIATIONS ON `DblH7` & `Cpl_H7jK1_n4e2`!
-- ============================================================================

theorem theorem_factor_list_peel_zero {K : Type} [FieldK K] {r : Nat}
    (rep : LinearRep K r) (W B : Word → Prop) (hcert : SignedPromiseCertifies rep W B)
    (fs : List Word) (tail : Word)
    (hfactors : ∀ m ∈ fs, ∃ (um vm : Fin r → Word),
      (∀ i : Fin r, W ((um i ++ m) ++ vm i)) ∧
      (∀ i j : Fin r, i.val < j.val → B ((um i ++ m) ++ vm j)))
    (hzero : ∀ p : Fin r, bwdVec rep (fs.flatten ++ tail) p = FieldK.zero) :
    ∀ p : Fin r, bwdVec rep tail p = FieldK.zero := by
  induction fs with
  | nil => exact hzero
  | cons m rest ih =>
    have hm := hfactors m (List.mem_cons_self ..)
    rcases hm with ⟨um, vm, hdm, hum⟩
    have hinj := theorem_triangular_factor_right_injective rep W B hcert m um vm hdm hum
    have hzero' : ∀ p : Fin r, matVecWord rep m (bwdVec rep (rest.flatten ++ tail)) p = FieldK.zero := by
      intro p
      have hp := hzero p
      simpa [List.flatten, List.append_assoc, bwdVec_append] using hp
    exact ih (fun m' hm' => hfactors m' (List.mem_cons_of_mem _ hm')) (hinj _ hzero')

/-- `[机证]` GENERAL PARAMETRIC FACTOR-LIST OBSTRUCTION (`r_K >= r + 1`) OVER EVERY `[FieldK K]`. -/
theorem theorem_general_factor_list_obs_forces_rK_gt_r (K : Type) [FieldK K] (r : Nat)
    (W B : Word → Prop)
    (u v : Fin r → Word)
    (hdiag : ∀ i : Fin r, W (u i ++ v i))
    (hupper : ∀ i j : Fin r, i.val < j.val → B (u i ++ v j))
    (fs : List Word) (pre tail : Word)
    (hann : ∀ i : Fin r, B (u i ++ (fs.flatten ++ tail)))
    (hpre : W (pre ++ tail))
    (hfactors : ∀ m ∈ fs, ∃ (um vm : Fin r → Word),
      (∀ i : Fin r, W ((um i ++ m) ++ vm i)) ∧
      (∀ i j : Fin r, i.val < j.val → B ((um i ++ m) ++ vm j))) :
    ∀ r' < r + 1, ∀ rep : LinearRep K r', ¬ SignedPromiseCertifies rep W B := by
  intro r' hr' rep hcert
  by_cases hlt : r' < r
  · exact (theorem_triangular_Km_rank_ge_m K r W B u v hdiag hupper).1 r' hlt rep hcert
  · have heq : r = r' := by omega
    rcases heq with rfl
    have hb0 : ∀ p : Fin r, bwdVec rep (fs.flatten ++ tail) p = FieldK.zero :=
      FieldK.triangular_right_annihilator_zero
        (fun i => fwdVec rep (u i)) (fun j => bwdVec rep (v j))
        (bwdVec rep (fs.flatten ++ tail))
        (fun i => by rw [← evalRep_split]; exact hcert.1 _ (hdiag i))
        (fun i j hij => by rw [← evalRep_split]; exact hcert.2 _ (hupper i j hij))
        (fun i => by rw [← evalRep_split]; exact hcert.2 _ (hann i))
    have htail0 := theorem_factor_list_peel_zero rep W B hcert fs tail hfactors hb0
    have hzero : evalRep rep (pre ++ tail) = FieldK.zero := by
      rw [evalRep_split]
      exact FieldK.dot_eq_zero_of_right_zero _ _ htail0
    exact hcert.1 _ hpre hzero

/-- Abstract parametric `e2`-induced 3-factor `obs15` non-invertibility schema over arbitrary
    prefix/infix/suffix words `(u, v, m1, m2, m3, pre, tail, p1, q1, p2, q2, p3, q3)`. -/
structure E2ThreeFactorObs15Schema (W B : Word → Prop) where
  u : Fin 3 → Word
  v : Fin 3 → Word
  hdiag : ∀ i : Fin 3, W (u i ++ v i)
  hupper : ∀ i j : Fin 3, i.val < j.val → B (u i ++ v j)
  m1 : Word
  m2 : Word
  m3 : Word
  pre : Word
  tail : Word
  hann : ∀ i : Fin 3, B (u i ++ (m1 ++ (m1 ++ (m1 ++ (m2 ++ (m3 ++ tail))))))
  hpre : W (pre ++ tail)
  p1 : Fin 3 → Word
  q1 : Fin 3 → Word
  hdiag1 : ∀ i : Fin 3, W ((p1 i ++ m1) ++ q1 i)
  hupper1 : ∀ i j : Fin 3, i.val < j.val → B ((p1 i ++ m1) ++ q1 j)
  p2 : Fin 3 → Word
  q2 : Fin 3 → Word
  hdiag2 : ∀ i : Fin 3, W ((p2 i ++ m2) ++ q2 i)
  hupper2 : ∀ i j : Fin 3, i.val < j.val → B ((p2 i ++ m2) ++ q2 j)
  p3 : Fin 3 → Word
  q3 : Fin 3 → Word
  hdiag3 : ∀ i : Fin 3, W ((p3 i ++ m3) ++ q3 i)
  hupper3 : ∀ i j : Fin 3, i.val < j.val → B ((p3 i ++ m3) ++ q3 j)

/-- `[机证]` PILLAR 3 UNIVERSAL `e1`/`e2` BIFURCATION MECHANISM THEOREM:
    Over EVERY field `[FieldK K]` (char 0 AND finite characteristic!),
    ANY promise language `(W, B)` containing an `E2ThreeFactorObs15Schema W B`
    UNCONDITIONALLY forces `r_K ≥ 4`! -/
theorem theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field
    (K : Type) [FieldK K] (W B : Word → Prop)
    (S : E2ThreeFactorObs15Schema W B) :
    ∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
  have hfs : ∀ m ∈ [S.m1, S.m1, S.m1, S.m2, S.m3],
      ∃ (um vm : Fin 3 → Word),
        (∀ i : Fin 3, W ((um i ++ m) ++ vm i)) ∧
        (∀ i j : Fin 3, i.val < j.val → B ((um i ++ m) ++ vm j)) := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨S.p1, S.q1, S.hdiag1, S.hupper1⟩
    · exact ⟨S.p1, S.q1, S.hdiag1, S.hupper1⟩
    · exact ⟨S.p1, S.q1, S.hdiag1, S.hupper1⟩
    · exact ⟨S.p2, S.q2, S.hdiag2, S.hupper2⟩
    · exact ⟨S.p3, S.q3, S.hdiag3, S.hupper3⟩
  have hann' : ∀ i : Fin 3, B (S.u i ++ ([S.m1, S.m1, S.m1, S.m2, S.m3].flatten ++ S.tail)) := by
    intro i
    have h := S.hann i
    simpa [List.flatten, List.append_assoc] using h
  exact theorem_general_factor_list_obs_forces_rK_gt_r K 3 W B S.u S.v S.hdiag S.hupper
    [S.m1, S.m1, S.m1, S.m2, S.m3] S.pre S.tail hann' S.hpre hfs

/-- Corollary: `P_d`-sound `E2ThreeFactorObs15Schema` instantiation on ANY promise language
    containing a verified `W_sub ⊆ P_d` and `B_sub ⊆ ¬P_d` core unconditionally forces `r_K ≥ 4`
    over EVERY `[FieldK K]`. -/
def ValidInPd (w : Word) : Prop := ValidWord w ∧ inPd w
def ValidNotInPd (w : Word) : Prop := ValidWord w ∧ ¬ inPd w

theorem theorem_E2Schema_on_Pd_forces_rK_ge_4_every_field
    (K : Type) [FieldK K]
    (S : E2ThreeFactorObs15Schema ValidInPd ValidNotInPd) :
    ∀ (W B : Word → Prop),
      (∀ w, ValidInPd w → W w) →
      (∀ w, ValidNotInPd w → B w) →
      ∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B := by
  intro W B hW hB
  let S' : E2ThreeFactorObs15Schema W B := {
    u := S.u, v := S.v,
    hdiag := fun i => hW _ (S.hdiag i),
    hupper := fun i j hij => hB _ (S.hupper i j hij),
    m1 := S.m1, m2 := S.m2, m3 := S.m3, pre := S.pre, tail := S.tail,
    hann := fun i => hB _ (S.hann i),
    hpre := hW _ S.hpre,
    p1 := S.p1, q1 := S.q1,
    hdiag1 := fun i => hW _ (S.hdiag1 i),
    hupper1 := fun i j hij => hB _ (S.hupper1 i j hij),
    p2 := S.p2, q2 := S.q2,
    hdiag2 := fun i => hW _ (S.hdiag2 i),
    hupper2 := fun i j hij => hB _ (S.hupper2 i j hij),
    p3 := S.p3, q3 := S.q3,
    hdiag3 := fun i => hW _ (S.hdiag3 i),
    hupper3 := fun i j hij => hB _ (S.hupper3 i j hij),
  }
  exact theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field K W B S'

private theorem validInPd_of_bool {w : Word} (hv : validWordBool w = true) (hp : isInPdBool w = true) :
    ValidInPd w := ⟨validWord_of_bool hv, inPd_of_isInPdBool hp⟩

private theorem validNotInPd_of_bool {w : Word} (hv : validWordBool w = true) (hp : isNotInPdBool w = true) :
    ValidNotInPd w := ⟨validWord_of_bool hv, not_inPd_of_isNotInPdBool hp⟩


-- Concrete Pillar 3 Instantiation on `DblH7_n4e1_n4e2(2669)` (exact `P_d`-verified 3-factor `obs15` schema!)
def dblH7ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 37, .neg 45, .pos 1, .pos 37, .neg 44, .neg 65, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .neg 37, .neg 45, .neg 52, .neg 60, .pos 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 88, .pos 1, .pos 59, .neg 37, .neg 45, .neg 52, .pos 1, .pos 45, .pos 37, .neg 57, .neg 68, .neg 123, .neg 139, .neg 1, .pos 13, .neg 12, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 37, .neg 45, .pos 1, .pos 37, .neg 44, .neg 65, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1]
  | ⟨_ + 3, h⟩ => by omega
def dblH7ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 60, .pos 52, .pos 45, .pos 37, .neg 78, .neg 1, .pos 127, .pos 78, .neg 77, .neg 89, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .neg 37, .neg 45, .neg 52, .neg 60, .pos 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 88]
  | ⟨1, _⟩ => [.pos 282, .pos 232, .pos 65, .pos 44, .neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 89, .pos 77, .neg 78, .neg 199]
  | ⟨2, _⟩ => [.pos 109, .pos 96, .pos 65, .pos 44, .neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def dblH7ObsM1 : Word := [.pos 1]
def dblH7ObsM2 : Word := [.pos 44]
def dblH7ObsM3 : Word := [.neg 37]
def dblH7ObsPre : Word := [.pos 3, .neg 15]
def dblH7ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def dblH7ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 37, .neg 45, .neg 52, .pos 1, .pos 45, .pos 37, .neg 57, .neg 68, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 44, .neg 1, .pos 65, .pos 44, .neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 12, .neg 13]
  | ⟨_ + 3, h⟩ => by omega
def dblH7ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 60, .pos 52, .pos 45, .pos 37, .neg 78, .neg 1, .pos 127, .pos 78, .neg 77, .neg 89, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13, .pos 1, .pos 1, .pos 1, .pos 1, .pos 77, .neg 37, .neg 45, .neg 52, .neg 60, .pos 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 88]
  | ⟨1, _⟩ => [.pos 194, .pos 164, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 89, .pos 77, .neg 78, .neg 145]
  | ⟨2, _⟩ => [.pos 139, .pos 123, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def dblH7ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 65]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 37, .neg 45, .neg 52, .pos 1, .pos 45, .pos 37, .neg 57, .neg 68, .pos 1, .pos 57, .neg 37, .neg 45, .pos 1, .pos 37, .neg 44, .neg 65, .neg 96, .neg 109, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 65]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 44, .neg 1, .pos 65]
  | ⟨_ + 3, h⟩ => by omega
def dblH7ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 89, .pos 77, .neg 78, .neg 234, .neg 1, .neg 1, .neg 2, .neg 7, .pos 1, .pos 2, .neg 13]
  | ⟨1, _⟩ => [.neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 37, .neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 12, .neg 13, .pos 1, .pos 139, .pos 123, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def dblH7ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 65, .pos 44]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 37, .neg 45, .neg 52, .pos 1, .pos 45, .pos 37, .neg 57, .neg 68, .pos 1, .pos 57, .neg 37, .neg 45, .pos 1, .pos 37, .neg 44, .neg 65, .neg 96, .neg 109, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 65, .pos 44]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 37, .neg 44, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 65, .pos 44]
  | ⟨_ + 3, h⟩ => by omega
def dblH7ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 13, .neg 2, .neg 1, .pos 7, .pos 2, .pos 1, .pos 1, .pos 89, .pos 77, .neg 78, .neg 234]
  | ⟨1, _⟩ => [.neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 45, .pos 37, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 12, .neg 13, .pos 1, .pos 139, .pos 123, .pos 68, .pos 57, .neg 37, .neg 45, .neg 1, .pos 52, .pos 45, .pos 37, .neg 59, .neg 1, .pos 88, .pos 59, .neg 37, .neg 45, .neg 52, .neg 1, .pos 60, .pos 52, .pos 45, .pos 37, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

def dblH7Obs15PosWords : List Word := [
  dblH7ObsU ⟨0, by decide⟩ ++ dblH7ObsV ⟨0, by decide⟩,
  dblH7ObsU ⟨1, by decide⟩ ++ dblH7ObsV ⟨1, by decide⟩,
  dblH7ObsU ⟨2, by decide⟩ ++ dblH7ObsV ⟨2, by decide⟩,
  dblH7ObsPre ++ dblH7ObsTail,
  (dblH7ObsP1 ⟨0, by decide⟩ ++ dblH7ObsM1) ++ dblH7ObsQ1 ⟨0, by decide⟩,
  (dblH7ObsP1 ⟨1, by decide⟩ ++ dblH7ObsM1) ++ dblH7ObsQ1 ⟨1, by decide⟩,
  (dblH7ObsP1 ⟨2, by decide⟩ ++ dblH7ObsM1) ++ dblH7ObsQ1 ⟨2, by decide⟩,
  (dblH7ObsP2 ⟨0, by decide⟩ ++ dblH7ObsM2) ++ dblH7ObsQ2 ⟨0, by decide⟩,
  (dblH7ObsP2 ⟨1, by decide⟩ ++ dblH7ObsM2) ++ dblH7ObsQ2 ⟨1, by decide⟩,
  (dblH7ObsP2 ⟨2, by decide⟩ ++ dblH7ObsM2) ++ dblH7ObsQ2 ⟨2, by decide⟩,
  (dblH7ObsP3 ⟨0, by decide⟩ ++ dblH7ObsM3) ++ dblH7ObsQ3 ⟨0, by decide⟩,
  (dblH7ObsP3 ⟨1, by decide⟩ ++ dblH7ObsM3) ++ dblH7ObsQ3 ⟨1, by decide⟩,
  (dblH7ObsP3 ⟨2, by decide⟩ ++ dblH7ObsM3) ++ dblH7ObsQ3 ⟨2, by decide⟩
]

def dblH7Obs15NegWords : List Word := [
  dblH7ObsU ⟨0, by decide⟩ ++ dblH7ObsV ⟨1, by decide⟩,
  dblH7ObsU ⟨0, by decide⟩ ++ dblH7ObsV ⟨2, by decide⟩,
  dblH7ObsU ⟨1, by decide⟩ ++ dblH7ObsV ⟨2, by decide⟩,
  dblH7ObsU ⟨0, by decide⟩ ++ (dblH7ObsM1 ++ (dblH7ObsM1 ++ (dblH7ObsM1 ++ (dblH7ObsM2 ++ (dblH7ObsM3 ++ dblH7ObsTail))))),
  dblH7ObsU ⟨1, by decide⟩ ++ (dblH7ObsM1 ++ (dblH7ObsM1 ++ (dblH7ObsM1 ++ (dblH7ObsM2 ++ (dblH7ObsM3 ++ dblH7ObsTail))))),
  dblH7ObsU ⟨2, by decide⟩ ++ (dblH7ObsM1 ++ (dblH7ObsM1 ++ (dblH7ObsM1 ++ (dblH7ObsM2 ++ (dblH7ObsM3 ++ dblH7ObsTail))))),
  (dblH7ObsP1 ⟨0, by decide⟩ ++ dblH7ObsM1) ++ dblH7ObsQ1 ⟨1, by decide⟩,
  (dblH7ObsP1 ⟨0, by decide⟩ ++ dblH7ObsM1) ++ dblH7ObsQ1 ⟨2, by decide⟩,
  (dblH7ObsP1 ⟨1, by decide⟩ ++ dblH7ObsM1) ++ dblH7ObsQ1 ⟨2, by decide⟩,
  (dblH7ObsP2 ⟨0, by decide⟩ ++ dblH7ObsM2) ++ dblH7ObsQ2 ⟨1, by decide⟩,
  (dblH7ObsP2 ⟨0, by decide⟩ ++ dblH7ObsM2) ++ dblH7ObsQ2 ⟨2, by decide⟩,
  (dblH7ObsP2 ⟨1, by decide⟩ ++ dblH7ObsM2) ++ dblH7ObsQ2 ⟨2, by decide⟩,
  (dblH7ObsP3 ⟨0, by decide⟩ ++ dblH7ObsM3) ++ dblH7ObsQ3 ⟨1, by decide⟩,
  (dblH7ObsP3 ⟨0, by decide⟩ ++ dblH7ObsM3) ++ dblH7ObsQ3 ⟨2, by decide⟩,
  (dblH7ObsP3 ⟨1, by decide⟩ ++ dblH7ObsM3) ++ dblH7ObsQ3 ⟨2, by decide⟩
]

section
set_option maxRecDepth 8192
private theorem dblH7Obs15Pos_pd_ok :
    dblH7Obs15PosWords.all (fun w => validWordBool w && isInPdBool w) = true := Eq.refl true
private theorem dblH7Obs15Neg_pd_ok :
    dblH7Obs15NegWords.all (fun w => validWordBool w && isNotInPdBool w) = true := Eq.refl true
end

def dblH7Obs15Schema : E2ThreeFactorObs15Schema (fun w => w ∈ dblH7Obs15PosWords) (fun w => w ∈ dblH7Obs15NegWords) where
  u := dblH7ObsU
  v := dblH7ObsV
  hdiag := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_self ..
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    | _ + 3, h => omega
  hupper := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  m1 := dblH7ObsM1
  m2 := dblH7ObsM2
  m3 := dblH7ObsM3
  pre := dblH7ObsPre
  tail := dblH7ObsTail
  hann := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    | _ + 3, h => omega
  hpre := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  p1 := dblH7ObsP1
  q1 := dblH7ObsQ1
  hdiag1 := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    | _ + 3, h => omega
  hupper1 := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  p2 := dblH7ObsP2
  q2 := dblH7ObsQ2
  hdiag2 := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
    | _ + 3, h => omega
  hupper2 := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))
  p3 := dblH7ObsP3
  q3 := dblH7ObsQ3
  hdiag3 := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))
    | _ + 3, h => omega
  hupper3 := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))))

/-- `[机证]` DIRECT PILLAR 3 INSTANTIATION ON `DblH7_n4e1_n4e2(2669)`:
    Every promise language `(W, B)` containing `DblH7_n4e1_n4e2(2669)`'s `P_d`-verified 3-factor `obs15` witness
    UNCONDITIONALLY satisfies `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND finite characteristic)! -/
theorem theorem_dblH7_obs15_instantiation_rK_ge_4_every_field (K : Type) [FieldK K]
    (W B : Word → Prop)
    (hW : ∀ w ∈ dblH7Obs15PosWords, W w)
    (hB : ∀ w ∈ dblH7Obs15NegWords, B w) :
    (∀ w ∈ dblH7Obs15PosWords, ValidWord w ∧ inPd w) ∧
    (∀ w ∈ dblH7Obs15NegWords, ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hb := List.all_eq_true.mp dblH7Obs15Pos_pd_ok w hw
    rw [Bool.and_eq_true] at hb
    exact ⟨validWord_of_bool hb.1, inPd_of_isInPdBool hb.2⟩
  · intro w hw
    have hb := List.all_eq_true.mp dblH7Obs15Neg_pd_ok w hw
    rw [Bool.and_eq_true] at hb
    exact ⟨validWord_of_bool hb.1, not_inPd_of_isNotInPdBool hb.2⟩
  · intro r hr rep hcert
    exact theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field K _ _ dblH7Obs15Schema r hr rep
      ⟨fun w hw => hcert.1 w (hW w hw), fun b hb => hcert.2 b (hB b hb)⟩


-- Concrete Pillar 3 Instantiation on `Cpl_H7jK1_n4e2(2042)` (exact `P_d`-verified 3-factor `obs15` schema!)
def cplH7E2ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 76, .neg 36, .neg 44, .neg 50, .neg 58, .pos 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 82, .pos 1, .pos 57, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 55, .neg 68, .neg 102, .neg 116, .neg 1, .pos 8, .neg 7, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1]
  | ⟨_ + 3, h⟩ => by omega
def cplH7E2ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 58, .pos 50, .pos 44, .pos 36, .neg 77, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 103, .pos 94, .pos 87, .pos 77, .neg 76, .neg 83]
  | ⟨1, _⟩ => [.pos 218, .pos 186, .pos 65, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 83, .pos 76, .neg 77, .neg 163]
  | ⟨2, _⟩ => [.pos 93, .pos 85, .pos 65, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def cplH7E2ObsM1 : Word := [.pos 1]
def cplH7E2ObsM2 : Word := [.pos 43]
def cplH7E2ObsM3 : Word := [.neg 36]
def cplH7E2ObsPre : Word := [.pos 3, .neg 24]
def cplH7E2ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def cplH7E2ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 67, .neg 36, .neg 44, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .pos 1, .pos 43, .neg 36, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 44, .pos 36, .neg 67, .neg 92, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1, .pos 1, .pos 1, .pos 67, .neg 36, .neg 44, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8, .pos 1, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1]
  | ⟨_ + 3, h⟩ => by omega
def cplH7E2ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 65, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 83, .pos 76, .neg 77, .neg 319]
  | ⟨1, _⟩ => [.pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 93, .pos 85, .pos 65, .pos 43, .neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def cplH7E2ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 65]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 55, .neg 68, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .neg 85, .neg 93, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 65]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 36, .neg 43, .neg 1, .pos 65]
  | ⟨_ + 3, h⟩ => by omega
def cplH7E2ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 83, .pos 76, .neg 77, .neg 188, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
  | ⟨1, _⟩ => [.neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 36, .neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 116, .pos 102, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def cplH7E2ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 65, .pos 43]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 36, .neg 44, .neg 50, .pos 1, .pos 44, .pos 36, .neg 55, .neg 68, .pos 1, .pos 55, .neg 36, .neg 44, .pos 1, .pos 36, .neg 43, .neg 65, .neg 85, .pos 1, .pos 65, .pos 43]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 36, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 65, .pos 43]
  | ⟨_ + 3, h⟩ => by omega
def cplH7E2ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 8, .neg 2, .neg 1, .pos 5, .pos 2, .pos 1, .pos 1, .pos 83, .pos 76, .neg 77, .neg 224, .neg 1, .neg 1, .neg 2, .neg 5, .pos 1, .pos 2, .neg 8]
  | ⟨1, _⟩ => [.neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 44, .pos 36, .neg 55, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 8, .pos 1, .pos 116, .pos 102, .pos 68, .pos 55, .neg 36, .neg 44, .neg 1, .pos 50, .pos 44, .pos 36, .neg 57, .neg 1, .pos 82, .pos 57, .neg 36, .neg 44, .neg 50, .neg 1, .pos 58, .pos 50, .pos 44, .pos 36, .neg 76, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

def cplH7E2Obs15PosWords : List Word := [
  cplH7E2ObsU ⟨0, by decide⟩ ++ cplH7E2ObsV ⟨0, by decide⟩,
  cplH7E2ObsU ⟨1, by decide⟩ ++ cplH7E2ObsV ⟨1, by decide⟩,
  cplH7E2ObsU ⟨2, by decide⟩ ++ cplH7E2ObsV ⟨2, by decide⟩,
  cplH7E2ObsPre ++ cplH7E2ObsTail,
  (cplH7E2ObsP1 ⟨0, by decide⟩ ++ cplH7E2ObsM1) ++ cplH7E2ObsQ1 ⟨0, by decide⟩,
  (cplH7E2ObsP1 ⟨1, by decide⟩ ++ cplH7E2ObsM1) ++ cplH7E2ObsQ1 ⟨1, by decide⟩,
  (cplH7E2ObsP1 ⟨2, by decide⟩ ++ cplH7E2ObsM1) ++ cplH7E2ObsQ1 ⟨2, by decide⟩,
  (cplH7E2ObsP2 ⟨0, by decide⟩ ++ cplH7E2ObsM2) ++ cplH7E2ObsQ2 ⟨0, by decide⟩,
  (cplH7E2ObsP2 ⟨1, by decide⟩ ++ cplH7E2ObsM2) ++ cplH7E2ObsQ2 ⟨1, by decide⟩,
  (cplH7E2ObsP2 ⟨2, by decide⟩ ++ cplH7E2ObsM2) ++ cplH7E2ObsQ2 ⟨2, by decide⟩,
  (cplH7E2ObsP3 ⟨0, by decide⟩ ++ cplH7E2ObsM3) ++ cplH7E2ObsQ3 ⟨0, by decide⟩,
  (cplH7E2ObsP3 ⟨1, by decide⟩ ++ cplH7E2ObsM3) ++ cplH7E2ObsQ3 ⟨1, by decide⟩,
  (cplH7E2ObsP3 ⟨2, by decide⟩ ++ cplH7E2ObsM3) ++ cplH7E2ObsQ3 ⟨2, by decide⟩
]

def cplH7E2Obs15NegWords : List Word := [
  cplH7E2ObsU ⟨0, by decide⟩ ++ cplH7E2ObsV ⟨1, by decide⟩,
  cplH7E2ObsU ⟨0, by decide⟩ ++ cplH7E2ObsV ⟨2, by decide⟩,
  cplH7E2ObsU ⟨1, by decide⟩ ++ cplH7E2ObsV ⟨2, by decide⟩,
  cplH7E2ObsU ⟨0, by decide⟩ ++ (cplH7E2ObsM1 ++ (cplH7E2ObsM1 ++ (cplH7E2ObsM1 ++ (cplH7E2ObsM2 ++ (cplH7E2ObsM3 ++ cplH7E2ObsTail))))),
  cplH7E2ObsU ⟨1, by decide⟩ ++ (cplH7E2ObsM1 ++ (cplH7E2ObsM1 ++ (cplH7E2ObsM1 ++ (cplH7E2ObsM2 ++ (cplH7E2ObsM3 ++ cplH7E2ObsTail))))),
  cplH7E2ObsU ⟨2, by decide⟩ ++ (cplH7E2ObsM1 ++ (cplH7E2ObsM1 ++ (cplH7E2ObsM1 ++ (cplH7E2ObsM2 ++ (cplH7E2ObsM3 ++ cplH7E2ObsTail))))),
  (cplH7E2ObsP1 ⟨0, by decide⟩ ++ cplH7E2ObsM1) ++ cplH7E2ObsQ1 ⟨1, by decide⟩,
  (cplH7E2ObsP1 ⟨0, by decide⟩ ++ cplH7E2ObsM1) ++ cplH7E2ObsQ1 ⟨2, by decide⟩,
  (cplH7E2ObsP1 ⟨1, by decide⟩ ++ cplH7E2ObsM1) ++ cplH7E2ObsQ1 ⟨2, by decide⟩,
  (cplH7E2ObsP2 ⟨0, by decide⟩ ++ cplH7E2ObsM2) ++ cplH7E2ObsQ2 ⟨1, by decide⟩,
  (cplH7E2ObsP2 ⟨0, by decide⟩ ++ cplH7E2ObsM2) ++ cplH7E2ObsQ2 ⟨2, by decide⟩,
  (cplH7E2ObsP2 ⟨1, by decide⟩ ++ cplH7E2ObsM2) ++ cplH7E2ObsQ2 ⟨2, by decide⟩,
  (cplH7E2ObsP3 ⟨0, by decide⟩ ++ cplH7E2ObsM3) ++ cplH7E2ObsQ3 ⟨1, by decide⟩,
  (cplH7E2ObsP3 ⟨0, by decide⟩ ++ cplH7E2ObsM3) ++ cplH7E2ObsQ3 ⟨2, by decide⟩,
  (cplH7E2ObsP3 ⟨1, by decide⟩ ++ cplH7E2ObsM3) ++ cplH7E2ObsQ3 ⟨2, by decide⟩
]

section
set_option maxRecDepth 8192
private theorem cplH7E2Obs15Pos_pd_ok :
    cplH7E2Obs15PosWords.all (fun w => validWordBool w && isInPdBool w) = true := Eq.refl true
private theorem cplH7E2Obs15Neg_pd_ok :
    cplH7E2Obs15NegWords.all (fun w => validWordBool w && isNotInPdBool w) = true := Eq.refl true
end

def cplH7E2Obs15Schema : E2ThreeFactorObs15Schema (fun w => w ∈ cplH7E2Obs15PosWords) (fun w => w ∈ cplH7E2Obs15NegWords) where
  u := cplH7E2ObsU
  v := cplH7E2ObsV
  hdiag := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_self ..
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    | _ + 3, h => omega
  hupper := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  m1 := cplH7E2ObsM1
  m2 := cplH7E2ObsM2
  m3 := cplH7E2ObsM3
  pre := cplH7E2ObsPre
  tail := cplH7E2ObsTail
  hann := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    | _ + 3, h => omega
  hpre := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  p1 := cplH7E2ObsP1
  q1 := cplH7E2ObsQ1
  hdiag1 := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    | _ + 3, h => omega
  hupper1 := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  p2 := cplH7E2ObsP2
  q2 := cplH7E2ObsQ2
  hdiag2 := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
    | _ + 3, h => omega
  hupper2 := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))
  p3 := cplH7E2ObsP3
  q3 := cplH7E2ObsQ3
  hdiag3 := fun i => by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))
    | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))
    | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))
    | _ + 3, h => omega
  hupper3 := fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by
    dsimp only at hij
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))))

/-- `[机证]` DIRECT PILLAR 3 INSTANTIATION ON `Cpl_H7jK1_n4e2(2042)`:
    Every promise language `(W, B)` containing `Cpl_H7jK1_n4e2(2042)`'s `P_d`-verified 3-factor `obs15` witness
    UNCONDITIONALLY satisfies `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND finite characteristic)! -/
theorem theorem_cplH7E2_obs15_instantiation_rK_ge_4_every_field (K : Type) [FieldK K]
    (W B : Word → Prop)
    (hW : ∀ w ∈ cplH7E2Obs15PosWords, W w)
    (hB : ∀ w ∈ cplH7E2Obs15NegWords, B w) :
    (∀ w ∈ cplH7E2Obs15PosWords, ValidWord w ∧ inPd w) ∧
    (∀ w ∈ cplH7E2Obs15NegWords, ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hb := List.all_eq_true.mp cplH7E2Obs15Pos_pd_ok w hw
    rw [Bool.and_eq_true] at hb
    exact ⟨validWord_of_bool hb.1, inPd_of_isInPdBool hb.2⟩
  · intro w hw
    have hb := List.all_eq_true.mp cplH7E2Obs15Neg_pd_ok w hw
    rw [Bool.and_eq_true] at hb
    exact ⟨validWord_of_bool hb.1, not_inPd_of_isNotInPdBool hb.2⟩
  · intro r hr rep hcert
    exact theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field K _ _ cplH7E2Obs15Schema r hr rep
      ⟨fun w hw => hcert.1 w (hW w hw), fun b hb => hcert.2 b (hB b hb)⟩


end Track60EZeroC38E1
