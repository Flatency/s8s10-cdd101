/-!
# Sprint 61E Pillar 2B (16th Atlas Family): `DblZeroC_k4e1_k4e2(2609)` (`60`c / `73` AST, `1,562` Unfiltered Words)
# Exact Side-B Closure `4 = r_K = r_+ = r_NFA` (`4 <= r_K` Over Every `[FieldK K]`) — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* Directly instantiates Sprint 60E's universal **3-Factor `obs15` Rank-4 Theorem**
  (`theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field`) on the 16th Atlas family
  `utDblZeroCK4E1K4E2` (`60` cells / `73` AST, `781` pos + `781` neg = `1,562` unfiltered words),
  proving `theorem_DblZeroCK4E1K4E2_rK_ge_4_every_field` over EVERY `[FieldK K]` and
  `theorem_DblZeroCK4E1K4E2_exact_rK_rplus_rNFA_4` over EVERY `[OrderedFieldK K]`,
  completing the `16 / 16` (`100%`) pure-`e1` vs `e2`-containing dichotomy!
-/

namespace Track61EDblZeroCE1E2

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
-- SECTION 6 (PILLAR 3): UNIVERSAL PARAMETRIC `e2` 3-FACTOR `obs15` RANK-4 THEOREM
--   Over EVERY `[FieldK K]` (char 0 AND finite characteristic!), ANY promise
--   language `(W, B)` containing an abstract `e2`-induced 3-factor non-invertibility
--   schema UNCONDITIONALLY forces `r_K >= 4` (and `r_+ >= 4`, `r_NFA >= 4`)!
-- ============================================================================

/-- Universal peeling lemma for an arbitrary list of right-injective middle factors `fs`:
    if every factor `m ∈ fs` has a `3 × 3` triangular block witnessing right-injectivity,
    then `bwdVec rep (fs.flatten ++ tail) = 0` forces `bwdVec rep tail = 0`! -/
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

/-- `[机证]` GENERAL PARAMETRIC `obs` FACTOR-LIST OBSTRUCTION (`r_K >= r + 1`) OVER EVERY `[FieldK K]`:
    For ANY dimension `r`, ANY promise language `(W, B)`, ANY base `r × r` triangular block `(u, v)`,
    and ANY factor list `fs` whose factors each possess an `r × r` triangular invertibility witness,
    if `u_i ++ (fs.flatten ++ tail) ∈ B` for all `i : Fin r` while `pre ++ tail ∈ W`, then
    NO `r'`-dimensional representation with `r' ≤ r` over ANY field `K` can certify `(W, B)`! -/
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
    Over EVERY field `[FieldK K]` (characteristic `0` AND finite characteristic!),
    ANY promise language `(W, B)` containing an `E2ThreeFactorObs15Schema W B`
    UNCONDITIONALLY forces `r_K ≥ 4` (no `LinearRep K r` with `r < 4` can certify `(W, B)`)! -/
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

/-- Corollary over EVERY `[OrderedFieldK K]`: an `E2ThreeFactorObs15Schema W B`
    simultaneously forces `4 ≤ r_K ≤ r_+ = r_NFA`. -/
theorem theorem_general_e2_3factor_obs15_forces_all_ranks_ge_4
    (K : Type) [OrderedFieldK K] (W B : Word → Prop)
    (S : E2ThreeFactorObs15Schema W B) :
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W B) ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W B) ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W B) := by
  have h4 := theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field K W B S
  exact ⟨h4,
    fun r hr nn hcert => h4 r hr nn.rep hcert,
    fun r hr A hA => h4 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W B hA)⟩


-- ============================================================================
-- ============================================================================
-- SECTION 7: 16TH ATLAS FAMILY `DblZeroC_k4e1_k4e2(2609)` (`60`c / `73` AST, `1,562` WORDS)
--   EXACT Side B `4 = r_K = r_+ = r_NFA` (`4 <= r_K` OVER EVERY `[FieldK K]`)
--   DIRECT INSTANTIATION OF `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field`!
-- ============================================================================

/-- Zero-Church `k = 4, end = 1` body (`utZeroC4E1Body`): ZERO Church numerals! -/
def utZeroC4E1Body : UTerm :=
  .lam (.lam (.lam (.lam
    (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2))))
          (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0)))))
                      (.app (.var 1) (.var 0))))))))

/-- Zero-Church `k = 4, end = 2` body (`utZeroC4E2Body`): ZERO Church numerals! -/
def utZeroC4E2Body : UTerm :=
  .lam (.lam (.lam (.lam
    (.app (.lam (.app (.var 0) (.app (.var 0) (.var 3))))
          (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0)))))
                      (.app (.var 1) (.var 0))))))))

/-- Left-associated 5-fold self-application chain on De Bruijn variable `idx`. -/
def utLeftChain5 (idx : Nat) : UTerm :=
  .app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)

/-- `60`-cell / `73`-AST closed UTLC term `utDblZeroCK4E1K4E2` (double zero-Church mixed `e1 + e2`). -/
def utDblZeroCK4E1K4E2 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain5 1) (utLeftChain5 0))) utZeroC4E2Body)) utZeroC4E1Body

theorem utDblZeroCK4E1K4E2_isClosed : utDblZeroCK4E1K4E2.isClosed 0 = true := rfl
theorem utDblZeroCK4E1K4E2_astSize : utDblZeroCK4E1K4E2.astSize = 73 := rfl

private def dblZcNfa4OpNat_d8 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.id) (.id) (.id)
private def dblZcNfa4OpNat_d64 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_d8 dblZcNfa4OpNat_d8 dblZcNfa4OpNat_d8 dblZcNfa4OpNat_d8 dblZcNfa4OpNat_d8 dblZcNfa4OpNat_d8 dblZcNfa4OpNat_d8 dblZcNfa4OpNat_d8
private def dblZcNfa4OpNat_lo_8_0_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.full) (.full) (.id)
private def dblZcNfa4OpNat_lo_8_0_1 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.full) (.id) (.mat m4_0 m4_11 m4_2 m4_0) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_lo_8_0_2 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_0 m4_1 m4_0) (.full) (.zero) (.mat m4_2 m4_4 m4_4 m4_5) (.id) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_0_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_0_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_64_0 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_lo_8_0_0 dblZcNfa4OpNat_lo_8_0_1 dblZcNfa4OpNat_lo_8_0_2 dblZcNfa4OpNat_lo_8_0_3 dblZcNfa4OpNat_lo_8_0_4 dblZcNfa4OpNat_lo_8_0_5 dblZcNfa4OpNat_lo_8_0_6 dblZcNfa4OpNat_lo_8_0_7
private def dblZcNfa4OpNat_lo_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_1_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_6 m4_1 m4_3 m4_14) (.mat m4_4 m4_0 m4_13 m4_5) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_1_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_6 m4_8 m4_4 m4_10) (.mat m4_1 m4_12 m4_2 m4_8) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.mat m4_3 m4_1 m4_13 m4_5)
private def dblZcNfa4OpNat_lo_8_1_5 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.mat m4_11 m4_14 m4_1 m4_5)
private def dblZcNfa4OpNat_lo_8_1_6 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.mat m4_7 m4_4 m4_1 m4_8) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_1_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.mat m4_6 m4_2 m4_6 m4_15)
private def dblZcNfa4OpNat_lo_64_1 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_lo_8_1_0 dblZcNfa4OpNat_lo_8_1_1 dblZcNfa4OpNat_lo_8_1_2 dblZcNfa4OpNat_lo_8_1_3 dblZcNfa4OpNat_lo_8_1_4 dblZcNfa4OpNat_lo_8_1_5 dblZcNfa4OpNat_lo_8_1_6 dblZcNfa4OpNat_lo_8_1_7
private def dblZcNfa4OpNat_lo_8_2_0 : T8 (Nfa4Op) := T8.mk (.mat m4_2 m4_2 m4_4 m4_8) (.mat m4_9 m4_3 m4_0 m4_8) (.id) (.id) (.mat m4_4 m4_0 m4_10 m4_2) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_2_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.mat m4_2 m4_8 m4_4 m4_4)
private def dblZcNfa4OpNat_lo_8_2_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.mat m4_7 m4_6 m4_2 m4_10) (.mat m4_0 m4_0 m4_4 m4_2) (.id)
private def dblZcNfa4OpNat_lo_8_2_4 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.mat m4_13 m4_1 m4_4 m4_2) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_2_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_6 m4_15 m4_9 m4_5) (.mat m4_1 m4_0 m4_12 m4_2) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_2_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_lo_8_2_7 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.full) (.zero) (.mat m4_1 m4_4 m4_0 m4_8)
private def dblZcNfa4OpNat_lo_64_2 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_lo_8_2_0 dblZcNfa4OpNat_lo_8_2_1 dblZcNfa4OpNat_lo_8_2_2 dblZcNfa4OpNat_lo_8_2_3 dblZcNfa4OpNat_lo_8_2_4 dblZcNfa4OpNat_lo_8_2_5 dblZcNfa4OpNat_lo_8_2_6 dblZcNfa4OpNat_lo_8_2_7
private def dblZcNfa4OpNat_lo_8_3_0 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_3 m4_0 m4_0) (.full) (.zero) (.mat m4_3 m4_2 m4_6 m4_10) (.mat m4_2 m4_0 m4_4 m4_9) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_lo_8_3_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_3_2 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_4 m4_12 m4_1 m4_15) (.mat m4_8 m4_8 m4_2 m4_13) (.id) (.id) (.id) (.id) (.id)
private def dblZcNfa4OpNat_lo_8_3_3 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_1 m4_9 m4_0 m4_8) (.mat m4_0 m4_11 m4_0 m4_0) (.id) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_3_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.mat m4_9 m4_4 m4_4 m4_8) (.mat m4_1 m4_0 m4_2 m4_4) (.id)
private def dblZcNfa4OpNat_lo_8_3_5 : T8 (Nfa4Op) := T8.mk (.mat m4_2 m4_0 m4_10 m4_0) (.full) (.zero) (.full) (.full) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_lo_8_3_6 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_8 m4_2 m4_6 m4_2) (.id) (.id) (.id) (.mat m4_1 m4_4 m4_0 m4_8)
private def dblZcNfa4OpNat_lo_8_3_7 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_0 m4_0) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_lo_64_3 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_lo_8_3_0 dblZcNfa4OpNat_lo_8_3_1 dblZcNfa4OpNat_lo_8_3_2 dblZcNfa4OpNat_lo_8_3_3 dblZcNfa4OpNat_lo_8_3_4 dblZcNfa4OpNat_lo_8_3_5 dblZcNfa4OpNat_lo_8_3_6 dblZcNfa4OpNat_lo_8_3_7
private def dblZcNfa4OpNat_lo_8_4_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_4_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_0 m4_6 m4_0 m4_4) (.mat m4_7 m4_6 m4_6 m4_7) (.mat m4_8 m4_2 m4_8 m4_4) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_4_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.mat m4_10 m4_2 m4_4 m4_14) (.id) (.id) (.id) (.mat m4_1 m4_4 m4_0 m4_8)
private def dblZcNfa4OpNat_lo_8_4_3 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_0 m4_0) (.id) (.id) (.id) (.mat m4_0 m4_7 m4_0 m4_0) (.id) (.id) (.id)
private def dblZcNfa4OpNat_lo_8_4_4 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.mat m4_3 m4_2 m4_3 m4_10) (.id) (.id)
private def dblZcNfa4OpNat_lo_8_4_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_4_6 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_13 m4_8 m4_2 m4_4) (.id) (.id) (.id) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_lo_8_4_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.mat m4_10 m4_2 m4_6 m4_8) (.id) (.id)
private def dblZcNfa4OpNat_lo_64_4 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_lo_8_4_0 dblZcNfa4OpNat_lo_8_4_1 dblZcNfa4OpNat_lo_8_4_2 dblZcNfa4OpNat_lo_8_4_3 dblZcNfa4OpNat_lo_8_4_4 dblZcNfa4OpNat_lo_8_4_5 dblZcNfa4OpNat_lo_8_4_6 dblZcNfa4OpNat_lo_8_4_7
private def dblZcNfa4OpNat_lo_8_5_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.mat m4_0 m4_2 m4_0 m4_0) (.mat m4_1 m4_0 m4_3 m4_0) (.id) (.id) (.mat m4_0 m4_7 m4_0 m4_0) (.full)
private def dblZcNfa4OpNat_lo_8_5_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_5_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_5_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_5_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.full) (.zero) (.full) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_lo_8_5_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.id) (.full) (.zero) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_5_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_10 m4_2 m4_6 m4_8) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_5_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_0 m4_2 m4_0 m4_0) (.id) (.id) (.id) (.mat m4_10 m4_2 m4_4 m4_15) (.mat m4_1 m4_2 m4_0 m4_1)
private def dblZcNfa4OpNat_lo_64_5 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_lo_8_5_0 dblZcNfa4OpNat_lo_8_5_1 dblZcNfa4OpNat_lo_8_5_2 dblZcNfa4OpNat_lo_8_5_3 dblZcNfa4OpNat_lo_8_5_4 dblZcNfa4OpNat_lo_8_5_5 dblZcNfa4OpNat_lo_8_5_6 dblZcNfa4OpNat_lo_8_5_7
private def dblZcNfa4OpNat_lo_8_6_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_lo_8_6_1 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.id) (.full) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_6_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.full) (.full)
private def dblZcNfa4OpNat_lo_8_6_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def dblZcNfa4OpNat_lo_8_6_4 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_6_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.full) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_6_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dblZcNfa4OpNat_lo_8_6_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_64_6 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_lo_8_6_0 dblZcNfa4OpNat_lo_8_6_1 dblZcNfa4OpNat_lo_8_6_2 dblZcNfa4OpNat_lo_8_6_3 dblZcNfa4OpNat_lo_8_6_4 dblZcNfa4OpNat_lo_8_6_5 dblZcNfa4OpNat_lo_8_6_6 dblZcNfa4OpNat_lo_8_6_7
private def dblZcNfa4OpNat_lo_8_7_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.mat m4_0 m4_2 m4_0 m4_0) (.mat m4_1 m4_0 m4_2 m4_2) (.id) (.id)
private def dblZcNfa4OpNat_lo_8_7_1 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_4 m4_9) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_7_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_7_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_7_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_7_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_7_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_8_7_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_lo_64_7 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_lo_8_7_0 dblZcNfa4OpNat_lo_8_7_1 dblZcNfa4OpNat_lo_8_7_2 dblZcNfa4OpNat_lo_8_7_3 dblZcNfa4OpNat_lo_8_7_4 dblZcNfa4OpNat_lo_8_7_5 dblZcNfa4OpNat_lo_8_7_6 dblZcNfa4OpNat_lo_8_7_7
private def dblZcNfa4OpNat_lo_512 : T512 (Nfa4Op) := T512.mk dblZcNfa4OpNat_lo_64_0 dblZcNfa4OpNat_lo_64_1 dblZcNfa4OpNat_lo_64_2 dblZcNfa4OpNat_lo_64_3 dblZcNfa4OpNat_lo_64_4 dblZcNfa4OpNat_lo_64_5 dblZcNfa4OpNat_lo_64_6 dblZcNfa4OpNat_lo_64_7
private def dblZcNfa4OpNat_hi_8_0_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_0_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_0 m4_2 m4_4 m4_8) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_0_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_0_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.mat m4_0 m4_2 m4_4 m4_8) (.id)
private def dblZcNfa4OpNat_hi_8_0_4 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.mat m4_0 m4_6 m4_4 m4_8) (.mat m4_1 m4_0 m4_0 m4_0) (.full) (.full) (.id) (.full)
private def dblZcNfa4OpNat_hi_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.zero) (.full) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_64_0 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_hi_8_0_0 dblZcNfa4OpNat_hi_8_0_1 dblZcNfa4OpNat_hi_8_0_2 dblZcNfa4OpNat_hi_8_0_3 dblZcNfa4OpNat_hi_8_0_4 dblZcNfa4OpNat_hi_8_0_5 dblZcNfa4OpNat_hi_8_0_6 dblZcNfa4OpNat_hi_8_0_7
private def dblZcNfa4OpNat_hi_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_1_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_1_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.zero) (.full) (.full)
private def dblZcNfa4OpNat_hi_8_1_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_1_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.id) (.id) (.mat m4_0 m4_2 m4_4 m4_8) (.full)
private def dblZcNfa4OpNat_hi_8_1_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_64_1 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_hi_8_1_0 dblZcNfa4OpNat_hi_8_1_1 dblZcNfa4OpNat_hi_8_1_2 dblZcNfa4OpNat_hi_8_1_3 dblZcNfa4OpNat_hi_8_1_4 dblZcNfa4OpNat_hi_8_1_5 dblZcNfa4OpNat_hi_8_1_6 dblZcNfa4OpNat_hi_8_1_7
private def dblZcNfa4OpNat_hi_8_2_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_2_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_2_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_2_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def dblZcNfa4OpNat_hi_8_2_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dblZcNfa4OpNat_hi_8_2_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_2_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_64_2 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_hi_8_2_0 dblZcNfa4OpNat_hi_8_2_1 dblZcNfa4OpNat_hi_8_2_2 dblZcNfa4OpNat_hi_8_2_3 dblZcNfa4OpNat_hi_8_2_4 dblZcNfa4OpNat_hi_8_2_5 dblZcNfa4OpNat_hi_8_2_6 dblZcNfa4OpNat_hi_8_2_7
private def dblZcNfa4OpNat_hi_8_3_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dblZcNfa4OpNat_hi_8_3_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_3_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_3_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_3_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.zero)
private def dblZcNfa4OpNat_hi_8_3_5 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_3_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_3_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_hi_64_3 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_hi_8_3_0 dblZcNfa4OpNat_hi_8_3_1 dblZcNfa4OpNat_hi_8_3_2 dblZcNfa4OpNat_hi_8_3_3 dblZcNfa4OpNat_hi_8_3_4 dblZcNfa4OpNat_hi_8_3_5 dblZcNfa4OpNat_hi_8_3_6 dblZcNfa4OpNat_hi_8_3_7
private def dblZcNfa4OpNat_hi_8_4_0 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_hi_8_4_1 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_4_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dblZcNfa4OpNat_hi_8_4_3 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.id) (.id) (.full)
private def dblZcNfa4OpNat_hi_8_4_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_4_5 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_4_6 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_hi_8_4_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_hi_64_4 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_hi_8_4_0 dblZcNfa4OpNat_hi_8_4_1 dblZcNfa4OpNat_hi_8_4_2 dblZcNfa4OpNat_hi_8_4_3 dblZcNfa4OpNat_hi_8_4_4 dblZcNfa4OpNat_hi_8_4_5 dblZcNfa4OpNat_hi_8_4_6 dblZcNfa4OpNat_hi_8_4_7
private def dblZcNfa4OpNat_hi_8_5_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.id) (.id) (.id)
private def dblZcNfa4OpNat_hi_8_5_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_5_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_5_3 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.id) (.id) (.full)
private def dblZcNfa4OpNat_hi_8_5_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_5_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.id)
private def dblZcNfa4OpNat_hi_8_5_6 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_hi_8_5_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_64_5 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_hi_8_5_0 dblZcNfa4OpNat_hi_8_5_1 dblZcNfa4OpNat_hi_8_5_2 dblZcNfa4OpNat_hi_8_5_3 dblZcNfa4OpNat_hi_8_5_4 dblZcNfa4OpNat_hi_8_5_5 dblZcNfa4OpNat_hi_8_5_6 dblZcNfa4OpNat_hi_8_5_7
private def dblZcNfa4OpNat_hi_8_6_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_6_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_6_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_6_3 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.full)
private def dblZcNfa4OpNat_hi_8_6_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.id)
private def dblZcNfa4OpNat_hi_64_6 : T64 (Nfa4Op) := T64.mk dblZcNfa4OpNat_hi_8_6_0 dblZcNfa4OpNat_hi_8_6_1 dblZcNfa4OpNat_hi_8_6_2 dblZcNfa4OpNat_hi_8_6_3 dblZcNfa4OpNat_hi_8_6_4 dblZcNfa4OpNat_d8 dblZcNfa4OpNat_d8 dblZcNfa4OpNat_d8
private def dblZcNfa4OpNat_hi_512 : T512 (Nfa4Op) := T512.mk dblZcNfa4OpNat_hi_64_0 dblZcNfa4OpNat_hi_64_1 dblZcNfa4OpNat_hi_64_2 dblZcNfa4OpNat_hi_64_3 dblZcNfa4OpNat_hi_64_4 dblZcNfa4OpNat_hi_64_5 dblZcNfa4OpNat_hi_64_6 dblZcNfa4OpNat_d64
private def dblZcNfa4OpNat_tbl : T1024 (Nfa4Op) := T1024.mk dblZcNfa4OpNat_lo_512 dblZcNfa4OpNat_hi_512
def dblZcNfa4OpNat (k : Nat) : Nfa4Op := getT1024 dblZcNfa4OpNat_tbl (.id) k

def dblZcNFA4 : PromiseSafeNFA 4 :=
  nfa4OfOp m4_5 (fun l => dblZcNfa4OpNat (encLetter l))

def dblZcChunk_0 : List Nat := [
  2102786,
  5530346631684,
  66925789579190019590,
  5079888232210624236448165502474,
  152047255658781306914641014467921143235462535947763499453378635683056971288,
  2795080766468324576392590883106911302977038,
  14981124041616428089395412466693069958814050169820689,
  157537515268216327006136316746308574562081008501506326386463343321878154455577,
  13754738428682967215500970289993908693183470599845534209405335371195591239575805527745216799591068954517301114294433546209135449335934239655521278230891545140,
  37761418335282683439797872426203453059442498287447942879508916150302001284870979333562988110482849532337436518961796589427311480034036357877962459757248784948,
  26720902093184235695053409745694551709723601424353033804252423897666106933531119470410127999677340487042392183310024756781291977740342400075098929916839439616362417802069767907040739035821133925315241490508036842396260609707117277274875615824,
  9824083659352629075324710502745055179451315214822700891152204834317827698673684081815670422194343755234060474879323257370700886640227072465532125351047465906509511214151182195456203083302692145044659779,
  4938480248053075995338819612335729735842398922025231911917350501000562603161409290677803436430379383086937345623590,
  39052642160147511499036717619906320209989295907882790722772752474184264406464793023382339181653292683941972229471818987990391912882978144293074924943568607991717194204099339759309029594775923219657252109007265147500181142834714046188787992581224638525315799972842985544933078190469981146720,
  32303589816173797736722236995188965836969045928064597476791750143698739143395326851056672532681511759541791803751187302113537113140817858054000632440324406007873988621397215776366899464116071706415498841961469471606204230114237464873360330106297505600226375980872280,
  940685401023424951237637166492584996597673451244956770076818018221032426489293986335441992098521666075127792592728479513164538166065282503141316156906204978277762657591218534962217004895538804316747900167381374447582514807857518719885599647312,
  6564366028427776547579343669926539707502788045275230296934246214080768095944471907828022109705037810107066275813872978741661072178570370539340141954610,
  517801841068955968706427802296194026056918363095513589927154799665984250893522897727554175112083729196464495152749480822557526507833525805,
  14702504297901706847863273317463720039148712777294319603950926191931858495919114275076993286566321554021972375918890558359391262250256587853157016587169949980403379573504675796385245177126161285833990126054903973442416484008807557184759420511942271305300,
  1650001005810450679875518973019161210707931596942526756801023831542007705721797222080752951345186053715706295356587239136168823342942408777870123054305102686707454772268074988515457169226138842895090935033396672189929433774631552588,
  8934952037955216906379710510686941397081059417198686196699328371884104037674031365155963396036632303160123375575371871168349282544262721116759864507636035221615591396654682324340767677371967,
  497710058629838239138003867041382287216405815230497593889629117702232163784965166050729646021309859243096837447544152293636880213629642760858182055060619022605975083144478005824963253942920043035115150156388452271922155002442,
  47960986904857248570576094290914813377663018621218091348956315824940005749019440570901687004824020390691038435785565857754885891323018543757277529649,
  40949663305718837017613925215010889620509735945904105164922161698371534028037475266320532085377818273064264764447599149540402885216271889621911351969787053266682252698718801738840224691797917937276459042695056065606102323081258925034135064323803977150992766298920907965609382279843398051614953058,
  55188374724952820227672551981864537458081921460331345885145418588624378630193575786381836253781089696328590438451883027313956315945646516633670698398076957102543926671372344024490776370173767621921860495940,
]
def dblZcChunk_1 : List Nat := [
  4201986,
  3641556210769873269163528,
  6071226461866849438021128,
  15333805348718719964534901940938051841689102,
  12994053785756281499219795249854987,
  4183055368640380801167150538386175132067544109281970198955825968313683654453162048289368590879,
  13952259013072054916429717528485818208880142,
  27092488972266856652015147677254477466507212897541346597823491793474471988502388326170194954732232103513159578420774,
  22103012161409615466046760309984751648083258082547981547024350654661813821616986212911864248431753262681826648844226900076738369373865298413975194111244789925353268912611050109876521500140220534944156388787487600807496,
  257386058311696737549027540390890132807718727750313522714176580110135363736713813791732357558380885372655167614886873086732261875854010240835171759685329252632060792031980258874,
  102745655079303199262734693999022862389562147576459294750999491324029368358458475663254094819130759750934935104204568177559174159766263522319167187550035450796851193872399031134036098303790130810955403990046700816446910029644359765716884675170409392377428,
  6260267284801270050754671004435373926870293655933325644260832045376748273613856523057061531071302625977837004078111584425988634836506372349101616,
  7048434539507709136372177481032255985893924226797533643680601282005532344043161771983158038829510037084357432851859906960185544945787723220085064880051350957621,
  26720902466104205266051280130428082941728367722793212155007551296774837972893947878563839036790394027627580154099617533383534746557587738768001430284500780512435030030755628491428125335531065913329593715095145848683869586467902443571780783696,
  7935831581167477851005196319819953575318214782930731659149671470289470642203866406844544871622527928990690072693870561423502759647660976416875256134702793415076541841509713466,
  7749835528483865092224214164860979951366067737250258008466115029430673016297854349327307679485646771012106564116628518371563207907070339447259083963661018975655218762101305,
  219575249200381183311051126498409464060902498885413061276369965150268403739440648110777088176986122784564634567569311271,
  68452207899858264222616063827458009478399095086459301778510631638088346461537742958674239741935967764382290293362087413979510197999955694501947291627442356651390527455165446037502796039481830976,
  14357914353419635705397780495055589432126445638166999723256454475004043960566373820709311207919422101442548305385591555074757642934001743535093074399817104488575984533183861976692706984029878757573499976690988250068040121712151654099873017229723162195,
  1573563581285906486392516110438500605304652783339049107361816245595939355584904882508042289109407476154047294003092993866127799361174019601698039106659987150866942188518595684543091935373438685317127439211546838018478862895690,
  1930505152285953724716858678776515008921327562353315370788484242144318117034067251532684471797576765415912240249013259412607640915379113212422087581328087207493733697947139680559542909727840018538077118252656898839098434388028271453291903568004074895029382424488436512157401966410619463555680,
  46746371697451599641525841148105022715117863878914039441972119035835601192665660324244168385905884852470546052479088287659582331165187783418540932188963515121122650111276574081828167229,
  983095388136091779585011104797361635678173770918506837258780289418465993307328618006948415562270446418168845490468364140711481982222744126899927877600073268202345815318118232232814887149938759043076140575282562141104329339137716756993824605731450502696532,
  409355810700804,
  512016270105324346966738819300038611987235589342991291174634384022526477714226177588374963198982164246267567628334625623293194057409043256032454881228757320717293142820676646073267263144215566596742050325632015178007014593429879288807900831043221416478027588568663,
]
def dblZcChunk_2 : List Nat := [
  3634451881402803253413384,
  3406872791531013,
  61157799984696472070,
  5429916312417173637161353610042162443357317379542116727479291732611454588677391250718411351452071920662863510464441542703580714,
  20911713907352666045450812449360545272827406,
  67243712212372645984580970493450,
  6410513699636500482064728614224781168519641024751310383078332704857503634739080758903462734575141962039442774436554331274684756606810855855460359729,
  20871294311867883145382796890739523685052732819647983072401016392071862788211532315,
  11377652958944646186970794516855465505660046607370372390872195742965627090075664386888836906147731551905546312044390707979349217262124,
  7568198758285024504125209145372050733755925525153121244295894461704772084773249754559116844180467751075099900714129217402823200167067664343994118361069688169537241885240,
  15123494839354309770958204554488165003247357649762151570720152934953192180986368417786166713943294287994454797049793078103698985937068052861975850087125115367285422296632,
  4283448697487749975595957363173086957669736843605171923771201642451738004091637501725866342753824,
  12161626511201856047598053602294968697862342633701141401207338384576444498378120650834833214329673852879820405106497684493741382749958429258557584704376838376351419303548236229499367752173306727307953193759688454468565905916823116,
  11377652958944646186970794516855465505660046607370372390872195742965627090075664386888836906147731551905546312044390708209147151650348,
  13371849761735308536902515077111929748888281007834229607352359555017627368141906367852237314369923800788430868050352371387206218910635499991850641992518522416838584798499106403535993485047624723402470217218945377847064870442908723203805283920,
  31235513149450449841520782066196446583128562859575655220822201344165878309395761445744301644569205554872640291917413787117991604782636,
  44580814073039630395865674398401592700254019097047036737851519152984194295558309480814669271781559257264985261095939804135703431753703959329674419976670994968036017631750208191035,
  641499672867318335039771629911179390139769728927164712412502550523548098079663298791007401220363656847276454708212364683954509621086821669397684188642860834523296383367916893377436710403260731455550018,
  17774237058728429153662897972426049265423891722554777669810578802864170264627605869101279103441484074023740424054806401864472443710921647179545427568765480411175640032418217444583559970211558046613036831988703508678807970459560343970635457574140168041301538941265140161745782364,
  700520730399513781368686574368834116179346604716671913188562026104908704487409246722496085196648313532749847452273608424880322364785454696189446495438080209263689467447,
  51398179237687409424715563378556673805808627002634812198368807749621525789575568950089808849035445187560541252326098590155728441646510682085986931086636595972892831624331592324408111451362163580481,
  29379942556120124547821248027639409864747333343166232990794395168169406247654416334879663611582214399742466947276285604947055970428569461415574495458626332564656877952919753057347422529670965496481441765477724224313800129497696435773270063933151372119636,
  78920022525354741122519242051927113489621701330772885578841570537499834952313643504714871918895855737381027842480686829048096815851555554311615793046107186233941958002542679275139442315762877154665079026877387334,
  35518171134888244977479842072995161479402027824001189149178346701032082279620948742270773673530694969117878441679174722033037194922867942166767339184497172117148021014248180629370353964638330450471773304848066190233244923435617251131328954098342621994587119281264831929786579548,
  394442986643722900315305261930794814643422964139207941033471693924188781000780079443744400445361101430347607874784166897379192005365202683900995828321930457198557569104473301866164798959122069619815569729498097899724639002514368076,
]
def dblZcChunk_3 : List Nat := [
  3228052995,
  2795080692415927469339405166962046293509646,
  20911713907352666045450723575217746603937294,
  3989272469177609254042768991838622219150108441621751975017382864932035369382187944748573,
  15858133503352857443914493277474181553503029808850221304866325136800046828761766223996340890828475250121004018015065288535825668050220431736214265407373899977695109708431494714,
  8975385487222089318700347505718603440301068427484367279705341553165066428195734387056630670337561857570,
  20911713907352666045450812449360545280177678,
  19904417335384257455237194910754703221371395892762441384974748062331159897625,
  10596265046805745164836565513960519345160617127428178108178261428108091550018325808354501525077718824060211248737192440972841,
  29090338525781826899871958481330840460144507567934370805343800544893255745429323469981832098745932388000786576343154336435753,
  9190794867183203387149344818255045510336939154564215137804902571711821196811281432021765665803860283481635,
  3299848932120903526177812925935731940879988881415202384080624149,
  7568198758285024563046240087670690252572510629051279880539517561755030694996137937409428235407633558206812171530456720533673161048000454015510963023288730887075540239928,
  297793172249136895116146010284732024904723763665011625501373706239914517590323867755495363536882810105320500307452495399,
  6883236672624684164589060988302708877887130735074577142482717597135569747356170887445658382303071599952448779309335713470141345769863456976916108709529126452,
  13371849761735308536902515077111929748888281006511262235639004650708038916074097265534799714586707063176105624139368763484669418250374489196754043447115088870156274203165714813475734988389911160310367258570160275451917613378105758088020624976,
  324770966934509106206694282302286088442357867160362572774786927600334678361460782245268974372973245823454998942378291281101995348127587280722637623470820380897490841206328,
  1999840212282740738965124378946600118935919029090623090646165745665148525329637304211965889183345577520899882133726006178875584866369854834826644644551164949866662466486699298804131655099731301598652067825846997572519730397416940852131774031,
  11060934876879269766139308196484279231174098307475233771589147170357423226373122479157174013431439421580802409075290390402000815841077780611932504881921100457478283376125432279584392089224833874401527027191267207415368,
  14021401107241992308177034061141610623394447953779998164216983847755360080343011826271939726205181230167198943453076030771365651831885051447327774248369997212851435713927744546052613837644761490371996485004090434743213763346928519108242798442186322,
  18200818748137911453350807523764274447794065123896093184243305448458254848738519753012714065959169497475042100285490179227626338932787325063299832832862179017107283595129920620819739937065081744753667310614158784943549440011501865905541261690798451832349444364927099403239461643869,
  26720902093184235625650442696168656643519473930761007969335328351161848556925557509093472264414426171917936651221939978265305372068332382164566748368701128535432463572204330351828268026565654167178445497190843557661627236288595666724955622992,
  1304337720063199918602074564390819006992952212774257588337511206324486693188474134649259124163400117507653472655546076530307745134234118006895222455552523899625288694065473917955043595219556771650466132528251930191369449379706962769709854094864464085646105605112635976629624551707948843328981403199318027854438,
  32303590101459437231300845734092958266320806657911462031672884537458915992375326230587477434683099305594384275996238101735579868279906573473544934404136799123065499646640947790036868809759234290142365682298320853875950874004961160543796474233554109858369212563198552,
  376170145648692035975747358256144346850798572673042241128417676853359967232494430011505508847581006460521324038299719712619010930409624751950259998628550011824185914139245321146168517073747701282326561350620615894183859661386,
]
def dblZcChunk_4 : List Nat := [
  6054664703873496427531784,
  6064133679754512760311304,
  79249770804881403157497682417683979,
  6260267284801269942465662066767228412088415952123296023569843265211076731218531447853431212125028541503477081283215121234830381701067578898646576,
  10347914940354549511591882365307843089869901168209725055696711529760579193517782807936582622567586567641549061670010097192,
  7784905955312845579678246841780066878696620188936513945197771383014121496972189765148,
  13754738236720265216835097975937497224874046152879570529260425329256330462498303531212782387985732019584569945541741046432897800628288428081461907066976210484,
  15333805348718774482278508797033960913765902,
  5585396179118050529098199560391335236089358,
  8321322756517986941885396873990939037130998290058334547366677698225824854307107020383381831640969240127436192695775536032839362136198138291479441926850392323645082490382532642604604,
  6439523366654116990615635311310660405435215207129779686870548,
  36012094817431209103314113877600665605664910807520204123192902388687286163221887074041626617273866073068899087664602423539022532723541788728732153808434,
  13371849761735308641006965651228641562281591480753384897550626118902092782718247228743128000809089986679076878921185011712088464672760927743051494722764489557495858324139898797134602175937599318762142786580324945991444538446598000344272209488,
  258294403443091401883490244067938961754843863309106058360140831808774671682283365563549293038856578593,
  12161626511201855952915607374154142006671719180152858468638769004444500176888965477566887161055932484294708836432942057648957095928107078933492229490884590880320452862496903447820584312549662229892829953015578041048252722047878732,
  11060934876879269680026125001090023949174537100222476356149975060481227818631633193646847933966098108094859333399827877243979711745882070942024658983285771258475771348910967392994119725962544719208817855825248002255432,
  15055364401051347929423183080383409744381419861486600894246525102209913650002683690968565333941047003191362385700932643804144992271906076944286656793861306187788321725712448287565536598445294137596068572190368107502969593229462262013554731608880653847596629,
  93446628924815012635676515855286981959181637263517854763449114510903535445739613044910671757077308215719416185135565343665694698687061871721533210764586231791714799779050057858165147849354469740642922195755312474090062613551264043816324173392,
  19542980320918997647471386982439575391610992262506976169059205753121905258688315603601318569228640037795022911720592693150551697928091994279577152397871239541690369753882783674531370185288866958836448124648596275560259754148895779991269384996761733986392634380001986740778022477418782000736,
  10301298620110205634818539621917097458213008157111989544859049754859293963526028174801780386224862764848812280541715043499103484790378522577532191438447702984596716445161501464569884138339296572570468386476613,
  6721910991199216019029093116380116087059850470078654218954893802305651430410874452763158691800285311418868836247878159693442864017456239682714325107672627,
  29379942556120124547821248027639409864747333343166232990794395168169406247654416334879663611582214399742466947276288550097400456046042710592005179661136708226654925444825001590366575856673090770984797430660487130023002660942809589656193476224257389235796,
  225864103085452509733444660427708260281598643890983174726970959258536805491947048847444575760896191368762585748305262737525341197276586510927734519988116851494407471771215443087595509767718243175702061761480571976040644325154378612677126867319336598369315139643587699681632190896052950783732096181633221284452349079871685771687345688880006435782419412255133804840928144149265279769760733695227067768017236791756081936468363213024454687637289815719936857196400537737321714403455191878814771956296839298789706491562,
  25483038037475810548349372716093327988134693880253973943254652506364118301845211041455400067755588270988253595772176999375873594236232990840181376789018406966067900832134020170543853525793293935311975654974929669990353321302948185116238,
  289790939075729545505791929898026185978871438915488771946300458176913202317164592430297705584584114408542363344263562565312220041026099230758966770897062563950578374504929715523732221861037631,
]
def dblZcChunk_5 : List Nat := [
  3634464563539353924545032,
  6080680427164545826437640,
  3658101805314476830893576,
  5178371727387593829973144467185408834540651261021726176640903593575005304834685033914365511300269775832076407336528250408,
  9868540706972646313675648671740672712543402250994662487256072033983716165814567663846357034771653614110625681640998,
  11377652800156820789933741812399497160731411764893771123377334404148538873213243908150117071383843170393822023023955723221558747991596,
  24302518880344210288649667469297725477662856001880762022970273711654816116122459713854081094702871234017418419261193797604829357394510524176412716125950935674284660138413914216904983439719859972915437374706632671371314906074713676,
  5970256281528222092297836117159690116415221828522978432129088586433201639042964608010607809308756259041614819527119650609246461481942264366,
  277341503881976842057095850151713960715312290624726214913068065643230935177136089425064030603396529429890681380,
  312524439193800892660177746213098750917520355577330464840101885638022551027519791440080736352925565951692750453612053889828509988918828,
  425024617996169115007535813682777399902460191643456120370071646891167190958358030615774295346303281330131097337546220820812470873353065389104897759116439058248360502,
  22410381623665845695542181511684184870479722873953488382080991400277141089291976377295177246,
  11060934876879269766139308196484279231174098307475234288365153028804747462689302347675796422053894141645123822951516271581332498471981849357493100300991934841820310182589672198333699329962841956841389373160710974998088,
  304940208383116180598933514531565593502437133992971904513406675189672466012491640581627444916057775982262683950153302059560,
  11060934876879269766139308196484279231174098307475233771589147170357423226373122479157174013431439421580802409075290390402000815841077780611932504881921100457478283376125432280965938424871498922517568402132398665378376,
  335570561384528859977767465383061745502299980154731386368178867030809737693422175056971876558853404921202869759638234132050759362703875463185967,
  13754738236720265216835097975937497224874046152879570529260425329256330682019908730318621775202256485642271284444746095810548465231951932464417681126618839604,
  39789199314600636053070804696172123454624289992908678266175404117472126468684127002243287236300692949996786171816171452729804755832364,
  16165574432969541843397471868616820998271479513782449130131298082109579140367355529725754516622586446850382730240022648890292151655486711369617685312519352383947662049120679009141549010445291533232113644275476465361620696104172125423147848907139510746296429798491736,
  14357914353419635587406405199571194703889137798331921992699158077898751232136794960539382325863991793284847900793763431903272963708750456278549126226492287874104668047124537401138115221677304029139635922813426813347559303258171640854263185926140074579,
  9368976516371008651562582927704046354860426592410284423539820924285072053964252928341135729862625358320619498995600576213562742094203763300991853959570501637563608298762337327449276629432439564865,
  29379942556120124547821248027639409864747333343166232990794395168169406247654416334879663611582214399742466947276288550097400456046042710592005179661138923911405507053850541394860690508003898769083621447725827538934338267475443274959161334913820264500820,
  28018898626584866744610164991958243391335436234915640441985760027331053677899648029689289498545147239733007861264829708581024235094169626647065451508198007442406110588416662951142776815358808954432041661979821289075032370411985925615492097407642194,
  5778116977910309356525239480348806403456236942744480394291001923141422567445866575940906288023557300585363493038935260477108787212498049328254333630577739940694372387463640785021162501109798806726653052090023948422064666720589578809047640749098168795527458210149571586828631742960732216408516136769540606305665271454867326764243858204238779198531463859521568649926237558580481462105590027213965111956643823997562398548034552041894054160433810,
  12453505547470700377321845318792312840885376564866239889522078031619151764188616363789270968900677150747666391906273073547260733593087072944373860656071302494270137731461623955736802658203043668387951296081124512175928978154491686477,
]
def dblZcChunk_6 : List Nat := [
  3641535431127107721233928,
  5663074950892037,
  14280719076021313634267916847894027,
  4938480117213815573913867682517807527716105232717813473407549446887412122419936108799837802695523990351422295115302,
  79249770804881495492660093255683595,
  11377652958944646186972983357580817707778637887082784774583634487688035025343290988524817703745476599887245534757861871418942261562924,
  79249770804881495492660093263033867,
  4938480248053075995338819889988907681923086202534237887954603939446448689386893646498767637587179447881300189391398,
  258294403443091401883490244067938961754843863309106058360140831808774671682283365563549293038851327521,
  5302652648844896173616858192260380004036452544398026341382232357665634024903907554342444713485377756560661615425821792122409,
  38742576685999257591479670919883540524677782648266652577310773275117937157779256990091795443766718606415107788593415579176,
  39595716992337442260088730705795739065385683008784835238587607582535423256827852878707218278338427722190579323972324681175918940443341336295406457481778649068734006,
  7935831791418063108331849226456651866608975110081957897413459216012215807159688304936746469290019947722004244300325604296942263073097163955855381878284431772790581708204279354,
  59372826012948608198754346609694097511584594685554550589267248388087925200164608511555105912989262183056243919058300036579660186655971352192322433657372367848235785222700707386,
  9149390886866142112132823562943427990611004843211454237953019174111846553789157496593585631059802840681804026207895573262264581099882243215597981547531534622499501438065396223605408234337207872,
  246538312006110833115225593401033545085595791939745600744875309552414941999910052535419540041570245477922,
  13754738236720265216835097975937497224874046152879570529260425329256330682019908730318621775202256485642271284444747474634621344421727859995906777842710482484,
  93446628924815012635676515855290087577510267630757301281475501900929328503648520482148564563188098697539510780324792539621828060802948527860433562950072813890409399655663598819205965823393435733194483279602535633027177919910041769532563508816,
  10301298347189342385287683640126398979848342302697928409640814336349650496964456959773948428622856197488310196507061263920740052909662742737617813872099947610384117230889790021782683604277203718682349436525125,
  13692774156016955935865788650103754714860093878108903877925069883249999267708582840480215383399955552372787380975497657683632816036940056112813116289608276247124355361103570366991152974774650601520191119016100705478249158786260515104673654251089,
  6883236854987997203485791351469501517027443668956939891569052050144345058992635898862802974769987224524484127617544781484572821392272222231421983455096875572,
  49505105274809250176621093601455098495669314431873658426421194723276553849608092841074765379854313031100440303562387865937939233898191282282657681437866324816229935181395296745539753329697521931228668399244919364890778284053110491354919001461877506120596802954469329646701432716882608609864007642811576958414002665295466,
  124211875278588607304059281702177149110348830297336135884411178421868670479792252079829858851806040756985059636761093350017040159512489666304009652536161555184019511999225627821021912853448203511992041838901859644264162879946346700698377952835715096191169484085812054295561826908,
  55737793417142028780933156714441545166041951035275910202473524932592622917381797242898533053883892696843919376095093822314812726568176636509619244117636839175156229922751987423491339861098982336861600932447737616897493702493776726800712311604545409934002059733654604563731769385196900172916408363634916558064692960522358951072539608687,
  17774237058728429069098228061544789704998195114697179276423494206825719690368132368298330979431119740496601750087291434572218678220749173269879680856842829883921901905733208264101936763947133544619937416498267813540027830239560811031528066578527830663434806820353054591321909852,
]
def dblZcChunk_7 : List Nat := [
  3234351619,
  5585396101167622874579502592843931973586446,
  4085015008437871839048014372665304383890864334536370931544330862755212544674110108898166302,
  3628222174645642786134163230980816663298350391199758873341861162757792573977,
  8559594619009103180866636625008423611460332105811163703667229787309582867813252865261458851641888,
  5856712383914888951599673702103846522218386969104,
  13754738236720265124564245018369698089177050448925655793825036681698938522675925378279470010520419175789500017436657554414617735170159765612363370076877884980,
  22948230782633824106922686446037803281066965554873572103777305332369927813873437644727841909279,
  36188065964416306135782001271010925351787855100072809606149716380488940984545594803642677321750573310052264943639030618664,
  20382123351433517482373041030273568717134296572381441171828956077192861055976986,
  36081836266442441932372442372034807246809622876594450862436344171984062677043729452501791942647396412052717176357,
  32752809436198012102353562911594659095194320623270345261116344422735925396981907550799149835004042259007421894018186823172775001010758223406,
  3222508722774319849781773744239932563033247582072386813437460,
  1019379993696638865639795593651411128042151441515974760335953204563891263257780310378299018171975910331618887922150742576484076813360260045131553546355620158838940405012474864798085852536436545007956546,
  5560234303915185850146470695807620223112527263194705897560776101118304118932745478116433534007454967727713916583389604343082189355,
  343624254857757552617233884552255227394355179678445232539196999395738906749911849764584228420116183433980776223801517241151249393876432828757783088,
  24302518880344210288649667469297725477662856001880762022970273711654816503983563515333546333217260482268044735266760341677526963805449825884874908908897671467568078478418405842859458344250964762768478903580285725536295814237785676,
  84989213905660119631353623713303102319978522819617229544269777671551608822163434963066324201634505423080109522129344432625602886566579025433313036443063641835129718734350963725681822769377178907790384958703364726443673031788214860,
  6260267284801270050754671004435373926870293655933325644260832045376748273613856523057061531071302625977837004078111584425988634836506372354352688,
  3228807469932315931278525155799020708455320527116226598010257066002620682277117782033253593142938387052429119493318275824870328164905449288945503950905269191825092326853997721243863184088975749459958190993495521600027822171052498619225354211005088443171463886027625721267278132048050527821515170043098902991130457838408167204254743899269234424936838373435451045359858455554109395859973741411755238020,
  7935831791418063108331849226798219439747782115924629950542252456919148854325454667991517396821421549082804728134703473228871983381627955712780887674131000097816822093373778490,
  54431438883927762469598674125313153549147776797603374834010586536376465599398313259353047756120906678559493630720196654046894432058374694644817656253134358062524986442008992198334042591339772245325159864918526749975234526605685152884305329446104132489465807000402200907004684979805589296450463773154982997250419162028852613480451694,
  102745655079303199262734693999026277053025910932047363255591979850157388270185219110301244572732776807002212984149612599209097146594243437539340645548409646716947275569047306825091032152632774832303236961418757075713553778123803538738225837988103013284436,
  34685715450966278282835206532574479402460830006339853684556171467447346274329495806129767892612146047767852935588049895937028394955516135758675729573627498858611174904494291896237770723824613381761370228437595968162761939759377063902257849857577997549837283758611497092122203,
  1771675089580747911271579835036200945335582804168301503016335733947384086563777785795120749270763326936064455024464712565194096748184759528103876763434012011332563041572627455137366033078750989647425762774960490377793020835644239080899750479,
]
def dblZcChunk_8 : List Nat := [
  5506701218308,
  3634464582704941117744648,
  3379045216967950343732506336261980232336318352515963959452501018134,
  4599318017450920876452358746159700817638914028052619186409520934317848997925625156780634215670159846737443,
  7971743698240353894295763806447781260554056713181700281488923157853617209767226935739933,
  5585396179118050529098199560391335228739086,
  20102572454024644199350186963770058035227755756339304956810603569706465494181632830860581815928525219751922659316361751803714724764773026383843503386938075355450719484335702440320955915138919797386702229060,
  201373269315721525629184025651694442681841026335876318114134922791029807794740089630809632686623036325205994557590644449615956130043641271953967,
  22519888737280946437371968885684013066391027907561663024347668,
  9149390886866142112132823562943427990611004843211454820230945817979225366459784607601568298592292173949213490681789335346645171926074257932528003339361649633786870136109616390234777949617260096,
  482240543764974892797346974067570665904244746170485010302769764946758980763631777584137558110136286538526876971823611131457170986,
  20871294311867883145382796890739523685052732819649269737691281424206958321017299483,
  4491521620414529020615108551078941989008720990197537663419548921194618527244353474198374057672175528482,
  739031482944565545318674957143542222942952731835751784730872171929221018061248229363570771045926008534119145588508595803595246488136317901804037133216764123924555207436654601136029244,
  157537515268216327006136316746308573180534672854841278230404063965194717505049,
  82593689622681858459229831767344970198000965853716354483133648143477881969112854935457386505157738567607093011059259859889979579471179387777052033823115810039101270123302364333349171514424170037918435570560025380466506703344950460267242657488464096915174997,
  29379942556120124624130617300747718758052800849135436325797536350516423681831681004459986751127187216241961685646103894604451663943634681830599730587554590990725834445175266926824450972456773044098526588968579966894905294713630846624171661689994954673748,
  118457675245846373848017961218053128419089764156913053542629725699610658783094845371037823962850631144424606786426328668838585716913129972615645627950631783699661450801311454886074934477513158159268214320594079396773276426377183574390919169638838192810723910374317426216538,
  6260267284801270050754671004435373926870293655933326802383499303762396503814500844044803298746623041623363867002727407938415510667203791607048752,
  355751042814463290118268532114678595863733893335338178970681891201272888935248132628689630531591876316609093262304618023,
  6883236854987997203485791351469501517027443668956939891569052050144345058992635898862803215022791287804548720573980500678455962858955358088082729477905328692,
  32303588463845012456469835197184831593585284169788858596861649854166843500632826698460178748591247418938497398460172507428953792678577496533450561264629205227474866750550547568328049166156106340821859240962347537033973033904846515264625439584576116080079579320946264,
  143206542136228397026362066255758405798674228357373911355911902337143678243600839799957946765136511620722721523499785688481473658685495054259927932926614399283691214663010854416101511110045252091668767206047380536514026738517532927930297730932671424510377232585611401768280622104873562332440811106,
  12161626511201855952915607374154142006671719177797870446181166986451832636976476474746482784302767633455172156835431385805755716266798394316036781795622522105517726294574687828102313542610254021858860383688427929895167394196751948,
  75118523111707817113317976964266285511631872041991853119348503897825195183190500071725881335245810755140509707083528386296403155357204219667989530313572308689334362375242427608978403366784032609598818676285202472455767788311912806558133859072593,
]
def dblZcChunk_9 : List Nat := [
  6064109436839235717959176,
  3649828431581422743979528,
  4183055368640380802976402014385634229609293839064017975571295690893883098583040730279641154079,
  107791542099071112459082279433,
  8163065660922799959521179280229385474265149617332314007098985879566821789684881547163875870,
  240555408823389002944799367401692049349512777579115758054089575827843203844766472991136175646,
  8559594619009103180866636625008423611460332105811163703667229787309582867813252865403295855808032,
  33538876862666707481073544651020992776795369294482845105695037935246817259900868298639221008346255754461961124023791382444513935498197161669167,
  20973280758858608489271224369931978235385406676491793,
  7568198758285024563046240087670690252572510629051279880539517561755030694996137937409428235407633558206812171530456720533673162429546789662176011179394127059962791209528,
  39789199314600636053070804696172123454624289992908678266175404117472126468684127002243287236300692949996786171816171452450528798194220,
  15333805348718774482278508797033960919016974,
  3460142393847608535864087742244423299187359535042973080125983809109527,
  44667149805330902869418351250621316374897042867930691082921173260491346706654355461617640224121529972824303839155999811137920144314894959150,
  185987470474297442177373600245427634074287734117820158426920579695165270860485429542965563757493792,
  20382123351433517482373041030273568717134296572381441171828956077192861061228058,
  18283183138941825927168053534633198101098747207596993536581615962592391492018244053597829239086900288159015562374735738379708641119196217954838466669589905477021615585931375507511539650525138496,
  20102572454024644042711028137520444153582511033097503149972252072602831555929132175907204350591303636812913856381229719513605135709132876852408583372429432112521581118912693615720106961780188271379545591364,
  224845055181191679217193236011131571463792969344808807100186351038805548885990865255608808654202593657169795302729502512680,
  82593689622682065167677251039353790107826940126201181485245353337359049232401360158084616526118018982814234847653031940718850883418763342779612480123145129154289924899455771910584384083218855393349303465236242071912306421119839346871302578395354852594951765,
  3715299605269657567336674988453568927097533144900833833437372004987707183859226,
  32303588463845012456469835197184831593585284169788858596861649854166843500632826698460178748591247418938497398460172507428953792678577496533450561264631641398740879124084425818634869663701612302599123603351053054120124599739172920228472110479127759921981832350928472,
  34511629070679002891332627554905059844046460420036309781234439494617698690622340393864202782291774649131071111695910,
  7390819099887719242309774556027393294683521021605437236998101081225243835805434106341599932294989420535540665562178105785688560378399591684887761409514973097609856567,
  71638606178005044091527916874185834418899414102546551818226341150117106612387180396772271476026354556217679698070076357170489459378437251728047876657078083695730554938547542199114230505737335786436861683163835977308686331345505658737737295,
]
def dblZcChunk_10 : List Nat := [
  3384858912513541,
  53273791352228492888781096457,
  75351740252579099124702670414162443,
  13619155002614368827698950665,
  19532889834473476269534997986565605929531918,
  12509861550570590422316943637213168790252935789685189346765060080775884182456414720229788497804958769470040302204997412999386980517112988809433648,
  14422888401307188860590810849493340322901336787409160970206461434001083591407424657634039525457965965696531262887023551760599359392880291273818728215070846465199670,
  6721910813110043129481504871389364138561651107540176884172644381734235805237495674128590002279174205393079795117037090739058737234915156251693331961754163,
  7784905955312845539238252840300912837893718176318309931075219972235164428559150965276,
  4938480248053075995336909063563186324804379024396774809363238926316123099669142265221870045904121593593509456119334,
  37056579547562297483040769301515187560230763622474557036697309573620675568174689078930101577472587069493519302286367353731625,
  250194452114707174805139284383236068590822779969039578679748889173049142848779195833011973187486379789825941397829925778800925512583621165,
  24651507884274117627603223284129948817511610718111575363837476301414377254852324674842920786659812026359453516301862,
  52888917658833151798711339162118066936807489696960612036021403467029249731774372861354423498392557445508039504808414883772782447331184623152533956062844044601311560207928,
  157537515268216327006136316746308574562081008501506326386463549602354157323801,
  8521034502674418628490645916461371102918658289085912739174305230377808254978246607821630762603213997901643772978891775431233603131942210871126956455881565920692093017255725243315337789,
  49505105274809250176621093601455098495669314431873658426421194723276553849608092841074765379854313031100440303562387865937939233898191282282657681437866324816229935181395296745539753329697521931228668399244919364890778284053110491354920923262051795736034081991174208439432605588688514552304974387135528323799360026447466,
  28018896633262753055402038600577745308635075896421654692453761261147886065253366017381036335276975153820905033012774012311145579664136247569246013011842901304608789570226334624929677432422779255968482895878768219193370745317818827534849283777903186,
  209403275680906771884479779760475802667246171594419336971069081722577613661344025430340225779011046938681230240293,
  8725539099565641442205112398611182066762758607499579651240507617860684570424882002167413266823745384784432182676697462866613758828225560053128750265631792722616621932578209966019192039998,
  180733994430273133513372876615304877870365398061489575367901807174523028752272543767300158283461910644969211289424843309560902279241467950813752709633033270839285649656415335081573476897517181337062352617546923714538814022426797820351191056846130585904304732762149211868087759195123792652387811625200888459959867769563290541064698350596599233261391878899103819274126970,
  39052642705170657611995399574354999305185219133079394241249789201460078425849210847865612022073334456257007419985471935104555498301680144320302781529094210626039409141265880438676346762600916636972246578923317131800243102556875845792917294179469072686175483344635862379547052633506881474144,
  22519888737280946437371968885684013066391027907798058035852820,
  22003439722749933534836305214921271568785894151704152537290678153351956525816672518090041085739537769138966326781054997448145698018669645033689042192345319892733260544215713008832088144009152956562141501023190083739436442185833527875711541576311492760411784070179983384443810665333606522492978749325118053,
  139922383922861531719136412568242290101680094976281107232894205978151140036152750099355133300989736075937852139197024380463694344622598182834742125467352077203847152818406702182212306631918121916972675836538094302240158138127028680133186309713449802301221644427772303167985310205206727977240908015067456054097872332313332086619748532957172229680757131662575563031576422975081104887154759124402076713869575681514318155512537504158747349801017626429223830372889329748618517891604960066670849472694426233838580979163385977636077896098201138867,
]
def dblZcChunk_11 : List Nat := [
  3641556183714190640294408,
  47316631868932,
  3001195040901860979494344062981840300975241340474897,
  2603121815685485095151319059642891,
  18191421250322345895259639235874315,
  7424264865219922579992535438824570501226156402891454630923480961069568382482970,
  260011766758800772928288479641509643945152236160561984907879788267132929929445712914487147248790087050786,
  331318977116107279544946301835289779923608427248278799439484152199023299790218596000866620365150157657087867428,
  14422888401307188763816605639907885737105088818543864640438480547007912551988040237172838071750477834460181096545183337999075335998805789844653085518852886829731382,
  3989272574868722128207484224197314039103120278004810529121780967538251984944567029421597,
  19532889834473476269534997986709641964303886,
  43535951243202760481765345808216391797287262863399497644949815269406513490402754698176093758927550960770385388731107383649407263067727225686072660568460672219929765906644731450,
  19913329484443023322534313498558877587677329993899972727633156993665504739291409756542493,
  39789199314600636053070804696173445814436460126802194179461768609780611967216027084504420726513118563224932724605935480891316207881772,
  3715299605269657567338112325438678993181647250606699548784198761471593595021850,
  7935831791418063108334919359964664190000536189494573268270404292622402547838396027518092433552457018074189694406738347088454545596317105470098705122827300270473204141198935610,
  18283183138941825927168053534633198101098747207596993536581615962592391492018244053597829239086900288159015562374735738379708641119196217954838466669591284301094494775707303318340641871588506176,
  26094630950375230103174260445477203753436986260508796845054031592931492314909925700520199104470177696850993701268708344838717560902364782587854203779104073815614720406221537501485717885589952819020005777365312184387231939768249939694305871,
  190451169765892528815214622286509014100142391847424779948530768112334791668622885486569244947055117857,
  7568198958795607670149726257290519895554100217337279547892126352378057757178983421996517427711482058561497130182968002156066094434766944579825781548355325926049394460216,
  53919028486872696622585700288638514743598304416611536326235049531188350335524988626221626840666109193593636875188985548791847977729636964643414665667659386881611462121963435857374741313091391825018779767683391844935,
  285885960909882685416069420368344505552136517645025876521008451406525554107297004640032548363747788659931020837008934,
  36188065964416306135782001271277777086055133454266931582899606107627008974500039706620784599384711294392823540690328679976,
  8321322536054269179538332260199834570577471881045600796648226821392296772737594679632347784853042652201392964666203622564591614759903087602375210580736350476347243307281506442937916,
  2707188648280377617286382044666649885573415969242707885395462713225191232765953119409118618445445806196152932271270805092521084664917439663723103391396016416177154277500594562509688188546877757553884029670415582559961139297672556790109615539999154399868501531309924520609458247674004025039911105031239407006806862006129380654108305788979824,
]
def dblZcChunk_12 : List Nat := [
  3649799572472129600357896,
  6054682020243750488389128,
  2795080766468324576393672215270895189493262,
  3715299506837138243533205989527685649472342042327909933157947410786370635957786,
  6752329559476422746222429340218305243275750765761999565187107656214,
  8358979120126077270787532912305186912697803627219393178546186698918224823666697795896250884639,
  22103012469881784329045472063277921041733153340493191522452038158354241289864389847252393082709619491501954173577959877923912757640573461847538710337569226984203134109795056910122693135737961553168461701904264358530632,
  181127745640278639999415187757338449324509976782938208775383811605,
  8975385487222089318700347505718603440301068427484367279705340174340993549005958459422420139601152708130,
  3715299605269657567336674988453568927097533144900833833437371743463368955013658,
  13754738236720265145383813274768584631483778772545993131843935082088047260502696869624242280456482415359981182264623411955905679698981555826436567572418395700,
  33538876862666761637422731943896849626038577011709946632818021585390813795796739980447287199293280462644943625789007986673058916974528893299247,
  18545733284617795909321227575241474050717091169954687187399133182709147782621722,
  77297239755043956057628405427115560378277698709659698164859744494198465710872765123955399941800811050670844926689227920462806630054964300307134199884419988923631832990942138010327527120162102990918651359301797827694152,
  402046983565657141206394854301850723972177282250804296627970326368918203640331870558141225023763868411220170267708095929116585949545219549909777487456148393731230406822068296211342848914866309170753,
  16553548657927729075315459127273908707842267052916592990439193250682778452235837925233521487016573885918243610729115448392126135978068325812153031744975935375663644535590042097767538942254196148046961514979204807439923512535829228880283450712910630727389910480481763929,
  17027541193125607378006031303324921150783772773665369988029465044469005886482302149383192173286248266845024714595392102729257793276753479572793903452894915175712196878816283604447760957,
  15123494628289086745567273826022843637870346696341520168220241242501223384160707956645098126829243392770160271569172807189745285231429552314797327895167495144373481377336,
  22410381623665845695542181511684184870479722873953488382080991400277141089291976377300428318,
  16553548657927729075315459333982356127114275872826418964711678077684890157425156651879187797020559944333503599819429361721471348131295136012916146356459846289941640341445423598700298556194957991665261615635321384512087846273517660371026420032779760206744104900472221273,
  24651507884274117627603223284129948817511610718111575363837476301414377254852324674842920786659812026359453521552934,
  51909865268638384324436221937128850423166058926263326690551933879925511787944830818433519201136290556459354604567735633137863179170892366452938147075127835910336032065111185969125172708303757756673388045540249047975531507518891703634964642614286585003258080591799238494355252881413430558709411928701677397881418809110536654444,
  102745655079303199262734693999780511507182846347239452015601482032332158896697032346174500308195887272028325707287689090728558052042337984455548202928573506354583549827187731109298467728928821462105899561512634755570926392462664987154355949416479853645396,
  8321322536054269179538332260199834573671782658664911956506024677362966035827234489457246700922169797131820062906057755996006879570716346157241736955965778472232698445448774215009852,
  10801694215702411792228573293048813836058443311748582189547536482862711213911960029648398300658240109190247713465881233729237079780129907185818750972284621620147211864403539993662501428256610372428349627074426369607,
]
def dblZcChunk_13 : List Nat := [
  3241698819,
  6071226461866849430670856,
  6080680427219521419359752,
  67243712212372645984580963143178,
  6752329559476422800298054106962644991655916844210651925920550098454,
  7424264865219922639449313649111819810002011067079750900907053405976875642141210,
  10347915084771235512535708509727069673008415163504080183767833425886808154314771297221192895583709789121300047594914492968,
  6883236854987997203488454267508604876233312295277938914579711042320000469739434852399228807709860073042438732286457245010592749578987890676452165246359963188,
  7784905955312845601583203508931075569092668756674216880669514432226289045662549632540,
  16085859454015475405072265239219356185736603106170758649349652,
  8559594619009103114170311859525512048051217687328743127029781477569551165912084940100900384422432,
  31985165465037118565962535804650163293875290881833979256456395707503141208454837780425345610898285353321975352359460141122904827184819757,
  4283448697487749914457659953650976636615429724960669620544583409773726856284126044746306025424416,
  32141459240279163132731455895029995445205327514592846651779897040331455590783004084475527314740954571525667,
  250194452114707174805139284383236068590822779969039578679748889173049142848779195833011973187484998243490294732781769644581742497952171565,
  857711735840024030709492835552109092787339471187996489275914374094518426182797193066472460717810449432834674994476433886499681693310802480856740141932384493292432936478980170707295825380926,
  13754738236720265124564245018369698089177050448925655793825034568657332457987481708892888252451583938722209482410804965960695213890261815806496472786354048564,
  29379942556120124395202230206048554738833878340698273444549841993355125916910766880300953807386422724957471006558908752378109499628644167399878825453266058958933890536659527575202647431748216294527910299204326127751157719571328029256262110157313563807316,
  26457508761979352199233542654683457049288891958289643260817455968599623413582737747980138131143053271354170008101,
  17774237058728429015284347783503057830160230575674771100266063782482552503860305126729689782733235437326165173002155212284826344304521730561970541199313821418556637448058105448181774984980004996357432845099127310997727642852520988576364022136062519312440314231556470762469590620,
  39613445867590529759799648724376209860680923161605457426224398471882893116621575756160028966618542969449232340685678886507908782803130779724984287193096647931530714727896319546,
  91716793082935126297222150385987306918357548539959920949105260733132547929970151681923583172708766290265629891709382827796108254565772324604377613985863630598775512203860944218171322507498738988122104527072148566879365075670919512151625818795269091323486582639279937571947996196078003837600440109458873686093027900836833903651526629289618685841880783399382927408724154584925240286050962947723759236,
  35518171134888244693034706838784869070818880598984817814848992079705080672805648006389176395980861426967838251994693707841591458686756269973508483234687606038067817737778219786916944405156327361288163982469429586682200603524993557706208144467390060243074078984096843709129166428,
  11598230849458557174299291231436699579107611306859152872900953342370980677055956191843588196396704538872761025111984858815166103833971727122105616722852909064106763138966096885457778912524148387845758934947492728227848259146,
]
def dblZcChunk_14 : List Nat := [
  6054682020214063662905864,
  3641556210769873274414600,
  67243712212372645888923447343626,
  8975385487222089318700347505718603440301068427484367279705341553165066428195734387056630547192255363618,
  15333805348718719964534901940938051846940174,
  266252049161011991478567403152905875399835889828415472545668903185544120246468280038939191575897291414464035,
  6439523366654116990615635311310660405435215206939564171082260,
  4599318139304477717111650493308650083693115899362817324620997999795305173063100586345236223591844908042787,
  15858133503352857550318857174194143960359635917685019566771372128532374008606113112710592508022779715743881161449541798898445359584809632316089705258851726497194478867133877818,
  13952259013072054916429717528485818214131214,
  7971743698240353832179970908468134746003167412549949369421025251568808374844570588676637,
  24640475178118189820662336371548708467966028261035121400105361117383812533616797441800336955220133152290,
  8934952037955216832953497398722234211165341042373266229337675145046276934722081483913783298240049758853486735301116057770470582186786425187060107682792625152807225011254671134584832614237759,
  22519888737280946437371968885684013066391027907798058028502548,
  442055333342706403898961890634018245564012708142429625270634401436915229576779143842232787974771756220163348996071592918874629973948503355394294646833281762809554043573489048773824496152469119973801935209760325,
  822001340936241016272399802971544080032625145445462749106199131999184324449422997985362658858575009497849846655140937575530279718205457533358168029176119548061928453027527240990937660,
  20102572454024644199350186963770058035227755756339304956810603569706465494181632831193692077288210780233980285721231524309868981916030909053911025047529068059707969454174889314659958629403928884523170795076,
  12216661670479092145832401139288045605265667934476774842384059278267871508690325938764490864346382088645058211580516435849148182250510287226415,
  22410381623665845695542181511684184870479722873954869928416638065325297181101092653982811678,
  11060934876879269680026125001090023949174537100222476356149975060481227818631633193646847933966098108094859333399827877243979711745882070942024658983285771258475771348910967391612573390315879671052617920179142943311432,
  26469355040010871977453237717380961496341560033940501039017987911131807208264117346008885906885484749147961880461034305517097,
  75866353083741569335730403321414197743856704110199604924073351336887644192535151658054987108253378803677351473648624393183915385949897178511027292005894021703790436064472701246162489414023438639403104534365925919590662738412092906353233622481346230740759428872091136919803816369621411663604401766279519747189299846958721294688567522562343595957284796186629530325797841145468,
  15123494628289086745567273826022843637870346696341520168220241242499901024348537747158450279255309292843573054720505029659276873822150888136126287345159967299058756750904,
  6883236672624684099112402144966425790661597342488257851892221634161170436797903351815507678874888087532342839625301985315181659323873309659249173227787781684,
]
def dblZcChunk_15 : List Nat := [
  5638862047571461,
  3658101805314476825642504,
  62625587184329187483143,
  8358979120126077270787532912305186912697803627219393178546187983048210319313904631004324807199,
  7935831581167477851005196319819953575318214782930731659149671470289470642203866406844307885444348640049729828336781719623536842139382695246229405698250875705751969089791723066,
  6883236672624684164589060988302708877887130733741701157116667693392549612851370338148308316538740795379170044567127801484315902249041255083044179958428609076,
  5997273481128846286438065870954338838751628256523793,
  7048434352767676639413684688201816987779467021162882335986492747212788737375417665959734688892619272886600505123340264459767528854310935377619194819860841042485,
  285885960909882685416069420368344505552136517645025876521008451406525554105918180567153358587789392120026115887599142,
  16471920080911846814793999605123419317036140769831830954394232341,
  14422888401307188820008079695216637090069527818801848547289779750050285971044621123544974505264526938167910015216375213702591200822309683776688290267181465020925494,
  9149391129268563136295124513279384233588771874956068075288779519342373867175081011731282877536852898355686021956132814672024077007208530163595004501759979064382318285393298843266746540953184832,
  8934952037955216836818035096177850436365064814079569562870279185539575060294428276002467685672280547061988125367950151400867199722160786118295845997943262966526780125221445391823038638230079,
  15123494628289086745567273826022843637870346696341520168220241242499901024348537747158450279255309292843573054720505029659276873822150888136126287345159966960409171212856,
  365659601416752722076484910123190933493039922041866063071184113477027680019393183609409993572413521606528618116664662221476488866259480771888735294182066274492618358392835393891417982525,
  4938480248053075995336909063563186324804379024396774809363238926316123099669142265221870045904121593593509461370406,
  40624536091093429844378722350767011471404191505669970710097134358722389264562151210665490851778161983838084195919407330139049514,
  8559594619009103114170311859525512048051217687328743127029781477569551165912084940382375365316128,
  5302652789332482268045719668556339344962646962433994300354101402395493221387764977756258616164335543167690989108283436521001,
  19542980320918997495322562014933944754312937667159653122029742296169630897838828613602599180560535474069539098403440326215492245971752114607356716996217211042172181852963446174001978521264965944344365087264910156870621205288844592333663061599311086950880200969830113400306789384192744490592,
  30517088638702162759297797585734635168062029733227393805921102985493505295232139753574675052187836453698403324144742943294960129663889632200239,
  113539890432217804081152200839849946354412860899835441913265350436788415505886796460909742579889888152089626917808025243681323508093024656547726971190399054445840944084958023189667977605887108251221935791160652301311555789987190879970655092017710125935206096273107152143165664725972350728748945053847210714676181755509838852973543996978250947175404772942974616611890958773316894372991473884588002994944671611699997311745567373,
  37243501815936576260711150305968170420116606410698668778299501406381521571810870443503847997643507032278616079156000676910597042509148789671885896078524122602030926992312590121557276525461874553159643626649152045779087958185067120496806441167514388021055842683533045943747379583782494,
  10059861667177092173132503554810936503758146779978447573571231686537040432793916638762658253763910188854185435568242746816989850589462508733060312452806052245062488921156685401866876624822154239740307572292,
]
def dblZcChunk_16 : List Nat := [
  5515297452548,
  53273791413333332632939801097,
  19019093003728508888753651671562,
  7784905955312845579678246841780066878696620188936513945197771383014121372727371643420,
  6564366028427776490795068206029396340826274473660687952870152800362457741054556037156885620054311808884991432379941653386217104113194378604543035311666,
  5693679927209150266222729021436760249237033294271846164325077280929231269693021364189901094337309641032897981085952643693216274581036,
  33603828648517319869596923116626969768488428440498608036373131137326418121386067431887417978278730448418,
  6721910813110043181813893020822350490359751721537477813707821604931629884124200502357229889767283699881172661898937477550284891262985444681788759150892595,
  5178371727387593829973144332558652059016115938512505035861781218000322859488683931747231852153748719795706271633227384360,
  6113542270313740196680614489057723904432790102501929567378418289579930218637741692692883673569542264884976753762942212907999465574884062243375,
  26720902093184235625650442696168656643519473930761007969335328351161848130467763917332683882977461961575417550099157345114846782364021537369962704988169043609453609625476419945023702394613316941663497397954445584237215181498253605952267750992,
  7568198958795607670149726832173322869896004235621725934685701966353203444137604995436158020586060592865299881344647889511519549952496969600905687491563938502451245623864,
  4491521501416914881499797547969353702689645703100878011740471470643700891291523940297802710545989641762,
  14084851954401551508873024793363030662639389463087096967008189524058160394754761594495224095187437993328620730638974373842847416011757113166271045194156437459509,
  233011741297978139300960380940917943223214503348841870836679720480972102702389653616595988336472194446088691612547194379474633258,
  7935831791418063108331849226456651866608975110470221019980247444380591605942671176549576197374626572851738191960804259891064941528090884100185832920251818169234849072280503866,
  39052642705170657611995399574354999305185219133079394241249789201460078425849210847865612022073334456257007419985471935104555498301680144320302781529094210626039409141265880438676346762600916639085288184988005575469629684314944681029984584714494925274629405865915760329352919530797405310560,
  20102572454024644203701269400925012028119650389894978009739829505996892652337221398920056080606920199920387105045426903545977062682891223184591614942282585392031991540724214705348742491967102089785952439876,
  57869205215592221866398263595116615226221180361313294819734417103197992644812928300804546021981256063746906018626191473081201459816168652367835868333833167516487866769562256817237467622222131986851608702889231942,
  16165574432969541717542913632772122428068751629029767264242822222952374890028572851160506418394320860285156571082693710454647174905878028368506912738042793915662184597802575308743902816456494720212358882803847672729265482288063833369504293132507802660286871443080792,
  35183807749553013053222770811572428871216532175526940164753972810858414548542308149881114964945855640307036526352118252393481405927235608971542884002177023063605,
  29379942556120124624130617300747718758052800849135436325797536350516423681831681004462166903241747441690569265388183899987456836869614230570162649077099876565822302961504730693388887628421719735005457585171024041793291671394582744149031621981720987831892,
  35518171134888244693034706838784869070818880598984817814848992079708186291134278551162312226922109164758900830913337179324791938853510770491142334920510000005076761970973961793262687402721927729320334990481885983481636963021754068227852390545717874580104118008903034294452735580,
  253153026682528364375616475517477084565360515861888204503272121491061593700738006732657790481680803487002475035161430019575847637298981421,
]
def dblZcChunk_17 : List Nat := [
  6071192986563540185779720,
  15333805348718719964534830378648713459402254,
  7424264865219922579992535438824570502604980475770644406851012450166284474125850,
  7250258657441330682186639720369192658641021874674143218619536033844688438809,
  4183055368640380801167150538386175132067544109281970198955827254978973919485297106352774715935,
  75351740252579099219381616691389963,
  20481719491072859852803930048761697495493561207312,
  3222508722774319849781773744239932563033247582072386808186388,
  6564366028427776544740129903146826650741945040563944085136080165941958676383794037045123663773984799022579799778606202422264911268613756936594747557426,
  5830328245462169870090346007555656218834782646856452699784525627202343533339631829106544890808074986323445514337465497966799337652203053,
  15858133503352857443914493277474181553503029808850221304866322700628780816388232346058092292522865619142430073358741429188430648987893986039505601690187030118808216537825021498,
  35168061345147605463674173155988988521920981153331643789549280097989366655117812877113919808047683473990705347584371072638138644428957586994594853425,
  5302652648844896130040384384806799261092180382103363893713424046052582490612087749661608905256227987256652927774913908739625,
  25483038037475810647631113716286331790465806895028121918998077727472160463779224316914256937959157907081048536395222993006560118068715607995951370878031322085561250396700720216294646372646438299824224391958312680065656191179931581732430,
  171189990981898508281976408170819525359237390487746928835238328261365809408693908777477661,
  5302652789332482268043668232432467623647310377102567476579614534361476383006172291613309521991505255456381427171193755885097,
  15123494839354309770961114022858617312366874714653202452747553542962453707100719527557562054316397397333176256532211250128266632021018234093335090133451756576253715418680,
  15123494628289086866682870077318328819617877881703395430346843842061432132713581152083648589169963665475744773834871035359005586898471853529715771140877805199018856287800,
  36012094817431206144739510856502868985316379574917907456464680757168904157943155119859194493221018474903945633131862874760897973171695215431784928904754,
  38876713919161909602927635391114896413624835729199663704474092157775416543176399499500276411374617817912666028525738785531901464671682269558988408444301405542839622750485639261594449633170446435929136647900444655997266182247948212825298056493227183478675569944442576165314431886850226605140115157632582939707739958360814470517683143396808897068862807608708086547106693606127229,
  30517088638702162759297797585734635168062029733227393805921102985493505295232139753574675238636794115863114725081804542795269565170270181373487,
  11377652958944646186970794516855465505660046607370372390872195742965627090075664386888836906147731551905546312044390708209147159000620,
  32303588463845012204760411658557922301787476134436308543489751245677495072536001817900171069524830422559626486793910934761508486966259416013729000879275600814424699410855302618757236713211775911456301583291458716461803877101338513643667360419190418045427654630324824,
  195021997840056914728581700250949526827080335090327390442666673774437619057804369768444658982578171088418,
]
def dblZcChunk_18 : List Nat := [
  3391463505821189,
  13619155002614320406215588361,
  72077246663758610786823,
  7784905955312845599898206842234161387259821008966504181141526521341423056413307554332,
  8321322536054269258694755934344465319407232863902644778481013314369670171564843762668285226144157859554503229789389438369187712410614626593682235181630616369478051156633064736556604,
  7568198758285024563046240087670690252572510629051279526947025662655955780999646227578431713772380902242979915887476956871831089044674640640883890844081430613112932805176,
  19532889834473476269534997986709641956953614,
  2795080766468324576392590883106911308228110,
  253153026682528364375616475517477084565360515861888204503272121491062655376283595031166496244653224482006237894403876346414152607632197165,
  11060934876879269680026125001090023949174537099495746994017433268210727544079851645389210520354724970689105390952526199566516628350744648504911832261790456907355576180536005238445476629203239220605249750196223070963272,
  13754738236720265255537806367390957184050310280966546479564243638433353928941333779773874808558396577543706884533930767635604363294807917181232208366265961012,
  289790939075729545505791929898026185978871438915488771946300458176913202317164592430297705584584114408542363344263562565312220041026099230758966770897062563950578374504929715220508905148787263,
  4283448697487749977448630790970145197366018618526183249442189050304853920471535852104078623508000,
  15858133503352857505697672383159578607859002457066535274228406646146312345877568174678128917827820295255600044038449640068515911165232230145274361314227070556734136986625915450,
  36012094817431206144739510856502868985316379574917907456464680757168904157943155119859194493221018474903945634513409210407563021327881316033028845218354,
  6113542432284899422510619039412117740741553423473089071976939879022290344139488292951869907527739677743458315377673512256049567341406911530543,
  37243501815936576365505902881532974450342271724275367633624875141187632343627495441839191060923929941033422223705695196431659849495909184619272626193544881454507606075027804927031981183739764167108078818300165721776597503028625031468990352011623082509679644078696089390322939519307358,
  29379942556120124630489731406811419517123366612858910644949660167352019234276386734271991451269255114999401764461740983536902763090236870651977817039293269283640712396278738671133253099194793398589268974906601622702431977059582534478692926038101471120980,
  63627864024699192880168095603766591411925916496475664604355977437147759468113938199026784167049316331211431060664356249827605803295029753313661328250256744551401960333165179684044301584819107882992345301745736724844594071114,
  788101752936886554366577524542801981790662113821860144965662834349015554186500438397442584276159596941039226219458818306770030304012174165863126729629750055311516635258304531043859269871496966418288372201813958434207062860745411614004137742495656183379,
  32767474418089737233913290138889503545310231090059920093781399728428059152076829638461031158732998808743249558265273994384147081946648004446023829161522,
  11377652958944646186970794517115275919246443366085280088011035158707880025147716775225302192556337687186723078844661098955789565966892,
  45024630958150055258445285685034793365144030786168795936845060635870422404868568953363916413657807496489094235537252974249465464452307455613422936856452514132930698623147002632273195686108757951337305431408947143049581780196807709732387482691694652661239194502411549965456492851324977403441822259477915635302,
  157537515268216327006136316746308574562081008501506326386463549602354162574873,
]
def dblZcChunk_19 : List Nat := [
  3649828395509744767347208,
  2729570988687429194061163731277693125133,
  5585396179118050529099273967138395056508430,
  7424264968833813290549350567952738378394451153628609979113194530843267593522714,
  6113542270313740236344078649735242050666466736556349165991146759850982317675667532828772291731969797172014975010448091449713727606721795989039,
  190451169765679439407078602038850150043969386153529470686779667309939859776623166038856981465073190433,
  13754738236720265216835097975937497224874046152879570529260425329256330462498303531212782387985732019584569945541739667608824921438512500549972810350884567604,
  3299848932120903526176536314243720339953765425723050193906768405,
  157537515268216327006136316746308573180534672854841278230404063965194712253977,
  6883236672624684164589060988302708877887130733741701157116667693392549612851370338148308316538740795379170044567126419937980255583993139189243086963042420276,
  8559594619009103182719310052805481852763545780038846266594994962076651500176307538846210028747296,
  49017123449026925384729487784632371535404060722891501006790191459297955637803302126945996298276396088075868429290639169286833046271103806662080250858064204965521563824262560188038015031720511,
  313388267796580206209771239980522487523865290815094695444448547825816226127046418266479722016538412652000074395042799647739302640544665279384639796762375522644432438,
  14769037722938561351688273607901836380231196486453092912424734464051492834349692030510053893390875584683939855581568218831453389642045116187328809233593820181427968567,
  355795769815309663831839262024416730264993078772717368825776372845740960776031896728215108839078224031907928824286925069873490772260503269648388015373449275004502640149923078379638875366148000426845073888901605623367,
  7048434539507709136369450343904769553436102317011906448966709299347809340408459160435510246164466917913288014251487487471086785284909684563166908608735310624309,
  51909865268638384313200639844239381360194947049716353258143030678154435729406655558926665178310497263126307246399239857096496806539964526660452871438959481296392038669409330099829892604397879468845090117928780113580934192802665406304096634879295026423706100270922761294671749588663828443144028244495863406140521013197714493036,
  12216661670479092243668800647951895030063616226249353573120476247057692205708026051224613392212888039624359237112419596474554456311996742486575,
  52631735539391431181137034941563447524659914380493587322902764847820428844727692467863149451642362749905174515193949300499687463858712343456435089103641826998904018625856698467389709774603643898562114,
  277577462520817957045851317421901739128671553993160198130004838088834698106988268245816129910972529983939674304336112167,
  24073738168236442995706272738646083537479710185330244507961627697915761312808367607718166984676216875259264924197,
  10596265046805745164836565514202486648453812455837875686596180460143722617204968608194312260072992823260578400310744624049705,
  28018896633262753055402038600577745308635075896421654692453761261147886065253366017381036335276975153820905033012774012311145579664136247569246014334202713474899837228845113568343086708335706541522488173020942523517785508568846992512290126705987154,
  31985165465037121193704651280854159272650703733660474735239012024023784664469871217722341924348199495010135353861719859992408112849573421,
]
def dblZcChunk_20 : List Nat := [
  3658063713817151479481864,
  2862162629033909755829818915852032615514703375,
  53273791413402090592586958345,
  5585396179118050529098199560263791875734030,
  3895773895681259038836138336347075393059564605237942641022274980454313068569418532380,
  146718244318120486108713146994177785870185748538785873195532768932374,
  37834547544916560728455635114355954780619769828086691638545258304776986375974632064499065305763187626434607219715264039,
  22958505790935938831049225557716515676594908086686930958030257654762246883336757006908693152163002664558115,
  278344696444127923093924920879705283628219434252226467320869334700173753076248587695269136513714640194170692981600828082956447710034645866450834687537,
  6113542270313740286584332277929912980182830286468593680238580530584573835082791659820845452793909059937173757528767901232150450515160682182191,
  7971743698240353896021200393145421382750892806834398085805582778599719982758450823958045,
  9824083659352628905389429276665411144047496513935196066502411884834500013532402327756659398328143266017087350595558459286756822921613919938499468033021073771666687634735288280752551670462686569655189059,
  29090338525781700076281277942604585947054353685762370611363190508374310848888037387320525716805843759551691556583028985469481,
  8975385487222089318700347505718603440301068427484367279705340174340993549005958459422420139601160058402,
  274095090869445243857781128254173274320049467146403440437804774720423871359292093696530546934399605498391142805690218446770299515608362308218532220079893737794874653659239087722007100,
  6113542432284899422510619039412117740741553423473089071976939879022290344139488292951870093976697339908169716314735111756359002847787460703791,
  72351792415372437609367889231721285593293922945399339244392672394790612403217202813644239304820860705686756107587538335346485475275829170539491026856309268084553418723068510082946833980462274030615226931536416410671555667942182123753102049821807868930324339575891871329227482299149314075328735936888105723247769487941703977976330550874746147138488661957767244606869114,
  8559594619009103182719310052805481852763545780038846266594994962076651500176307539130983544524320,
  33538876862666761637422731943896849626038577011709946632818021585390813795796739980447287199293280462644943627075673276938091052070149851833903,
  386886516533215315987796784613943097348272630458515736463400278558252824329103617719469227403324360325669692106059780809274100688155863066779437357967092664511029,
  10548529507521886451973864712052012075904245121143477449297739157917073601359552520681641059476649996315513020997126537158709096664724799901005672930290854597764094860353033414317355238723987679168470228286834246,
  733353026137778775814343953971982405676873793282219569616770219835495152009666601816738023649171975722182247804261868352067726763653236823291363540058103610081753736722161477913037275227667719382216984677610314743017686791544394221133,
  54431438883927762328222333381072004731875255269861011262072900501157961135071952987828827605654837458514785028613994972229625834313488827236153243757014366939158894868965046250373123476702172743771279951731384668796139674000632856579853792138327434341359821632584047063310050307742933098137769586527193944289752493187361933507546734,
  29788506650400460878112028614482059397409394135382468565589759521208502971073492632920230023874995263386936624509376491107133994,
]
def dblZcChunk_21 : List Nat := [
  3249047043,
  6064133679754512767661576,
  4709701649869742940820567781942183997837167007218858578525511197323415496913401643476455441368090567524756004,
  5201805549783679218122921474642443,
  6721910813110043181813893020822350490359751721537477499654600932160480458498993374741587304452733155673431678323017163798019781002212838530670682896400947,
  139921421354408727749550959581544673115588225177591331759486484,
  14084851954401551618622131151540380450060300864439456579185375686521300595732050349778659752060193133281209355960722611357039450976029678999886765400638822732341,
  3989272469177609229886587666022569534010654059202102590859479652506976254548994865963549,
  230241336505540279518405873675398731198056232205194354040444208361487485150570177946492191337068807558510648763164731438532137,
  204495386407134293868254056664565078970885368888651077892975849239405620600507266922646284268224726230431939108,
  17436202181760621958852138479426258806901902506220571409511201689879281034476992722484136645805507015794666432400249756291524954312628179773518024457445320458739711657418848095337725939262,
  9368976268150929445831046488362565460207668077233258959742893913291962516904965277704638524978266685366849667639004374116686410961777948920856064148934233364570958147466533169194294239347561133633,
  29379942556120124547821248027639409864747333343166232990794395168169405778759113525041337556299389498892909315896405467883516272959374579107600391542416557740696843271703234830009797551976550351311177246248918011636179773684523692012177117758763856563796,
  29379942556120124547821248027639409864747333343166232990794395168169405778759113525041337556299389498892909315896402522733171787341901329931169707339906182078698795779797986296990644224974425076807821581066155105926977242239410538129253705467657839447636,
  261397448415227168901234749082730554885911433359530868947796606750892516478817075439959093984984975336447851949396341749925899043663370426386387081223659899792804418367705124410,
  39613445867590529759799648724376209860680923161160332913446148220027069370702846050785319181324080731023349689518120301322968363198098465931539230287245881866055449376653837882,
  9868540844699130547080715665558121063472195902398798287195047443492141694226008308596382673700811367026690799701542,
  40624536091093429844378722350767011471404191505669970710097134358722389264562151210664112027705282794062125772820636328554149418,
  24640475178118189820662336371548708467966028261035121400105361117383812533616797441800336955220138403362,
  37761418335282817637089941233537801642882229654750763338462735042916902444612466655592877721329933959081974181380929558027854290123674909886777201705986557492,
  4283448697487749914457659953650976636615429724960669620544583409773726856284126044746306030675488,
  297793172249136895116146010284732024904723763665011625501373706239914517590323867755495363536882810105320500307457746471,
  22633484453283446178445282829271373783855564894043618834549816056764513362313117565451265400930187882871756720599896611118282512781188493985197293839127188423430599720386924611286293286753066180663472552807441713694964297,
  27092488972266856652015147920214362489390270750863049050147612397317381296868887999869954566597072105091927428302374,
]
def dblZcChunk_22 : List Nat := [
  6064133679716029849156104,
  6080680427219521412009480,
  70176776733788754064013832,
  17765059814767915913339491441162,
  5693679927209150310549985992507003108467227917511378839102234727545143417787131369393288014444098051843215319618066311698087445268012,
  107791542099191716790025586185,
  4491521501416914881499797547969353702689645703100878011740472852190036537956572056157150310916385932834,
  7217596777234100819446390523644325708408555131364420648560252656633004016440433125652857978185195365326319576403165107625636468131340437215430420518080397071877686,
  146718244318120486108713146994177787156851038803818008291035471113750,
  15858133503352857443914493277474181553503029808850221304866325136800046828761766223996341108407411557001114334312127847770008100310820020885798287949000922153235695278957268538,
  17436202181760621958852138479426258806901902506220571409511201689879734005054452461794210956416283503519201003223433217499436366993112347231975616142853522572606380656068704593138772097598,
  652410770207190682523591978818955008107560318630814471457676986330103785253511040213048537444927090343786261465655275084898176011429591752765184729768037990964,
  12509861550570590422316943637213168790252935789685189346765060080775884382110151573505046849461229144837735734149415380498383879268614630258905648,
  15123494628289086866682870077318328819617877881703395430346843842060109772901410940607707795956882996927628564398919897426712572299802319589188823018232292342620764518968,
  201373269315721525629184025651694442681841026335876318114134922791029807794740089630809632686623036325205994557590644449615956340832114948703791,
  16085859454015475405072265239219356185736603106170758654600724,
  6439523366654116990615635311310660405435215207129779694220820,
  1645129280896365442143268546421324614262953524758259781872249350412443092145908413428762767778062955145445101248391460696757917933061617656520962622473942138947430058813212700078306781328730404627221655955698779533398974574947560286576633997183808823037137493,
  294307362819603882007978705244413947180462274624007305175563857364217017686467652034491611937059840752722934741626292733993588310915639414479416976592736074081693113519595903166867773862193727,
  27742708707601312727977650159572830338129518852524775381669694238409712315008467401025505003400751109642249402924467751,
  9593831698586551752530991604083267031251874456419932169926637622161453960297616705614212337393007017922102995922025545106154456255581964878793461220958166745323508503963011112569267653946272615761474,
  415063103511883901374546693049587304592246280901812617548898092667155459920271514273217347526555204450088717948320968204103054785008258080019426495721809284966965,
  15858133503352857505697672383159578607859002457066535274228406646146312345877568174678128917827820295255600044038449640068515911165232230145274361314227070556734477835234709050,
  250194452114707174805139284383236068590822779969039578679748889173049142848779195833011973187484998243490294732781769644581742497957422637,
]
def dblZcChunk_23 : List Nat := [
  5647664591441413,
  6752329559476422736001908692437529578072331018144039415608076406294,
  3379045216967950402182639614028354246301046135336943710137833499158,
  7424264865219922639449313649111819811380835139958940676865280276086344520830490,
  3989272469177609286826064217065541965579368959744620997245611289936805147763004062442013,
  5302652789332482268045719668556339346934455595071031022984050160651839873241793565019045591060291781093826051070115646625321,
  12161626511201855952915607374154142006671719177797870446181166986451832636976476474746482784302767633455172156835431385805755716266798394315730079058907928425389395208035670405133719980098908720213846155288210162487435325104719436,
  4491521501416914881499797547969353702689645703100878011740471470643700891291523940297802710545984390690,
  107791542099191716790030837257,
  10347914940354549511591882365307843087948100993920109618417674824881786462344911002030640181600842243690183676312648945192,
  40624536091093429844378722350767011471404191505669970710097134358722389264562151210664112027705282794062125772820636328546799146,
  355751042814463290118268532114678595863733893335338178970681891201272888935248132628689630531591876316609093262299366951,
  26720902093184235695053409745694551709723601424353033804252423897666106933531119470408145162880088915919224460272838673158231962537351757264877715522340446728398896217066667334338697574232777310972719410650642499791811560787736182481020259920,
  14084851954401551621670713720208340156467517727709743595073785485755754423235925790488447803963798095404755849762745106058858868013883307193581781367056344342069,
  11876588704501894842731116544212042443134092432075816108809163368236158044228560710481128275590411785859551512279634381130476590692793841682500847077068193326162999144025290131964791207460825164285647055822440034882191242101323,
  22420415811460877764696509333929124788841088266901982376224705681300395660041155016939328520805469399586,
  10347915084771235512535708509963365867630676226404175475191582480609104118364227156439758066477532053965408594053461546536,
  23732928594086142767546114247379198659336611170750690945156706388199152877660157910656192009820916684896021182567950087410399946332370725259737419061643474612453136259763562955792944768520099051059978126792716063263871563688523,
  66718651147562873140671741163768814437750220776622870951066492958216727027671765487069768589072042747635207624145478952052241394671606832444072493438408365252465237060706865320994987496270220692114496771599198785480301378992604748,
  38667692375329605260380099823142708882311403166464781658585840684283610706757818833861575290267913887102016188368258829591792289275049654465934398098586858307125,
  9593831698586551756680507360266020555941820623348017903571216248070497749425449394112065081314813180842056970798923466706243302211445215707932861453454699426190115836502223178932464192635574054553154,
  319752983945534432187707308933450923772411520213814507747049917843685995721514434514520579680300198508377076085715948860739597866,
  35518171134888244977479842072995161479402027824001189149178346701032082279620947723180815211574820463230910017475088341589429173736716254912838177320560302723642361695887123213197186752724894100640012493386255131879152464566441129703457900530059469612958340061411115597576539740,
  295377473716606897329888199512684958283314578839383623539822044768092999550104952894341506314545146934211114027161019398502474740151095663461836086208953784884,
]
def dblZcChunk_24 : List Nat := [
  5521748300292,
  67243712212295314579721872739850,
  95738121518596,
  53273791413402090592592209417,
  3715299605269657567338112325438678994563193482314888932399809403492475466689050,
  4386251582436063496696139070749805234769472676772194225376884245030999521436711790220173693577418273,
  10059861667177092094813019685798302770467250501947771221255091648536770248101540023880452754706061542209777499876989549762477768651677555811156041271971800190726845106998606559203944295076921239060801914436,
  3989272469177609288551500803763182086279633099703288869412791962087949663839802008219165,
  22410381623665845695542181511684184870479722873954869928416638065325297180853104403403516446,
  17027541193125607378006031303324921150783772773665369988029465044469005886482302149383192173286248266845024714595392102729257793276753479572793903452893631045726701231609448331884611133,
  931110175686153146457964103977689035423784035437537983651053719208098526375704284335514602467910664570061007648716630346769719701950825394553190558686144173155687017481733842618976834109,
  10059861933701372690252480099528415486536140778429513044254273979415309479449658867839802036191415286978791129088833005557725899221568077628126109441256480995978812728810881140724344473025938697774256096836,
  16628458196411725955084014944653243311312278099282587878935024457489263561017873192757023606724851823090844447847062600321540813746829569895306546340717690601281442264469026957468220,
  285885960909882685416069420368344505552136517645025876521008451406525554105918180567153358587789392120026115894949414,
  9824083919630246767824688489855858897991266405154500681202836214165909782579494878859542611915708173238661775012394008171069725354653603191033470995277352436710484926054929742516707680068884193447838275,
  17272060070762220685669432929941894533780488343867181974834886852045335,
  456366708572109850560657278329069562757245028262634132350124285143605789108583659838429335057454396952600110614338422828445959637500993426888762647207197902788436792988141113,
  32303588463845012463461755099156254327137528729509712456254734844181444108645012249438151826967397419003095914173447901524081150996341814643462325556766338260121746571103069941025412469355633790443718662638793334710777326086214201154032178170483830287524155352955480,
  51398179237686861518465496582784259187133909631829099622690508690312857395218290189636718718131156355448617076922099131451878990927381922149724046139118221683934261360974990183325231274457077509697,
  20012012378815924665266500675829148982288464116307340273782965235095535230550705096070782372840046836285430819732162721988101979671931130263540307069322562341077634786453418308892932800760087093520264418075401808167470637408247968291837073669134701158746130215147095399703606216393693974119009,
  7217596777234100819446390523644325708408555131364420648560252656633004016440433125652857978184135374777397974809446511341658411928547077401564769513864344610286134,
  63751086499178086185591846656621156344122703827968049601220090107686588676800311843443104499526275668849033240238567443616311050120163140194730688711385997300563647207094903693000050237,
  15123494628289086866682870077318328819617877881703395430346843842060109772901410940607707795956882996927628564398919897426712572299802319589188823018232292684568884940344,
  250194452114707174805139284383236068590822779969039578679748889173049142848779195833011973187486379789825941397829925779099640831621989933,
]
def dblZcChunk_25 : List Nat := [
  6080637719529279476207112,
  3649828431581422749230600,
  20911713907352666045450812449252793129122318,
  4491521501416914881499797547969353702689645703100878011740472852190036537956572056157016181492909353506,
  3073223803304977273734112335606541473030062269962136082,
  159433103149662267679326616386714880689268364093962059202825956289997146845510170,
  6410513699636500482064728614224781168519641024751310383078332704857503634739080758903462734575141962039442774436555617939975021638945913951115466289,
  8975385487222089318700347505718603440301068427484367279705341553165066428195734387056630670337569207842,
  302466533085805462865805516300989397282114128731528830504777773842527231538166089211841089998346982359378597645441341477060149824717411425939368265063227711292981,
  8559594619009103180866636625008423611460332105811163703667229787309582867813252865403295863158304,
  1359843641401786833404364553991972853533106660203378647478489173563463092766377608526761180232010362673200050448769417941618829217642073354557150229358750627922186326799542730732663716444578831772424693211447633969930502075826685776675285685262172663157888597,
  7048434539507709136372177169928811393262911790364682253349690094942280796523190496486162233829015920461618462747864427190335555407001585308300127785983798956597,
  285885960909882685416069420368344505552136517645025876521008451406525554107297004640032548363747788659931020829658662,
  19171307043099064067555684472012531307334566488165834436168508058545010235154363510684777228568039190873704557906318647941728045764105096601388986754162511311461312803280528664427286586101496574655042,
  269888843480245718272209102192918011898986472669512752393540421665565299165588424010479548559136795260517265036947617833793368228735494642293981063083803806407915777065725732151169596,
  6564366028427776451045961746921668506434065730069568817196433752488514466752807560352904387478380902342686089783020435294431690357401221581681081714226,
  368650091353014543015961639804334119745240521927531867118064650294644710655475274195340549289450397596546975929784089668664264025651052207894255152,
  32303588463845012463461755099156254327137528729509712456254734844180422696464073617126608654444403299856165578311606370364677054497285955373415471680798120466668498024089950039861245354257635381574594525634953415859167692756834413677396654837450680128847233646651992,
  49017123449026929396119591315063723742612752563313579199495800676644189257829942884098738401538044314812295033380602961971167555739767000341152235163801404651579153678550987671239248628806207,
  4938480248053075995338819612335729735842398922025231911917350501000562603161409290677803436430379383086937350874662,
  5560234303915185804453226096683174341998994136344416898214447332513632737676060524189171219437954517965632100394508126770883888683,
  51497717559874201137844843866124293275593997829641659977745235869044039892093556520405369097440463707121620900081849295705565499478076967574829696189236598324,
  35518171134888244977479842072995161479402027824001189149178346701035187897949578272625890234961196104910532320630830129763295645325996124343565167335240459979665324228154396585547546730367741531176661016169313747581494041404431995884499573107904553911481516876536178763122724444,
  5970256281528222092297836117159690114195162731174130245699740048658738414870390829768056792118364998548513402619979593323913529601300638254,
]
def dblZcChunk_26 : List Nat := [
  3634464582704941112493576,
  49615084578657607174,
  19475551235817993102083739311770123,
  75351740252579099219381616686138891,
  14280719076021364407873255011657227,
  24640475178118189820662336371548708467966028261035121400105361117383812533616797441800157732625778223650,
  3895773895681259038836138336347075393059564605237942641022274980454313068569423783452,
  29379942556120124547821248027639409864747333343166232990794395168169405778759113525041337556299389498892909315896405467883516272959374579107600391542418773425447424880728774634503912203307358349410001263314258420547515380217157377315144976448326731828820,
  233011741297978139300960380940917943223214503348841870836679720480972102702389653616595988336470907780798426580412098806893213226,
  17436202181760621958852138479426258810140129555530999823015961212235199483692777892802594138156149242123896155094591672703609655102696909841054946613740469523237484318279442472278936899134,
  24302518880344210351771298288162644630323121804715839768391954477416622157794747807370073568615935885096894133843771067963661101607449721122409163341840426946446832932445708469892577591074168085121323896228307441470473683939102284,
  10301298347189342305088532158257462036958464514671337191155157108308028260834173479719877181543128665624986713193196689005922257663572273163147884405484210009198422868653170197841314031105376473676988780665413,
  19171307043099064067555684472012531310895034782261416999433047422094002391679120988501779967683615206970212342233839934698316127811219457956128764398610320957048163837166651217564489158077130200857154,
  1023766464907479583765620240723486187725552110789409456777998950384115248417137487408158799086110001607177709715467208629938453852919209592271935995395317235723427035262931745644778621752301796211265,
  55188374724952815711248808107528035271306575072570144294309710070091149366794388482566466950721485502422237962725538846742558953215477835218220902190379617011670954595577859230886758964525984363066546989636,
  6260267284801269999308651166943928089928602673879195388036360953926988362562701091673317801394143269743711440529328355323939412252668335971370544,
  343332152211120857872033156272335089505874106592994059545979509404529547929275104957949881711462872013946880956063423275217713899969194541,
  20102573473114602661306061469657026459431842136782912977996755256960394656045570081022325498430079273471313253404394129314643873002217145399903673903543003592213785846889198868706656906896899927173295520324,
  37761418335282683439797872426203453059442498287447942879508916150302001284870979333562988110482849532337436518961796589427311480034036357878214956005501961780,
  11326397313924372353200967514505221359710204863446839937355754002284697014217342408610270323350269883491436033378061592440583880699712307568683867062712405392160007129819725358142525198823003545139433293185461094476301897,
  9824083659352628998840839536912405049284424318308370333256925438024189695411660179570754643267638224814235839723620635381099777872599652987972113980612990465631972535847013143299673411243836979469178435,
  47960986904682778881718259180080418731639159684667047092453796294558830458757985867937439212054446066842992686098288928319379513945564039112673995313,
  32303588463845012463461755099156254327137528729509712456254734844183247239879691071679090086910215272756006307309535377283551174810778433623968492006716506775571410623696880774364857840163532836662298201395047345862875505757654981881747759735819281181290974677056088,
  472933698020355331999385511936547251619233675731769248772818801096910524991743056748200168367933504638834793766100539188757569902224661081095822693131299404587393580359674562531442801145929635917146657922541950607867029017067866760556307759592684652115,
]
def dblZcChunk_27 : List Nat := [
  3399167611805189,
  15333805348718719964534901859781999079729678,
  13117540585251107371565563553220168375542097072451601562023354529349282167175928070714912766347708606072871649697443103880986889052099703933292202954290,
  5178371727387593919547713078379277347691848187888697599006086286782634528645298753038633298150541823791475408081157892648,
  171189990981898508281976408170819525359237390487746928835238328261365809253145998786570781,
  178855392110685263444111137733200716121687380365191726840143824609290319744605648138610860697126835394859862444852400331299652138,
  10059861667177091999118775317770168566194514408947884436081921830890609214400437593026725831668303094195910003287387671418606288006016544007809240762152544581888058787139381865424382540231033236002011350596,
  7784905955312845579678246841780066878696620188936513945197771383014121496972197115420,
  222217313096979274083099728527944510672773841236917372547797890168163397505178121201129902206871218153084460842654413584936,
  40624536091093429844378722350767011471404191505669970710097134358722389264562151210665490851778161983838084195919140148809316906,
  15123494628289086863409479469422188514101688360171998844903305723770633516513618357831176118452499532721640838795131569076550655330960687807472911274742020285780126076472,
  9824083659352628998840839536912405049284424318953835669665486439044979344209836463661076718848351159691797936623760880475923783935138962901256451039776048669050619953778429221275309869165810211918470723,
  19171307310656020569469032476734722052318400428450379943030207131842436183107374967533522820269820372258597560697103328739628704710384229785679221253547482546573547635606228222777425407101175777463874,
  953456819902620821972955242473153572273954852288038895258679008469092891008721187159566952927140520519742471832285829475092192974797645204022467132094611633311423505901295454841832278385214,
  11876588389845562341043324774544060555348755421510925187608793288821365131558052409924765557194401884792009727388642381236325009911620209640859470993109991544981134158574699359642794283106845539462996765214085113693169572977227,
  13692774156016955941788175438962616062861599749370770322828306755859381290291536011027942853732115200422165697504971601386596004130733840870649768248413370991018513278650753709025672882128978340687775763497209161093021267908561298038332403314257,
  41599524957284718108921228712435510670545439353025385976735970711275587658911275189905914367224965866946895938080900438332048148011,
  1460120991873556511358786525764287413111122789713323999906205965986285440983651499252282502474711550003623338085753693376052127196895492822863993199513683249586313676605601094062831195273820869739112442991500200179357538452133931893722177907414495193542088811406689880,
  13371850116006843860795053540364847777742813066273094741145679381480765393906283408389655752325521902772980598447113674403032883042365453605222399045708882256104190758178446111656253156999127365202766775646385720464536650089204631174534670928,
  7568198958795607670149726591335299945128660469799373453266974893957358677183900055776268209893060932245265591818313578291899922408524091047141290999464678790843754087992,
  9149390886866142040901667938486118846837826369617479232379165885992524861741494554626526910129597619934227168302629734744410754994116400357309835013573038180935079234593852893436954830968990272,
  1094550933780937518261365047714429004797877237697592064301089246647077729548073212656880917789386559643532909590381708337028472144533553189973876624817552142002893592705393504082450095011068402297101285890983493,
  45024630958150055619022332096681354036212522684736961749884254945315679305728663724009067715524721950565127164025092026909221262783296519361642502885836649206443201702139451558822481945206158903787867438737360264980874393335972383810837300036116658793874560009142946455135278797313566224595680599760940568166,
  294307362819603882007978705244413947180462274624007305175563857364217017686467652034491611937059840752722934741626292733993588310915639414479416976591354527746046448471439652502723844613604927,
]
def dblZcChunk_28 : List Nat := [
  3658101760226803501246984,
  3715299506837138188897248046493688165670333562027540932540148593647431108789786,
  8163065546998122334753450109673034094431448854706438650924011702195517889954984991215160862,
  3299848932120903526177812925935731942107048448700077648946747925,
  21885138304361175639078794904744914322916951708673069099213891346330573858140409130790429,
  5178371727387593919547713078379277347691848187888697839258890350062699121601734472232516439617224959648136154103966345768,
  8321322536054269179538332476536691808369636357686285808762384491498325013677757201919929751984656055210063408021626278878952551781498879557592915661397589516207933017871867898234428,
  285885960909882685416069420368344505552136517645025876521008451406525554107297004640032548363747788659705620941781542,
  171189990981898508281976408170819525359237390487746928835238328261365809408693908772226589,
  37834547544916560728455635114355954780619769828086691638545258304776986375974632064500349435748683273641471002175852071,
  4491521501416914881499797547969353702689645703100878011740472852190036537956572056157150310916391183906,
  733976953604152942417727340518312511770671339539680764978437530201874258170370420811178706843554598224385852198543789150910480231058014711237630555061390674963143314475477236363905733331569439189777124861082023414044699501940432576466480030288,
  29379942556120124630489731406811419522579768396954769083249850864117494825964284865883106888486865037475930483836531435081722883560960301715066357221017696131837260844777919490942724197584627101636220910651218139312681275541745874527711684502436444125780,
  29379942556120124630489731406811419517123366612858910644949660167350379295971845066958987287732631938527534579564824436169220599364363638090673999210381533212168275505157971511858170260307482558749796828705069251291913429746468137776930396440078611965524,
  11060934876879269574809190894766096855355344184416842643924765940248974702839916248178130986475300429220025033813710525036696185170347938984550084513686607607394938337056694411713387087314919884054190547137668969409096,
  6410513699636500479292058794950582364088158665684265578974756622295142719672285669976526259525093975690699798883406500619538103727765478902224999985,
  36081836266442441932372442372034807246809622876594450862436344171984062677043729452501791942647396412052722427429,
  15123494628289086863409479469422188514101688360171998844903305723770633516513618357831176118452499532721640838795131569076550655330960687807472911274742020285780133426744,
  11060935169925815279345137848197382504974309501637514674446198855932608239682550610552625903508524292470783153504923293238236966272256884685933500292177604217414842404678053650123390194445167792235751143662507194853960,
  2014372535365157817168294894027728392192127961884408731707385062030707451921070536360857378996479254388213903793072089052676575716703102693443609417854851724496382673692929295943065269206831203417202686867005652363407747090056696354214357571097849609407498965206223988325489352330007049555176999522,
  10548529507521886607097028665111625589458042534383865981031400035499450974321630670766912122122495793730602197466515568594007778792253253423719218088555818787594826018912018928124560991827716113749900015932802630,
  120944582605720745800861685472792838674925852829075910861478612855019431646359542662893876229348624053959668573330014268528574846791124160506110916054568007332578786285480031548567152529702037588111683198586747329391432121204224111815660847929601381041158163894550104,
  1808838773540323107653099149676812046146355336500390929667431580154543921210314520547272528217401082516173218105664024652350625472397200636829106074102777881337727991257626910599215171804651651347139605420208610028304060292949829720533767888810551038889153680119758338649,
  519996100140484119868565264861104146653002670553553354674622690417960865658298137284759508480503832966773691077710461251502114202237142268925583951161116123919897359890425322577098216579006487734569747878750058423960091635984404834550088342449048276816650634790487,
]
def dblZcChunk_29 : List Nat := [
  6054682020243750481038856,
  3073223721883505617746876340512757977374152630829328914,
  7080330720157549494322890351923039705704122924486467986933140658051453464,
  2729571061004223219134445627809989220877,
  4599318017450920876452358746159700817638914028052619372858478596482560398862686756280943651176540395910691,
  18982331595787329117183611756445438337637387749162913460125174445279767,
  7935831581167477916220774246169381702281472905368074481248004381245131489017485042729281612700588076950335864573247609111854798928992441401492069221399067829499623668573013562,
  266252049161011991478567403152905875399835889828415472545668903185544120247752410024434838782761049140180515,
  8126291754412096622934957424603816130560549058042581118656550402006108614672744798603885087390343325220580543162734395691107568674234831668092271200242018333467857014661196613179,
  15123494839354309770961114022858617312366874714653202452747553542962453707100719527557562054316397397333176256532211250128266632021018234093335090133451756307972874058296,
  6883236672624684164589060988302708877887130733741701157116667693392549612851370338148308316538740795379170044567127801484315902249041255083217767555691185716,
  181127745640278639999415187757338449324509976782938208775389062677,
  29379942556120124624130617300747718758052800849135436325797536350516423681831681004462166903241747441690569265388183899987456836869614230570162649077099876565822302961504730693388887628421719735005457585171024041793291671394582744149031621655166030199380,
  18283184065798743778310437364468295035687189862785919993254315392696657596430277481906455703601822527590514485750094653953641566660932899503590009684142390680984850266112697562408954497092872768,
  10548529507521886515848216106492982261776855963212119721202334991903095437770423536242805445897736127264866148137075032092262532825125282595196275509928889443494354180628349336646308412386750907464079019048184390,
  5970256123353261946972514311736991968087999770123758892505203021965122520618406748377276826207613538949458580790550275621399825017135442478,
  42597913556259551343535338201533962926638529897497995240177634008346201762725145794463656312038365274157840799505593423929798570122796,
  57075500459153437471675552475588142250026957860122532047332889530973354863163001582182966335589925803294186118506738092931413728124761289303863934723352445526058674991692498414990582462797738422773684889061248201716246721167387504035699352070248753036872354654585420878038318742706821319223505881075367113180304954666669619439457438331504,
  51398179237686857312218107383258673615107848376566678559696031799624813130865235331064525014461470304450241814111861257574110248326768945174497461123745531785926739308589938311732149649901642184257,
  20012011848621053591010700270018125201009656076807144532094335848465105458320734513827738722686417884921871461619029141276629414695562669079073139385887177557248246690485480572687581520146495233455921419201026962342930580893139292500188478586315410102691482571198546208554150668494309864394337,
  4283448697487749977448630790970145197366018618526183249442189050304853920471535852104078628759072,
  49505105274809250048040060738523611445885085477003495963865953400416366220593135436490304004473711850651948082860898625053551183430439153351021491906272109198430137633218933499357549780476800396105114000039058593147165640627186448096724847647348329705356105241015764247517053727418535988269017049762973193735164799141482,
  48344829369930908375606536720170994624677064874876619557051947971949759618757903165112075566263977569434023733947644400330018783102440525482822681569667229281138713308434403201880281477884294865596987539873633746877689401873896310803212111732424305369742806560888395658786347690979501387620753705532705144277586111081,
  430130692639391174452053302899500751317858590238546865996630732385629494266816488332733723262148036736866555444158201852367319499739697749733588983084263840241010990970085050873895949738873006547464062098318686335300395266507635816631633487,
]
def dblZcChunk_30 : List Nat := [
  6071226461819570426493448,
  3222508637397718788028345243451170765867841785820845812230676,
  79249770804881495492549042577095179,
  100388696509591971334,
  168688358404001817106655973715091542643038534357154936338,
  5693680078056547252939068203615720453907388898255822535804892658158603977207643016415917903743004449142541831237842920549751099229740,
  5830328245462169918003185656327171183070441387531650852654904169381361709548026810453330661236590357476693581862479061285023237426305581,
  15858133503352857550318857174194143963304786262170637040086113905404373521625541755380329319125076419561076258382533837482062553834035603662843498848345495370186299883359582778,
  6721910991199216019031694055397184459360008598222059712527008551266026064612102509992905746320881119182230017887771719270838278560180009568674946058094131,
  14084852150971358428672993576953762501819873894241827030431063420104285429325624860411102002781254609425716341037499951318154700119996661407253788908432942420533,
  13371849761735308641006965651228641562281591480753384272806769679304253273239707407270848013385592122974384860494724991800969134023414685889233904331752196409344658752143254481901141800014189218705055732387183818811912464492584877788191786576,
  35168061345147730444641729102970847527386834523408453295438303652142083686415540665008945131050361282268515025620283147346092658232594756304078923313,
  27362203743420657351734691579591220950756967858537506615554482071210093499935866337699971071669596658731409595709465350944042985206110617676901304234843586167155115829319442336809716772680841139522807286280229726613770864340088091929472630826577,
  51909865268638384324436221937128850413525431449782019669631053630814536397700940485017870603021134340058937087743630467275914481438860889998841326793317533261288171562135207861188184340576624811498076592057698980809649175492838701978989235688508870018648039301535677689809137382727954697717361490833495331988383979091755069036,
  42515577385940552816270461099621513818317648910088396164636095404877716185413002145691467395041177250002378433666708976178397615653595821541313867059882288676381443263110713,
  6883236672624684164589060988302708877887130733741701157116667693392549612851370338148308316538740795379170044567126419937980255583993139189243086963047671348,
  1562195294787996953558967609867389366415708871961144397672715528324112322354188420168109104715511011906122883170100264768250657425073108697356452902579144411448458431042758299926614297462787432948614663039491941983735932689035252104434163573423419632230996,
  6883236672624684164589060988302708877887130733741701157116667693392549612851370338148308316538740795379170044567127801484315902249041255083217767555696436788,
  13371849761735308409703046427645919466950886007686330734996994553941077688612702814491339361777660358678922275388940487032721890291819387494113039678771837014253367236510826292234929750146984670846529964277310685674892189897629458708259940944,
  3678833562180016405149296012318159120924646873698765863739854209842039460661622529223878570795328190874153127448731338477024898751326223090202670666383541120767477433867248717047075361656282491887856989021698337908033035873199099979998993923715464890519355724194642606037464724469970779058623946674929375128537946924063929098874502778015045147116871122372322027720498774751157298440929732872657566235632401859569854904527818493132646909585,
  336498090284100491577975897839427940226892360890090225019246674416643148930451276882116854777050913367023237129068952251830156293746445250555932732958622388257186131983992377,
  42938834150457435123761415431932832389547408687526082883230933915080798772080521751240373847073177549558748129439542398496297336505856571763938257243254385058634752640770554196269182563313846947629720766013399060599004217171717346604386514806477294679975626053242834080527925889715207401525068515166820,
  1023766464907479583765620240723486187725552110789409456777998950384115248417137487408158799086110001607177709715467208629938453852919209592271935995395317235723427035262931745644778622095349428260417,
  274095090869445243857781128254173274320049467146403440437804774720423871359292093696530546934399605498391142805690218446770299515608362308218532220081180403085139685794334768869875260,
]
def dblZcChunk_31 : List Nat := [
  5654270259539461,
  75351740252579014961432834118518283,
  73807100583688817445803528,
  15333805348718774482278508659523539181775374,
  3001195120415016868879807874783810752474933473460753,
  4599318139304477717109871156106876511875893012058711433190143598538006748695990317707760302260631316894243,
  4283448697487749975595957363173086957669736843605171923771201642451738004091637501725866337502752,
  36947800336832578836382456166363237090448993972740909803266853813258775757787726625488622495848323509415499025562150,
  187543471637853910801172280359728674108014466553811280163130651033511206316519612102592021866350468551000575122973550529792864193052204,
  26720902093184235700836990333128978384211012232258116531056521911630165801365624125431265282247172797247849742995214396689082499106880551803502710045920772365059074986473132858866596686843538101708164422826683348205443758653696817898627782224,
  10301298347189342385287683640126398979848342302697928409640814336349650496964456959773948428622856197488310196507061263920740052909662742737617813872099947610384117230889790020496018314012171583624116170398277,
  5970256123353261996035262112079023291464131980832410473118621869446794150713619030071832395262300810022752619013803208647452541456710904366,
  39052642160147511186285983965575310601935104028663982928715418665189464784573935296391452587292914091708097980450564157623451523288112188088768088396878607655511098866212839990286951370507453091997536685391267964036452111258976828473808872190148636724060578753261486268685271686100864208480,
  26720902093184235695053409745694551709723601424353031776875432701446441660036452688184876479057780892396537368584510338615018943444820373039377348936685235759529401257989185458743610451876208419212224053868224397055532067444995686337647480400,
  11598231156740131682354606885884343969480581345015720924067133759614445312308815307050286054759874899545306769623146225222524181906190309844222886024606500066407277033841971924265176527005935821115190539550554180917865219658,
  8126291539115497322944097592133266913483625843654926541485364564814131026918792736980747291157454288365460087375628836831618744257813702664803154907933658340488739954737920439867,
  78920022525732621443348562582527137453361933068675267291430380585423285606353986669892988930483147354332640095965029262262035193744085121503889231421841055591654717326858323296784000287183526296798254840420345414,
  14702504297901706847863273317463720039148712777294319603950926191931858495919114275076993286566321554021972375918890558359391262250256587853157016587167729921197481152211334353282397780058029768609636927276043171258024730326704146425685401180960750306900,
  15786693782196818131334328737786867073998382617625306135898716603472386746148121588627271964560989428335881390530285481485800394648277110283167417798504699074799175223067855945748349423449437929018956886738205559286310224677728096615261736149562770726570810016343,
  7568198758285024563046240087670690252572510629051279880539517561755030694996137937409428235407633558206812171530456720533673161048000454015510963023288730887075545491000,
  31235513149450313665727198515143215425554909153691610650809107302921319805628029636041735755802014132240050714250860750302826545022508,
  793529012490322699518028709746428856283780714227102989748182034998123374832221617513610838855938980172464657617526773097831105721901084344526919721983899297800513946821731875881792448688555583,
  51909865268638384324436221937128850413525431449782019669631053630814821683340435063626609507013563691819666934608185348410308241615709869998220857598219534848834224154607452911987806383331763900213496136359662793202764367003863945711002905657854513179422514774042948987698110488611096861205688416576988775476117371804694745708,
  201373269315721525629184025651694442681841026335876318114134922791029807794740089630809632686623036325205994557590644449615956340832114953954863,
]
def dblZcChunk : Fin 32 → List Nat
  | ⟨0, _⟩ => dblZcChunk_0
  | ⟨1, _⟩ => dblZcChunk_1
  | ⟨2, _⟩ => dblZcChunk_2
  | ⟨3, _⟩ => dblZcChunk_3
  | ⟨4, _⟩ => dblZcChunk_4
  | ⟨5, _⟩ => dblZcChunk_5
  | ⟨6, _⟩ => dblZcChunk_6
  | ⟨7, _⟩ => dblZcChunk_7
  | ⟨8, _⟩ => dblZcChunk_8
  | ⟨9, _⟩ => dblZcChunk_9
  | ⟨10, _⟩ => dblZcChunk_10
  | ⟨11, _⟩ => dblZcChunk_11
  | ⟨12, _⟩ => dblZcChunk_12
  | ⟨13, _⟩ => dblZcChunk_13
  | ⟨14, _⟩ => dblZcChunk_14
  | ⟨15, _⟩ => dblZcChunk_15
  | ⟨16, _⟩ => dblZcChunk_16
  | ⟨17, _⟩ => dblZcChunk_17
  | ⟨18, _⟩ => dblZcChunk_18
  | ⟨19, _⟩ => dblZcChunk_19
  | ⟨20, _⟩ => dblZcChunk_20
  | ⟨21, _⟩ => dblZcChunk_21
  | ⟨22, _⟩ => dblZcChunk_22
  | ⟨23, _⟩ => dblZcChunk_23
  | ⟨24, _⟩ => dblZcChunk_24
  | ⟨25, _⟩ => dblZcChunk_25
  | ⟨26, _⟩ => dblZcChunk_26
  | ⟨27, _⟩ => dblZcChunk_27
  | ⟨28, _⟩ => dblZcChunk_28
  | ⟨29, _⟩ => dblZcChunk_29
  | ⟨30, _⟩ => dblZcChunk_30
  | ⟨_, _⟩ => dblZcChunk_31

def W_DblZeroCMixed (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ dblZcChunk c ∧ w = decWord (unpack55Word v)

def B_DblZeroCMixed (w : Word) : Prop :=
  ∃ (c : Fin 32) (v : Nat), v ∈ dblZcChunk c ∧ w = invWord (decWord (unpack55Word v))

theorem DblZeroCMixed_inv_iff (w : Word) : B_DblZeroCMixed w ↔ W_DblZeroCMixed (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; exact ⟨c, v, hm, invWord_invWord _⟩
  · rintro ⟨c, v, hm, heq⟩; exact ⟨c, v, hm, by rw [← invWord_invWord w, heq]⟩

def checkDblZcPacked (v : Nat) : Bool := checkJointNfa4Only m4_5 dblZcNfa4OpNat v

def dblZcObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 65, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 75, .neg 35, .neg 43, .neg 50, .neg 58, .pos 1, .pos 50, .pos 43, .pos 35, .neg 57, .neg 86, .pos 1, .pos 57, .neg 35, .neg 43, .neg 50, .pos 1, .pos 43, .pos 35, .neg 56, .neg 66, .neg 121, .neg 137, .neg 1, .pos 11, .neg 10, .pos 1, .pos 1, .pos 1, .pos 1, .pos 56, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 65, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1]
  | ⟨_ + 3, h⟩ => by omega
def dblZcObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 57, .neg 35, .neg 43, .neg 50, .pos 1, .pos 43, .pos 35, .neg 56, .neg 66, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11]
  | ⟨1, _⟩ => [.pos 273, .pos 227, .pos 65, .pos 42, .neg 35, .neg 1, .pos 43, .pos 35, .neg 56, .neg 1, .pos 66, .pos 56, .neg 35, .neg 43, .neg 1, .pos 50, .pos 43, .pos 35, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 86, .pos 57, .neg 35, .neg 43, .neg 50, .neg 1, .pos 58, .pos 50, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 87, .pos 75, .neg 76, .neg 190]
  | ⟨2, _⟩ => [.pos 107, .pos 94, .pos 65, .pos 42, .neg 35, .neg 1, .pos 43, .pos 35, .neg 56, .neg 1, .pos 66, .pos 56, .neg 35, .neg 43, .neg 1, .pos 50, .pos 43, .pos 35, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def dblZcObsM1 : Word := [.pos 1]
def dblZcObsM2 : Word := [.pos 42]
def dblZcObsM3 : Word := [.neg 35]
def dblZcObsPre : Word := [.pos 3, .neg 7]
def dblZcObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def dblZcObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 35, .neg 43, .neg 50, .pos 1, .pos 43, .pos 35, .neg 56, .neg 66, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 65, .pos 42, .neg 35, .neg 1, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11]
  | ⟨_ + 3, h⟩ => by omega
def dblZcObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨1, _⟩ => [.pos 191, .pos 162, .pos 66, .pos 56, .neg 35, .neg 43, .neg 1, .pos 50, .pos 43, .pos 35, .neg 57, .neg 1, .pos 86, .pos 57, .neg 35, .neg 43, .neg 50, .neg 1, .pos 58, .pos 50, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 87, .pos 75, .neg 76, .neg 141]
  | ⟨2, _⟩ => [.pos 137, .pos 121, .pos 66, .pos 56, .neg 35, .neg 43, .neg 1, .pos 50, .pos 43, .pos 35, .neg 57, .neg 1, .pos 86, .pos 57, .neg 35, .neg 43, .neg 50, .neg 1, .pos 58, .pos 50, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def dblZcObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 65]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 35, .neg 43, .neg 50, .pos 1, .pos 43, .pos 35, .neg 56, .neg 66, .pos 1, .pos 56, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 65, .neg 94, .pos 1, .pos 65]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 65]
  | ⟨_ + 3, h⟩ => by omega
def dblZcObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 35, .neg 1, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 66, .pos 56, .neg 35, .neg 43, .neg 1, .pos 50, .pos 43, .pos 35, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 86, .pos 57, .neg 35, .neg 43, .neg 50, .neg 1, .pos 58, .pos 50, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 87, .pos 75, .neg 76, .neg 226]
  | ⟨1, _⟩ => [.neg 35, .neg 1, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 35, .neg 1, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11, .pos 1, .pos 137, .pos 121, .pos 66, .pos 56, .neg 35, .neg 43, .neg 1, .pos 50, .pos 43, .pos 35, .neg 57, .neg 1, .pos 86, .pos 57, .neg 35, .neg 43, .neg 50, .neg 1, .pos 58, .pos 50, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def dblZcObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 65, .pos 42]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 57, .neg 35, .neg 43, .neg 50, .pos 1, .pos 43, .pos 35, .neg 56, .neg 66, .pos 1, .pos 56, .neg 35, .neg 43, .pos 1, .pos 35, .neg 42, .neg 65, .neg 94, .pos 1, .pos 65, .pos 42]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 42, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 65, .pos 42]
  | ⟨_ + 3, h⟩ => by omega
def dblZcObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 66, .pos 56, .neg 35, .neg 43, .neg 1, .pos 50, .pos 43, .pos 35, .neg 57, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 86, .pos 57, .neg 35, .neg 43, .neg 50, .neg 1, .pos 58, .pos 50, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 87, .pos 75, .neg 76, .neg 226]
  | ⟨1, _⟩ => [.neg 1, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 43, .pos 35, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11, .pos 1, .pos 137, .pos 121, .pos 66, .pos 56, .neg 35, .neg 43, .neg 1, .pos 50, .pos 43, .pos 35, .neg 57, .neg 1, .pos 86, .pos 57, .neg 35, .neg 43, .neg 50, .neg 1, .pos 58, .pos 50, .pos 43, .pos 35, .neg 75, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

section
set_option maxRecDepth 8192

private theorem dblZcChunk_0_ok : dblZcChunk_0.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_1_ok : dblZcChunk_1.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_2_ok : dblZcChunk_2.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_3_ok : dblZcChunk_3.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_4_ok : dblZcChunk_4.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_5_ok : dblZcChunk_5.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_6_ok : dblZcChunk_6.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_7_ok : dblZcChunk_7.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_8_ok : dblZcChunk_8.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_9_ok : dblZcChunk_9.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_10_ok : dblZcChunk_10.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_11_ok : dblZcChunk_11.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_12_ok : dblZcChunk_12.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_13_ok : dblZcChunk_13.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_14_ok : dblZcChunk_14.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_15_ok : dblZcChunk_15.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_16_ok : dblZcChunk_16.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_17_ok : dblZcChunk_17.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_18_ok : dblZcChunk_18.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_19_ok : dblZcChunk_19.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_20_ok : dblZcChunk_20.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_21_ok : dblZcChunk_21.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_22_ok : dblZcChunk_22.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_23_ok : dblZcChunk_23.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_24_ok : dblZcChunk_24.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_25_ok : dblZcChunk_25.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_26_ok : dblZcChunk_26.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_27_ok : dblZcChunk_27.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_28_ok : dblZcChunk_28.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_29_ok : dblZcChunk_29.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_30_ok : dblZcChunk_30.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_31_ok : dblZcChunk_31.all checkDblZcPacked = true := Eq.refl true
private theorem dblZcChunk_all_ok (c : Fin 32) : (dblZcChunk c).all checkDblZcPacked = true := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact dblZcChunk_0_ok
  | 1, _ => exact dblZcChunk_1_ok
  | 2, _ => exact dblZcChunk_2_ok
  | 3, _ => exact dblZcChunk_3_ok
  | 4, _ => exact dblZcChunk_4_ok
  | 5, _ => exact dblZcChunk_5_ok
  | 6, _ => exact dblZcChunk_6_ok
  | 7, _ => exact dblZcChunk_7_ok
  | 8, _ => exact dblZcChunk_8_ok
  | 9, _ => exact dblZcChunk_9_ok
  | 10, _ => exact dblZcChunk_10_ok
  | 11, _ => exact dblZcChunk_11_ok
  | 12, _ => exact dblZcChunk_12_ok
  | 13, _ => exact dblZcChunk_13_ok
  | 14, _ => exact dblZcChunk_14_ok
  | 15, _ => exact dblZcChunk_15_ok
  | 16, _ => exact dblZcChunk_16_ok
  | 17, _ => exact dblZcChunk_17_ok
  | 18, _ => exact dblZcChunk_18_ok
  | 19, _ => exact dblZcChunk_19_ok
  | 20, _ => exact dblZcChunk_20_ok
  | 21, _ => exact dblZcChunk_21_ok
  | 22, _ => exact dblZcChunk_22_ok
  | 23, _ => exact dblZcChunk_23_ok
  | 24, _ => exact dblZcChunk_24_ok
  | 25, _ => exact dblZcChunk_25_ok
  | 26, _ => exact dblZcChunk_26_ok
  | 27, _ => exact dblZcChunk_27_ok
  | 28, _ => exact dblZcChunk_28_ok
  | 29, _ => exact dblZcChunk_29_ok
  | 30, _ => exact dblZcChunk_30_ok
  | 31, _ => exact dblZcChunk_31_ok
  | _ + 32, h => omega

private theorem dblZc_obs_diag : ∀ i : Fin 3, W_DblZeroCMixed (dblZcObsU i ++ dblZcObsV i)
  | ⟨0, _⟩ => ⟨⟨30, by decide⟩, dblZcChunk_30[1]'(by decide), List.getElem_mem (l := dblZcChunk_30) (n := 1) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨12, by decide⟩, dblZcChunk_12[24]'(by decide), List.getElem_mem (l := dblZcChunk_12) (n := 24) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨13, by decide⟩, dblZcChunk_13[23]'(by decide), List.getElem_mem (l := dblZcChunk_13) (n := 23) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dblZc_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_DblZeroCMixed (dblZcObsU i ++ dblZcObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨2, by decide⟩, dblZcChunk_2[19]'(by decide), List.getElem_mem (l := dblZcChunk_2) (n := 19) (by decide), by rfl⟩
  · exact ⟨⟨20, by decide⟩, dblZcChunk_20[4]'(by decide), List.getElem_mem (l := dblZcChunk_20) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨16, by decide⟩, dblZcChunk_16[5]'(by decide), List.getElem_mem (l := dblZcChunk_16) (n := 5) (by decide), by rfl⟩
private theorem dblZc_obs_ann : ∀ i : Fin 3, B_DblZeroCMixed (dblZcObsU i ++ (dblZcObsM1 ++ (dblZcObsM1 ++ (dblZcObsM1 ++ (dblZcObsM2 ++ (dblZcObsM3 ++ dblZcObsTail))))))
  | ⟨0, _⟩ => ⟨⟨3, by decide⟩, dblZcChunk_3[1]'(by decide), List.getElem_mem (l := dblZcChunk_3) (n := 1) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨7, by decide⟩, dblZcChunk_7[2]'(by decide), List.getElem_mem (l := dblZcChunk_7) (n := 2) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨12, by decide⟩, dblZcChunk_12[23]'(by decide), List.getElem_mem (l := dblZcChunk_12) (n := 23) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dblZc_obs_pre : W_DblZeroCMixed (dblZcObsPre ++ dblZcObsTail) :=
  ⟨⟨2, by decide⟩, dblZcChunk_2[0]'(by decide), List.getElem_mem (l := dblZcChunk_2) (n := 0) (by decide), by rfl⟩
private theorem dblZc_obs_p1_diag : ∀ i : Fin 3, W_DblZeroCMixed ((dblZcObsP1 i ++ dblZcObsM1) ++ dblZcObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨3, by decide⟩, dblZcChunk_3[1]'(by decide), List.getElem_mem (l := dblZcChunk_3) (n := 1) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, dblZcChunk_1[15]'(by decide), List.getElem_mem (l := dblZcChunk_1) (n := 15) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨12, by decide⟩, dblZcChunk_12[23]'(by decide), List.getElem_mem (l := dblZcChunk_12) (n := 23) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dblZc_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_DblZeroCMixed ((dblZcObsP1 i ++ dblZcObsM1) ++ dblZcObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨23, by decide⟩, dblZcChunk_23[11]'(by decide), List.getElem_mem (l := dblZcChunk_23) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨31, by decide⟩, dblZcChunk_31[6]'(by decide), List.getElem_mem (l := dblZcChunk_31) (n := 6) (by decide), by rfl⟩
  · exact ⟨⟨17, by decide⟩, dblZcChunk_17[8]'(by decide), List.getElem_mem (l := dblZcChunk_17) (n := 8) (by decide), by rfl⟩
private theorem dblZc_obs_p2_diag : ∀ i : Fin 3, W_DblZeroCMixed ((dblZcObsP2 i ++ dblZcObsM2) ++ dblZcObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨1, by decide⟩, dblZcChunk_1[9]'(by decide), List.getElem_mem (l := dblZcChunk_1) (n := 9) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨6, by decide⟩, dblZcChunk_6[3]'(by decide), List.getElem_mem (l := dblZcChunk_6) (n := 3) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨12, by decide⟩, dblZcChunk_12[23]'(by decide), List.getElem_mem (l := dblZcChunk_12) (n := 23) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dblZc_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_DblZeroCMixed ((dblZcObsP2 i ++ dblZcObsM2) ++ dblZcObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨19, by decide⟩, dblZcChunk_19[1]'(by decide), List.getElem_mem (l := dblZcChunk_19) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨7, by decide⟩, dblZcChunk_7[14]'(by decide), List.getElem_mem (l := dblZcChunk_7) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨15, by decide⟩, dblZcChunk_15[23]'(by decide), List.getElem_mem (l := dblZcChunk_15) (n := 23) (by decide), by rfl⟩
private theorem dblZc_obs_p3_diag : ∀ i : Fin 3, W_DblZeroCMixed ((dblZcObsP3 i ++ dblZcObsM3) ++ dblZcObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨1, by decide⟩, dblZcChunk_1[9]'(by decide), List.getElem_mem (l := dblZcChunk_1) (n := 9) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨6, by decide⟩, dblZcChunk_6[3]'(by decide), List.getElem_mem (l := dblZcChunk_6) (n := 3) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨12, by decide⟩, dblZcChunk_12[23]'(by decide), List.getElem_mem (l := dblZcChunk_12) (n := 23) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dblZc_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_DblZeroCMixed ((dblZcObsP3 i ++ dblZcObsM3) ++ dblZcObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨19, by decide⟩, dblZcChunk_19[1]'(by decide), List.getElem_mem (l := dblZcChunk_19) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨7, by decide⟩, dblZcChunk_7[14]'(by decide), List.getElem_mem (l := dblZcChunk_7) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨15, by decide⟩, dblZcChunk_15[23]'(by decide), List.getElem_mem (l := dblZcChunk_15) (n := 23) (by decide), by rfl⟩
end

/-- Concrete `E2ThreeFactorObs15Schema` instantiation on `DblZeroC_k4e1_k4e2(2609)` (`1,562` unfiltered words)! -/
def dblZcObs15Schema : E2ThreeFactorObs15Schema W_DblZeroCMixed B_DblZeroCMixed where
  u := dblZcObsU
  v := dblZcObsV
  hdiag := dblZc_obs_diag
  hupper := dblZc_obs_upper
  m1 := dblZcObsM1
  m2 := dblZcObsM2
  m3 := dblZcObsM3
  pre := dblZcObsPre
  tail := dblZcObsTail
  hann := dblZc_obs_ann
  hpre := dblZc_obs_pre
  p1 := dblZcObsP1
  q1 := dblZcObsQ1
  hdiag1 := dblZc_obs_p1_diag
  hupper1 := dblZc_obs_p1_upper
  p2 := dblZcObsP2
  q2 := dblZcObsQ2
  hdiag2 := dblZc_obs_p2_diag
  hupper2 := dblZc_obs_p2_upper
  p3 := dblZcObsP3
  q3 := dblZcObsQ3
  hdiag3 := dblZc_obs_p3_diag
  hupper3 := dblZc_obs_p3_upper

/-- `[机证]` 16TH ATLAS FAMILY `DblZeroC_k4e1_k4e2(2609)` (`60`c / `73` AST, `1,562` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field` proves `4 <= r_K`
    over EVERY `[FieldK K]` (char 0 AND finite characteristic)! -/
theorem theorem_DblZeroCK4E1K4E2_rK_ge_4_every_field (K : Type) [FieldK K] :
    utDblZeroCK4E1K4E2.isClosed 0 = true ∧
    utDblZeroCK4E1K4E2.astSize = 73 ∧
    (∀ w, B_DblZeroCMixed w ↔ W_DblZeroCMixed (invWord w)) ∧
    (∀ w, W_DblZeroCMixed w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_DblZeroCMixed w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_DblZeroCMixed B_DblZeroCMixed) := by
  refine ⟨utDblZeroCK4E1K4E2_isClosed, utDblZeroCK4E1K4E2_astSize, DblZeroCMixed_inv_iff, ?_, ?_,
    theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field K W_DblZeroCMixed B_DblZeroCMixed dblZcObs15Schema⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_5 dblZcNfa4OpNat (List.all_eq_true.mp (dblZcChunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_5 dblZcNfa4OpNat (List.all_eq_true.mp (dblZcChunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 16TH ATLAS FAMILY CROWN JEWEL (`DblZeroC_k4e1_k4e2(2609)`, `60`c / `73` AST, `1,562` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, EXACT Side-B `4 = r_K = r_+ = r_NFA` holds! -/
theorem theorem_DblZeroCK4E1K4E2_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utDblZeroCK4E1K4E2.isClosed 0 = true ∧
    utDblZeroCK4E1K4E2.astSize = 73 ∧
    (∀ w, B_DblZeroCMixed w ↔ W_DblZeroCMixed (invWord w)) ∧
    (∀ w, W_DblZeroCMixed w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_DblZeroCMixed w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_DblZeroCMixed B_DblZeroCMixed) ∧
    SignedPromiseCertifies (nfaToNonNeg K dblZcNFA4).rep W_DblZeroCMixed B_DblZeroCMixed ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_DblZeroCMixed B_DblZeroCMixed) ∧
    NonNegPromiseCertifies (nfaToNonNeg K dblZcNFA4) W_DblZeroCMixed B_DblZeroCMixed ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_DblZeroCMixed B_DblZeroCMixed) ∧
    NFAPromiseCertifies dblZcNFA4 W_DblZeroCMixed B_DblZeroCMixed := by
  have hbase := theorem_DblZeroCK4E1K4E2_rK_ge_4_every_field K
  have h4 := hbase.2.2.2.2.2
  have hnfa : NFAPromiseCertifies dblZcNFA4 W_DblZeroCMixed B_DblZeroCMixed := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_5 dblZcNfa4OpNat (List.all_eq_true.mp (dblZcChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_5 dblZcNfa4OpNat (unpack55Word v) hpd.1).mp hc.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_5 dblZcNfa4OpNat (List.all_eq_true.mp (dblZcChunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_5 dblZcNfa4OpNat (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2] at ht; cases ht
  have hnn := theorem_nfa_compiles_to_nonneg K dblZcNFA4 W_DblZeroCMixed B_DblZeroCMixed hnfa
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    h4, hnn,
    fun r hr nn hcert => h4 r hr nn.rep hcert, hnn,
    fun r hr A hA => h4 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W_DblZeroCMixed B_DblZeroCMixed hA),
    hnfa⟩

end Track61EDblZeroCE1E2
