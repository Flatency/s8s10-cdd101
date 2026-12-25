/-!
# Sprint 62E Pillar 2B (18th Atlas Family): `DblZeroC_k5e1_k4e2(2053)` (`62`c / `76` AST, `1,172` Unfiltered Words)
# Exact Side-B Closure `4 = r_K = r_+ = r_NFA` (`4 <= r_K` Over Every `[FieldK K]`) — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
* Directly instantiates Sprint 60E's universal **3-Factor `obs15` Rank-4 Theorem**
  (`theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field`) on the 18th Atlas family
  `utDblZeroCK5E1K4E2` (`62` cells / `76` AST, `586` pos + `586` neg = `1,172` unfiltered words),
  proving `theorem_DblZeroCK5E1K4E2_rK_ge_4_every_field` over EVERY `[FieldK K]` and
  `theorem_DblZeroCK5E1K4E2_exact_rK_rplus_rNFA_4` over EVERY `[OrderedFieldK K]`,
  completing the `18 / 18` (`100%`) pure-`e1` vs active-`e2` dichotomy!
-/

namespace Track62EDblZeroCK5E1K4E2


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
-- ============================================================================
-- SECTION 7: 18TH ATLAS FAMILY `DblZeroC_k5e1_k4e2(2053)` (`62`c / `76` AST, `1,172` WORDS)
--   EXACT Side B `4 = r_K = r_+ = r_NFA` (`4 <= r_K` OVER EVERY `[FieldK K]`)
--   DIRECT INSTANTIATION OF `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field`!
-- ============================================================================

/-- Zero-Church `k = 5, end = 1` body (`utZeroC5E1Body`): ZERO Church numerals! -/
def utZeroC5E1Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 2)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.var 0)))))) (.app (.var 1) (.var 0))))))))))

/-- Zero-Church `k = 4, end = 2` body (`utZeroC4E2Body`): ZERO Church numerals! -/
def utZeroC4E2Body : UTerm := (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 3)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.var 0))))) (.app (.var 1) (.var 0)))))))))

/-- Left-associated 5-fold self-application chain on De Bruijn variable `idx`. -/
def utLeftChain5 (idx : Nat) : UTerm :=
  .app (.app (.app (.app (.var idx) (.var idx)) (.var idx)) (.var idx)) (.var idx)

/-- `62`-cell / `76`-AST closed UTLC term `utDblZeroCK5E1K4E2` (double zero-Church mixed `k5_e1 + k4_e2`). -/
def utDblZeroCK5E1K4E2 : UTerm :=
  .app (.lam (.app (.lam (.app (utLeftChain5 1) (utLeftChain5 0))) utZeroC4E2Body)) utZeroC5E1Body

theorem utDblZeroCK5E1K4E2_isClosed : utDblZeroCK5E1K4E2.isClosed 0 = true := rfl
theorem utDblZeroCK5E1K4E2_astSize : utDblZeroCK5E1K4E2.astSize = 76 := rfl

private def dz54Nfa4OpNat_d8 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.id) (.id) (.id)
private def dz54Nfa4OpNat_d64 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_d8 dz54Nfa4OpNat_d8 dz54Nfa4OpNat_d8 dz54Nfa4OpNat_d8 dz54Nfa4OpNat_d8 dz54Nfa4OpNat_d8 dz54Nfa4OpNat_d8 dz54Nfa4OpNat_d8
private def dz54Nfa4OpNat_lo_8_0_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.mat m4_4 m4_2 m4_4 m4_8) (.id) (.full) (.zero) (.mat m4_6 m4_2 m4_4 m4_8)
private def dz54Nfa4OpNat_lo_8_0_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.mat m4_1 m4_0 m4_9 m4_2) (.id) (.id) (.full)
private def dz54Nfa4OpNat_lo_8_0_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.mat m4_1 m4_4 m4_8 m4_8) (.id) (.id) (.full)
private def dz54Nfa4OpNat_lo_8_0_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_64_0 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_d8 dz54Nfa4OpNat_lo_8_0_1 dz54Nfa4OpNat_lo_8_0_2 dz54Nfa4OpNat_lo_8_0_3 dz54Nfa4OpNat_lo_8_0_4 dz54Nfa4OpNat_lo_8_0_5 dz54Nfa4OpNat_lo_8_0_6 dz54Nfa4OpNat_lo_8_0_7
private def dz54Nfa4OpNat_lo_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dz54Nfa4OpNat_lo_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_8_1_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.mat m4_6 m4_9 m4_1 m4_1) (.id)
private def dz54Nfa4OpNat_lo_8_1_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_8_1_4 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_0 m4_8 m4_3) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_8_1_5 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def dz54Nfa4OpNat_lo_8_1_6 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def dz54Nfa4OpNat_lo_8_1_7 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.id) (.mat m4_0 m4_4 m4_10 m4_12) (.id)
private def dz54Nfa4OpNat_lo_64_1 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_lo_8_1_0 dz54Nfa4OpNat_lo_8_1_1 dz54Nfa4OpNat_lo_8_1_2 dz54Nfa4OpNat_lo_8_1_3 dz54Nfa4OpNat_lo_8_1_4 dz54Nfa4OpNat_lo_8_1_5 dz54Nfa4OpNat_lo_8_1_6 dz54Nfa4OpNat_lo_8_1_7
private def dz54Nfa4OpNat_lo_8_2_0 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.mat m4_3 m4_2 m4_2 m4_15)
private def dz54Nfa4OpNat_lo_8_2_1 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_0 m4_1 m4_10) (.mat m4_2 m4_6 m4_2 m4_10) (.mat m4_8 m4_8 m4_11 m4_1) (.mat m4_1 m4_11 m4_12 m4_0) (.mat m4_1 m4_8 m4_1 m4_5) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_8_2_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_2_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.mat m4_8 m4_0 m4_9 m4_2) (.full)
private def dz54Nfa4OpNat_lo_8_2_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_2_5 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_13 m4_0 m4_15 m4_1) (.mat m4_1 m4_0 m4_0 m4_2) (.id) (.id) (.mat m4_1 m4_1 m4_4 m4_8) (.mat m4_15 m4_0 m4_1 m4_4) (.full)
private def dz54Nfa4OpNat_lo_8_2_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_11 m4_14 m4_1 m4_3) (.mat m4_2 m4_0 m4_0 m4_4) (.id) (.id) (.id)
private def dz54Nfa4OpNat_lo_8_2_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.mat m4_4 m4_2 m4_4 m4_8) (.mat m4_0 m4_0 m4_15 m4_0) (.full) (.zero) (.mat m4_1 m4_2 m4_6 m4_4)
private def dz54Nfa4OpNat_lo_64_2 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_lo_8_2_0 dz54Nfa4OpNat_lo_8_2_1 dz54Nfa4OpNat_lo_8_2_2 dz54Nfa4OpNat_lo_8_2_3 dz54Nfa4OpNat_lo_8_2_4 dz54Nfa4OpNat_lo_8_2_5 dz54Nfa4OpNat_lo_8_2_6 dz54Nfa4OpNat_lo_8_2_7
private def dz54Nfa4OpNat_lo_8_3_0 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_5 m4_1 m4_0) (.id) (.mat m4_0 m4_0 m4_9 m4_1) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_8_3_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.mat m4_9 m4_0 m4_0 m4_4) (.id) (.id) (.mat m4_4 m4_2 m4_4 m4_8)
private def dz54Nfa4OpNat_lo_8_3_2 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_11 m4_14 m4_0) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_3_3 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_1 m4_0 m4_0 m4_10) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_8_3_4 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.mat m4_1 m4_0 m4_0 m4_4) (.id) (.id) (.id) (.id) (.id)
private def dz54Nfa4OpNat_lo_8_3_5 : T8 (Nfa4Op) := T8.mk (.mat m4_9 m4_0 m4_2 m4_4) (.id) (.id) (.mat m4_4 m4_0 m4_4 m4_10) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_lo_8_3_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_lo_8_3_7 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_64_3 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_lo_8_3_0 dz54Nfa4OpNat_lo_8_3_1 dz54Nfa4OpNat_lo_8_3_2 dz54Nfa4OpNat_lo_8_3_3 dz54Nfa4OpNat_lo_8_3_4 dz54Nfa4OpNat_lo_8_3_5 dz54Nfa4OpNat_lo_8_3_6 dz54Nfa4OpNat_lo_8_3_7
private def dz54Nfa4OpNat_lo_8_4_0 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_1 m4_6 m4_5 m4_8) (.id) (.id) (.id) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_8_4_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.mat m4_9 m4_0 m4_0 m4_2) (.id) (.mat m4_1 m4_2 m4_0 m4_12) (.mat m4_4 m4_0 m4_4 m4_10) (.id) (.id)
private def dz54Nfa4OpNat_lo_8_4_2 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_5 m4_2 m4_4 m4_12) (.id) (.id) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_lo_8_4_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_lo_8_4_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_1 m4_8 m4_0 m4_0) (.id) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_lo_8_4_5 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_8_4_6 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.mat m4_5 m4_2 m4_0 m4_8) (.mat m4_4 m4_2 m4_4 m4_14) (.id) (.id) (.mat m4_1 m4_10 m4_12 m4_10) (.mat m4_5 m4_2 m4_4 m4_8)
private def dz54Nfa4OpNat_lo_8_4_7 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_lo_64_4 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_lo_8_4_0 dz54Nfa4OpNat_lo_8_4_1 dz54Nfa4OpNat_lo_8_4_2 dz54Nfa4OpNat_lo_8_4_3 dz54Nfa4OpNat_lo_8_4_4 dz54Nfa4OpNat_lo_8_4_5 dz54Nfa4OpNat_lo_8_4_6 dz54Nfa4OpNat_lo_8_4_7
private def dz54Nfa4OpNat_lo_8_5_0 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_3 m4_4 m4_8) (.mat m4_4 m4_2 m4_4 m4_8) (.mat m4_1 m4_2 m4_0 m4_0) (.zero) (.full) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_5_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_5_2 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_0 m4_0 m4_0 m4_8) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_5_3 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.mat m4_0 m4_2 m4_4 m4_11) (.full) (.zero) (.mat m4_4 m4_2 m4_4 m4_14) (.id) (.id)
private def dz54Nfa4OpNat_lo_8_5_4 : T8 (Nfa4Op) := T8.mk (.id) (.mat m4_5 m4_0 m4_12 m4_4) (.mat m4_0 m4_2 m4_0 m4_8) (.id) (.mat m4_1 m4_10 m4_4 m4_10) (.id) (.id) (.id)
private def dz54Nfa4OpNat_lo_8_5_5 : T8 (Nfa4Op) := T8.mk (.mat m4_3 m4_6 m4_4 m4_8) (.full) (.zero) (.id) (.full) (.full) (.mat m4_1 m4_0 m4_0 m4_14) (.full)
private def dz54Nfa4OpNat_lo_8_5_6 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.id) (.id) (.zero)
private def dz54Nfa4OpNat_lo_8_5_7 : T8 (Nfa4Op) := T8.mk (.full) (.id) (.mat m4_1 m4_2 m4_1 m4_0) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_64_5 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_lo_8_5_0 dz54Nfa4OpNat_lo_8_5_1 dz54Nfa4OpNat_lo_8_5_2 dz54Nfa4OpNat_lo_8_5_3 dz54Nfa4OpNat_lo_8_5_4 dz54Nfa4OpNat_lo_8_5_5 dz54Nfa4OpNat_lo_8_5_6 dz54Nfa4OpNat_lo_8_5_7
private def dz54Nfa4OpNat_lo_8_6_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.full) (.full)
private def dz54Nfa4OpNat_lo_8_6_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_6_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_4 m4_2 m4_4 m4_10)
private def dz54Nfa4OpNat_lo_8_6_3 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_4 m4_8) (.id) (.mat m4_5 m4_6 m4_4 m4_8) (.mat m4_5 m4_0 m4_4 m4_4) (.id) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_6_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_6_5 : T8 (Nfa4Op) := T8.mk (.zero) (.mat m4_1 m4_2 m4_4 m4_0) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_6_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_6_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_64_6 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_lo_8_6_0 dz54Nfa4OpNat_lo_8_6_1 dz54Nfa4OpNat_lo_8_6_2 dz54Nfa4OpNat_lo_8_6_3 dz54Nfa4OpNat_lo_8_6_4 dz54Nfa4OpNat_lo_8_6_5 dz54Nfa4OpNat_lo_8_6_6 dz54Nfa4OpNat_lo_8_6_7
private def dz54Nfa4OpNat_lo_8_7_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_7_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.mat m4_4 m4_2 m4_4 m4_10)
private def dz54Nfa4OpNat_lo_8_7_2 : T8 (Nfa4Op) := T8.mk (.mat m4_0 m4_2 m4_4 m4_8) (.id) (.id) (.mat m4_1 m4_2 m4_4 m4_2) (.mat m4_0 m4_4 m4_0 m4_8) (.id) (.full) (.full)
private def dz54Nfa4OpNat_lo_8_7_3 : T8 (Nfa4Op) := T8.mk (.mat m4_1 m4_8 m4_4 m4_8) (.full) (.zero) (.full) (.zero) (.zero) (.full) (.full)
private def dz54Nfa4OpNat_lo_8_7_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.mat m4_3 m4_2 m4_4 m4_10) (.mat m4_1 m4_2 m4_4 m4_10) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_7_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_7_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_8_7_7 : T8 (Nfa4Op) := T8.mk (.full) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_lo_64_7 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_lo_8_7_0 dz54Nfa4OpNat_lo_8_7_1 dz54Nfa4OpNat_lo_8_7_2 dz54Nfa4OpNat_lo_8_7_3 dz54Nfa4OpNat_lo_8_7_4 dz54Nfa4OpNat_lo_8_7_5 dz54Nfa4OpNat_lo_8_7_6 dz54Nfa4OpNat_lo_8_7_7
private def dz54Nfa4OpNat_lo_512 : T512 (Nfa4Op) := T512.mk dz54Nfa4OpNat_lo_64_0 dz54Nfa4OpNat_lo_64_1 dz54Nfa4OpNat_lo_64_2 dz54Nfa4OpNat_lo_64_3 dz54Nfa4OpNat_lo_64_4 dz54Nfa4OpNat_lo_64_5 dz54Nfa4OpNat_lo_64_6 dz54Nfa4OpNat_lo_64_7
private def dz54Nfa4OpNat_hi_8_0_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_hi_8_0_1 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_0_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_0_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_0_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_0_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_0_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_0_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_hi_64_0 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_hi_8_0_0 dz54Nfa4OpNat_hi_8_0_1 dz54Nfa4OpNat_hi_8_0_2 dz54Nfa4OpNat_hi_8_0_3 dz54Nfa4OpNat_hi_8_0_4 dz54Nfa4OpNat_hi_8_0_5 dz54Nfa4OpNat_hi_8_0_6 dz54Nfa4OpNat_hi_8_0_7
private def dz54Nfa4OpNat_hi_8_1_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_1_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_1_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.full) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_1_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_1_4 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_1_5 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.id)
private def dz54Nfa4OpNat_hi_8_1_6 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_1_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_64_1 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_hi_8_1_0 dz54Nfa4OpNat_hi_8_1_1 dz54Nfa4OpNat_hi_8_1_2 dz54Nfa4OpNat_hi_8_1_3 dz54Nfa4OpNat_hi_8_1_4 dz54Nfa4OpNat_hi_8_1_5 dz54Nfa4OpNat_hi_8_1_6 dz54Nfa4OpNat_hi_8_1_7
private def dz54Nfa4OpNat_hi_8_2_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_2_1 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_2_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.full) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_hi_8_2_3 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_2_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.id) (.id) (.id)
private def dz54Nfa4OpNat_hi_8_2_5 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_2_6 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dz54Nfa4OpNat_hi_8_2_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dz54Nfa4OpNat_hi_64_2 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_hi_8_2_0 dz54Nfa4OpNat_hi_8_2_1 dz54Nfa4OpNat_hi_8_2_2 dz54Nfa4OpNat_hi_8_2_3 dz54Nfa4OpNat_hi_8_2_4 dz54Nfa4OpNat_hi_8_2_5 dz54Nfa4OpNat_hi_8_2_6 dz54Nfa4OpNat_hi_8_2_7
private def dz54Nfa4OpNat_hi_8_3_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_3_1 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_hi_8_3_2 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.id) (.id) (.full)
private def dz54Nfa4OpNat_hi_8_3_3 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_hi_8_3_4 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.full) (.zero) (.full) (.zero) (.full)
private def dz54Nfa4OpNat_hi_8_3_5 : T8 (Nfa4Op) := T8.mk (.zero) (.id) (.id) (.id) (.id) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_hi_8_3_6 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.id) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_hi_8_3_7 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.id) (.id) (.id) (.id) (.full)
private def dz54Nfa4OpNat_hi_64_3 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_hi_8_3_0 dz54Nfa4OpNat_hi_8_3_1 dz54Nfa4OpNat_hi_8_3_2 dz54Nfa4OpNat_hi_8_3_3 dz54Nfa4OpNat_hi_8_3_4 dz54Nfa4OpNat_hi_8_3_5 dz54Nfa4OpNat_hi_8_3_6 dz54Nfa4OpNat_hi_8_3_7
private def dz54Nfa4OpNat_hi_8_4_0 : T8 (Nfa4Op) := T8.mk (.zero) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_hi_8_4_1 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_hi_8_4_2 : T8 (Nfa4Op) := T8.mk (.id) (.full) (.zero) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_hi_8_4_3 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.full) (.zero) (.id)
private def dz54Nfa4OpNat_hi_8_4_4 : T8 (Nfa4Op) := T8.mk (.id) (.id) (.id) (.full) (.zero) (.id) (.id) (.id)
private def dz54Nfa4OpNat_hi_64_4 : T64 (Nfa4Op) := T64.mk dz54Nfa4OpNat_hi_8_4_0 dz54Nfa4OpNat_hi_8_4_1 dz54Nfa4OpNat_hi_8_4_2 dz54Nfa4OpNat_hi_8_4_3 dz54Nfa4OpNat_hi_8_4_4 dz54Nfa4OpNat_d8 dz54Nfa4OpNat_d8 dz54Nfa4OpNat_d8
private def dz54Nfa4OpNat_hi_512 : T512 (Nfa4Op) := T512.mk dz54Nfa4OpNat_hi_64_0 dz54Nfa4OpNat_hi_64_1 dz54Nfa4OpNat_hi_64_2 dz54Nfa4OpNat_hi_64_3 dz54Nfa4OpNat_hi_64_4 dz54Nfa4OpNat_d64 dz54Nfa4OpNat_d64 dz54Nfa4OpNat_d64
private def dz54Nfa4OpNat_tbl : T1024 (Nfa4Op) := T1024.mk dz54Nfa4OpNat_lo_512 dz54Nfa4OpNat_hi_512
def dz54Nfa4OpNat (k : Nat) : Nfa4Op := getT1024 dz54Nfa4OpNat_tbl (.id) k

def dz54NFA4 : PromiseSafeNFA 4 :=
  nfa4OfOp m4_6 (fun l => dz54Nfa4OpNat (encLetter l))

def dz54Chunk_0 : List Nat := [
  2102786,
  6199994388729638967442411017,
  86472574046523679792997665427683282444,
  3715299506837138248354021657797737200152768562934183720872514586327029047625242,
  5693679927209150317937864507467267205083512264269740186463210762074278417093215622649644419752017375928564606820264765391889015768620,
  18982331595787321459200023534550063703122366291151800255908280004144663,
  33538876862666718319747211457670229925404252204165859499783997021115798305497427080821166445922473060262430715475028211758725688481683274906159,
  145038188982771121138684869622658123504127658487481245044388644197910,
  16471920085512328054250737223552310351010923465936387957779553813,
  49017123449026941217739719589938951085091805173406653878495445386586402402097260082407249691299797270107784467252620795268438164019474842215667545776838768663047075174379130358286467233193535,
  24651507891159095152314773939921600293121428804601293674680348281087911466157335578334195191331514525541955862005286,
  290705309932726966623525662185950429412665140467455799810446884715818769510794721242559628446853010013601451150912687759463148661775434167924074396081997125930049416291982529890367036,
  6113542440808088769930996305583013093791680674062644258053854651618066605444421857904613759782945051255257591577497334971469368415043602457135,
  29379942556120124109200689079617333042771405240475651341790482024605887269237182048499272479910918815828788831095276627323369724244307053886629091475035270889994562120117647171195688110938989664983626580705803159192482432296364757321151407705831994560084,
  13371850134649195938403125667316442508345658330741458266991210231705723984534009780683041475622760810119797029073960667958105633952275525827342312116250965872928409048849337857144422908182894436910430372247897683347636576041411568265687214672,
  7568198969346805025732046205224354365087640166633370824646776458132151217298396426656739649687882926988899646521838008195637967463446675660303250800432167016010096838200,
  3001195238985832930533130715017764940513031326907921,
  62755176415973630320199947631375121091510051954532989298909222172513233769191312524352843676295165690381991105998790873397072108514049970153911485056067001146055918583645869223566108557849737713594010902384133537121035327932325429209610303048369717518547923111988189102210211193033899597938249671719626845117004260739335708878948647260613530754223732,
  399310116026352430296699274013015664519286243188541295309879124744091132238787921909339033640524186251276179987662562761527650468853135977823589595712273447151885067322680013281805799042294399782927998194691817635011490621002
]
def dz54Chunk_1 : List Nat := [
  4201986,
  6216935898106827113374956041,
  3658101806442575760991752,
  8163065546998122244688236722147467354653688244730855770987924997719519437395228685917764126,
  3989272469177609292002375625881606045175615432149422349234561148335713835762753691323933,
  5693680085994385899913836488818199504071659572332264869039955900320792670415009335849447972768586744854532210097643788621036979750444,
  6721910813110043138203572341021714024555388485909292780525672733950017325393049617108950395915372604368455515041557223299704952471316568598920722656140851,
  106557232376828563449072068105,
  6113542270313740199324838364218718300240451341045148721176102734593949337467870960024673407991879508282038100183067039138908127906004866916911,
  9824083659352628905393578808067302368811315501348574972103939483938447704359686431850644009095017427556510458826537479119007002434206825845430234219650072841893349073266927755789729422436336531380347459,
  19913329490004663875566275126444674465091328608514770921951571917009685347945969826222621,
  277238187725760428069615995584440640843072071521240043459364781108683366308970185511169079253056535733796549940979659804785870229506906669544290920336993972031293210778224310842,
  380453352755560547779040153858829146678609546093608611745605052730234208698603216629990663231970643345638730284102809928235549827642856613393175772486747812900639372126533979303421136918024578766766524719957573,
  19171307043099063727362242418496221750974900073490004283204754285135531647350260919170881511539539492731998034174927988211993201627497875935432039734224636274231177643974165271287043111883837768994370,
  11060935185346407490330190896171349361912275281994677373295223956635584831809910308178521515363884912422402291213423684290272339442677884151507896123722234273316762157030138753327113131471081352772969868675877311621704,
  1871280754656302802608149132005994494960302158452543728641069313173227968500991645742464771842455692125981326689069766685110960506276467598045260231786634799585718836512412707520998251000821238921138961146437637366522350144234817992787409817182853705334102765975319089005040600509485015417695855202,
  3379045512178876857555097618085577306437389815836147034363818682902,
  62755176415973630320199947631375121091510051954532989298909222172513233769191312524352843676295165690381991105998790873397072108514049970153911485056067001146055918583645869223566108557849737713594010902384133537121035327932325429209610303048369717518547923114003342651251806940115145518892169730513665483206510905527755611222940839505337438177332852,
  307617323820757452807572819503118849097121138371118579907232490248497940526574702241923398558137864157306201437428975699223540551014873379258662643380685325866497980266083154482000379443676735
]
def dz54Chunk_2 : List Nat := [
  3634451881402803253413384,
  5789972746844295686,
  14280719076021314787192724287736331,
  7602447221985200647905689405414711082962982584471680010657687669358699989873308187,
  3715299610449338966273694143496661433698899424905329851058480945470878615874074,
  4599318145716612711593936871116444181364486218642261585770280882118782638642852619090813485487097421395491,
  319583151415133059428663351061983340525772793509696843266453898617894352519591468729114194556982610906413974052,
  22410381623665843891596496257735364619866884900440238770530938449227551235715284025844181534,
  5830328245462169877655533602171003236491328781848415917573241076747128395350124366156921654579517900181718353146530711286388325414037037,
  9368976268150929457987834246106126148797900198400587938869773807438807339077993164487646623353901734421552049411091703766935611532515472200135667532263856237874285752083292217637595036079706783297,
  18545733289797477308256807854813220412544567692481201778204714550234282534644250,
  213576530987476733885283902107796329205590016482187540660883247002561154676330431102334461231121889946044730173629856710214556187147062204171823,
  154490956976855384621496735203237034131398564748363022869622731488545299819444699859172646200863,
  32303588463845011890421296470218156639614366905198831535711029593109867071638621023634663111583573619101049339392084496353262084562450010365372065429158715005024904050587596775053224163721294194317994928646729583232414026291053579580307750410707151346710978456718936,
  51398179237686873914332644208739825573001224701510055497297240141685223485181536588170264252304376222300540205533884103019397816274884852151135812480494488689623249898049770994570590665513364164161,
  20012011848621053616977441335146278632353451959764297145552018708541003042208461886822459795182533802775517524573097164279249784131534679267254219832348050562564814809681214350620361017724981336916226762488033413069826420467817692353099582382464175201073490672717995682189080012565346100536929,
  22103012536721095007384578652054211309541691274975480303612495626086370358336476234129291665253329329363321486171878882988463165302623188773884368971491867377156787370155912987477120732955363730382259805588035200878152,
  19171307043099063727471653473740847137268097980961526098417093742539231550307779926513170247313880979766398223782728613051785113700471274795391147397566286649038498681857007070034891304605008413982274,
  12453505547470700377327105454693861214392617554749136620302165196903126895941490969635716638656182573630190412758851919104226954404849169012385271510344331743420833494348182813225109238623129016682653549298841517731641287002911812173
]
def dz54Chunk_3 : List Nat := [
  3228052995,
  5663076026734085,
  4085015008437871839049739809252002024837723023501945633754542372036530009270669135658878494,
  86472574046523773160149085294931491340,
  3073223807589509306135170206885776442036339484273945106,
  143880915806494080109053044769202390808051978003571762581935833663256186823774780946972,
  172905048374099197143117960264842725332405810450208245207300834837,
  298962053883588570564386149841357933546185375404284340507409978532968029780226160712532090016451293800688155836445959767669044992985240608760000993078125176817205,
  11060934876879269694378326771633095572524876397107946845019839692844841256375607428752609909262301493750545667216576907221427996905312833437273364492012273866323929229396035277341952925040231837773970457636178122245704,
  604367252259199024639445387738768244890766700594615670828489407853453182416509017786771826199281823422688007998062338609161233440768174135225304719542545262132,
  4283448697487749916310333381448035763392565489592333606603873496222815713406111892332283728758304,
  11876588721059629650514400427244903209663158998968886870489189644222362454149358879844312776446604946575642762133062077769764883043979834885835214157302058721544574095196399288520703584160047330888749089042810840649142123434571,
  215328966688625549541762803891145052305345548169197719616217251375403959461363245691494792544212258565552763431516354617624019388942264877,
  6883236672624684173520458077206235161144717809208106452347885235846165202378894996942294462188817911786394025287289849888595383573694987056060858074661922356,
  13371849761735308409708694455563335901944784225370757817108442289672082624551674711016182999137838385486694955263002531764873096132627581180242840022252357634241785755821711504957780116478449798960158851184212012336100858019848797654244928080,
  1908527698224994520324626149074305537655606415157621852192732449858531499806062086745786239604980724020324171180463967941394966614902094392058754923599813250011805172533200216681006133757031463939315728580714417204089259155902282054938158226487343149657056442298899870082234668509430874070070905219736140129273744753967394530509473886130268187442294588126273514732844313879964559922572915691530719640241017928550025,
  8975385639625082329428029905495600645515879493773384337888942500067602212167098840343475129916962383394,
  15123494628289086598269638198837818588117642527336144926609889485273452226292674294765501678147947809207479091005526637738223735574244599679567554667528791036295494241848,
  17774237058728429099849024323888244976550125366711782401120763154687130687281754027557620733663325922323663651804072718157603688077515135029753000745675216827032486934065120126286841433655813964057483837256215573744082044692997203200077376050679072369972738950790677311933917788
]
def dz54Chunk_4 : List Nat := [
  6199976656766460333744197129,
  5856712302177941275157601851418653844070360682000,
  3379045216967950343733933589400533290949414913353371222984588527126,
  80533860294636127688129623561,
  14280719076021363258332743285215755,
  133999544946936965090272058517860612653244266289818810841008866023494144493081,
  6883236864584255295751105119428345501895142124732744656392163645019465093553031470692201828503129072362265012508282885336390647749581193530019143724990203444,
  230311988723965417677234771787704129708580644578714565507411237443290873661647062524459381885750314589377780320280116665291316778,
  6883236672624684173520458077206235161144717809208106452347885235846165202378894996942294462188817911786394025287288468342263633666591971563290960442444219956,
  343149795920153152433633384451246329113756398312677250175964327113888961113685139368038037167905380570935233759571609127,
  8934952037955216844547113653284193180844511508809828349115220459126560229696069961048211544919911374192084813751600905165776365648374025506528578115193498988087288148797716478500163541533247,
  9824083933326483988617453110429801309604669132613655761978928497045842360020006817226102406031511157511575408511790507964621112387095564376458708386222053608533792427967173559164865289843861596116947523,
  165883401935834226467707454067168743732598150583889413190182426062914100660616625621281522248076689707554,
  14702504297901706866940621712023408175013459732029518892332750295877352908524521471040822553156970946161256587534751805305090505571760171207200016303693089203764550188287263552722516070547259721875039477330774407937935742379112686774375513648896365561428,
  15786693782196818158646522366595594789862145083524842449236980672366508826415691071394338903444888020220971870880852988035062345841832551789132744298238734638879498581034539596045755013214607810618769289995291748013601247085266624026258398361725341247894450936407,
  7568198758285024572866415039213762715865578056703198321312397332910199588099333507543649598004045587325296478033055808963062105091413338361399317682784214848034669864504,
  19171307043099063727795834377559674710157089693558080154162688217384408716192495534432360846528306846888928581290881036178046621306286510070592888905438212853856769142053590502488887687448080737633858,
  22103012161409615078740633331759583023992758468358928196540495422126811342353552523444642230341265842321106914475492384348457883776189506102206522381132886103139860704873167975011050308574252995642164808659740827586120,
  1517736604607458611301719417895310428606777221545281850048328646669887301444971245705205879016590806724767295883240440532231111555751698720561315922675748220875276532167572420619137823054504858295455287717104703166224650310961425590685542991
]
def dz54Chunk_5 : List Nat := [
  3634464563539353924545032,
  3634464582704941117744648,
  4183055368640380808404157926191412528066608326292185827242663513614798892537699830330800280095,
  19942964465492142683190841259309251084,
  169206526044792330836333044220772416727034003566983134768301723953698765290470317980920349,
  157361287889412,
  4599318145716612711595718109161156434630081444743388249165916811635765232359220870188476459210422132331043,
  219642628406491677930102130687431459148960728243555608279620397036829827939650595211467153440238572363533416951916810412584,
  6113542270313740294517006430073758234216074692343504058766074533399221523577125230175008862228192613319531321544759084062042285227202335960623,
  10059861947726319604344271160133997617096532619799286938705567836003074806522404870434824413526744839968470951201894834238123555416777658365902755917210069102548024723209101891380163476399283810406634620484,
  8934952037955216848411651357938071463915374521576146715285589783715619431027982418121372377315807556802563326510910779611108612260296651877440789325781490197298561075745106242620206833468991,
  286490958017071199424166995569242955275924073877854812803894737966822404904826266916397398857528217283362710324515565949700344867086851391250884759594393266240598615506741362141445692,
  32303588463845011890421296470218156639614366905198831533713052796064086874569524546537540048909153458219228856975188113779842873612390129462403568472016218835666916589796459701159369293377903968263828307265783802759579667955797467473543836463655544476489599972017752,
  14702504297901706866940621712023408175013459732029518892332750295877352908524521471040822553156970946161256587534751805305090505571760171207200016303695309262980890455995295571503575520214177711552942503095566799343088352004606656076036396935773981509204,
  1413502362191172885989508980787648287235551720061601931274243301404535119836191875585546604373111209575801432023980133731133408430732506067083511429536853191326629866070647184382321148230233097724107938046355688254462214736341442124,
  8934952037955216917973326772457703328135844082348259283374138181346427575130812404233570270052512341172239209609496331247043162476407047909584675674203487185219779641224626506800903440133695,
  180733994480750755225007735396371182551268015331257835969355207476744277472763032049364815839392554583754977933905130885880610324211626862144686487369403727633076951534931321971816352071748531256025542909303932979453577692858309855294236510721261761726024238226468969787325870996184915216121368063300232443515823408591113622790200759888898504227439945701584692106495610,
  12161626511201855968696020105053543934780605509637360814353047539694407270001865062048540066541340774745738757849524915370805133811902067119424868357600836776935904074615288901359147313100182605949264434832919630932869711772255820,
  75118523111707580614674357686472399501639640529068380739471622972999668402660362599139995729899315548793537632239388481433070548251799184253077320410861522077709594125747046784072205938979899473577822770540031489458780747327977339339095568954961
]
def dz54Chunk_6 : List Nat := [
  3641535431127107721233928,
  3649828431582522255607304,
  79248499435625441415531194432367115,
  15123494628289086598317563428729627613249938941027371495148125077642705488732289793004790178307269901679857652368523481565787398398368421652736341803195286533068870913592,
  21885138304361173877408041535171945590400780025254413982266079899820839213664393851705885,
  14981124045800541402287069307379538010427319167651345,
  7048434352767676648559435307247343208515623637198655234009397526188008103612189653835864363241983193275794832066684783401956879618962610477022191214174232304181,
  169206526044792330836333044220772416727034003566983134768301723953698765440381031850968605,
  202153731035068155938746016354043485455434843980349231771878552491124851888562961700199495153860069953614082596,
  7048434549334277422849131642294625793940625535726403332965641560100274794795829917521161458173051556370167234627020562701223553343192174216762274280623697540661,
  4491521501416914887327806077319970444683733172073845937020212523093241124404300516427719528360918918690,
  55188374724952833537633553135435337052196180165233262544009165699899110298826460067304676360831297128115211516475287610580652118628611746538730890964528116707543438218339775150492520117945386934016296364612,
  168965396285362604615175,
  14357914353419635724028003536634723456169066311336869467547689952778448206426771403207682275879562046848240769221140142171249179545606226710700468726889924467182043180604875169818569375560527386760994574460920366797332390618879598165998152048393907795,
  1348020899001286397923954945361755645022918434201814585947268773464713210903350711427256206868277749610711509727459081393369110518200403277476798467194417182280187479086539444334336422186120126461133217536585163257556141679178,
  1794051722319001252904240854035457462633138483904724330658497099727616105654718161820134828790793886096277624454545989065631403308648564266577601310469520031765735690699007504871749179857962329148874420664064094774995118820521343811341766346762664019705539929428122691345798413794979733140064,
  53919028501931868703625786852567297512406250741637308089562780491313837432268933372669302303199073569044658672833404946002430984741602604255287016878313457564153678258732081768893429860079240960973804967599699510855,
  7390819099887719251899789157134955766100463229863126097017542454017838731773073145652598664194054534198480785158308357198669031883396493765181679557666839079764754999,
  71638606178004818548845632254097365857734337357586270083877203915595692064915049170627589921855273770135438568343533021386213825465964493039204903040753862455091089368578955444404798449497127030923674364604979983087011369670744736016513615
]
def dz54Chunk_7 : List Nat := [
  3234351619,
  54511733752697114598502827529,
  3001195040901860983388567947244393724097698398294545,
  54511733817333983714296735241,
  4599318017450920882420239483925505200921722450697462903673675467373845566090778981139732755414479505302051,
  13952259016968814099474874611500708226139662,
  6721910813110043190535960490462630470767615925978331789025685812175758460628690389476646769754393761897845108095822127725560074716213128197589573115239987,
  8126291765741358516901893885329378822819627443455007131391775041210939426687904257570787811662219530065636229139412940526286293544725718219520795425327795995588162843867280381499,
  11377652800156820590464695033705855608363922215308846986074132605315821979000459740221554950300863997975966419419841462033091781463596,
  10301298347189342318455061662600464720767807585915416000450959805994218506800467177669857930405689333160624010425581024684849678158819890356211120059178131768776904576286258044274039930330077276439627291147845,
  5302652648844896136920882420027740623929717454692114440844834566241174230936904496999846579934659792319815827301111952050729,
  11876588389845562341048341231054173674004190020321976299574055859473349471990099877963749540954763959531965649374820632080294565586899918568024894247383434050961335653637106717324361075041893974955228375719872968417779242518091,
  199479131045695904843005114910440963162544654,
  17774237058728429176725997016413919233771291992031656764029991409438759360412507963760402393212389297108182449999325157194517621761756535078861774117470084573588594454568404965574168854842250628639534195718719189202708564794810282272861577023356617298660743166965875623285753436,
  648934395806660481495379032979012250782290517854924514974365807953246744786507120470816823735027852571922944690766043923906405904780215257106441340517420995308880397879,
  51398179237687351323393080313722088277262333422785358119514671065261817682776966009634020527369273596313838798292718544562810150148542994265762857069153942288373411276725338090558156475159997675073,
  24651507891159095152314773939921600293121428804601293674680348281087911466157335578334195191331514525541955867256358,
  22003439722749933563387038951478231578127791022053058619581188892375992594776771635978240186487796789880385290899513044242160977851262676426428129149551147491181719662204017424389212694701332823562477154227348753681601470547892972727329350393931307809431344671036312712340283702558302674073384103086786149,
  139922383922861531719195513482490169583272100395121956558041502745470019640759565587761557034825724449033396444709065498581358928096416554410188577709103483515743206731861220578579889665531303688903749494489827019108690775333000175696319160923007318362755650522529613318155362776953955697686045891772588654729542999318218627842654109605654164589941737748954797150608552871551978213102454911015951973548544549519101200193793918000058927205089268440104768616930375565096470701182420592312376091859470807057613136793485230162683749228209684147
]
def dz54Chunk_8 : List Nat := [
  6209648063323377367141846537,
  48416145596932,
  2795080770365083759438830455714187975853582,
  4491521501416914887327806077319970444683733172073845937020213904639572874311403531885736113039913003554,
  161030374815779921732021458693633531529834317462712754706,
  6410513699636500490382740345975603127055538640551368195887548137312908845375194211436709819537417880991840758628480572572223500969439718465591744049,
  3222508727266977310188744077336846610157618988164077427099156,
  6721911000570561812256939009029199842807270309243659206873724076723169528501506821845755431631623438001027145022925383574197681300388874846904521216038451,
  21927521322132191582533210146677936498638966502928,
  9824083659352629011588155424690689774291808687129417419863662534708231455612628152532442026525201161537765512872296356854295423659152880054675216731241351860787300659452684445915894715276690263218307651,
  4283448697487749983006652844664315519477128125412239026191963380515199153139542144470946806760992,
  11060934876879269574813862851784926728287140045921969347334119724490096683838637302248491915831260324273916900158192486903819263659189392823049363658641806044679297561943962442664919045781070556516494812881479241050696,
  989537992419018191829815444325637061870382118074646355394417904605080159855045193121345274076775690821786381883008326885558133232352023108820059549631540772912600383912981247208145818733031873466627116326725656134,
  11060934876879269780491509967040399861022870736778698981239629445573789736716589082164479937763698338420986001766361168551144939992250422145112754661271226187340594516928648887006068683803888448000412771512515119023688,
  14021401126789915280306995899732006019631057029815293715173798332758443473462176562283766221047092377811517156342510965329650158831089466705679108924061066326571591249113419159810489188866393528275439275533079981649265178742434674740944727382689362,
  18200818748137911476967420944807853295381802999840417347106284713428070101334434991097132110719516097356533941431823372367261788699263410600406430336020658087503913963211860590693307916648846582029964346435922169794201308276413322740386926294678487409453654921371176193291938791005,
  39613445878654262078126731825626224179461538643686291763122591288727189673455674662191205223948139902262483241199183945543987414055081775915224490728548447113596342141418735162,
  8321322536054269179541847036601821442751542573531898506440486634536411016772036435672203581866925845478723695067668024727108687389486495670989596740778238490983851951709212366603836,
  2507831322571372817547640687350668284954587250941784036623687749412960320647923171691549477772233610614664534554854344100358786403447551507549236198845314958798963735903838630709496152253114495724514635463426116649300473362495936859632964556760297244075558642324472472705898128042106204876671488983997995174136705594951365760196283752924784
]
def dz54Chunk_9 : List Nat := [
  3384858912513541,
  6209672888069795336928890377,
  6216935898106884287991133705,
  79248499435625441509082041774245387,
  3001195124599130181771464717888130443317460816506385,
  15858133503352857268947604957855985253337686657273365381577913905335454345736994173320319013198014364709882710851347180317302956419919947852402151832454287496754067725774491194,
  2795080770365083759437747968371402115917326,
  198908644716699359831664620067734577884515762778173704315799518490732791532138764022229668899552794123110110101876646941727545286665772,
  4491521501416914887327806077319970444683733172073845937020213904639572874311403531885863481566395639330,
  700656435709419762334470457924511698635978531837858822348400487673900769060569484126929982379009100831473249929475086315891366472687468584790108504748578572867316716894914211286632202352998967441258071927054515660787792756578241657579290478160,
  309799691380644195950988295297065277179746094487639593404992723910839348023671347345370669062390374137135676080913611746266855662339911478135018206084979441099608630,
  10548529507521886529535542310442009140746739505254029813735876334076249216606067733485151276841465402064427880596153143177106970529177368588678922560241167339473464684209197913351108657810412336311971006814104134,
  474388134008597019811336698814453488864207834568992727199374798633664190574253350823434467181074895209662693902347418151,
  19542980320918997672829532553853787726907667929457320549940736580275306794953113286064763253413720169753618175167553733688451147766385208749564953789202758528490782346490433825679396721153552210858089022069889721530828427475167489468244838075467557559879365236435632691743106044824309991008,
  10301298634471751274848533667977213559906849402674607121187704076261448239894924215189605588157389582235902143299924021123505389590623998756976715801154525155256084082537231212834326041810826792558604305902149,
  6721911000570561812254335310872920599985838002209033623727033107174918119760240215525786108698770876595500160282894136361445108779724527575404136750454323,
  26469355047403560303036023192399085515735137618432551261613906904206448329926985390152697015195526089824791206514946869152297,
  8321322536054269179541847036601821445845853391874052723219728362182671594452687079586928266801142988939514076046361813107015300811788951383008323905283492715979632406413630681122364,
  10801694215702411806244395325892617360123754760663360587773301047659098217538520461322067199419318424407427910895871955553349489925163311446727999092304260374878193140710061004133649878737171495410272133096497921607
]
def dz54Chunk_10 : List Nat := [
  3641556183714190640294408,
  6226617940373631344190700041,
  21927521322132191582533210042672763580527075659280,
  5178371727387593926266949445077686691623523315019828376169933866323393946155459850056641288983750764134474480858074982952,
  2795080770365083759437747968371402110666254,
  29379942556120124109200689079617333042771405240475651341790482024605887269236754661524017054113205802384286578753170458908375482816234021143668131906314401654556704088999790570629473199148858866076816108346329594384038454512478144936868019465645820218964,
  3299848936721384765633273935328471217069112453820956069688173077,
  37761418335282695643059544181411709159318954389334466628499062461524548033195190864909869700824321057165981017815417428162927519246296956469754110960207931956,
  6883236672624684173520458077206235161144717809208106452347885235846165202378894996942294462188817911786394025287289849888595383573694987056060858074656671284,
  172905048374099197143117960264842725332405810450208245207306085909,
  29090338525781697734625899314714482089978270046662173807974186147019897071953979829239994542641623714634807521387221087950377,
  42515577385940504772752513107963629671726568723325179371018059206077086997834525495088630393018750973291132788399787877924930022717120084598743205642264748796371217752541753,
  441808378331919219169147963462819800585701907583505592494620754042327581508321082986364576202887012818514387492,
  16165574432969541864373238255588075147690044097572951399370132466573303973211757660247169399747135045898341968494901409207630078309881842032029248109638578692819095935709269695320679798203517303659305932795813260569505812195353675058751317671672740373059200807339608,
  14357914353419635606036628229566228995730211259292432963549896139216583841916971400980328224205875302851853038004958037584378360239284520619052263730325121246937279390388101081352907536744870765778734500629003628480047378425166184322641080668982686291,
  9368976529432758320439956286856615604963649476528166871429591701170449183979600792396857823716762143123822864197696013608767039883256857703169197473089898151131771037803117081682150680975832351297,
  30517088647225352106718174846985089561772367892732786635742290594686379545589056724129090583353990187345731117627458623627807763953139594106415,
  11598230849458557189348665555199354324671917705688463219897308325213473254222956968730688175529587017911045042629824550018255302806181560986547751025658765281049223910093921526846387559336318221582245868412697370129535600202
]
def dz54Chunk_11 : List Nat := [
  3649799572472129600357896,
  5798989851375760902,
  54511733817333983714291484169,
  3299848936721384765634551910814896865619249610639689393261598229,
  4183055368640380806594906446821960103403528381207814381476689617236369405318331454347557880351,
  21927521322132191582533210146677936498638959152656,
  220496861889152562730765111184532533560673841325258464887006465192359294010359794439550964627578265990080366404877151219413626150641633781294,
  273219068543502044128577228135340647960590433004240811160940874068090824990106837192914389474418847354281149220004621457767815463148929015398869285196679369202231040484181749306,
  13371849761735308658357712939972731709637740916886245335962334603796199156368869732327463362253794490218386770432014150704489256763464051029365946284392778265459503215369652183557459503002955938466820919779127985659704555635225667254240675408,
  35168061345147716256899024698289395666030298901327952445814121629514861686071282224396415347907892975987869904418811999239277805868195372632447371825,
  9868540706972646166326946685845005116045662865913651567459645175516027459429213749679078318109412164816795216131622,
  11598231172909794580580469987515174051589363348333506264102907020875819480938487852175385630078165797513836853116342700995011059696980804863853850861695082944170892802381232421189163939657617539131321449736832105946309199434,
  296781735990999592859741965703292739193500409691468092942867,
  10301298347189342398654213144481554497985980228314827178828073149150041618120473886061906756613122614492649214124643400824763756238157322765433001016519243072104262669504293136659651077868226497448993892397637,
  13692774156016955953632953862730244632463656672756607974576851023880561677853557015400245880323291113712170637135465657791498527755054970377971900682759400603234557524097539025643260514016028180865034580830577496032761254396870441642889104406097,
  6883236864584255295748439358616597548492403279652268944555636250492815160936635413385150312889698299522352034646716575447988847556957490861332234882502371892,
  35183807759379581339699722365218173013265463614181521694255485774784297676714042939953197417242924585334535566951570643680259615838369632492026506635275473101365,
  6883236672624684099115309510956994679957740669906065712654474778171688782630938319874834521419720539271177243995183491157916171269620489267041791439859090996
]
def dz54Chunk_12 : List Nat := [
  3241698819,
  3641556210769873274414600,
  4709701649869742946931677657408811471756529466360787125760673879663053893813256642451350766062055029420861988,
  2729571064809652108826982969797093447181,
  8163065546998122244688236722147467354653688244730855770987924997719519437395347433177746974,
  19171307043099063727362242418496221750974900073490004283204754285135531647350260919170881511539539492422279891560989579531007251848631775807467395786759478909800778381969218042472503949900700647951938,
  2367525592971355025927,
  7568198758285024513945384096906194704486874346365106480867164379200838118086374648857879516321665158416319344334271219019523277017362221278401215762123745569046226020920,
  10301298347189342398654213144481554497985980228314827178828073149150041618120473886061906756613122614492649214124643400824763756238157322765433001016519243072104262669504293135372985791232333004475024316005957,
  5970256123353262003782014213781997176837648956018905975460996142860084801338091497059162641440464153030474009197165124983462182637552020014,
  8975385487222089219706746604628845339625588101226701544425363126619384600171057221611222910145311815202,
  907364883128691753387215060224835872570298317597725522891051526448852984613446636249160970350232649203410855336323355034145322048135001734212802255466387560962272819922378415785112621884743467641501163700471340580759591573529626875491647246928,
  10105385855530505419148725277114649921288193041873953453892336803594850608931290395955048923139469254022591432172023335,
  6260267284801270058877729336230671471699714591706480352124989491495375604478784456538262073224651873959122896745936890561497976646082225285113392,
  3114438163293263648141937589127366230863933732807289969796200127898292216086795365389012743015225985921903839926947021251268375458432855796453113951505659593764749653526558544642081568917009424819624797618531799469842128420591585714284685664528046378739759177037228279507551587005555411846229574024543568584257366697680520452132574899488393947863646705975112996321227748053321115971040142406562167428,
  7935831802481795426658932334425969086466436287462854797799038498137396718908611139641019758230149940274387497673538014099129603500815428996453224898122008977000481452084701754,
  30517088647225352106718174846985089561772367892732786635742290594686379545589056724129090760822024569856485992009997139698457481940507227169327,
  10059861667177092186185755023907768064439433816713700287675839072446566357778780100652282910736456786596764100887913461981073521075952323139277792513868431251758531764625116048422403740688466310268048115268
]
def dz54Chunk_13 : List Nat := [
  5638862047571461,
  3658101806442575755740680,
  73805916528799982284272136,
  99239156001087802886,
  86472574046523773160149205141703101964,
  4491521501416914887327806077319970444683733172073845937020213904639572874311403531885863481566390388258,
  8358979262062425100643215612969920640360451763284750597448034677717464242286140881798672610847,
  29090338525781815164046257507110724177193734261494972969710061962937082715175742341034561471618660635574978408796403655194153,
  9824083659352629088072026390534929750429134586634471110179970883512536638374780546247393375981447805874489988445895577263606792677075693860466958061713450500587713880066197525653506353252626893471711811,
  4938480254938053520050372313120531220069040415747320910599577995958050984229173640375041937093660260179066444842534,
  7935831581167477861302396083406479104424033160776671845718558833768636110345684406645986783874121979091129602832499483495388316657124282647249861916880748004302595221618689594,
  7749835528483865102280073315231943377394559330208339688402649371338017578232837349772996399089568111342797494458489699777650635710664730470359815668449474376991689285443129,
  3001195303101835116836946342720417840899029663003153,
  6260267284801270058877729336230671471699714591706481516358766625347651308598786171795260186645019001991565441603356669505192144006497835065289264,
  343149795920153152433633384451246329113756398312677250175964327113888961113685139368038037167905380570935233759576860199,
  6883236864584255295748439358616597548492403279652268944555636250492815160936635413385150544715878345576188751398881229840836413907485367850624833521314703924,
  32767474427241442110109815714152690966841583713104041341465617589608426029314722327887139612169320453806368269222693327898440518068554481989457931142706,
  250254197739239995569534769089901097098769797217088588266027280281982757796385143795258558266849278512304901701629822112201682966670223917
]
def dz54Chunk_14 : List Nat := [
  6216901618241065142190083593,
  54511733817260718856482073097,
  3379045216967950406567145922543884530967448578830259214179144575510,
  15333805348718773247968782843241781006445070,
  9868540706972646166326946685845005116045662865913651567459645175516027459429213749679078318109412164657366018570790,
  12161626511201855968696020105053543934780605509637360814353047539694407270001865062048540066541340774745738757849524915370805133811902067119132117868870208282994916563491077991178059516506909770345880723159446674101481450114123340,
  22958505797348073825533291269020736490489383046143961767368342989206231633347771669117915622267419961785891,
  8321322768119151121307539793023985080289534628275329079182688573533964457367444535504521125636149693039000746230750954316759559556747519114098579617577084526249102797872658852611644,
  6260267284801270058877729336230671471699714591706480352124989491495375604478784456538262073224651873959122896745936890561497976646082225279862320,
  7048434549334277422849131939210327682166956520297909923500173220534018443243947277457210840366671725165936766678316526297142698861143249701990979537770307637813,
  13371849761735308554253262365840244615368155547939312684623246510343372309329899027071244339055711812908390663810449818211087734818083364806435706669711478875947428124766567016970068150865810343586467659920136973082420721459296286597898569296,
  31235513149450437240273887756058761947980899427308905243327178683237083591831674061816480081575944903279276605421668105368393436104236,
  13754738470277172366802131429030270622469809800621412653106549438583740434609005849882314160759363624595633930700697589034685290797841486107099527525534008884,
  222270377871360831862488155765601313883523635099493798842142737976586237810381468978045800947684254922180803594526763078184,
  82593689622682031847159356306155939685720672377077154110111706106111863465909587978642740678767932701792486558636160202941674575290643557733282330077510191652783391455255032029859724335810009501621035061349760760146887752902953029084214540199412562988449365,
  3715299610449338966272255271015547638904037038072087591980473017602219442177562,
  24073738174960053859682396425936928616100112298198928897856809023659748599549512093504916901966760925408018681381,
  192788821253842723604875332923254156982098939023239670237845915284022877722842778564902763529511408372258
]
def dz54Chunk_15 : List Nat := [
  3391463505821189,
  15333805348718721202478411438891140592436750,
  94641834259972,
  150285584905411733945908498296237724580345588136316989718734159667777885720,
  9190794738915419360927256462951195534361212389463234289977369062151785436486093094273543281582567994312227,
  10059861667177092107866271154883266328874812095007607099450833350460781054039768995383028513299269883419170280118650341392629700097309313382424029201256450406046354695330192012219884228338411045607740278340,
  3989272469177609231612024252720210480869343028955472266863913737444966764567524094444061,
  298336696489396211208316389677476670416670731395305894949209315650511019035829825452867813300965312341023391826349950586159633157275180,
  4283448697487749981153979416867257282996291714438668993813482691253523938353935579784862204175904,
  12161626511201856063378466333208718160347180780159984295957239921542528304799729164156122542169910114618680454544950548233489580577923970874632689760210787666392930954566249537777433882132892416783327142812567368934303057791944268,
  6883236672624684173520458077206235161144717810548028067702001383544726978776113265801778681756979352048114673381959871037627780379505004747937217355569956404,
  13371849761735308554253262365840244615368155546424740637705591013316244234733387816217310306889533836740124849168827160732037092793281895198218375510590027833205075967553501103490986496714727965163023307459915274966198191877984243390502405712,
  39613445878654262078126731825626224179461538643246569407475607305254104304515486344929173797458440657811136708695701080723681187489829685857957473514760686517712893044808746554,
  207005420579911053052626695265622170533541250135278141910343186908016202783854171521506795694817900119719250242085,
  8725539099565641453527003279236397913979857931226705776646084315682911236297861318047833978845914433132427930131656047666580913464427431217660073293571313817032133870306175547191418956350,
  236756702671134758520806151398842763172779145053669601359214275835436379214036000577788510500175368026946058530161114846257011153444046626617792931377,
  10548529507521886456536305329674207294545416737907501092518050769612318366242936565601908284022988765135025264216068689560982749029059794533252921184656678237912383932040059839033136016781594795283930229403289158,
  155733569588017368185976448869835125259739303553197193219752823785927826482713
]
def dz54Chunk_16 : List Nat := [
  3649828395509744767347208,
  13619155002614321505730365961,
  6226617940373698414411527689,
  124796801197283868761986548563335661453422406958247358762667389608470,
  8975385487222089219706746604628845339625588101226701544425363126619384600171057221611222749616602626594,
  6410513699636500490382740345975603127055538640551368195887548137312908845375194211436709819537417880991840758628481859237510136862932692334112579121,
  7217596777234100828811639151723719900859608206498407385623574002954733262120791499567403536253349737591185963067873111064545143001498800508277648592944199186253366,
  5302652648844896180497356231759551172222487874580304257198012279115363996975680626846194672004342437542379899082901241307689,
  3299848936721384765634551910814896864392190036431655601220179477,
  7568198758285024572866415039213762715865578056703198321312397332910199588099333507543649598004045587325296478033055808963062105091413338361399317682784214848034664613432,
  12161626511201855968696020105053543934780605512004797387474578963832184226093794702202325733247300206956779824222805929910618573494235698171535622929979106564457390983254796808793941629355226889521181945176751106102396316941289036,
  11060934876879269694378326771633095572524876397781855486042998404638918312946490031403365324014669924565232109932558385704899518592064230758558137781424915146318859768815553859975026722391357199913913623222250561874504,
  16085859458508132865479235569720121803593560702504099271157268,
  188270333255907768847220040881420631646194428415859427098932827243034154329926834702249067398972835361,
  7568198969346805025732045886413547045383255410431845479698207298072274681065300123232941462697232085782942185693453018680318145198480463126032095760465176854877291152952,
  380453352755560547779040153858829146678609546093608611745605052730234208698603217056174592638130335512188873715779976294581248410233621704391183337420070744157222265964159553309058877198186619629902174919591493,
  4283448697487749916310333381448035763392565489592333606603873496222815713406111892332283734009376,
  31985165465037118619027334235283990286354782126918501129061418610918736374498155200685364841314460067293799901623433653869216383945495085
]
def dz54Chunk_17 : List Nat := [
  3658063713817151479481864,
  2729570988687429197602939719329834930701,
  10347914940354549426522129704690600073038815973357800512358776676522541950713211522937129834514143196605618444134254644776,
  12994053789385421294229919660371467,
  8358979120126077178592557650645119454362977390388680197694677046145670674900577609996518967839,
  3895773895681259043891129946514416977825209803047103883222909582278712561091663111708,
  4491521501416914887327806077319970444683733172073845937020212523093241124404300516427719528360913667618,
  20382123351433509259675774850830712419906804076657449067662623348352993856587290,
  36012094817431206204485162466176115029383699310397432425783720177634304653293043057506815853138426481058486379858911306473544047645576207254625168918066,
  13371849761735308658357712939972731709637740916886245938946542202227395825220904086965238209737765073291992080113914154649627732498949781134804365665948439581525759766372888292760712440927905459117826673791585654917655499986250348322225129040,
  11060934876879269780491509967040399861022870736778698981239629445573789736716589082164479937763698338420986001766361168551144939992250422145112754661271226187340594516928648888387615015553795551016013750276903948790344,
  320336588654658684481506884221388571810642871135809816680716397944371448111630638135363911884669955433780166766291687204692913661463483941652015,
  22420415817722728345247354755119354106592244538215007058057958491251965869340313827050478110227585575458,
  22410381623665843891596496257735364619866884900438857224199188542124502639277046919456630302,
  16553548681005843138641486696889159597811113298849237313146652584052408951554949680530284526746967395415947201246110051058183603970605149419198841057102491882909261765746207033935598009587616521767173648163962440326458742749226168053070430137875935543396715455448958553,
  254215573770329907763929938953413580018339906359087775656795615742380581653234701946832030782003248133507426736675826959900154059880879935183486986268633303604,
  9593831698586551764979542268012673176368347647858457160705885601944670227879717125607515616180163572843355674280344238832751737227376068781602519373534349716410999048103643498659622385384141287851586,
  29788506650400458480256920899529001010912267609423493155335466015076950541230063141030588326325045463680187268984332599743752746
]
def dz54Chunk_18 : List Nat := [
  3249047043,
  2862162629033909759543640216605638266351851023,
  7424264865219922507720399809975303791956037680148125010407898114608105458860570,
  11377652800156820590464695033705855608363924230462396027669879686561742932920518534260193039807508786395868763412033706756999204572716,
  6883236672624684173520458077206235161144717809208106452347885235846165202378894996942294462188817911786394025287289849888595383573694987055895167169904781876,
  10059861667177091999123024421712702702984031114600317596181879129374258204556873759547333328335236186267007134065644303948857415329264229404855275272195531274271812276605529552634079595110904920792293705284,
  3989272469177609293727812212579246162881262717221154855743016470703481839168390393695773,
  9149390886866142124004686614996688208011104340324617634191768330435392255605255537633638583171918212496327124687869546897722648286315061594789164352125951983053503662286966750335718584467064384,
  22410381623665843891596496257735364619866884900438857224199188542124502639277046919451379230,
  11060934876879269780491509967040399861022870736778699480016475646646111549489186622082454543642516104790666262983859767913135858905646574630746338015111569502815740478366505701477961813565974969809323087061551396423240,
  9149390886866142124004686614996688208011104340324617093596580329828464089310523631281585782749064085888202468431888543555088586899360638342225802176268290940395826669449760880086603658893985344,
  235346156453271349989055970703403289965617187177896233482515604557757230647113199753226865080342044808738,
  17272060075586174901814021034923587378621630084217713939216653665222167,
  26457508761979350069510382414542882588392796003361245343064448234461983259207030219988777309869694555004737485349,
  17774237058728429038347446827469958853525515853573436150188021008731854604540762454685680066032155810999767856994917688299725726727499111797766390534925398512543029040202529800302408273267776464815978206521709307419046218739909843531171330530056036235855197860069527509541062236,
  293090601805781660030001005217697575938512428334202239092382976185389834562228734446516951983135770526940551411624403129404360700554241106180475657084141989564105361753431938618,
  9593831698586551769129058031924501732706844420440299128962357855282574705161828036673573029802291430074167954083332896400893771990479689767976297582664347509885476842045952536024807424626191541208642,
  27092488972266854471178631822359115214603686017592920343369237836064168504768928060570663712239489411139332502193702
]
def dz54Chunk_19 : List Nat := [
  6199994388729600484531255817,
  6199994388729638967449761289,
  78646347943980593445438984,
  21927521322132191582533210146677936360100489869840,
  5693679927209150273610607536390307294609714931431969592951669124718084793800814602202729761021228390120799311170796625142648070473260,
  8321322536054269179541847266349760001097248923630186322703041446640186432321496351041792884892800555121437516271033866872976269257965786234237558134241838584244684108895956836025916,
  8163065546998122244688236722147467354653688244730855770987924997719519437395347433185097246,
  7568198758285024572866415039213762715865578056703198321312397332910199588099333507543649598004045587325296478033055808963062106472959670111306420731394488130002200046136,
  39595716992337439072792591695225118778249489298858050589045530152394111751625034261872450846600179678712771924340651205994795940763481056498741038608758157709674038,
  7935831802481795426658932334100007216436742670947026741576063457098723000577854702294406237233874894932519778090586435878767449640999232918183560302987465728137752569037456954,
  5560234303915185857361195808073503129964367445575918150842979259838162516692593381679952268332750799465782735356495320560192524843,
  328024666782370492909063049442701897534098300043069534751642300314254062226292525232320154280877907624445031571001687492709102726231807526454451760,
  6564366028427776453885175513701382922642361861517064054226895975454295060976343306013523910101496880410978696128061136519290602626218966356191350883890,
  22410381623665843891596496257735364619866884900440238770530938449227551235938459597519455774,
  11060934876879269694378326771633095572524876397781855486042998404638918312946490031403365324014669924565232109932558385704899518592064230758558137781424915146318859768815553858593480390641450096865237633477192598947400,
  337910457620048052777264183762565915961503956038577289207585122013297424621779770595323723161068521235822318393783130094971982449925462262269396541751094188094917286990486793370294732263583752768,
  7217596777234100828811639151723719900859608206498407385623574002954733262120791499567403536252294803672948193872056389956493174546485646494392513230129722564815414,
  247295614861538060089675907135553173005623969761044689143295227610456239248010475759255061319918102395772308866168876659122695924022781485
]
def dz54Chunk_20 : List Nat := [
  5774194736713207302,
  6216935898106884287983783433,
  8163065546998122244660629657687703896628891432763362378500835433840963341908060171759783454,
  20421595612663954107587421449532673227277,
  79248499435625441509082041779496459,
  7935831581167477926517974016158610453551464376385612525113631291116531107669825425497677088029997790719247883719958874429348759121833123204398169600368534760922268847417853498,
  86472574046523773160149205141710452236,
  4938480254938053520048459723333423691692490241227804758590113839358550655075909455785747293550713513714854093915686,
  32752809436198009465883990256930806053227296897966564288384793649599299139212223075692016090856497549561988743203096983662780296684640405038,
  3222508727266977310188744077336846610157618988164077432350228,
  155733569588017368185976448869835123878192971803290090171180406383640382023193,
  82593689622681825138711937034164886941118372052903219790325946326097692549692522180609448309921345643775856972810426877866903028667619535871951348779803976594816217569792506273443458392452564762428920851638815320250038258783484744593319787560016087977058901,
  6260267284801270007431709493688383375060102726405616198845725527338185629985435655544176927613309503181768195961832025208663986902373635536717360,
  5302652796725170593628507339369138322114068216319472672491345955617643382858878200696369565744938068077568996292450756153897,
  19542980320918997520680707586325101490779582692512622847846833787766846965741974487495597527840570801310812162402605135221566423568497097994356329778039944297251675013234722487884630218701249690079632970403919602334354019437373672010666763442056709859594512237046528854029006133653537818208,
  293090601805781660030001005217697575938512428334202239092382976185389834562228734446516951983135770526940551411624403129404538168588623616935350039622658060213823349121065001530,
  5560234303915185811667951204463008152477727409771238591923313250130905510378895569846111127401565826391543200928090766233822943787,
  291955130745691963441783349454451106978696655668246426276767557161101591583372432883818043850134980347542202968134386499377976741032546610124717352070637557300
]
def dz54Chunk_21 : List Nat := [
  5647664591442437,
  7080330720157549388582944286062822805425690745984924449026226975137599000,
  15333805348718721202478487616243097611011598,
  8975385487222089219655523889600776889024621474085189736306024474757602965318450287376507110920476556834,
  7568198758285024572866415039213762715865578056703197980035430232159167392415833878991772735624311247557875559209200568978824990572853375087010511561731643515143668640312,
  5830328245462169925568373255646481618005516558612212866661129045761540163754284807050844722636651130355077699521497721375429981058540077,
  37243501815936575704693535483066508270636221664615217496606604762982655856706130265895001686390829520100653066582012049034090113506518821431721473541154353335157200145865866598141871818671458686184640948953784235552879656173364351307339820947764841217102042866508922171786156086136414,
  3989272580430362681239445855293848454167406103321615013410917262718787403442480752448029,
  20871294311867881465327456833548252116764788423143549608561153010677128318639900187,
  4491521626676379601165953975884140401296451599837989031772813014529220789551028672626329934938991766050,
  183857747320025180439830143855337292654131831191291494596334376606009366724818018498327983407508000,
  20382123351433509259675774850830712419906804076657449067662623348352993861838362,
  13692774156016955959555340662620410486136991278424359571920851194588886744108276724663186974397945688493819283304256467859073826156742290311112396758986838667391688781265056692344835134860640187042583917436691206333537731260008932637387329946193,
  57869205215592217208146397362435954198311647587208802517980652936332119938666136455421683632498285923690624997920609986431823682478966363496517021669484829882423396751949976430724353310877501850153376125043082822,
  16165574432969541738518680019724305433124314598511260692419474261197915079302003918824702910598858407865707574269361146707274862571920595471753031720186662380495389734462632807228572013321494839423957684457747400275458757052148570438729583761728201761190647571678808,
  242438863535241992725305499032414989488925844534957671791835418693041133877703687470847387235989177385567611849426081429819298845441098270306634016067122,
  9824083659352629011588155424690689774291808686530866308057454443809356498085711909553738782518818245526533476678367502207425585063760594406255468139261690606011043799110028879519859819093488283571278403,
  247295614861538060089675907135553173005623969761044689143295227610456239248010475759255061319919483942104058773271925289250371726726923821
]
def dz54Chunk_22 : List Nat := [
  6226573024797982175587733001,
  3649828431582522260858376,
  5429916312417173644206983598108406398902953399204105062012785185824267934402566744162147006632491531359349007852020817318643242,
  11930333662577238307573001066880843068983582629622217991162927135017195369019943284511749628023589962972309425479761511692668878932271959598,
  188270333255704637559825569720979300751755800079879566814638707707825159228339436877902765815752558113,
  4283448697487749981153979416867257282996291714438668993813482691253523938353935579784862198924832,
  9868540706972646166326946685845005116045662865913651567459645175516027459429213749679078318109412164816795208781350,
  3715299610449338966272255271015547638904037038072087591980472780890560117352986,
  15333805348718773247968782973991305744492046,
  3460142398671562752008675850010987034909461660377762831729345971347991,
  155733569588017368185976448869835125259739303553197193219752823785927821231641,
  8521034514554010748218920282703138728516913666148138436331689701093050532709422888137669460345755266877404868145205228186152539935021693028594630967210895453178099265672410228663805501,
  6410513699636500487610070521536904576062817012969936479315057556287212447650595503361084880335858219233944938039876495456053695095808861110235910705,
  36012094817431203245902257687388153521939131892022322257654472762279367704281592526957278721167641632979244754678953883692133681805118542146588272231986,
  38876713973361843210760466701023888439209845980183013872733216857498176214405063579640345293666081042971588359604157033388927928612261628591018328426645547617536734406851617876686741403251170209294815100791693471018215474437027853005495608762076079990668027197451730742045076437558947405423935011492530780229074015891424553244486738218988019799105625961832483212157181540016765,
  25977076563639211291800924026047687351924901777774251248415289428737390244770845278414333957557830689887554664537374024571816419587510128365305701954947367053641514607403076127046177593322388494101568756620227267054876911125787636704576870687117996861579627822877901292856804566662545364186446107522813790195797007651527724652,
  9149390886866142052773530990528585179049343510093974236452443938524794297372653996156285314372571413895612095183103813051642463601902680849894385914561971010638349936223699705583938962660010560,
  5970256289851649189388050758601650304497807979407885701262774438676155868836614259395452081487264441877056071314755602447278760845968943662
]
def dz54Chunk_23 : List Nat := [
  3634464582704941112493576,
  50768008285513132550,
  3989272469177609259219080397436103919414070492942633038975420860196739236080002239402525,
  8163065546998122244719294580708124467151345107801445505561208052876631518457595322262225438,
  145038188982771121138684869622658122217462371851587752039712300881430,
  155733569588017368185976448869835125259739303553197193219752633292239769971225,
  15123494628289086598269638198837818588117642527336144926609889485275667910972334459238980015062540255450626179049182731209690907983432340327479100637936318963377206464056,
  154490956976855384621496735203237034131398564748363022869622731488545299819444699859172640949791,
  247295614861538060089675907135553173005623969761044689143295227610456239248010475759255061319919483942104058773271925288995624778171689517,
  236756702671134758520806151398842763172779145053669601359214275835436379214036000577788510500175368026946058530161114846257011153444046626617787680305,
  3715299610449338966273694143496661432317353186699163490672966391377896113449498,
  7935831802481795426662005747391971506659792425248900834779897426341707383011861600109999496811772945539825061285291359816014628030423226094244983094195946270642437576047199802,
  5970256123353261954719266408623107314168305148342565148430930037318926721485886260272082761242853670885722934739326672173118847420335139374,
  63627864024699187758366003571682069037133420749552413372940635218501843284715668976309630231254686929486946815335467582508163093692364413059096652928129175999412070372536309161466531606640821378319017349256088141761016235594,
  752324119275971109590660807565980445602733900800424604162863503117463728966098644365188846799925091239386003986482450543382636022235888700175229763046651418237869561584436801550429847771646203170493055005678710593050849871382309196121970782559994381907,
  241155471995431941884689243156992376705921976011152388589391292486166,
  10548529507521886620784354877571304832112546385564008880291735266445163242538152683223203001987680631871387190805218234702384131930258079448458112117942907330895694129307120069995657764634107692348854742537995846,
  501593577705204234639348345072085860981127477211515864623860489030179952746913164992740849740077430280528660052174562058303789706779371043349993727379929699759745379501394980794009133807256224553179370165582268956657611906748422483791609718166318483027
]
def dz54Chunk_24 : List Nat := [
  3399167611806213,
  15333805348718721202478487531710444640152078,
  6260267284801269942468306290642389406484223613355435453465551928229572315736027001273302161428247606454424907062575738794560018296506586792724016,
  15333805348718721202478487616243097616262670,
  138319195730944749010739202139528392318847330558282132191074836,
  27092488972266854471178631591344701210016636221354989156102934989165418849734034303048298607859171859287391707596326,
  22103012161409615078740633331759583023992758468358928196540495422126811342353552523444641835019191208024870204221667990297818263031508275295991082503746380779855039478791391101340733023425428375024720529023592306839112,
  133999544946936965090272058517860612653244266289818810841008866023494149744153,
  43535951243202756977286143591324090377920803231935761716196488024916516122607445138976372854975386137856671938730958071368649736079683770831877068846997874152421117510293653050,
  191250541349164348707179431744358535199297886614642400729928485403700441712760534410881867501263772060540414293964377117224,
  397388731699424460545366944769076619479875528486637430755264179577072818070257139423142907435698061127503341752785177305131870477177190990139625435112370911090606999860197101369889763492034823325249,
  16553548681005843138641486490180712178539122246104635012822478649732623191779497950231689656167575274652800905512986649979606430573132438975760286378759810433633589063948047013893529277467673624774310788124084616939259680263086686785982881420119971232310015316126887513,
  6883236672624684173520458077206235161144717809208106452347885235846165202378894996942294462188817911786394025287288468342263633666591971563290960442449471028,
  52631735539391426944481643079085146562930865536335479662721493638248029982302010881013924183660752463484300278779000424790139336407797033393906471509908247953674662451398762067480705171479925926921794,
  264976215626507826080452536456878816310363628079565991284306007657083266331280699490310463419494824659426320246961613351,
  224593535061396604285572869757617020789553879604180102949395,
  4283448697487749983006652844664315519477128125412239026191963380515199153139542144470946812012064,
  312142449733651570436331565826350241251138316626742203127848092249880967227956311676557521877286238031894686967827888619588434504877913761858717935560782047558888956659488638220617157382768191
]
def dz54Chunk_25 : List Nat := [
  3658101760226803501246984,
  3715299506837138190504186090752678441212295654368704773007113239293368488429082,
  5178371727387593829975331726255928241509310401708484154964495536332036791090678451589713066055889491027047259428012164648,
  7935831581167477861302396083406479104424033160776671845718558833768636110345684406645761743166960986158226442246675699513179343308499333082520188874936314817427749296955983418,
  106557232376828563449066817033,
  20871294311867881465327456833548252116764788423142262943274517117184123619717589531,
  8975385487222089219706746604628845339625588101226701544425363126619384600171057221611222910145304464930,
  158198739944299913852412656848114722950552130302323735418493677199281788502327561970979234932018720,
  33538876862666758937670157931175225900429423797896431998959251458085484527313702299219815732136034996229451852551618482630824373853503300013615,
  178115946565907773289065278828477985411228506466972083533116137053538525198650100559319954916146164628300891171365,
  247295614861538060089675907135553173005623969761044689143295227610456239248010475759255061319918102395772308866168876659122695924017530413,
  796783830270668262168922373145239164600195696699331072738401204484251281264269932341630973098321277001200367701723060617912247098017889488706996659988014097192159505445926346097560488014398,
  8126291539115497333488430156592650258894877444232539997106496033407547139202490523640674270897729248993012958364715648197711373869636269562283802083301838879448508677881779243579,
  33538876862666758937670157931175225900429423797896431998959251458085484527313702299219815732136034996229451853838283769266717866858263499046447,
  369322941772353717246315908132617761793270151521023831103829222920010260780698919816939402648104471472609810382098202556366280366665250803833510281556995239586357,
  38137346507095212398270869608677896781536412345234328911412096193660879858191186289575377627508105489152087870713453978364004061411220964236057989195613064258719522126483672744377908075549733760914485459147644404734752782831960763994755396326259679525071987547553029780602269720479899231,
  332644885697689977255427586794921492566046147352034482477295258078753054917907667675155860155151410126050486970593353062864398789625584658531230566874893724088794278623446585,
  551507971104636650694838143190100873066993916884594153765028900262704551434961256600492550921441961872023219331786597817225528838010579998371231063273337064856392265697395433686815743531896048798142773635376160278245592905371206946832286967528653506149013704934999
]
def dz54Chunk_26 : List Nat := [
  6209672888069746958413085193,
  3073223721883505621734561595518107009518282044212259346,
  4938480117213815580321830831295101897808574642680075333360236182407291959463214318437276272788957180288595218400806,
  6564366028427776499312712214053790285888324621281214954818620956770331447386228260101619481035362775544845795490917185437935538725694248856692595885618,
  5302652796725170593628507339369138324085876861934269646672373929081406838889756210326431540744640647488536090891171699184169,
  19904417335384255853011566957042934529080189154761838539658692370106819456537,
  5178371727387593829975331583283435070940488431689838894863593310135548618627845027904038525637440439197825963117565183528,
  30085061177467007087935969671437662690518765622003778381005910035282454336592484774568621114743085073511329346313316480982902342092609153559807286106065119463640187484953980614579626632274970382697720366777650828249361056793292488412506726070917718556234325,
  31985165465037115991277845317054010296277450368782455443343402345738873030961706446857276661048922535161449292982372063891141764505637421,
  431453494464764862469871058069159961509474519124517180170528080119460528816719807603871656448131848455580195,
  436933531250674319376587098138271322312781292800210979354451003167692509445711934498025239800496110222229456840846976912909212093975588850490795247424855927735450434548862594418418962582733910544214585944049221,
  763900018453176181686871256677964230578546291308778389398092333396243868661101331813771412156120976117804253736849439607842459494131440050704483509755771941807694603072551038839717436,
  6564366028427776556096987683247125620942187250277152882610888058812029038905761449324533854945064240849040256020600116561346612504984490631370209494578,
  24640475178118187837197399265371262824602078213926489196718440353589745597012489774757519304351428912674,
  37761418335282802403117211363362305382301067981577071681353716123433139821909893969642184314724215588034003633045360855976268763715634002998723722555311523380,
  327925313151492,
  31235513149450311151393881087821878038508599800267607616379228378416676446332125545907360273966062825673633721903233781267058741216812,
  456196701366210831692431697840298385000212399255829827437865323218084042989096965350418804282596675221183122677916400842426619153029033480697756865431210607421363199486116789211744193944140290120573197019644666033273747938006972377264555599
]
def dz54Chunk_27 : List Nat := [
  5783208541637095942,
  3222508637397718792209736299999808057032661351943167599979028,
  3628222174645642790841991032021508531482154320038020502052185667938285098521,
  4183055368640380806594906446821960103403528381207814381476690903901656041211824428183830791711,
  4386251588551151954265325858108946429259302436211273237914424097834146556542824623756566600611353121,
  15333805348718773247968782973991305739240974,
  6564366028427776553257773916467412569108999927713215562497410072940538818565280808876386745458933241561632843057806454840968815861170101037037223151154,
  7971743833601403332370010006875916138039066088948011968086275747029747239858975312329245,
  24640475178118187837197399265371262824602078213926489196718440353589745597012489774757519304351423661602,
  263595133268345798480451561210540435803207182,
  361422946024890243775523181074346775385379740770656490672321687795440828331499814724468621930737100398677045751053506930720952924721104054785782876208586193904043468030362980931782837821,
  4938480254938053520048459723333423691692490241227804758590113839358550655075909455785747293550713513714854099166758,
  217060915889999489721985579872724481848236080088615604279735628858300142278555439234814347090384872152761180400604153383,
  312142449733651570436331565826350241251138316626742203127848092249880967227956311676557521877286238031894686967827888619588434504877913761858717935562163593890638863762537348797974368202271295,
  27742708707601301535822097320089704168506821222269655403064932390571952340816107912496018087160875152961771947059385895,
  5057004079484487033725382580828901509396619405394637336414628880487870744920218350088828827842736440664940425198282279,
  491943422131552958459281590085069783776118894854801042499829301415675620713117172028082553399252010141987041987949734541379339061667535191157355889776675202008075882089180785109502051463362331710357720882193432487861242687050,
  290705309932726966623525662185950429412665140467455799810446884715818769510794721242559628446853010013601451150912687759463148661775434167924074396083283791216685309784987335241112124
]
def dz54Chunk_28 : List Nat := [
  5654270260590085,
  79248499435625353793496844316182027,
  4599318017450920882420239483925505200921722450697462726205641084863090691708240465069083037427111872239139,
  8321322536054269269492152480350873865108354502894120957037051938209328270543350296208050453398197476568225143953143413747761968765684079266082694198913075553179542601884854426535484,
  157585857477777014334064949509475768289560455425626723811311390207799864411708954,
  5970256289851649189388050758601650306717867105973940896257656911798935601864899001599214269028179345244319953311786642238150069515079133742,
  250254197739239995569534769089901097098769797217088588266027280281983814415300048261369362154645773419564781114255331901047408936538342957,
  168965396285362599364103,
  9149391142024178047308188215660263828882791694740642619611103124338838509416871036077798032550613803145009802325122219769960532753747928215976146292367087393327185955367941840279062313307220544,
  8559594764351923303058652787681198735729102605603584611786787509982683383618198220011430135989792,
  230311988723965417677234771787704129708580644578714565507411237443290873661647062524459381885751601254664416213773121395381513770,
  7935831802481795426658932334100007216436742671321764651267090842300439287077189495257146169769453438463380995625879094693062579124650649628414689543475442985860554914380383802,
  44580814073039626807289248406535386460361510959317943964270596088357789395439361211265483105387615593051798511651701298490438092452006091598537151495831611164487942582503555780155,
  66718651147562894701968806627017903535105092729191089761117874383061193258294052136801324157813982625891071672985446609410393763006971871548887185748419895788658405796290271308467842512787681546118866332965621256179274780036302412,
  38667692375329589660792024436083000711476293613134921401706205310717638338300114403907395600343071331156748065178874226352878281627243165197991989921983044081205,
  11326398298197086522492106618548465874170075663436354382250930225787513762787513041890158279731418160142942250916006911322610359000893961737465709405403163273829978766441501230675134844474349297433284934229695051790659145,
  46746371697451595878619950389674239377529532589803799835978187394268017469213925779504424082205358586766538378062595164818896144035316778012139487593184416572330418823830116047500735037,
  213576530987476733885283902107796329205590016482187540660883247002561154676330431102334461231121889946044730173629856710214556187147062209422895
]
def dz54Chunk_29 : List Nat := [
  3641556210769873269163528,
  70386806992340070918,
  106557232376713595214727490057,
  6113542270313740244276752801871874930434740677405708499801204812348278851866907321392736262833993798248139151218873843419561516631062214216239,
  24640475178118187837197399265371262824602078213926489196718440353589745597012489774757347978449579420194,
  4938480254938053520050372580833078134190768805130026864702070755451022356834834622873895187014160957001320296884774,
  155733569588017368185976448869835123878192971803290090171180406383640376772121,
  12810098445301104678588110421812413840060876496714924139069904981724676149533135676646897719017568626064466247987651814738926748556868625904526121521,
  7568198969346805025732046418625134171843325338270072108288957966995241084208173532087353307291185942810642989680402558490769531611488774849856198705164904836438077483576,
  2542111248563744325283451241994,
  169206526044792330836333044220772416727034003566983134768301723953698765440381031856219677,
  5302652796725170593626453711722565714882708118968539646143402052872503618904037527361302796813788047729856902514219272669737,
  321008061043750675423356693970996978202751873228721005191063475865789936429906356935991345992796602212710792903021730516884152520912385091671089631863609710926279501206072,
  51398179237686878128684559864507024931667841408984192238363829742672230037328285584534870220758702384530129530326614341760224213396694614987885285174051235889397631973749709129908741990087185466945,
  20012012406715652624432818410346771162195057769707418482584818741313257811060135875931437380902696214684404329981684036432974663949604064528982337463965066026779503971472197865859875193012705939465463151360264346407579049437466493048959300487944118499683147282500575660211509806179096487352929,
  276399530461988963987437976247903648012784072765968,
  37243501815936575704693535483066508270636221664615217496606604762982655856706672043250713954330125932353741724883237810032280801968295450554363401660103958337190034582542940797195592758598152283584425821490554186612884696386535903980209232813034182119243167060514646011139224927997534,
  55188374724952838062759466029552965810942503396625416561187421323522330914428461450331377742440731762238530664849162199066182517541532111468069684005545931493336076998321064550524768626752133660510336854596
]
def dz54Chunk_30 : List Nat := [
  3406872792581637,
  6209672888069795336936240649,
  13619155002614367731411688969,
  3895773895681259043891129946514416977825209803047103883222909582278712561091657860636,
  189694065777491912681259746616110399136081469324277595821189421168072501690043224355916661166718286631689176656605383817412896298,
  22948230782633822259677014560784458019400088315761172395868636997034536299307355447446479745567,
  275157400314048746717782202157065447794897691892933871049504155458130211278952424139381958035274604430621900105966251071319930508161389387715176302129,
  16085859458508132865479235569720121803593560702504099265906196,
  35168061345147616828847252001438019014260689159235420290845504460413519323985270098699135427199603111637738549909943182173117547525369521668163868209,
  8975385639625082329428029905495600645515879493773384337888942500067602212167098840343475129916957132322,
  36012094817431203245902257687388153521939131892022322257654472762279367704281592526957278721167641632979244756060500215442040784853780696846785092528690,
  6113542440808088769930996305583013093791680674062644258053854651618066605444421857904613582314910668744502717194958818900819650427675969394223,
  15055364401051347948958387836430291782775934876476370192040615099382925595930287999071934464231334688736103492001657279245560423291090136577693675500490789951111789178724967628013562756559021303809774547309339927602724124117880409670502526204973881003663957,
  49017123449026945236858901848322892123859254273399536360133962385818700826004300674948568554648115524797563104941000310669159139057821860301862034963656650437734254131712909475137934679935551,
  4938480254938053520050372313120531220069040415747320910599577995958050984229173640375041937093660260179066450093606,
  11377652993350566282682576987827983785504738720031280631301755496420359169472090016764612001389356801805397956060418488302229381982764,
  37243501815936575704693535483066508270636221664615217496606604762982655856706672043250713954330125932353741724883237810032280801968295450554363401660103958337190034582540504626124527767423424159871178110538815669012213432714213545509897595715878314438367247695254835019227986944593502,
  543512765667687072119607015450532088582645654505818088432845405796151814848601228043173826404568815626866696564990679474967558713889643483380342574484576259688307246594080618839825603709033760710636780952807346771863114641925699453349753198832650664338228735116887
]
def dz54Chunk_31 : List Nat := [
  2795080692415927469340585758582763704813070,
  6226617940373698414404177417,
  2603121819314624890161443472254475,
  6721910813110043190535960490462630470767615925978331485910848492579077089118152591666242244294259264909885906299891694873971373323276679101044194519093811,
  5178371727387593926266949445077686691623523315019828607996113912377230662907624504449488855334278641123767079496887314984,
  213576530987476733885283902107796329205590016482187540660883247002561154676330431102334461231121889946044730173629856710214555992145376479029807,
  227604866940273491827187871503975747435860428242873668527410504903919561435032270053039043981977883642146921951572130898380329,
  13952259016968814099474874611500708231390734,
  307617323820757452807572819503118849097121138371118579907232490248497940526574702241923398558137864157306201437428975699223540551014873379258662643380685325866497980266083154222745433214560831,
  17854671034122876569438571461997623285424979118218720102834224903382741581827863617271520985782432227292031591097713481800674108142300052634061210700718884220213414302145680880629352934144575,
  377357066880772912920936616896369298483803130154142213292006995132390692331600638668093364703127063999565286976655260434912609846204647622581528087662003724057617473283695257394247332718854847518414116219245933102663,
  7048434549334277422846401903223395889656220958363923399224971520504642724799114663306393920399051058711097079590727513646934571983306125710682239203914887569973,
  15858133503352857268947604957855985253337686657273365381577913905335454345737224859942603877933646734856533303523234844893923225424796337712174734649829218335565201265678880314,
  37761418335282695643059544181411709159318954389334466628499062461524548033195190864909869700824321057165981017815417428162927519246296956469981794529557087796,
  11326397313924372343403205565129728930942407961082877085137881493948724139874135597532993616732325084663498475546192242377430772321730724022480153786701847229208663622406497542684902848646477018599371681444532511377808969,
  2542111248563744325283456493066,
  37243501815936575704693535483066508270636221664615217496606604762982655856706130265895001686390829520100653066582012049034090113506518821431721473541154353335157200145863430427070806827496730562471393238002045717952208392501041992837028183850608973536226123501249111179874918102732382,
  418707004222448525950791737947471913438975091737667877270851813107660103078419284004007086538646289122618171706743259410231617618028145911082348283913592842120735036352946517606982797536572892546782221969710531474956803852245803596
]

def dz54Chunk : Fin 32 → List Nat
  | ⟨0, _⟩ => dz54Chunk_0
  | ⟨1, _⟩ => dz54Chunk_1
  | ⟨2, _⟩ => dz54Chunk_2
  | ⟨3, _⟩ => dz54Chunk_3
  | ⟨4, _⟩ => dz54Chunk_4
  | ⟨5, _⟩ => dz54Chunk_5
  | ⟨6, _⟩ => dz54Chunk_6
  | ⟨7, _⟩ => dz54Chunk_7
  | ⟨8, _⟩ => dz54Chunk_8
  | ⟨9, _⟩ => dz54Chunk_9
  | ⟨10, _⟩ => dz54Chunk_10
  | ⟨11, _⟩ => dz54Chunk_11
  | ⟨12, _⟩ => dz54Chunk_12
  | ⟨13, _⟩ => dz54Chunk_13
  | ⟨14, _⟩ => dz54Chunk_14
  | ⟨15, _⟩ => dz54Chunk_15
  | ⟨16, _⟩ => dz54Chunk_16
  | ⟨17, _⟩ => dz54Chunk_17
  | ⟨18, _⟩ => dz54Chunk_18
  | ⟨19, _⟩ => dz54Chunk_19
  | ⟨20, _⟩ => dz54Chunk_20
  | ⟨21, _⟩ => dz54Chunk_21
  | ⟨22, _⟩ => dz54Chunk_22
  | ⟨23, _⟩ => dz54Chunk_23
  | ⟨24, _⟩ => dz54Chunk_24
  | ⟨25, _⟩ => dz54Chunk_25
  | ⟨26, _⟩ => dz54Chunk_26
  | ⟨27, _⟩ => dz54Chunk_27
  | ⟨28, _⟩ => dz54Chunk_28
  | ⟨29, _⟩ => dz54Chunk_29
  | ⟨30, _⟩ => dz54Chunk_30
  | ⟨31, _⟩ => dz54Chunk_31
  | ⟨_ + 32, h⟩ => absurd h (by omega)

def W_DblZeroCK5E1K4E2 (w : Word) : Prop :=
  ∃ c : Fin 32, ∃ v ∈ dz54Chunk c, decWord (unpack55Word v) = w

def B_DblZeroCK5E1K4E2 (w : Word) : Prop :=
  ∃ c : Fin 32, ∃ v ∈ dz54Chunk c, invWord (decWord (unpack55Word v)) = w

theorem DblZeroCK5E1K4E2_inv_iff (w : Word) : B_DblZeroCK5E1K4E2 w ↔ W_DblZeroCK5E1K4E2 (invWord w) := by
  constructor
  · rintro ⟨c, v, hmem, rfl⟩; exact ⟨c, v, hmem, (invWord_invWord _).symm⟩
  · rintro ⟨c, v, hmem, heq⟩; exact ⟨c, v, hmem, by rw [← invWord_invWord w, heq]⟩

def dz54ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 35, .neg 44, .pos 1, .pos 35, .neg 43, .neg 69, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 78, .neg 35, .neg 44, .neg 52, .neg 61, .pos 1, .pos 52, .pos 44, .pos 35, .neg 60, .neg 85, .pos 1, .pos 60, .neg 35, .neg 44, .neg 52, .pos 1, .pos 44, .pos 35, .neg 59, .neg 70, .neg 115, .neg 132, .neg 1, .pos 11, .neg 10, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 35, .neg 44, .pos 1, .pos 35, .neg 43, .neg 69, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11, .pos 1]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def dz54ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 143, .pos 122, .neg 123, .neg 189]
  | ⟨1, _⟩ => [.pos 234, .pos 205, .pos 69, .pos 43, .neg 35, .neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .pos 70, .pos 59, .neg 35, .neg 44, .neg 1, .pos 52, .pos 44, .pos 35, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 85, .pos 60, .neg 35, .neg 44, .neg 52, .neg 1, .pos 61, .pos 52, .pos 44, .pos 35, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 86, .pos 78, .neg 79, .neg 176]
  | ⟨2, _⟩ => [.pos 102, .pos 92, .pos 69, .pos 43, .neg 35, .neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .pos 70, .pos 59, .neg 35, .neg 44, .neg 1, .pos 52, .pos 44, .pos 35, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def dz54ObsM1 : Word := [.pos 1]
def dz54ObsM2 : Word := [.pos 43]
def dz54ObsM3 : Word := [.neg 35]
def dz54ObsPre : Word := [.pos 3, .neg 7]
def dz54ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
def dz54ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 6]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 59, .neg 35, .neg 44, .pos 1, .pos 35, .neg 43, .neg 69, .neg 1, .neg 1, .neg 1, .pos 2, .neg 11]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 43, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def dz54ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 143, .pos 122, .neg 123, .neg 189]
  | ⟨1, _⟩ => [.pos 234, .pos 205, .pos 69, .pos 43, .neg 35, .neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .pos 70, .pos 59, .neg 35, .neg 44, .neg 1, .pos 52, .pos 44, .pos 35, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 85, .pos 60, .neg 35, .neg 44, .neg 52, .neg 1, .pos 61, .pos 52, .pos 44, .pos 35, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 86, .pos 78, .neg 79, .neg 176]
  | ⟨2, _⟩ => [.pos 102, .pos 92, .pos 69, .pos 43, .neg 35, .neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .pos 70, .pos 59, .neg 35, .neg 44, .neg 1, .pos 52, .pos 44, .pos 35, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def dz54ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 69]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 60, .neg 35, .neg 44, .neg 52, .pos 1, .pos 44, .pos 35, .neg 59, .neg 70, .pos 1, .pos 59, .neg 35, .neg 44, .pos 1, .pos 35, .neg 43, .neg 69, .neg 92, .pos 1, .pos 69]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 43, .neg 1, .pos 69]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def dz54ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 35, .neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 70, .pos 59, .neg 35, .neg 44, .neg 1, .pos 52, .pos 44, .pos 35, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 85, .pos 60, .neg 35, .neg 44, .neg 52, .neg 1, .pos 61, .pos 52, .pos 44, .pos 35, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 86, .pos 78, .neg 79, .neg 204]
  | ⟨1, _⟩ => [.neg 35, .neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 35, .neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11, .pos 1, .pos 132, .pos 115, .pos 70, .pos 59, .neg 35, .neg 44, .neg 1, .pos 52, .pos 44, .pos 35, .neg 60, .neg 1, .pos 85, .pos 60, .neg 35, .neg 44, .neg 52, .neg 1, .pos 61, .pos 52, .pos 44, .pos 35, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def dz54ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 69, .pos 43]
  | ⟨1, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 60, .neg 35, .neg 44, .neg 52, .pos 1, .pos 44, .pos 35, .neg 59, .neg 70, .pos 1, .pos 59, .neg 35, .neg 44, .pos 1, .pos 35, .neg 43, .neg 69, .neg 92, .pos 1, .pos 69, .pos 43]
  | ⟨2, _⟩ => [.pos 2, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 35, .neg 43, .neg 1, .pos 69, .pos 43]
  | ⟨_ + 3, h⟩ => absurd h (by omega)
def dz54ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 70, .pos 59, .neg 35, .neg 44, .neg 1, .pos 52, .pos 44, .pos 35, .neg 60, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 85, .pos 60, .neg 35, .neg 44, .neg 52, .neg 1, .pos 61, .pos 52, .pos 44, .pos 35, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .pos 11, .neg 2, .pos 1, .pos 1, .pos 1, .pos 86, .pos 78, .neg 79, .neg 204]
  | ⟨1, _⟩ => [.neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 44, .pos 35, .neg 59, .neg 1, .neg 1, .neg 1, .neg 1, .pos 10, .neg 11, .pos 1, .pos 132, .pos 115, .pos 70, .pos 59, .neg 35, .neg 44, .neg 1, .pos 52, .pos 44, .pos 35, .neg 60, .neg 1, .pos 85, .pos 60, .neg 35, .neg 44, .neg 52, .neg 1, .pos 61, .pos 52, .pos 44, .pos 35, .neg 78, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 2]
  | ⟨_ + 3, h⟩ => absurd h (by omega)

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private def checkDz54Packed (v : Nat) : Bool := checkJointNfa4Only m4_6 dz54Nfa4OpNat v
private theorem dz54Chunk_0_ok : dz54Chunk_0.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_1_ok : dz54Chunk_1.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_2_ok : dz54Chunk_2.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_3_ok : dz54Chunk_3.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_4_ok : dz54Chunk_4.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_5_ok : dz54Chunk_5.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_6_ok : dz54Chunk_6.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_7_ok : dz54Chunk_7.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_8_ok : dz54Chunk_8.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_9_ok : dz54Chunk_9.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_10_ok : dz54Chunk_10.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_11_ok : dz54Chunk_11.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_12_ok : dz54Chunk_12.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_13_ok : dz54Chunk_13.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_14_ok : dz54Chunk_14.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_15_ok : dz54Chunk_15.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_16_ok : dz54Chunk_16.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_17_ok : dz54Chunk_17.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_18_ok : dz54Chunk_18.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_19_ok : dz54Chunk_19.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_20_ok : dz54Chunk_20.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_21_ok : dz54Chunk_21.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_22_ok : dz54Chunk_22.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_23_ok : dz54Chunk_23.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_24_ok : dz54Chunk_24.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_25_ok : dz54Chunk_25.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_26_ok : dz54Chunk_26.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_27_ok : dz54Chunk_27.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_28_ok : dz54Chunk_28.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_29_ok : dz54Chunk_29.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_30_ok : dz54Chunk_30.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_31_ok : dz54Chunk_31.all checkDz54Packed = true := Eq.refl true
private theorem dz54Chunk_all_ok (c : Fin 32) : (dz54Chunk c).all checkDz54Packed = true := by
  rcases c with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact dz54Chunk_0_ok
  | 1, _ => exact dz54Chunk_1_ok
  | 2, _ => exact dz54Chunk_2_ok
  | 3, _ => exact dz54Chunk_3_ok
  | 4, _ => exact dz54Chunk_4_ok
  | 5, _ => exact dz54Chunk_5_ok
  | 6, _ => exact dz54Chunk_6_ok
  | 7, _ => exact dz54Chunk_7_ok
  | 8, _ => exact dz54Chunk_8_ok
  | 9, _ => exact dz54Chunk_9_ok
  | 10, _ => exact dz54Chunk_10_ok
  | 11, _ => exact dz54Chunk_11_ok
  | 12, _ => exact dz54Chunk_12_ok
  | 13, _ => exact dz54Chunk_13_ok
  | 14, _ => exact dz54Chunk_14_ok
  | 15, _ => exact dz54Chunk_15_ok
  | 16, _ => exact dz54Chunk_16_ok
  | 17, _ => exact dz54Chunk_17_ok
  | 18, _ => exact dz54Chunk_18_ok
  | 19, _ => exact dz54Chunk_19_ok
  | 20, _ => exact dz54Chunk_20_ok
  | 21, _ => exact dz54Chunk_21_ok
  | 22, _ => exact dz54Chunk_22_ok
  | 23, _ => exact dz54Chunk_23_ok
  | 24, _ => exact dz54Chunk_24_ok
  | 25, _ => exact dz54Chunk_25_ok
  | 26, _ => exact dz54Chunk_26_ok
  | 27, _ => exact dz54Chunk_27_ok
  | 28, _ => exact dz54Chunk_28_ok
  | 29, _ => exact dz54Chunk_29_ok
  | 30, _ => exact dz54Chunk_30_ok
  | 31, _ => exact dz54Chunk_31_ok
  | _ + 32, h => omega

private theorem dz54_obs_diag : ∀ i : Fin 3, W_DblZeroCK5E1K4E2 (dz54ObsU i ++ dz54ObsV i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, dz54Chunk_12[6]'(by decide), List.getElem_mem (l := dz54Chunk_12) (n := 6) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨9, by decide⟩, dz54Chunk_9[18]'(by decide), List.getElem_mem (l := dz54Chunk_9) (n := 18) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨10, by decide⟩, dz54Chunk_10[17]'(by decide), List.getElem_mem (l := dz54Chunk_10) (n := 17) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dz54_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_DblZeroCK5E1K4E2 (dz54ObsU i ++ dz54ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨7, by decide⟩, dz54Chunk_7[14]'(by decide), List.getElem_mem (l := dz54Chunk_7) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨30, by decide⟩, dz54Chunk_30[3]'(by decide), List.getElem_mem (l := dz54Chunk_30) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, dz54Chunk_19[4]'(by decide), List.getElem_mem (l := dz54Chunk_19) (n := 4) (by decide), by rfl⟩
private theorem dz54_obs_ann : ∀ i : Fin 3, B_DblZeroCK5E1K4E2 (dz54ObsU i ++ (dz54ObsM1 ++ (dz54ObsM1 ++ (dz54ObsM1 ++ (dz54ObsM2 ++ (dz54ObsM3 ++ dz54ObsTail))))))
  | ⟨0, _⟩ => ⟨⟨31, by decide⟩, dz54Chunk_31[0]'(by decide), List.getElem_mem (l := dz54Chunk_31) (n := 0) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨3, by decide⟩, dz54Chunk_3[2]'(by decide), List.getElem_mem (l := dz54Chunk_3) (n := 2) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨9, by decide⟩, dz54Chunk_9[17]'(by decide), List.getElem_mem (l := dz54Chunk_9) (n := 17) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dz54_obs_pre : W_DblZeroCK5E1K4E2 (dz54ObsPre ++ dz54ObsTail) :=
  ⟨⟨2, by decide⟩, dz54Chunk_2[0]'(by decide), List.getElem_mem (l := dz54Chunk_2) (n := 0) (by decide), by rfl⟩
private theorem dz54_obs_p1_diag : ∀ i : Fin 3, W_DblZeroCK5E1K4E2 ((dz54ObsP1 i ++ dz54ObsM1) ++ dz54ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨12, by decide⟩, dz54Chunk_12[6]'(by decide), List.getElem_mem (l := dz54Chunk_12) (n := 6) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨9, by decide⟩, dz54Chunk_9[18]'(by decide), List.getElem_mem (l := dz54Chunk_9) (n := 18) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨26, by decide⟩, dz54Chunk_26[6]'(by decide), List.getElem_mem (l := dz54Chunk_26) (n := 6) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dz54_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_DblZeroCK5E1K4E2 ((dz54ObsP1 i ++ dz54ObsM1) ++ dz54ObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨7, by decide⟩, dz54Chunk_7[14]'(by decide), List.getElem_mem (l := dz54Chunk_7) (n := 14) (by decide), by rfl⟩
  · exact ⟨⟨30, by decide⟩, dz54Chunk_30[3]'(by decide), List.getElem_mem (l := dz54Chunk_30) (n := 3) (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, dz54Chunk_19[4]'(by decide), List.getElem_mem (l := dz54Chunk_19) (n := 4) (by decide), by rfl⟩
private theorem dz54_obs_p2_diag : ∀ i : Fin 3, W_DblZeroCK5E1K4E2 ((dz54ObsP2 i ++ dz54ObsM2) ++ dz54ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨11, by decide⟩, dz54Chunk_11[7]'(by decide), List.getElem_mem (l := dz54Chunk_11) (n := 7) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨26, by decide⟩, dz54Chunk_26[2]'(by decide), List.getElem_mem (l := dz54Chunk_26) (n := 2) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨11, by decide⟩, dz54Chunk_11[17]'(by decide), List.getElem_mem (l := dz54Chunk_11) (n := 17) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dz54_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_DblZeroCK5E1K4E2 ((dz54ObsP2 i ++ dz54ObsM2) ++ dz54ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨17, by decide⟩, dz54Chunk_17[1]'(by decide), List.getElem_mem (l := dz54Chunk_17) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, dz54Chunk_19[10]'(by decide), List.getElem_mem (l := dz54Chunk_19) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨12, by decide⟩, dz54Chunk_12[17]'(by decide), List.getElem_mem (l := dz54Chunk_12) (n := 17) (by decide), by rfl⟩
private theorem dz54_obs_p3_diag : ∀ i : Fin 3, W_DblZeroCK5E1K4E2 ((dz54ObsP3 i ++ dz54ObsM3) ++ dz54ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨11, by decide⟩, dz54Chunk_11[7]'(by decide), List.getElem_mem (l := dz54Chunk_11) (n := 7) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨26, by decide⟩, dz54Chunk_26[2]'(by decide), List.getElem_mem (l := dz54Chunk_26) (n := 2) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨11, by decide⟩, dz54Chunk_11[17]'(by decide), List.getElem_mem (l := dz54Chunk_11) (n := 17) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem dz54_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_DblZeroCK5E1K4E2 ((dz54ObsP3 i ++ dz54ObsM3) ++ dz54ObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨17, by decide⟩, dz54Chunk_17[1]'(by decide), List.getElem_mem (l := dz54Chunk_17) (n := 1) (by decide), by rfl⟩
  · exact ⟨⟨19, by decide⟩, dz54Chunk_19[10]'(by decide), List.getElem_mem (l := dz54Chunk_19) (n := 10) (by decide), by rfl⟩
  · exact ⟨⟨12, by decide⟩, dz54Chunk_12[17]'(by decide), List.getElem_mem (l := dz54Chunk_12) (n := 17) (by decide), by rfl⟩
end

/-- Concrete `E2ThreeFactorObs15Schema` instantiation on `DblZeroC_k5e1_k4e2(2053)` (`1,172` unfiltered words)! -/
def dz54Obs15Schema : E2ThreeFactorObs15Schema W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2 where
  u := dz54ObsU; v := dz54ObsV; hdiag := dz54_obs_diag; hupper := dz54_obs_upper
  m1 := dz54ObsM1; m2 := dz54ObsM2; m3 := dz54ObsM3; pre := dz54ObsPre; tail := dz54ObsTail
  hann := dz54_obs_ann; hpre := dz54_obs_pre
  p1 := dz54ObsP1; q1 := dz54ObsQ1; hdiag1 := dz54_obs_p1_diag; hupper1 := dz54_obs_p1_upper
  p2 := dz54ObsP2; q2 := dz54ObsQ2; hdiag2 := dz54_obs_p2_diag; hupper2 := dz54_obs_p2_upper
  p3 := dz54ObsP3; q3 := dz54ObsQ3; hdiag3 := dz54_obs_p3_diag; hupper3 := dz54_obs_p3_upper

/-- `[机证]` 18TH ATLAS FAMILY `DblZeroC_k5e1_k4e2(2053)` (`62`c / `76` AST, `1,172` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field` proves `4 <= r_K`
    over EVERY `[FieldK K]` (char 0 AND finite characteristic)! -/
theorem theorem_DblZeroCK5E1K4E2_rK_ge_4_every_field (K : Type) [FieldK K] :
    utDblZeroCK5E1K4E2.isClosed 0 = true ∧
    utDblZeroCK5E1K4E2.astSize = 76 ∧
    (∀ w, B_DblZeroCK5E1K4E2 w ↔ W_DblZeroCK5E1K4E2 (invWord w)) ∧
    (∀ w, W_DblZeroCK5E1K4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_DblZeroCK5E1K4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2) := by
  refine ⟨utDblZeroCK5E1K4E2_isClosed, utDblZeroCK5E1K4E2_astSize, DblZeroCK5E1K4E2_inv_iff, ?_, ?_,
    theorem_general_e2_3factor_obs15_forces_rK_ge_4_every_field K W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2 dz54Obs15Schema⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_6 dz54Nfa4OpNat (List.all_eq_true.mp (dz54Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Only_sound m4_6 dz54Nfa4OpNat (List.all_eq_true.mp (dz54Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 18TH ATLAS FAMILY CROWN JEWEL (`DblZeroC_k5e1_k4e2(2053)`, `62`c / `76` AST, `1,172` UNFILTERED WORDS):
    Over EVERY `[OrderedFieldK K]`, EXACT Side-B `4 = r_K = r_+ = r_NFA` holds! -/
theorem theorem_DblZeroCK5E1K4E2_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utDblZeroCK5E1K4E2.isClosed 0 = true ∧
    utDblZeroCK5E1K4E2.astSize = 76 ∧
    (∀ w, B_DblZeroCK5E1K4E2 w ↔ W_DblZeroCK5E1K4E2 (invWord w)) ∧
    (∀ w, W_DblZeroCK5E1K4E2 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_DblZeroCK5E1K4E2 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2) ∧
    SignedPromiseCertifies (nfaToNonNeg K dz54NFA4).rep W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2) ∧
    NonNegPromiseCertifies (nfaToNonNeg K dz54NFA4) W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2) ∧
    NFAPromiseCertifies dz54NFA4 W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2 := by
  have hbase := theorem_DblZeroCK5E1K4E2_rK_ge_4_every_field K
  have h4 := hbase.2.2.2.2.2
  have hnfa : NFAPromiseCertifies dz54NFA4 W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2 := by
    constructor
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_6 dz54Nfa4OpNat (List.all_eq_true.mp (dz54Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      exact (evalNfa4Nat_iff m4_6 dz54Nfa4OpNat (unpack55Word v) hpd.1).mp hc.2.1
    · rintro w ⟨c, v, hmem, rfl⟩
      have hc := checkJointNfa4Only_sound m4_6 dz54Nfa4OpNat (List.all_eq_true.mp (dz54Chunk_all_ok c) v hmem)
      have hpd := pd_of_checkPdNatWord hc.1
      intro hacc
      rw [← decWord_invWordNat hpd.1] at hacc
      have ht := (evalNfa4Nat_iff m4_6 dz54Nfa4OpNat (invWordNat (unpack55Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
      rw [hc.2.2] at ht; cases ht
  have hnn := theorem_nfa_compiles_to_nonneg K dz54NFA4 W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2 hnfa
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    h4, hnn,
    fun r hr nn hcert => h4 r hr nn.rep hcert, hnn,
    fun r hr A hA => h4 r hr (nfaToNonNeg K A).rep (theorem_nfa_compiles_to_nonneg K A W_DblZeroCK5E1K4E2 B_DblZeroCK5E1K4E2 hA),
    hnfa⟩

end Track62EDblZeroCK5E1K4E2
